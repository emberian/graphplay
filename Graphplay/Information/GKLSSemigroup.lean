/-
# Graphplay.Information.GKLSSemigroup

**The Gorini–Kossakowski–Sudarshan–Lindblad semigroup `exp (t • 𝓛)` of a weighted
graph with jump operators, its exact reduction to the unitary walk on equitable
dark sectors, and a three-site dephasing-assisted transport witness.**

1. **Generator and semigroup** (`hamiltonianLiouvillian`, `gklsGenerator`,
   `lindbladSemigroup`): for a finite family `jumps : Finset (ℝ × Matrix V V ℂ)` of
   rates and jump operators,
   `𝓛 ρ = -i [A, ρ] + ∑ (γ, L) ∈ jumps, γ • 𝒟_L ρ` is a continuous linear map on
   `Matrix V V ℂ`, and `lindbladSemigroup G jumps t = exp (t • 𝓛)`.

2. **Decoherence-free reduction** (`lindbladSemigroup_eq_unitary_of_darkSubspace`,
   `lindbladSemigroup_eq_unitary_of_moduleDarkSubspace`): on states supported in
   the equitable dark sector (jumps factoring through the cell projector), or in a
   module-cell dark subspace (cell-diagonal jumps), the open-system semigroup
   coincides with the unitary walk `ρ ↦ U(t) ρ U(t)ᴴ` at every `t : ℝ`, and the
   powers of the two generators agree on the state
   (`gklsGenerator_pow_apply_eq_of_darkSubspace`,
   `gklsGenerator_pow_apply_eq_of_moduleDarkSubspace`).

3. **Dephasing-assisted transport** (`lambdaGraph`, `lambdaGraph_coherent_arrival_eq_zero`,
   `lambdaGraph_dephasing_arrival_pos`): on the three-site graph `0 — 2 — 1` the
   antisymmetric state `(|0⟩ - |1⟩)/√2` is an eigenstate that never reaches site `2`
   under the coherent walk, while local dephasing `L = |0⟩⟨0|` at any rate `γ > 0`
   produces arrival probability `γ t³ / 6 + O(t⁴) > 0` at site `2`.
-/

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Graphplay.Information.EquitableEntanglementDFS

open scoped Matrix ComplexOrder NNReal
open NormedSpace

universe u v

namespace Graphplay
namespace Information

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

-- Continuous linear maps on `Matrix V V ℂ` are taken with respect to the norm topology, so
-- that they form a Banach algebra carrying `NormedSpace.exp`.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-! ## 1. The GKLS generator and its semigroup -/

section Generator

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The dissipator `ρ ↦ 𝒟_L ρ` as a linear map. -/
noncomputable def lindbladDissipatorLin (L : Matrix V V ℂ) :
    Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ :=
  LinearMap.mulLeft ℂ L ∘ₗ LinearMap.mulRight ℂ Lᴴ
    - (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ (Lᴴ * L) + LinearMap.mulRight ℂ (Lᴴ * L))

@[simp]
theorem lindbladDissipatorLin_apply (L ρ : Matrix V V ℂ) :
    lindbladDissipatorLin L ρ = lindbladDissipator L ρ := by
  simp [lindbladDissipatorLin, lindbladDissipator, Matrix.mul_assoc]

/-- The Hamiltonian (von Neumann) Liouvillian `ρ ↦ -i [A, ρ]` of the walk on `G`. -/
noncomputable def hamiltonianLiouvillian (G : WeightedGraph V) :
    Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  LinearMap.toContinuousLinearMap
    ((-Complex.I) • (LinearMap.mulLeft ℂ G.adj - LinearMap.mulRight ℂ G.adj))

@[simp]
theorem hamiltonianLiouvillian_apply (G : WeightedGraph V) (ρ : Matrix V V ℂ) :
    hamiltonianLiouvillian G ρ = -Complex.I • (G.adj * ρ - ρ * G.adj) := by
  simp [hamiltonianLiouvillian]

/-- The **GKLS generator**
`𝓛 ρ = -i [A, ρ] + ∑ (γ, L) ∈ jumps, γ • 𝒟_L ρ`
of the walk on `G` with rates and jump operators `jumps`. -/
noncomputable def gklsGenerator (G : WeightedGraph V) (jumps : Finset (ℝ × Matrix V V ℂ)) :
    Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  hamiltonianLiouvillian G +
    ∑ p ∈ jumps, (p.1 : ℂ) • LinearMap.toContinuousLinearMap (lindbladDissipatorLin p.2)

theorem gklsGenerator_apply (G : WeightedGraph V) (jumps : Finset (ℝ × Matrix V V ℂ))
    (ρ : Matrix V V ℂ) :
    gklsGenerator G jumps ρ =
      -Complex.I • (G.adj * ρ - ρ * G.adj) +
        ∑ p ∈ jumps, (p.1 : ℂ) • lindbladDissipator p.2 ρ := by
  simp [gklsGenerator]

/-- Without jumps the GKLS generator is the Hamiltonian Liouvillian. -/
@[simp]
theorem gklsGenerator_empty (G : WeightedGraph V) :
    gklsGenerator G ∅ = hamiltonianLiouvillian G := by
  simp [gklsGenerator]

/-- Where every dissipator vanishes the generator acts as the Hamiltonian Liouvillian. -/
theorem gklsGenerator_apply_of_dissipator_eq_zero (G : WeightedGraph V)
    {jumps : Finset (ℝ × Matrix V V ℂ)} {ρ : Matrix V V ℂ}
    (h : ∀ p ∈ jumps, lindbladDissipator p.2 ρ = 0) :
    gklsGenerator G jumps ρ = hamiltonianLiouvillian G ρ := by
  rw [gklsGenerator_apply, hamiltonianLiouvillian_apply, Finset.sum_eq_zero, add_zero]
  intro p hp
  rw [h p hp, smul_zero]

/-- The **GKLS quantum dynamical semigroup** `Λ_t = exp (t • 𝓛)`. -/
noncomputable def lindbladSemigroup (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (t : ℝ) : Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  NormedSpace.exp ((t : ℂ) • gklsGenerator G jumps)

/-- The semigroup in real-scalar form: `Λ_t = exp (t • 𝓛)` with `t : ℝ` acting on the
complex Banach algebra of superoperators. -/
theorem lindbladSemigroup_eq_exp_smul (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (t : ℝ) :
    lindbladSemigroup G jumps t = NormedSpace.exp (t • gklsGenerator G jumps) := by
  unfold lindbladSemigroup
  congr 1

@[simp]
theorem lindbladSemigroup_zero (G : WeightedGraph V) (jumps : Finset (ℝ × Matrix V V ℂ)) :
    lindbladSemigroup G jumps 0 = 1 := by
  simp [lindbladSemigroup, NormedSpace.exp_zero]

/-- Semigroup law `Λ_{s+t} = Λ_s ∘ Λ_t`. -/
theorem lindbladSemigroup_add (G : WeightedGraph V) (jumps : Finset (ℝ × Matrix V V ℂ))
    (s t : ℝ) :
    lindbladSemigroup G jumps (s + t) = lindbladSemigroup G jumps s * lindbladSemigroup G jumps t := by
  unfold lindbladSemigroup
  rw [Complex.ofReal_add, add_smul]
  have hc : Commute ((s : ℂ) • gklsGenerator G jumps) ((t : ℂ) • gklsGenerator G jumps) :=
    ((Commute.refl (gklsGenerator G jumps)).smul_left _).smul_right _
  let _ : NormedAlgebra ℚ (Matrix V V ℂ →L[ℂ] Matrix V V ℂ) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.exp_add_of_commute (𝔸 := Matrix V V ℂ →L[ℂ] Matrix V V ℂ) hc

private theorem hasDerivAt_comp_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {f' : E} {t : ℝ} (h : HasDerivAt f f' (t : ℂ)) :
    HasDerivAt (fun s : ℝ => f (s : ℂ)) f' t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
    simpa using (hasDerivAt_id t).ofReal_comp
  have h2 := HasDerivAt.scomp t h h1
  rw [one_smul] at h2
  exact h2

/-- Complex-time master equation, generator on the left. -/
theorem exp_smul_gklsGenerator_hasDerivAt (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp (u • gklsGenerator G jumps) ρ)
      (gklsGenerator G jumps (NormedSpace.exp (z • gklsGenerator G jumps) ρ)) z :=
  ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gklsGenerator G jumps) z).clm_apply
    (hasDerivAt_const z ρ)).congr_deriv (by simp only [map_zero, add_zero]; rfl)

/-- Complex-time master equation, generator on the right. -/
theorem exp_smul_gklsGenerator_hasDerivAt' (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (z : ℂ) :
    HasDerivAt (fun u : ℂ => NormedSpace.exp (u • gklsGenerator G jumps) ρ)
      (NormedSpace.exp (z • gklsGenerator G jumps) (gklsGenerator G jumps ρ)) z :=
  ((hasDerivAt_exp_smul_const (𝕂 := ℂ) (gklsGenerator G jumps) z).clm_apply
    (hasDerivAt_const z ρ)).congr_deriv (by simp only [map_zero, add_zero]; rfl)

/-- Master equation, generator on the left: `d/dt Λ_t ρ = 𝓛 (Λ_t ρ)`. -/
theorem lindbladSemigroup_hasDerivAt (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lindbladSemigroup G jumps s ρ)
      (gklsGenerator G jumps (lindbladSemigroup G jumps t ρ)) t :=
  hasDerivAt_comp_ofReal (exp_smul_gklsGenerator_hasDerivAt G jumps ρ (t : ℂ))

/-- Master equation, generator on the right: `d/dt Λ_t ρ = Λ_t (𝓛 ρ)`. -/
theorem lindbladSemigroup_hasDerivAt' (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => lindbladSemigroup G jumps s ρ)
      (lindbladSemigroup G jumps t (gklsGenerator G jumps ρ)) t :=
  hasDerivAt_comp_ofReal (exp_smul_gklsGenerator_hasDerivAt' G jumps ρ (t : ℂ))

theorem evolve_eq_exp_smul (G : WeightedGraph V) (s : ℝ) :
    G.evolve s = NormedSpace.exp ((s : ℂ) • (-Complex.I • G.adj)) := by
  rw [WeightedGraph.evolve, smul_smul, mul_neg, mul_comm]
  rfl

theorem evolve_conjTranspose_eq_exp_smul (G : WeightedGraph V) (s : ℝ) :
    (G.evolve s)ᴴ = NormedSpace.exp ((s : ℂ) • (Complex.I • G.adj)) := by
  rw [G.evolve_conjTranspose, WeightedGraph.evolve, smul_smul, Complex.ofReal_neg, mul_neg,
    neg_neg, mul_comm]
  rfl

/-- Schrödinger equation for the walk propagator: `d/dt U(t) = -i A U(t)`. -/
theorem evolve_hasDerivAt (G : WeightedGraph V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G.evolve s) ((-Complex.I • G.adj) * G.evolve t) t := by
  simp only [evolve_eq_exp_smul]
  exact hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const' (𝕂 := ℂ) (-Complex.I • G.adj) (t : ℂ))

/-- Adjoint Schrödinger equation: `d/dt U(t)ᴴ = U(t)ᴴ (i A)`. -/
theorem evolve_conjTranspose_hasDerivAt (G : WeightedGraph V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (G.evolve s)ᴴ) ((G.evolve t)ᴴ * (Complex.I • G.adj)) t := by
  simp only [evolve_conjTranspose_eq_exp_smul]
  exact hasDerivAt_comp_ofReal
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) (Complex.I • G.adj) (t : ℂ))

/-- Heisenberg–von Neumann equation for the unitary walk:
`d/dt (U(t) ρ U(t)ᴴ) = -i [A, U(t) ρ U(t)ᴴ]`. -/
theorem evolve_conj_hasDerivAt (G : WeightedGraph V) (ρ : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => G.evolve s * ρ * (G.evolve s)ᴴ)
      (hamiltonianLiouvillian G (G.evolve t * ρ * (G.evolve t)ᴴ)) t := by
  refine (((evolve_hasDerivAt G t).mul_const ρ).fun_mul
    (evolve_conjTranspose_hasDerivAt G t)).congr_deriv ?_
  rw [hamiltonianLiouvillian_apply]
  simp only [Matrix.mul_smul, Matrix.mul_assoc, smul_sub, neg_smul]
  rw [neg_mul, Matrix.smul_mul, sub_neg_eq_add]

/-- **Decoherence-free reduction.**  If every dissipator vanishes along the unitary
orbit of `ρ₀`, the GKLS semigroup acts on `ρ₀` as the unitary walk at every time. -/
theorem lindbladSemigroup_eq_unitary_of_dissipator_eq_zero (G : WeightedGraph V)
    {jumps : Finset (ℝ × Matrix V V ℂ)} {ρ₀ : Matrix V V ℂ}
    (hdiss : ∀ t : ℝ, ∀ p ∈ jumps,
      lindbladDissipator p.2 (G.evolve t * ρ₀ * (G.evolve t)ᴴ) = 0) (t : ℝ) :
    lindbladSemigroup G jumps t ρ₀ = G.evolve t * ρ₀ * (G.evolve t)ᴴ := by
  have key : (fun s : ℝ => lindbladSemigroup G jumps s ρ₀) =
      fun s : ℝ => G.evolve s * ρ₀ * (G.evolve s)ᴴ := by
    refine ODE_solution_unique_univ (v := fun _ σ => gklsGenerator G jumps σ)
      (s := fun _ => Set.univ) (K := ‖gklsGenerator G jumps‖₊) (t₀ := 0)
      (fun _ => (gklsGenerator G jumps).lipschitzWith.lipschitzOnWith)
      (fun s => ⟨lindbladSemigroup_hasDerivAt G jumps ρ₀ s, trivial⟩)
      (fun s => ⟨?_, trivial⟩) ?_
    · rw [gklsGenerator_apply_of_dissipator_eq_zero G (hdiss s)]
      exact evolve_conj_hasDerivAt G ρ₀ s
    · simp [G.evolve_zero]
  exact congrFun key t

/-- The unitary walk is the jump-free GKLS semigroup:
`exp (t • 𝓗) ρ = U(t) ρ U(t)ᴴ`. -/
theorem lindbladSemigroup_empty_apply (G : WeightedGraph V) (ρ : Matrix V V ℂ) (t : ℝ) :
    lindbladSemigroup G ∅ t ρ = G.evolve t * ρ * (G.evolve t)ᴴ :=
  lindbladSemigroup_eq_unitary_of_dissipator_eq_zero G (fun _ _ hp => by simp at hp) t

theorem lindbladSemigroup_zero_apply (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) :
    lindbladSemigroup G jumps 0 ρ = ρ := by
  rw [lindbladSemigroup_zero]
  rfl

theorem gklsGenerator_pow_succ_apply (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (n : ℕ) (ρ : Matrix V V ℂ) :
    (gklsGenerator G jumps ^ (n + 1)) ρ = gklsGenerator G jumps ((gklsGenerator G jumps ^ n) ρ) := by
  rw [pow_succ']
  rfl

/-- Entrywise master equation for the real part of a matrix element of `Λ_t ρ`. -/
theorem lindbladSemigroup_apply_re_hasDerivAt (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (i j : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (lindbladSemigroup G jumps s ρ i j).re)
      ((lindbladSemigroup G jumps t (gklsGenerator G jumps ρ) i j).re) t := by
  let entry : Matrix V V ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hc : HasDerivAt
      (fun z : ℂ => entry (NormedSpace.exp (z • gklsGenerator G jumps) ρ))
      (entry (NormedSpace.exp ((t : ℂ) • gklsGenerator G jumps) (gklsGenerator G jumps ρ)))
      (t : ℂ) :=
    entry.hasFDerivAt.comp_hasDerivAt _ (exp_smul_gklsGenerator_hasDerivAt' G jumps ρ (t : ℂ))
  exact hc.real_of_complex

/-- Stationary states: if `𝓛 ρ = 0` then `Λ_t ρ = ρ` at every time. -/
theorem lindbladSemigroup_apply_of_generator_eq_zero (G : WeightedGraph V)
    {jumps : Finset (ℝ × Matrix V V ℂ)} {ρ : Matrix V V ℂ}
    (h : gklsGenerator G jumps ρ = 0) (t : ℝ) :
    lindbladSemigroup G jumps t ρ = ρ := by
  have key : (fun s : ℝ => lindbladSemigroup G jumps s ρ) = fun _ : ℝ => ρ := by
    refine ODE_solution_unique_univ (v := fun _ σ => gklsGenerator G jumps σ)
      (s := fun _ => Set.univ) (K := ‖gklsGenerator G jumps‖₊) (t₀ := 0)
      (fun _ => (gklsGenerator G jumps).lipschitzWith.lipschitzOnWith)
      (fun s => ⟨lindbladSemigroup_hasDerivAt G jumps ρ s, trivial⟩)
      (fun s => ⟨?_, trivial⟩) ?_
    · rw [h]
      exact hasDerivAt_const s ρ
    · simp
  exact congrFun key t

end Generator

/-! ## 2. Exact unitary reduction on equitable dark sectors -/

section DarkSectors

variable {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} [Fintype I] [DecidableEq I]

/-- **GKLS semigroup on the equitable dark sector.**  If every jump operator factors
through the cell projector (`L = L * cellProjMatrix P`) and `ρ₀` is supported on the
dark sector (`cellProjMatrix P * ρ₀ = 0 = ρ₀ * cellProjMatrix P`), then the open-system
evolution of `ρ₀` is exactly the unitary walk, for every rate and every `t : ℝ`. -/
theorem lindbladSemigroup_eq_unitary_of_darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hL : ∀ p ∈ jumps, p.2 = p.2 * cellProjMatrix P) {ρ₀ : Matrix V V ℂ}
    (hρ_left : cellProjMatrix P * ρ₀ = 0) (hρ_right : ρ₀ * cellProjMatrix P = 0) (t : ℝ) :
    lindbladSemigroup G jumps t ρ₀ = G.evolve t * ρ₀ * (G.evolve t)ᴴ :=
  lindbladSemigroup_eq_unitary_of_dissipator_eq_zero G
    (fun s p hp =>
      (lindbladDissipator_eq_zero_of_cellProj_zero P (hL p hp) hρ_left hρ_right s).1) t

/-- Pure-state form: every `ψ₀ ∈ darkSubspace P` evolves unitarily under the GKLS
semigroup with jumps factoring through the cell projector. -/
theorem lindbladSemigroup_ketBra_eq_unitary_of_mem_darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hL : ∀ p ∈ jumps, p.2 = p.2 * cellProjMatrix P) {ψ₀ : V → ℂ}
    (hψ₀ : ψ₀ ∈ darkSubspace P) (t : ℝ) :
    lindbladSemigroup G jumps t (ketBra ψ₀) =
      G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ :=
  lindbladSemigroup_eq_unitary_of_dissipator_eq_zero G
    (fun s p hp =>
      (lindbladDissipator_ketBra_eq_zero_of_mem_darkSubspace P (hL p hp) hψ₀ s).1) t

/-- The Hamiltonian Liouvillian preserves dark-sector support. -/
theorem cellProjMatrix_hamiltonianLiouvillian_eq_zero {G : WeightedGraph V}
    (P : EquitablePartition G I) {σ : Matrix V V ℂ}
    (hl : cellProjMatrix P * σ = 0) (hr : σ * cellProjMatrix P = 0) :
    cellProjMatrix P * hamiltonianLiouvillian G σ = 0 ∧
      hamiltonianLiouvillian G σ * cellProjMatrix P = 0 := by
  have hPA : cellProjMatrix P * G.adj = G.adj * cellProjMatrix P :=
    (adj_comm_cellProjMatrix P).symm
  have h1 : cellProjMatrix P * (G.adj * σ) = 0 := by
    rw [← Matrix.mul_assoc, hPA, Matrix.mul_assoc, hl, Matrix.mul_zero]
  have h2 : cellProjMatrix P * (σ * G.adj) = 0 := by
    rw [← Matrix.mul_assoc, hl, Matrix.zero_mul]
  have h3 : G.adj * σ * cellProjMatrix P = 0 := by
    rw [Matrix.mul_assoc, hr, Matrix.mul_zero]
  have h4 : σ * G.adj * cellProjMatrix P = 0 := by
    rw [Matrix.mul_assoc, ← hPA, ← Matrix.mul_assoc, hr, Matrix.zero_mul]
  constructor
  · rw [hamiltonianLiouvillian_apply, Matrix.mul_smul, Matrix.mul_sub, h1, h2, sub_zero,
      smul_zero]
  · rw [hamiltonianLiouvillian_apply, Matrix.smul_mul, Matrix.sub_mul, h3, h4, sub_zero,
      smul_zero]

/-- On the dark sector the powers of the GKLS generator are the powers of the
Hamiltonian Liouvillian: `𝓛ⁿ ρ₀ = 𝓗ⁿ ρ₀` for all `n`. -/
theorem gklsGenerator_pow_apply_eq_of_darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hL : ∀ p ∈ jumps, p.2 = p.2 * cellProjMatrix P) {ρ₀ : Matrix V V ℂ}
    (hρ_left : cellProjMatrix P * ρ₀ = 0) (hρ_right : ρ₀ * cellProjMatrix P = 0) (n : ℕ) :
    (gklsGenerator G jumps ^ n) ρ₀ = (hamiltonianLiouvillian G ^ n) ρ₀ := by
  have hsupp : ∀ n : ℕ, cellProjMatrix P * (hamiltonianLiouvillian G ^ n) ρ₀ = 0 ∧
      (hamiltonianLiouvillian G ^ n) ρ₀ * cellProjMatrix P = 0 := by
    intro n
    induction n with
    | zero => exact ⟨hρ_left, hρ_right⟩
    | succ n ih =>
      rw [pow_succ']
      exact cellProjMatrix_hamiltonianLiouvillian_eq_zero P ih.1 ih.2
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change gklsGenerator G jumps ((gklsGenerator G jumps ^ n) ρ₀) =
      hamiltonianLiouvillian G ((hamiltonianLiouvillian G ^ n) ρ₀)
    rw [ih]
    refine gklsGenerator_apply_of_dissipator_eq_zero G (fun p hp => ?_)
    have h := lindbladDissipator_eq_zero_of_cellProj_zero P (hL p hp) (hsupp n).1 (hsupp n).2 0
    simp only [G.evolve_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    exact h.1

/-- The Hamiltonian Liouvillian preserves module-dark support. -/
theorem supportedOnModuleDark_hamiltonianLiouvillian {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀) {σ : Matrix V V ℂ}
    (hσ : SupportedOnModuleDark P i₀ σ) :
    SupportedOnModuleDark P i₀ (hamiltonianLiouvillian G σ) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have hv : hamiltonianLiouvillian G σ *ᵥ v =
        -Complex.I • (G.adj *ᵥ (σ *ᵥ v) - σ *ᵥ (G.adj *ᵥ v)) := by
      rw [hamiltonianLiouvillian_apply, Matrix.smul_mulVec, Matrix.sub_mulVec,
        Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hv]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (moduleDarkSubspace_adj_invariant P hmod (hσ.1 _)) (hσ.1 _))
  · have hv : (hamiltonianLiouvillian G σ)ᴴ *ᵥ v =
        Complex.I • (σᴴ *ᵥ (G.adj *ᵥ v) - G.adj *ᵥ (σᴴ *ᵥ v)) := by
      rw [hamiltonianLiouvillian_apply, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, G.herm.eq, Matrix.smul_mulVec,
        Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, star_neg,
        Complex.star_def, Complex.conj_I, neg_neg]
    rw [hv]
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (hσ.2 _) (moduleDarkSubspace_adj_invariant P hmod (hσ.2 _)))

/-- **GKLS semigroup on a module-cell dark subspace.**  For a module cell `i₀`,
arbitrary cell-diagonal jump operators `L = diagonal (c ∘ P.cells)` at arbitrary
rates, and `ρ₀` supported on `moduleDarkSubspace P i₀`, the open-system evolution
of `ρ₀` is exactly the unitary walk at every `t : ℝ`. -/
theorem lindbladSemigroup_eq_unitary_of_moduleDarkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hL : ∀ p ∈ jumps, ∃ c : I → ℂ, p.2 = Matrix.diagonal (fun x : V => c (P.cells x)))
    {ρ₀ : Matrix V V ℂ} (hρ₀ : SupportedOnModuleDark P i₀ ρ₀) (t : ℝ) :
    lindbladSemigroup G jumps t ρ₀ = G.evolve t * ρ₀ * (G.evolve t)ᴴ := by
  refine lindbladSemigroup_eq_unitary_of_dissipator_eq_zero G (fun s p hp => ?_) t
  obtain ⟨c, hc⟩ := hL p hp
  rw [hc]
  exact (moduleDark_lindbladDissipator_eq_zero P hmod c hρ₀ s).2.1

/-- On a module-cell dark subspace the powers of the GKLS generator with
cell-diagonal jumps are the powers of the Hamiltonian Liouvillian. -/
theorem gklsGenerator_pow_apply_eq_of_moduleDarkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hL : ∀ p ∈ jumps, ∃ c : I → ℂ, p.2 = Matrix.diagonal (fun x : V => c (P.cells x)))
    {ρ₀ : Matrix V V ℂ} (hρ₀ : SupportedOnModuleDark P i₀ ρ₀) (n : ℕ) :
    (gklsGenerator G jumps ^ n) ρ₀ = (hamiltonianLiouvillian G ^ n) ρ₀ := by
  have hsupp : ∀ n : ℕ, SupportedOnModuleDark P i₀ ((hamiltonianLiouvillian G ^ n) ρ₀) := by
    intro n
    induction n with
    | zero => exact hρ₀
    | succ n ih =>
      rw [pow_succ']
      exact supportedOnModuleDark_hamiltonianLiouvillian P hmod ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change gklsGenerator G jumps ((gklsGenerator G jumps ^ n) ρ₀) =
      hamiltonianLiouvillian G ((hamiltonianLiouvillian G ^ n) ρ₀)
    rw [ih]
    refine gklsGenerator_apply_of_dissipator_eq_zero G (fun p hp => ?_)
    obtain ⟨c, hc⟩ := hL p hp
    have h := moduleDark_lindbladDissipator_eq_zero P hmod c (hsupp n) 0
    simp only [G.evolve_zero, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one] at h
    rw [hc]
    exact h.2.1

end DarkSectors

/-! ## 3. Dephasing-assisted transport on three sites -/

section DephasingAssistedTransport

/-- The three-site graph `0 — 2 — 1`: sites `0` and `1` are each coupled to the
target site `2` with unit weight and not to each other. -/
def lambdaGraph : WeightedGraph (Fin 3) where
  adj := !![0, 0, 1; 0, 0, 1; 1, 1, 0]
  herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  loopless := by
    intro v
    fin_cases v <;> simp

/-- The antisymmetric state `(|0⟩ - |1⟩)/√2`. -/
noncomputable def lambdaDarkState : Fin 3 → ℂ :=
  ![1 / (Real.sqrt 2 : ℂ), -(1 / (Real.sqrt 2 : ℂ)), 0]

/-- Local dephasing at site `0`: the projector `|0⟩⟨0|`. -/
def lambdaDephasing : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, 0]

theorem lambdaDephasing_eq_single : lambdaDephasing = Matrix.single 0 0 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lambdaDephasing, Matrix.single]

theorem ketBra_lambdaDarkState :
    ketBra lambdaDarkState = !![1 / 2, -(1 / 2), 0; -(1 / 2), 1 / 2, 0; 0, 0, 0] := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h2' : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ketBra_apply, lambdaDarkState, h2']

/-- The antisymmetric state is normalized. -/
theorem ketBra_lambdaDarkState_trace : (ketBra lambdaDarkState).trace = 1 := by
  rw [ketBra_lambdaDarkState]
  simp [Matrix.trace, Fin.sum_univ_three]
  norm_num

/-- The GKLS generator of the three-site graph with dephasing rate `γ` at site `0`. -/
theorem lambdaGenerator_apply (γ : ℝ) (ρ : Matrix (Fin 3) (Fin 3) ℂ) :
    gklsGenerator lambdaGraph {(γ, lambdaDephasing)} ρ =
      -Complex.I • (lambdaGraph.adj * ρ - ρ * lambdaGraph.adj) +
        (γ : ℂ) • lindbladDissipator lambdaDephasing ρ := by
  rw [gklsGenerator_apply, Finset.sum_singleton]

/-- The antisymmetric state is annihilated by the Hamiltonian Liouvillian. -/
theorem lambdaGraph_hamiltonianLiouvillian_darkState :
    hamiltonianLiouvillian lambdaGraph (ketBra lambdaDarkState) = 0 := by
  rw [hamiltonianLiouvillian_apply, ketBra_lambdaDarkState]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lambdaGraph]

/-- **Coherent trapping.**  Under the unitary walk the antisymmetric state is
stationary. -/
theorem lambdaGraph_evolve_darkState (t : ℝ) :
    lambdaGraph.evolve t * ketBra lambdaDarkState * (lambdaGraph.evolve t)ᴴ =
      ketBra lambdaDarkState := by
  rw [← lindbladSemigroup_empty_apply]
  exact lindbladSemigroup_apply_of_generator_eq_zero lambdaGraph
    (by rw [gklsGenerator_empty]; exact lambdaGraph_hamiltonianLiouvillian_darkState) t

/-- **Coherent arrival probability vanishes identically.**  Starting from the
antisymmetric state, the unitary walk never populates site `2`. -/
theorem lambdaGraph_coherent_arrival_eq_zero (t : ℝ) :
    ((lambdaGraph.evolve t * ketBra lambdaDarkState * (lambdaGraph.evolve t)ᴴ) 2 2).re = 0 := by
  rw [lambdaGraph_evolve_darkState, ketBra_lambdaDarkState]
  simp

/-- First-order term: dephasing at site `0` creates symmetric coherence. -/
theorem lambdaGenerator_darkState (γ : ℝ) :
    gklsGenerator lambdaGraph {(γ, lambdaDephasing)} (ketBra lambdaDarkState) =
      !![0, (γ : ℂ) / 4, 0; (γ : ℂ) / 4, 0, 0; 0, 0, 0] := by
  rw [lambdaGenerator_apply, ketBra_lambdaDarkState]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, lindbladDissipator, Matrix.conjTranspose_apply, smul_eq_mul] <;>
    simp [lambdaGraph, lambdaDephasing] <;> first | ring1 | norm_num

/-- Second-order term: the coherent walk carries the symmetric coherence to site `2`. -/
theorem lambdaGenerator_sq_darkState (γ : ℝ) :
    gklsGenerator lambdaGraph {(γ, lambdaDephasing)}
        !![0, (γ : ℂ) / 4, 0; (γ : ℂ) / 4, 0, 0; 0, 0, 0] =
      !![0, -((γ : ℂ) ^ 2 / 8), Complex.I * γ / 4;
         -((γ : ℂ) ^ 2 / 8), 0, Complex.I * γ / 4;
         -(Complex.I * γ / 4), -(Complex.I * γ / 4), 0] := by
  rw [lambdaGenerator_apply]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three, lindbladDissipator, Matrix.conjTranspose_apply, smul_eq_mul] <;>
    simp [lambdaGraph, lambdaDephasing] <;> ring

/-- Third-order term: population arrives at site `2` at rate `γ`. -/
theorem lambdaGenerator_cube_darkState_apply (γ : ℝ) :
    gklsGenerator lambdaGraph {(γ, lambdaDephasing)}
        !![0, -((γ : ℂ) ^ 2 / 8), Complex.I * γ / 4;
           -((γ : ℂ) ^ 2 / 8), 0, Complex.I * γ / 4;
           -(Complex.I * γ / 4), -(Complex.I * γ / 4), 0] 2 2 = γ := by
  rw [lambdaGenerator_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three, lindbladDissipator, Matrix.conjTranspose_apply, smul_eq_mul]
  simp [lambdaGraph, lambdaDephasing]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- If `F (k+1)` is the derivative of `F k` for every `k`, the first `n` functions
vanish at `0` and `F n 0 > 0`, then `F 0` is positive on a punctured right
neighbourhood of `0`. -/
private theorem pos_of_iterated_hasDerivAt {F : ℕ → ℝ → ℝ}
    (hF : ∀ k t, HasDerivAt (F k) (F (k + 1) t) t) (n : ℕ)
    (h0 : ∀ k < n, F k 0 = 0) (hn : 0 < F n 0) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε → 0 < F 0 t := by
  have hcont : ContinuousAt (F n) 0 := (hF n 0).continuousAt
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually (lt_mem_nhds hn))
  refine ⟨ε, hε, ?_⟩
  have key : ∀ j ≤ n, ∀ t : ℝ, 0 < t → t < ε → 0 < F (n - j) t := by
    intro j
    induction j with
    | zero =>
      intro _ t ht0 htε
      exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact htε)
    | succ j ih =>
      intro hj t ht0 htε
      have hk : n - (j + 1) + 1 = n - j := by omega
      have hmono : StrictMonoOn (F (n - (j + 1))) (Set.Ico 0 ε) := by
        refine strictMonoOn_of_deriv_pos (convex_Ico 0 ε)
          (fun x _ => (hF _ x).continuousAt.continuousWithinAt) (fun x hx => ?_)
        rw [interior_Ico] at hx
        rw [(hF _ x).deriv, hk]
        exact ih (by omega) x hx.1 hx.2
      have h := hmono (Set.left_mem_Ico.mpr hε) ⟨ht0.le, htε⟩ ht0
      rwa [h0 _ (by omega)] at h
  simpa using key n le_rfl

/-- **Dephasing-assisted transport.**  With local dephasing `L = |0⟩⟨0|` at any
rate `γ > 0`, the GKLS semigroup moves the coherently trapped antisymmetric state
to site `2`: the arrival probability `⟨2| Λ_t ρ₀ |2⟩ = γ t³ / 6 + O(t⁴)` is strictly
positive for all sufficiently small `t > 0`. -/
theorem lambdaGraph_dephasing_arrival_pos {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
      0 < (lindbladSemigroup lambdaGraph {(γ, lambdaDephasing)} t
        (ketBra lambdaDarkState) 2 2).re := by
  have h1 : (gklsGenerator lambdaGraph {(γ, lambdaDephasing)} ^ 1) (ketBra lambdaDarkState) =
      !![0, (γ : ℂ) / 4, 0; (γ : ℂ) / 4, 0, 0; 0, 0, 0] := by
    rw [pow_one]
    exact lambdaGenerator_darkState γ
  have h2 : (gklsGenerator lambdaGraph {(γ, lambdaDephasing)} ^ 2) (ketBra lambdaDarkState) =
      !![0, -((γ : ℂ) ^ 2 / 8), Complex.I * γ / 4;
         -((γ : ℂ) ^ 2 / 8), 0, Complex.I * γ / 4;
         -(Complex.I * γ / 4), -(Complex.I * γ / 4), 0] := by
    refine (gklsGenerator_pow_succ_apply _ _ 1 _).trans ?_
    rw [h1]
    exact lambdaGenerator_sq_darkState γ
  have h3 : (gklsGenerator lambdaGraph {(γ, lambdaDephasing)} ^ 3)
      (ketBra lambdaDarkState) 2 2 = γ := by
    rw [gklsGenerator_pow_succ_apply _ _ 2 _, h2]
    exact lambdaGenerator_cube_darkState_apply γ
  have key := pos_of_iterated_hasDerivAt
    (F := fun k t => (lindbladSemigroup lambdaGraph {(γ, lambdaDephasing)} t
      ((gklsGenerator lambdaGraph {(γ, lambdaDephasing)} ^ k) (ketBra lambdaDarkState)) 2 2).re)
    (fun k t => by
      simp only [gklsGenerator_pow_succ_apply]
      exact lindbladSemigroup_apply_re_hasDerivAt _ _ _ 2 2 t)
    3
    (fun k hk => by
      simp only [lindbladSemigroup_zero_apply]
      interval_cases k
      · rw [pow_zero, ketBra_lambdaDarkState]
        simp
      · rw [h1]
        simp
      · rw [h2]
        simp)
    (by
      simp only [lindbladSemigroup_zero_apply]
      rw [h3]
      simpa using hγ)
  simpa using key

end DephasingAssistedTransport

/-! ## 4. Arbitrary Hamiltonians, uniqueness of solutions, and trace preservation -/

section GeneralHamiltonian

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The **GKLS generator** `𝓛 ρ = -i [H, ρ] + ∑ (γ, L) ∈ jumps, γ • 𝒟_L ρ` with an
arbitrary Hamiltonian `H`; `gklsGenerator G jumps` is the case `H = G.adj`. -/
noncomputable def gklsGeneratorOf (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ)) :
    Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  LinearMap.toContinuousLinearMap
      ((-Complex.I) • (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H)) +
    ∑ p ∈ jumps, (p.1 : ℂ) • LinearMap.toContinuousLinearMap (lindbladDissipatorLin p.2)

theorem gklsGeneratorOf_apply (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (ρ : Matrix V V ℂ) :
    gklsGeneratorOf H jumps ρ =
      -Complex.I • (H * ρ - ρ * H) + ∑ p ∈ jumps, (p.1 : ℂ) • lindbladDissipator p.2 ρ := by
  simp [gklsGeneratorOf]

theorem gklsGenerator_eq_gklsGeneratorOf (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) :
    gklsGenerator G jumps = gklsGeneratorOf G.adj jumps :=
  rfl

/-- The GKLS semigroup `exp (t • 𝓛)` with an arbitrary Hamiltonian. -/
noncomputable def gklsSemigroupOf (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (t : ℝ) : Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  NormedSpace.exp ((t : ℂ) • gklsGeneratorOf H jumps)

theorem lindbladSemigroup_eq_gklsSemigroupOf (G : WeightedGraph V)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (t : ℝ) :
    lindbladSemigroup G jumps t = gklsSemigroupOf G.adj jumps t :=
  rfl

theorem gklsSemigroupOf_zero_apply (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (ρ : Matrix V V ℂ) : gklsSemigroupOf H jumps 0 ρ = ρ := by
  simp [gklsSemigroupOf, NormedSpace.exp_zero]

/-- Master equation `d/dt Λ_t ρ = 𝓛 (Λ_t ρ)` for an arbitrary Hamiltonian. -/
theorem gklsSemigroupOf_hasDerivAt (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (ρ : Matrix V V ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gklsSemigroupOf H jumps s ρ)
      (gklsGeneratorOf H jumps (gklsSemigroupOf H jumps t ρ)) t :=
  hasDerivAt_comp_ofReal
    (((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gklsGeneratorOf H jumps) (t : ℂ)).clm_apply
      (hasDerivAt_const (t : ℂ) ρ)).congr_deriv (by simp only [map_zero, add_zero]; rfl))

/-- Entrywise master equation: every matrix element of `Λ_t ρ` is differentiable in `t`
with derivative the corresponding matrix element of `𝓛 (Λ_t ρ)`. -/
theorem gklsSemigroupOf_apply_hasDerivAt (H : Matrix V V ℂ)
    (jumps : Finset (ℝ × Matrix V V ℂ)) (ρ : Matrix V V ℂ) (i j : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => gklsSemigroupOf H jumps s ρ i j)
      (gklsGeneratorOf H jumps (gklsSemigroupOf H jumps t ρ) i j) t := by
  let entry : Matrix V V ℂ →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  have hc : HasDerivAt
      (fun z : ℂ => entry (NormedSpace.exp (z • gklsGeneratorOf H jumps) ρ))
      (entry (gklsGeneratorOf H jumps (NormedSpace.exp ((t : ℂ) • gklsGeneratorOf H jumps) ρ)))
      (t : ℂ) :=
    entry.hasFDerivAt.comp_hasDerivAt _
      (((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (gklsGeneratorOf H jumps) (t : ℂ)).clm_apply
        (hasDerivAt_const (t : ℂ) ρ)).congr_deriv (by simp only [map_zero, add_zero]; rfl))
  exact hasDerivAt_comp_ofReal hc

private theorem hasDerivAt_of_apply {f : ℝ → Matrix V V ℂ} {f' : Matrix V V ℂ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s => f s i j) (f' i j) t) : HasDerivAt f f' t := by
  have hsum : HasDerivAt (fun s => ∑ i : V, ∑ j : V, f s i j • Matrix.single i j (1 : ℂ))
      (∑ i : V, ∑ j : V, f' i j • Matrix.single i j (1 : ℂ)) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (h i j).smul_const _
  have hrep : ∀ X : Matrix V V ℂ, ∑ i : V, ∑ j : V, X i j • Matrix.single i j (1 : ℂ) = X := by
    intro X
    conv_rhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  simp only [hrep] at hsum
  exact hsum

/-- **Uniqueness for the GKLS master equation.**  A curve of operators whose matrix
elements solve `d/dt f = 𝓛 f` and which starts at `ρ` is the semigroup orbit `Λ_t ρ`.
The hypothesis is entrywise, so it can be checked without choosing a matrix norm. -/
theorem gklsSemigroupOf_apply_eq_of_hasDerivAt (H : Matrix V V ℂ)
    (jumps : Finset (ℝ × Matrix V V ℂ)) {f : ℝ → Matrix V V ℂ} {ρ : Matrix V V ℂ}
    (hf : ∀ s i j, HasDerivAt (fun r => f r i j) (gklsGeneratorOf H jumps (f s) i j) s)
    (h0 : f 0 = ρ) (t : ℝ) :
    gklsSemigroupOf H jumps t ρ = f t := by
  have key : (fun s : ℝ => gklsSemigroupOf H jumps s ρ) = f := by
    refine ODE_solution_unique_univ (v := fun _ σ => gklsGeneratorOf H jumps σ)
      (s := fun _ => Set.univ) (K := ‖gklsGeneratorOf H jumps‖₊) (t₀ := 0)
      (fun _ => (gklsGeneratorOf H jumps).lipschitzWith.lipschitzOnWith)
      (fun s => ⟨gklsSemigroupOf_hasDerivAt H jumps ρ s, trivial⟩)
      (fun s => ⟨hasDerivAt_of_apply (hf s), trivial⟩) ?_
    rw [gklsSemigroupOf_zero_apply, h0]
  exact congrFun key t

omit [DecidableEq V] in
/-- The Lindblad dissipator is traceless. -/
theorem lindbladDissipator_trace (L ρ : Matrix V V ℂ) :
    (lindbladDissipator L ρ).trace = 0 := by
  have h1 : (Lᴴ * (L * ρ)).trace = (Lᴴ * L * ρ).trace := by rw [Matrix.mul_assoc]
  have h2 : (ρ * Lᴴ * L).trace = (Lᴴ * L * ρ).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
  unfold lindbladDissipator
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm (L * ρ) Lᴴ,
    h1, h2, smul_eq_mul]
  ring

/-- The GKLS generator is traceless: `Tr (𝓛 ρ) = 0`. -/
theorem gklsGeneratorOf_trace (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (ρ : Matrix V V ℂ) : (gklsGeneratorOf H jumps ρ).trace = 0 := by
  rw [gklsGeneratorOf_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_mul_comm H ρ, sub_self, smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [Matrix.trace_smul, lindbladDissipator_trace, smul_zero]

/-- **Trace preservation.**  The GKLS semigroup preserves the trace at every time
`t : ℝ`, for every Hamiltonian, every family of jumps and rates, and every operator. -/
theorem gklsSemigroupOf_trace (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (t : ℝ) (ρ : Matrix V V ℂ) :
    (gklsSemigroupOf H jumps t ρ).trace = ρ.trace := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => (gklsSemigroupOf H jumps r ρ).trace) 0 s := by
    intro s
    have h := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => gklsSemigroupOf_apply_hasDerivAt H jumps ρ i i s)
    have h0 : ∑ i : V, gklsGeneratorOf H jumps (gklsSemigroupOf H jumps s ρ) i i = 0 :=
      gklsGeneratorOf_trace H jumps _
    rw [h0] at h
    exact h
  have hconst := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [hconst, gklsSemigroupOf_zero_apply]

/-- **Trace preservation of the graph GKLS semigroup**: `Tr (Λ_t ρ) = Tr ρ` for all
`t : ℝ`, with no hypotheses on the rates or the jump operators. -/
theorem lindbladSemigroup_trace (G : WeightedGraph V) (jumps : Finset (ℝ × Matrix V V ℂ))
    (t : ℝ) (ρ : Matrix V V ℂ) :
    (lindbladSemigroup G jumps t ρ).trace = ρ.trace :=
  gklsSemigroupOf_trace G.adj jumps t ρ

end GeneralHamiltonian

end Information
end Graphplay
