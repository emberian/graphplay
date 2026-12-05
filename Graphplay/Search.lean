import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
universe u v w
namespace Graphplay

/-! ## Spatial search via continuous-time quantum walks

The Childs–Goldstone spatial-search Hamiltonian for a marked set `M ⊆ V` is
`H_search := -γ · A − P_M`, where `A` is the adjacency matrix of `G`, `γ > 0`
is a tuning parameter, and `P_M` is the diagonal projector onto `span{|m⟩ :
m ∈ M}`.  An "optimal search" finds the marked set with constant probability
in time `τ = O(√(n / |M|))`.

For an equitable partition `P` of which the marked set is a union of cells, the
marked projector preserves the cell-uniform subspace, the search Hamiltonian acts
there as the quotient generator `-γ·Q̃ − D_M`, and the host marked success
probability equals the quotient one (`isOptimalSearch_iff_quotient`).
-/

/-- Search Hamiltonian `H = -γ · A − P_M` for marked set `M ⊆ V`. -/
noncomputable def WeightedGraph.searchHamiltonian {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Finset V) (γ : ℝ) : Matrix V V ℂ :=
  fun u v =>
    -(γ : ℂ) * G.adj u v
      - (if u = v ∧ u ∈ M then (1 : ℂ) else 0)

/-- Continuous-time search evolution at time `τ` with marked set `M` and
coupling `γ`: `U(τ) = exp(-i τ · H_search)`. -/
noncomputable def WeightedGraph.searchEvolve {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Finset V) (γ τ : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp (-(Complex.I * (τ : ℂ)) • G.searchHamiltonian M γ)

/-- **The search Hamiltonian is symmetric when the adjacency is.**  For a graph
with *symmetric* adjacency (`G.adj u v = G.adj v u`, i.e. real-symmetric — the
standard 0/1 or real-weighted undirected case), `H = -γ·A − P_M` is a symmetric
matrix (`Hᵀ = H`); the diagonal projector `P_M` is symmetric and `A` is by
hypothesis. -/
theorem WeightedGraph.searchHamiltonian_transpose_of_symm
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V) (M : Finset V)
    (γ : ℝ) (hsymm : ∀ u v : V, G.adj u v = G.adj v u) :
    Matrix.transpose (G.searchHamiltonian M γ) = G.searchHamiltonian M γ := by
  ext u v
  simp only [Matrix.transpose_apply, WeightedGraph.searchHamiltonian]
  rw [hsymm v u]
  by_cases h : u = v
  · subst h; simp
  · rw [ite_eq_right (fun hc => h hc.1.symm), ite_eq_right (fun hc => h hc.1)]

/-- **The search evolution is symmetric when the adjacency is.**  Since
`H = -γ·A − P_M` is symmetric (`searchHamiltonian_transpose_of_symm`), and
matrix exponential commutes with transpose (`Matrix.exp_transpose`), the
propagator `U(τ) = exp(-iτ·H)` is a *symmetric* matrix: `U(τ)ᵀ = U(τ)`.  (It is
unitary by Hermiticity; here it is additionally symmetric, hence *orthogonal up
to phase* — the real-symmetric-Hamiltonian special case.) -/
theorem WeightedGraph.searchEvolve_transpose_of_symm
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V) (M : Finset V)
    (γ τ : ℝ) (hsymm : ∀ u v : V, G.adj u v = G.adj v u) :
    Matrix.transpose (G.searchEvolve M γ τ) = G.searchEvolve M γ τ := by
  unfold WeightedGraph.searchEvolve
  rw [← Matrix.exp_transpose, Matrix.transpose_smul,
    G.searchHamiltonian_transpose_of_symm M γ hsymm]

/-- **Entrywise symmetry of the search propagator** for symmetric adjacency:
`U(τ)_{u,v} = U(τ)_{v,u}`.  This is what makes the genuine row success
amplitude `∑_v U_{m,v}` (the Childs–Goldstone `⟨w|U|s⟩` functional) coincide
with the column sum `∑_v U_{v,m}` for the real-symmetric search graphs
(complete graph, hypercube, lattice, …). -/
theorem WeightedGraph.searchEvolve_apply_comm_of_symm
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V) (M : Finset V)
    (γ τ : ℝ) (hsymm : ∀ u v : V, G.adj u v = G.adj v u) (u v : V) :
    G.searchEvolve M γ τ u v = G.searchEvolve M γ τ v u := by
  have h := congrFun (congrFun (G.searchEvolve_transpose_of_symm M γ τ hsymm) v) u
  rwa [Matrix.transpose_apply] at h

/-- Optimal spatial search: starting from the **uniform** state
`|s⟩ = 𝟙/√N` (`N = card V`), the search evolution `U(τ)` places probability at
least `1/2` on the marked set:

  `∑_{m∈M} |⟨m|U(τ)|s⟩|² ≥ 1/2`,  `⟨m|U(τ)|s⟩ = (∑_v U(τ)_{m,v})/√N`.

The amplitude is the row projection `⟨m|U(τ)|s⟩`; it agrees with the column
sum `∑_v U(τ)_{v,m}/√N` when `U(τ)` is symmetric
(`searchEvolve_apply_comm_of_symm`).  For a single marked vertex this is the
amplitude bound `|⟨w|U(τ)|s⟩| ≥ 1/√2` (`isOptimalSearch_singleton_iff`). -/
def IsOptimalSearch {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (M : Finset V) (γ τ : ℝ) : Prop :=
  ∑ m ∈ M, ‖(∑ v, G.searchEvolve M γ τ m v) / Real.sqrt (Fintype.card V)‖ ^ 2 ≥ 1 / 2

/-- **Single marked vertex.**  For `M = {w}`, optimal search is the amplitude bound
`‖⟨w|U(τ)|s⟩‖ ≥ 1/√2`. -/
theorem isOptimalSearch_singleton_iff {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (w : V) (γ τ : ℝ) :
    IsOptimalSearch G {w} γ τ ↔
      ‖(∑ v, G.searchEvolve {w} γ τ w v) / Real.sqrt (Fintype.card V)‖ ≥ 1 / Real.sqrt 2 := by
  unfold IsOptimalSearch
  rw [Finset.sum_singleton, ge_iff_le, ge_iff_le]
  have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  rw [← h2]
  exact pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero

/-! ### The cell embedding and exponential intertwining

The columns of the cell-embedding matrix `E` are the normalized cell indicators.
A generator identity `H · E = E · M` passes to the exponentials, and the uniform
start `𝟙` is `E · m̂` for the cell-mass vector `m̂_i = √|C_i|`. -/

section CellEmbedLift

open NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I] [DecidableEq I]
  {G : WeightedGraph V}

/-- The **cell-embedding matrix** of an equitable partition: the `V × I` matrix
whose `(v, i)` entry is `cellUniformVec i v`.  Its columns are the normalized cell
indicators; `mulVec` is the canonical cell-uniform combination map. -/
noncomputable def cellEmbed (P : EquitablePartition G I) : Matrix V I ℂ :=
  fun v i => P.cellUniformVec i v

/-- `cellEmbed.mulVec w` is the cell-uniform combination `∑ i, w i · e_i`. -/
theorem cellEmbed_mulVec (P : EquitablePartition G I) (w : I → ℂ) :
    (cellEmbed P).mulVec w = fun v => ∑ i, w i * P.cellUniformVec i v := by
  funext v
  simp only [cellEmbed, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]

/-- The cell of a vertex is nonempty. -/
theorem _root_.Graphplay.EquitablePartition.cellCard_pos_of_mem (P : EquitablePartition G I)
    (v : V) : 0 < P.cellCard (P.cells v) := by
  unfold EquitablePartition.cellCard
  exact_mod_cast Finset.card_pos.mpr ⟨v, by simp⟩

/-- The **cell-mass vector** `m̂_i = √|C_i|`: the chain image of the host uniform
state's *unnormalized* weights. -/
noncomputable def massVec (P : EquitablePartition G I) : I → ℂ :=
  fun i => (Real.sqrt (P.cellCard i) : ℂ)

/-- **The cell-embedding of the cell-mass vector is the all-ones vector.**  Each
normalized cell indicator `e_i = 𝟙_{C_i}/√|C_i|`, rescaled by `√|C_i|`, is the raw
indicator `𝟙_{C_i}`; summing the raw indicators over all cells gives `𝟙`.  Hence
`E·m̂ = 𝟙` (every cell `P.cells v` contains `v`, so no emptiness hypothesis is
needed), i.e. the host uniform start `|s⟩ = 𝟙/√N` is the cell-embedding image of
`m̂/√N` — the chain image of the uniform state. -/
theorem cellEmbed_mulVec_massVec (P : EquitablePartition G I) :
    (cellEmbed P).mulVec (massVec P) = (fun _ => (1 : ℂ)) := by
  funext v
  rw [cellEmbed_mulVec]
  simp only [massVec]
  rw [Finset.sum_eq_single (P.cells v)]
  · unfold EquitablePartition.cellUniformVec
    rw [ite_eq_left rfl]
    have hne' : (Real.sqrt (P.cellCard (P.cells v)) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact ne_of_gt (Real.sqrt_pos.mpr (P.cellCard_pos_of_mem v))
    field_simp
  · intro i _ hi
    unfold EquitablePartition.cellUniformVec
    rw [ite_eq_right (fun h => hi h.symm), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Generic exponential intertwining through a rectangular embedding.**  If
`H · E = E · M` (intertwining at the generator level), then
`exp(s•H) · E = E · exp(s•M)`.  Pushes the power intertwining through the
convergent `exp` series. -/
theorem exp_intertwine_cellEmbed (H : Matrix V V ℂ) (E : Matrix V I ℂ)
    (M : Matrix I I ℂ) (s : ℂ) (hHE : H * E = E * M) :
    NormedSpace.exp (s • H) * E = E * NormedSpace.exp (s • M) := by
  have hpow : ∀ k : ℕ, (s • H) ^ k * E = E * (s • M) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ n ih =>
      have hstep : (s • H) * E = E * (s • M) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, hHE]
      rw [pow_succ, pow_succ, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  let φ : Matrix V V ℂ →+ Matrix V I ℂ :=
    { toFun := fun A => A * E, map_zero' := Matrix.zero_mul _,
      map_add' := fun A C => Matrix.add_mul A C _ }
  have hφc : Continuous φ := Continuous.matrix_mul continuous_id continuous_const
  let ψ : Matrix I I ℂ →+ Matrix V I ℂ :=
    { toFun := fun N => E * N, map_zero' := Matrix.mul_zero _,
      map_add' := fun M₁ M₂ => Matrix.mul_add _ M₁ M₂ }
  have hψc : Continuous ψ := Continuous.matrix_mul continuous_const continuous_id
  have hH : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • (s • H) ^ k)
      (NormedSpace.exp (s • H)) := exp_series_hasSum_exp' _
  have hM : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • (s • M) ^ k)
      (NormedSpace.exp (s • M)) := exp_series_hasSum_exp' _
  have hHφ := hH.map φ hφc
  have hMψ := hM.map ψ hψc
  have hterm : (φ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • (s • H) ^ k)
      = (ψ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • (s • M) ^ k) := by
    funext k
    show ((Nat.factorial k : ℂ)⁻¹ • (s • H) ^ k) * E
        = E * ((Nat.factorial k : ℂ)⁻¹ • (s • M) ^ k)
    rw [Matrix.smul_mul, Matrix.mul_smul, hpow k]
  rw [hterm] at hHφ
  exact hHφ.unique hMψ

/-! ### Search on a marked-union equitable partition.

When the marked set `M` is a union of cells (`hM`), the marked projector `P_M`
already preserves the cell-uniform subspace of `P` itself: on it, `P_M` acts as
the diagonal indicator of the marked cells `M.image P.cells`.  The search
dynamics from the uniform start therefore live on the `|I|`-dimensional quotient
with generator `-γ·Q̃ − D_M`, and the host marked success probability equals the
quotient success probability `∑_{i marked} |(exp(-iτ·H_Q)·m̂)_i|² / N`. -/

/-- The marked-cell diagonal `D_M` on the quotient: `1` on the cells meeting `M`. -/
noncomputable def quotientMarkedDiag (P : EquitablePartition G I) (M : Finset V) :
    Matrix I I ℂ :=
  Matrix.diagonal (fun i => if i ∈ M.image P.cells then (1 : ℂ) else 0)

/-- The quotient search Hamiltonian `H_Q = -γ·Q̃ − D_M`. -/
noncomputable def quotientSearchHamiltonian (P : EquitablePartition G I) (M : Finset V)
    (γ : ℝ) : Matrix I I ℂ :=
  -(γ : ℂ) • P.symmQuotient - quotientMarkedDiag P M

/-- `A · E = E · Q̃`: the adjacency preserves the cell-uniform subspace and acts
there as the symmetric quotient. -/
theorem adj_mul_cellEmbed (P : EquitablePartition G I) :
    G.adj * cellEmbed P = cellEmbed P * P.symmQuotient := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cellEmbed_mulVec,
    P.restrict_eq_symmQuotient, cellEmbed_mulVec]

/-- **Generator intertwining for a marked-union partition.**  If `M` is a union of
cells of `P`, then `H_search · E = E · H_Q`. -/
theorem searchHamiltonian_mul_cellEmbed (P : EquitablePartition G I) (M : Finset V)
    (γ : ℝ) (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M)) :
    G.searchHamiltonian M γ * cellEmbed P
      = cellEmbed P * quotientSearchHamiltonian P M γ := by
  classical
  have hH : G.searchHamiltonian M γ
      = -(γ : ℂ) • G.adj - Matrix.diagonal (fun v => if v ∈ M then (1 : ℂ) else 0) := by
    ext u v
    simp only [WeightedGraph.searchHamiltonian, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.diagonal_apply]
    by_cases h : u = v
    · subst h; by_cases hu : u ∈ M <;> simp [hu]
    · simp [h]
  have hD : Matrix.diagonal (fun v => if v ∈ M then (1 : ℂ) else 0) * cellEmbed P
      = cellEmbed P * quotientMarkedDiag P M := by
    ext v j
    rw [Matrix.diagonal_mul, quotientMarkedDiag, Matrix.mul_diagonal]
    by_cases hv : P.cells v = j
    · have hiff : v ∈ M ↔ j ∈ M.image P.cells := by
        constructor
        · intro hvM; exact Finset.mem_image.mpr ⟨v, hvM, hv⟩
        · intro hj
          obtain ⟨u, huM, huj⟩ := Finset.mem_image.mp hj
          exact (hM u v (huj.trans hv.symm)).mp huM
      by_cases hvM : v ∈ M
      · simp [hvM, hiff.mp hvM]
      · have hj : j ∉ M.image P.cells := fun h => hvM (hiff.mpr h)
        simp only [hvM, hj, ↓reduceIte, zero_mul, mul_zero]
    · have : cellEmbed P v j = 0 := by
        simp [cellEmbed, EquitablePartition.cellUniformVec, hv]
      rw [this]; ring
  rw [hH, Matrix.sub_mul, Matrix.smul_mul, adj_mul_cellEmbed, hD, quotientSearchHamiltonian,
    Matrix.mul_sub, Matrix.mul_smul]

/-- **Evolution intertwining for a marked-union partition:**
`U(τ) · E = E · exp(-iτ·H_Q)`. -/
theorem searchEvolve_mul_cellEmbed_quotient (P : EquitablePartition G I) (M : Finset V)
    (γ τ : ℝ) (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M)) :
    G.searchEvolve M γ τ * cellEmbed P
      = cellEmbed P
        * NormedSpace.exp (-(Complex.I * (τ : ℂ)) • quotientSearchHamiltonian P M γ) := by
  unfold WeightedGraph.searchEvolve
  exact exp_intertwine_cellEmbed _ _ _ _ (searchHamiltonian_mul_cellEmbed P M γ hM)

/-- **Host marked success probability = quotient success probability.**  If `M` is
a union of cells of `P`, then with `z = exp(-iτ·H_Q)·m̂` (`m̂_i = √|C_i|`),

  `∑_{m∈M} ‖⟨m|U(τ)|s⟩‖² = ∑_{i ∈ M.image P.cells} ‖z_i‖² / N`. -/
theorem searchSuccess_eq_quotient (P : EquitablePartition G I) (M : Finset V)
    (γ τ : ℝ) (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M)) :
    ∑ m ∈ M, ‖(∑ v, G.searchEvolve M γ τ m v) / Real.sqrt (Fintype.card V)‖ ^ 2
      = ∑ i ∈ M.image P.cells,
          ‖(NormedSpace.exp (-(Complex.I * (τ : ℂ)) • quotientSearchHamiltonian P M γ)).mulVec
              (massVec P) i‖ ^ 2 / (Fintype.card V : ℝ) := by
  classical
  set z : I → ℂ :=
    (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • quotientSearchHamiltonian P M γ)).mulVec
      (massVec P) with hz
  set U := G.searchEvolve M γ τ with hU
  set N : ℝ := (Fintype.card V : ℝ) with hN
  -- Row sums of `U` are the entries of `U·𝟙 = E·z`.
  have hUone : U.mulVec (fun _ => (1 : ℂ)) = (cellEmbed P).mulVec z := by
    rw [← cellEmbed_mulVec_massVec P, Matrix.mulVec_mulVec, hU,
      searchEvolve_mul_cellEmbed_quotient P M γ τ hM, ← Matrix.mulVec_mulVec]
  have hrow : ∀ m : V, (∑ v, U m v)
      = z (P.cells m) * (1 / (Real.sqrt (P.cellCard (P.cells m)) : ℂ)) := by
    intro m
    have h1 : (∑ v, U m v) = U.mulVec (fun _ => (1 : ℂ)) m := by
      simp only [Matrix.mulVec, dotProduct, mul_one]
    rw [h1, hUone, cellEmbed_mulVec]
    show ∑ i, z i * P.cellUniformVec i m = _
    rw [Finset.sum_eq_single (P.cells m)]
    · unfold EquitablePartition.cellUniformVec; rw [ite_eq_left rfl]
    · intro i _ hi
      unfold EquitablePartition.cellUniformVec
      rw [ite_eq_right (fun h => hi h.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Each marked vertex contributes `‖z_{cell}‖² / (|C| · N)`.
  have hterm : ∀ m : V,
      ‖(∑ v, U m v) / Real.sqrt N‖ ^ 2
        = ‖z (P.cells m)‖ ^ 2 / (P.cellCard (P.cells m) * N) := by
    intro m
    rw [hrow m, norm_div, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, mul_pow, div_pow, one_pow, Real.sq_sqrt (P.cellCard_nonneg _),
      Real.sq_sqrt (by positivity)]
    field_simp
  rw [Finset.sum_congr rfl (fun m _ => hterm m),
    Finset.sum_comp (f := fun i => ‖z i‖ ^ 2 / (P.cellCard i * N)) (g := P.cells)]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨u, huM, hui⟩ := Finset.mem_image.mp hi
  -- The marked vertices in cell `i` are the whole cell.
  have hfilter : M.filter (fun m => P.cells m = i)
      = Finset.univ.filter (fun m => P.cells m = i) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    intro hm; exact (hM u m (hui.trans hm.symm)).mp huM
  have hcard : ((M.filter (fun m => P.cells m = i)).card : ℝ) = P.cellCard i := by
    rw [hfilter]; rfl
  have hpos : 0 < P.cellCard i := hui ▸ P.cellCard_pos_of_mem u
  rw [nsmul_eq_mul, hcard]
  field_simp

/-- The **quotient optimal-search** predicate: on the `|I|`-dimensional quotient
`H_Q = -γ·Q̃ − D_M`, started from the cell-mass vector `m̂` (the image of the
uniform state), the marked cells carry probability at least `1/2`. -/
def IsQuotientOptimalSearch (P : EquitablePartition G I) (M : Finset V) (γ τ : ℝ) :
    Prop :=
  ∑ i ∈ M.image P.cells,
      ‖(NormedSpace.exp (-(Complex.I * (τ : ℂ)) • quotientSearchHamiltonian P M γ)).mulVec
          (massVec P) i‖ ^ 2 / (Fintype.card V : ℝ) ≥ 1 / 2

/-- **Optimal search on a marked-union equitable partition is exactly optimal
search on its quotient.** -/
theorem isOptimalSearch_iff_quotient (P : EquitablePartition G I) (M : Finset V)
    (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M)) (γ τ : ℝ) :
    IsOptimalSearch G M γ τ ↔ IsQuotientOptimalSearch P M γ τ := by
  unfold IsOptimalSearch IsQuotientOptimalSearch
  rw [searchSuccess_eq_quotient P M γ τ hM]

/-- **Optimal search on the quotient lifts to the host**, for any equitable
partition of which the marked set is a union of cells. -/
theorem optimal_search_lift (P : EquitablePartition G I) (M : Finset V)
    (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M)) (γ τ : ℝ)
    (hquot : IsQuotientOptimalSearch P M γ τ) :
    IsOptimalSearch G M γ τ :=
  (isOptimalSearch_iff_quotient P M hM γ τ).mpr hquot

end CellEmbedLift

end Graphplay
