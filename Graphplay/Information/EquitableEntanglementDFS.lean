/-
# Graphplay.Information.EquitableEntanglementDFS

Quantum information across equitable graph cuts and decoherence-free dark
subspaces for continuous-time quantum walks on Hermitian weighted graphs.

Main results:

1. **Partial trace, purity, and Rényi-2 entropy**:
   `traceRight`, `traceLeft`, `purity`, `linearEntropy`, `renyi2Entropy`,
   `concurrenceOfProb`, and `ketBra`, together with Hermiticity, trace
   preservation, positive-semidefiniteness preservation (`traceRight_posSemidef`,
   `traceLeft_posSemidef`), pure-state unit purity (`purity_ketBra_eq_one`), and
   unitary conjugation invariance (`purity_unitary_conj`).

2. **Equitable cut entanglement invariance and 1-ebit fractional revival**:
   For the single-excitation spin-network reduced state `singleExcitationCutState`
   across a cell union `S = {x : V | P.cells x ∈ J}` (realized explicitly as the
   right partial trace of `singleExcitationBipartite`), purity equals
   `p_S ^ 2 + (1 - p_S) ^ 2 = 1 - 2 * p_S * (1 - p_S)`.  For any cell-uniform
   initial state `ψ₀ = P.cellEmbed *ᵥ w₀`, the cut occupation probability,
   purity, linear entropy, Wootters concurrence, and Rényi-2 entropy of
   `G.evolve t *ᵥ ψ₀` match the `|I|`-vertex quotient walk at all times `t : ℝ`,
   independent of `|V|` and fiber sizes.  Under `(α, β)`-fractional revival
   across the cut (`i ∈ J`, `j ∉ J`), cut purity at `τ` is
   `‖α‖ ^ 4 + ‖β‖ ^ 4 ≥ 1 / 2`, attaining minimal purity `1 / 2`
   (`renyi2Entropy = 1` bit, Wootters concurrence `1`) iff
   `‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2`.
   The same reduced state has von Neumann entropy
   `vonNeumannEntropy (singleExcitationCutState P ψ J) = binaryEntropy (cutProb P ψ J)`
   (`vonNeumannEntropy_singleExcitationCutState`, on the native `cfc` entropy of
   `Graphplay.Information.Entropy`), the bipartite single-excitation state of a unit
   vector is pure with quantum mutual information `2 * binaryEntropy p_S`
   (`quantumMutualInfo_singleExcitationBipartite`), and under fractional revival
   the cut entropy is `binaryEntropy (‖α‖ ^ 2) ≤ 1`, equal to one ebit exactly at
   balanced revival (`vonNeumannEntropy_cut_of_isQuotientFR`).

3. **Regular-fiber partial trace cross-term cancellation (`V = I × F`)**:
   Orthogonal decomposition `ψ = symPart P ψ + darkPart P ψ` into cell-uniform
   and fiber-zero-sum sectors, invariance of both sectors under `G.evolve t`,
   exact cancellation of symmetric–dark cross terms under `traceRight`, and unit
   reduced purity at all times for cell-uniform states.

4. **Equitable dark subspaces as exact decoherence-free subspaces**:
   `darkSubspace` (`ker P.cellEmbedᴴ.mulVecLin`), its `G.adj`- and `G.evolve t`-
   invariance, dimension formula `finrank (darkSubspace P) + |I| = |V|`,
   collective cell-bath Lindblad decoupling (`lindbladDissipator_eq_zero_of_cellProj_zero`),
   and module-cell Lidar–Chuang–Whaley DFS decoupling under arbitrary
   cell-diagonal dephasing (`arXiv:2504.11585`).

The GKLS semigroup `exp (t • 𝓛)` built on these
dissipators, its exact reduction to the unitary walk on the dark sectors for all
`t : ℝ`, and a three-site dephasing-assisted transport witness are developed in
`Graphplay.Information.GKLSSemigroup`.
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.Spectral
import Graphplay.Frontier.FractionalRevivalNC
import Graphplay.Information.Entropy

open scoped Matrix ComplexOrder
open NormedSpace

universe u v w

namespace Graphplay
namespace Information

/-! ## 1. Partial Trace, Purity, and Rényi-2 Entropy -/

section PartialTraceAndPurity

/-- Partial trace over the right tensor factor `F` of a bipartite matrix on `I × F`. -/
def traceRight {I : Type u} {F : Type w} [Fintype F]
    (ρ : Matrix (I × F) (I × F) ℂ) : Matrix I I ℂ :=
  fun i₁ i₂ => ∑ f : F, ρ (i₁, f) (i₂, f)

/-- Partial trace over the left tensor factor `I` of a bipartite matrix on `I × F`. -/
def traceLeft {I : Type u} {F : Type w} [Fintype I]
    (ρ : Matrix (I × F) (I × F) ℂ) : Matrix F F ℂ :=
  fun f₁ f₂ => ∑ i : I, ρ (i, f₁) (i, f₂)

/-- Purity `Tr(ρ²)` (real part) of an operator `ρ`. -/
def purity {V : Type u} [Fintype V] (ρ : Matrix V V ℂ) : ℝ :=
  (ρ * ρ).trace.re

/-- Linear entropy `S_L(ρ) = 1 - Tr(ρ²)`. -/
def linearEntropy {V : Type u} [Fintype V] (ρ : Matrix V V ℂ) : ℝ :=
  1 - purity ρ

/-- Rényi-2 entropy `S_2(ρ) = -log₂ Tr(ρ²)`, in bits. -/
noncomputable def renyi2Entropy {V : Type u} [Fintype V] (ρ : Matrix V V ℂ) : ℝ :=
  -Real.logb 2 (purity ρ)

/-- Single-excitation Wootters concurrence `C = 2 √(p (1 - p))` associated with
cut occupation probability `p`. -/
noncomputable def concurrenceOfProb (p : ℝ) : ℝ :=
  2 * Real.sqrt (p * (1 - p))

/-- Rank-one outer product `|ψ⟩⟨ψ|` of a state vector `ψ : V → ℂ`. -/
def ketBra {V : Type u} (ψ : V → ℂ) : Matrix V V ℂ :=
  Matrix.of fun u v => ψ u * star (ψ v)

@[simp]
theorem ketBra_apply {V : Type u} (ψ : V → ℂ) (u v : V) :
    ketBra ψ u v = ψ u * star (ψ v) :=
  rfl

private lemma star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_norm_sq]

/-- `traceRight` is the sum of principal fiber-slice submatrices. -/
theorem traceRight_eq_sum_submatrix {I : Type u} {F : Type w} [Fintype F]
    (ρ : Matrix (I × F) (I × F) ℂ) :
    traceRight ρ = ∑ f : F, ρ.submatrix (fun i => (i, f)) (fun i => (i, f)) := by
  ext i₁ i₂
  simp [traceRight, Matrix.sum_apply, Matrix.submatrix_apply]

/-- `traceLeft` is the sum of principal cell-slice submatrices. -/
theorem traceLeft_eq_sum_submatrix {I : Type u} {F : Type w} [Fintype I]
    (ρ : Matrix (I × F) (I × F) ℂ) :
    traceLeft ρ = ∑ i : I, ρ.submatrix (fun f => (i, f)) (fun f => (i, f)) := by
  ext f₁ f₂
  simp [traceLeft, Matrix.sum_apply, Matrix.submatrix_apply]

/-- `traceRight` preserves Hermiticity. -/
theorem traceRight_isHermitian {I : Type u} {F : Type w} [Fintype F]
    {ρ : Matrix (I × F) (I × F) ℂ} (hρ : ρ.IsHermitian) :
    (traceRight ρ).IsHermitian := by
  ext i₁ i₂
  simp only [Matrix.conjTranspose_apply, traceRight, star_sum]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  exact congrFun (congrFun hρ (i₁, f)) (i₂, f)

/-- `traceLeft` preserves Hermiticity. -/
theorem traceLeft_isHermitian {I : Type u} {F : Type w} [Fintype I]
    {ρ : Matrix (I × F) (I × F) ℂ} (hρ : ρ.IsHermitian) :
    (traceLeft ρ).IsHermitian := by
  ext f₁ f₂
  simp only [Matrix.conjTranspose_apply, traceLeft, star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact congrFun (congrFun hρ (i, f₁)) (i, f₂)

/-- `traceRight` preserves trace: `Tr(Tr_F(ρ)) = Tr(ρ)`. -/
theorem traceRight_trace {I : Type u} {F : Type w} [Fintype I] [Fintype F]
    (ρ : Matrix (I × F) (I × F) ℂ) :
    (traceRight ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, traceRight]
  exact (Fintype.sum_prod_type (fun p : I × F => ρ p p)).symm

/-- `traceLeft` preserves trace: `Tr(Tr_I(ρ)) = Tr(ρ)`. -/
theorem traceLeft_trace {I : Type u} {F : Type w} [Fintype I] [Fintype F]
    (ρ : Matrix (I × F) (I × F) ℂ) :
    (traceLeft ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft]
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun p : I × F => ρ p p)).symm

/-- `traceRight` preserves positive-semidefiniteness. -/
theorem traceRight_posSemidef {I : Type u} {F : Type w} [Fintype F]
    {ρ : Matrix (I × F) (I × F) ℂ} (hρ : ρ.PosSemidef) :
    (traceRight ρ).PosSemidef := by
  rw [traceRight_eq_sum_submatrix]
  exact Matrix.posSemidef_sum Finset.univ (fun f _ => hρ.submatrix (fun i => (i, f)))

/-- `traceLeft` preserves positive-semidefiniteness. -/
theorem traceLeft_posSemidef {I : Type u} {F : Type w} [Fintype I]
    {ρ : Matrix (I × F) (I × F) ℂ} (hρ : ρ.PosSemidef) :
    (traceLeft ρ).PosSemidef := by
  rw [traceLeft_eq_sum_submatrix]
  exact Matrix.posSemidef_sum Finset.univ (fun i _ => hρ.submatrix (fun f => (i, f)))

/-- Every outer product `ketBra ψ` is Hermitian. -/
theorem ketBra_isHermitian {V : Type u} (ψ : V → ℂ) :
    (ketBra ψ).IsHermitian := by
  ext u v
  simp [ketBra, Matrix.conjTranspose_apply, mul_comm]

/-- Every outer product `ketBra ψ` is positive semidefinite. -/
theorem ketBra_posSemidef {V : Type u} (ψ : V → ℂ) :
    (ketBra ψ).PosSemidef := by
  refine ⟨ketBra_isHermitian ψ, fun x => ?_⟩
  simp only [Finsupp.sum, ketBra_apply]
  set S : ℂ := ∑ v ∈ x.support, star (ψ v) * x v
  have hrew :
      (∑ u ∈ x.support, ∑ v ∈ x.support, star (x u) * (ψ u * star (ψ v)) * x v) =
        star S * S := by
    simp only [S, star_sum, star_mul, star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [hrew]
  exact star_mul_self_nonneg S

/-- `Tr(|ψ⟩⟨ψ|) = ∑_u ‖ψ u‖²`. -/
theorem ketBra_trace {V : Type u} [Fintype V] (ψ : V → ℂ) :
    (ketBra ψ).trace = ∑ u : V, ((‖ψ u‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, ketBra_apply]
  exact Finset.sum_congr rfl (fun u _ => mul_star_self_eq_norm_sq (ψ u))

/-- Conjugating `|ψ⟩⟨ψ|` by a matrix `M` equals `|M *ᵥ ψ⟩⟨M *ᵥ ψ|`. -/
theorem ketBra_mulVec {V : Type u} {W : Type v} [Fintype V]
    (M : Matrix W V ℂ) (ψ : V → ℂ) :
    M * ketBra ψ * Mᴴ = ketBra (M *ᵥ ψ) := by
  ext w₁ w₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ketBra_apply,
    Matrix.mulVec, dotProduct, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
  ring

/-- `(|ψ⟩⟨ψ|)² = (∑_u ‖ψ u‖²) |ψ⟩⟨ψ|`. -/
theorem ketBra_mul_self {V : Type u} [Fintype V] (ψ : V → ℂ) :
    ketBra ψ * ketBra ψ = ((∑ u : V, ‖ψ u‖ ^ 2 : ℝ) : ℂ) • ketBra ψ := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ketBra_apply,
    Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  calc ψ u * star (ψ w) * (ψ w * star (ψ v))
      = (star (ψ w) * ψ w) * (ψ u * star (ψ v)) := by ring
    _ = ((‖ψ w‖ ^ 2 : ℝ) : ℂ) * (ψ u * star (ψ v)) := by
        rw [star_mul_self_eq_norm_sq]

/-- Purity of a rank-one outer product `|ψ⟩⟨ψ|` equals `(∑_u ‖ψ u‖²)²`. -/
theorem purity_ketBra_eq_sq {V : Type u} [Fintype V] (ψ : V → ℂ) :
    purity (ketBra ψ) = (∑ u : V, ‖ψ u‖ ^ 2) ^ 2 := by
  unfold purity
  rw [ketBra_mul_self, Matrix.trace_smul, ketBra_trace, smul_eq_mul, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re, sq]

/-- Every normalized pure state `ψ` (`∑_u ‖ψ u‖² = 1`) has unit purity. -/
theorem purity_ketBra_eq_one {V : Type u} [Fintype V] {ψ : V → ℂ}
    (hψ : ∑ u : V, ‖ψ u‖ ^ 2 = 1) :
    purity (ketBra ψ) = 1 := by
  rw [purity_ketBra_eq_sq, hψ, one_pow]

/-- Purity is invariant under conjugation `ρ ↦ U * ρ * Uᴴ` whenever `Uᴴ * U = 1`. -/
theorem purity_unitary_conj {V : Type u} [Fintype V] [DecidableEq V]
    (U ρ : Matrix V V ℂ) (hU : Uᴴ * U = 1) :
    purity (U * ρ * Uᴴ) = purity ρ := by
  unfold purity
  congr 1
  have hassoc : (U * ρ * Uᴴ) * (U * ρ * Uᴴ) = (U * ρ * (Uᴴ * U) * ρ) * Uᴴ := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, hU, Matrix.mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

end PartialTraceAndPurity

/-! ## 2. Equitable Operator Intertwining and Cut Entanglement Invariance -/

section EquitableIntertwiningAndCut

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I] [DecidableEq I]

/-- Quotient continuous-time evolution `exp(-i t P.symmQuotient)`. -/
noncomputable def quotientEvolve {G : WeightedGraph V}
    (P : EquitablePartition G I) (t : ℝ) : Matrix I I ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)

/-- Conjugate-transpose intertwining `P.cellEmbedᴴ * G.adj = P.symmQuotient * P.cellEmbedᴴ`. -/
theorem cellEmbed_conjTranspose_mul_adj {G : WeightedGraph V}
    (P : EquitablePartition G I) :
    P.cellEmbedᴴ * G.adj = P.symmQuotient * P.cellEmbedᴴ := by
  have h := congrArg Matrix.conjTranspose P.adj_mul_cellEmbed
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    G.herm.eq, P.symmQuotient_isHermitian.eq] at h

/-- Conjugate-transpose of `quotientEvolve P t` is `quotientEvolve P (-t)`. -/
theorem quotientEvolve_conjTranspose {G : WeightedGraph V}
    (P : EquitablePartition G I) (t : ℝ) :
    (quotientEvolve P t)ᴴ = quotientEvolve P (-t) := by
  unfold quotientEvolve
  rw [← Matrix.exp_conjTranspose]
  have hscal : (-(Complex.I * (t : ℂ)) • P.symmQuotient)ᴴ =
      (-(Complex.I * ((-t : ℝ) : ℂ))) • P.symmQuotient := by
    rw [Matrix.conjTranspose_smul, P.symmQuotient_isHermitian.eq]
    congr 1
    push_cast
    rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hscal]

/-- Unitarity of `quotientEvolve P t`: `(quotientEvolve P t)ᴴ * quotientEvolve P t = 1`. -/
theorem quotientEvolve_unitary {G : WeightedGraph V}
    (P : EquitablePartition G I) (t : ℝ) :
    (quotientEvolve P t)ᴴ * quotientEvolve P t = (1 : Matrix I I ℂ) := by
  rw [quotientEvolve_conjTranspose]
  unfold quotientEvolve
  have hcomm : Commute (-(Complex.I * ((-t : ℝ) : ℂ)) • P.symmQuotient)
      (-(Complex.I * (t : ℂ)) • P.symmQuotient) :=
    ((Commute.refl P.symmQuotient).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm]
  have hzero : -(Complex.I * ((-t : ℝ) : ℂ)) • P.symmQuotient +
      -(Complex.I * (t : ℂ)) • P.symmQuotient = 0 := by
    rw [← add_smul]
    have hs : -(Complex.I * ((-t : ℝ) : ℂ)) + -(Complex.I * (t : ℂ)) = 0 := by
      push_cast; ring
    rw [hs, zero_smul]
  rw [hzero, NormedSpace.exp_zero]

/-- Conjugate-transpose evolution intertwining:
`P.cellEmbedᴴ * G.evolve t = quotientEvolve P t * P.cellEmbedᴴ`. -/
theorem cellEmbed_conjTranspose_mul_evolve {G : WeightedGraph V}
    (P : EquitablePartition G I) (t : ℝ) :
    P.cellEmbedᴴ * G.evolve t = quotientEvolve P t * P.cellEmbedᴴ := by
  have h := congrArg Matrix.conjTranspose
    (P.exp_smul_adj_mul_cellEmbed (-(Complex.I * ((-t : ℝ) : ℂ))))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at h
  have hG : (NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • G.adj))ᴴ = G.evolve t := by
    change (G.evolve (-t))ᴴ = G.evolve t
    rw [G.evolve_conjTranspose, neg_neg]
  have hQ : (NormedSpace.exp (-(Complex.I * ((-t : ℝ) : ℂ)) • P.symmQuotient))ᴴ =
      quotientEvolve P t := by
    change (quotientEvolve P (-t))ᴴ = quotientEvolve P t
    rw [quotientEvolve_conjTranspose, neg_neg]
  rwa [hG, hQ] at h

/-- Intertwining of host evolution and quotient evolution on cell-embedded states:
`G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀) = P.cellEmbed *ᵥ (quotientEvolve P t *ᵥ w₀)`. -/
theorem evolve_mulVec_cellEmbed {G : WeightedGraph V}
    (P : EquitablePartition G I) (w₀ : I → ℂ) (t : ℝ) :
    G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀) =
      P.cellEmbed *ᵥ (quotientEvolve P t *ᵥ w₀) := by
  rw [Matrix.mulVec_mulVec, WeightedGraph.evolve, P.exp_smul_adj_mul_cellEmbed,
    ← Matrix.mulVec_mulVec, quotientEvolve]

/-- Cut occupation probability `p_S = ∑_{x : P.cells x ∈ J} ‖ψ x‖²` of a state
`ψ : V → ℂ` on the cell union `S = {x : V | P.cells x ∈ J}`. -/
noncomputable def cutProb {G : WeightedGraph V} (P : EquitablePartition G I)
    (ψ : V → ℂ) (J : Finset I) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x ∈ J), ‖ψ x‖ ^ 2

/-- Quotient cut occupation probability `q_J = ∑_{i ∈ J} ‖w i‖²`. -/
noncomputable def quotientCutProb (w : I → ℂ) (J : Finset I) : ℝ :=
  ∑ i ∈ J, ‖w i‖ ^ 2

/-- Single-excitation spin-network reduced state on `Option {x : V // P.cells x ∈ J}`:
`none` represents the vacuum sector `|0_S⟩` on `S` (carrying weight `1 - p_S`)
and `some x` represents a single excitation localized at `x ∈ S`. -/
noncomputable def singleExcitationCutState {G : WeightedGraph V} (P : EquitablePartition G I)
    (ψ : V → ℂ) (J : Finset I) :
    Matrix (Option {x : V // P.cells x ∈ J}) (Option {x : V // P.cells x ∈ J}) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | none, none => ((1 - cutProb P ψ J : ℝ) : ℂ)
    | some x, some y => ψ x.1 * star (ψ y.1)
    | none, some _ => 0
    | some _, none => 0

/-- Quotient-side single-excitation reduced state across a cell subset `J : Finset I`. -/
noncomputable def quotientSingleExcitationCutState (w : I → ℂ) (J : Finset I) :
    Matrix (Option {i : I // i ∈ J}) (Option {i : I // i ∈ J}) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | none, none => ((1 - quotientCutProb w J : ℝ) : ℂ)
    | some i, some j => w i.1 * star (w j.1)
    | none, some _ => 0
    | some _, none => 0

/-- Bipartite single-excitation spin-network embedding of `ψ : V → ℂ` into
`Option {x : V // P.cells x ∈ J} × Option {y : V // P.cells y ∉ J}`. -/
def singleExcitationBipartite {G : WeightedGraph V} (P : EquitablePartition G I)
    (ψ : V → ℂ) (J : Finset I) :
    Option {x : V // P.cells x ∈ J} × Option {y : V // P.cells y ∉ J} → ℂ
  | (some x, none) => ψ x.1
  | (none, some y) => ψ y.1
  | (none, none) => 0
  | (some _, some _) => 0

private lemma sum_subtype_cells_mem {G : WeightedGraph V} (P : EquitablePartition G I)
    (J : Finset I) {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ x : {x : V // P.cells x ∈ J}, f x.1) =
      ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x ∈ J), f x := by
  symm
  exact Finset.sum_subtype (Finset.univ.filter (fun x : V => P.cells x ∈ J))
    (fun x => by simp) f

private lemma sum_subtype_cells_not_mem {G : WeightedGraph V} (P : EquitablePartition G I)
    (J : Finset I) {M : Type*} [AddCommMonoid M] (f : V → M) :
    (∑ y : {y : V // P.cells y ∉ J}, f y.1) =
      ∑ y ∈ Finset.univ.filter (fun y : V => P.cells y ∉ J), f y := by
  symm
  exact Finset.sum_subtype (Finset.univ.filter (fun y : V => P.cells y ∉ J))
    (fun y => by simp) f

/-- For any unit state `ψ` (`∑_x ‖ψ x‖² = 1`), `singleExcitationCutState P ψ J` is
the exact right partial trace `traceRight (ketBra (singleExcitationBipartite P ψ J))`
of the bipartite single-excitation spin-network state. -/
theorem traceRight_ketBra_singleExcitationBipartite {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ∑ x : V, ‖ψ x‖ ^ 2 = 1)
    (J : Finset I) :
    traceRight (ketBra (singleExcitationBipartite P ψ J)) =
      singleExcitationCutState P ψ J := by
  ext a b
  rw [traceRight, Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [ketBra_apply, singleExcitationBipartite, singleExcitationCutState,
        Matrix.of_apply, star_zero, mul_zero, zero_add]
      rw [Finset.sum_congr rfl (fun y _ => mul_star_self_eq_norm_sq (ψ y.1)),
        ← Complex.ofReal_sum, sum_subtype_cells_not_mem P J (fun y => ‖ψ y‖ ^ 2)]
      congr 1
      have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun x : V => P.cells x ∈ J) (fun x : V => ‖ψ x‖ ^ 2)
      unfold cutProb
      linarith
    | some y =>
      simp [ketBra_apply, singleExcitationBipartite, singleExcitationCutState]
  | some x =>
    cases b with
    | none =>
      simp [ketBra_apply, singleExcitationBipartite, singleExcitationCutState]
    | some y =>
      simp [ketBra_apply, singleExcitationBipartite, singleExcitationCutState]

/-- For any unit state `ψ`, `singleExcitationCutState P ψ J` is positive semidefinite
and has trace `1`. -/
theorem singleExcitationCutState_posSemidef_and_trace {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ∑ x : V, ‖ψ x‖ ^ 2 = 1)
    (J : Finset I) :
    (singleExcitationCutState P ψ J).PosSemidef ∧
      (singleExcitationCutState P ψ J).trace = 1 := by
  rw [← traceRight_ketBra_singleExcitationBipartite P hψ J]
  refine ⟨traceRight_posSemidef (ketBra_posSemidef _), ?_⟩
  rw [traceRight_trace, ketBra_trace, Fintype.sum_prod_type]
  simp only [Fintype.sum_option, singleExcitationBipartite, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, zero_add,
    add_zero, Finset.sum_const_zero]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add,
    sum_subtype_cells_not_mem P J (fun y => ‖ψ y‖ ^ 2),
    sum_subtype_cells_mem P J (fun x => ‖ψ x‖ ^ 2)]
  have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun x : V => P.cells x ∈ J) (fun x : V => ‖ψ x‖ ^ 2)
  have hone : (∑ y ∈ Finset.univ.filter (fun y : V => P.cells y ∉ J), ‖ψ y‖ ^ 2) +
      (∑ x ∈ Finset.univ.filter (fun x : V => P.cells x ∈ J), ‖ψ x‖ ^ 2) = 1 := by
    linarith
  rw [hone, Complex.ofReal_one]

/-- Exact purity formula for `singleExcitationCutState`:
`purity (singleExcitationCutState P ψ J) = p_S ^ 2 + (1 - p_S) ^ 2`. -/
theorem purity_singleExcitationCutState {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (J : Finset I) :
    purity (singleExcitationCutState P ψ J) =
      cutProb P ψ J ^ 2 + (1 - cutProb P ψ J) ^ 2 := by
  set ρ := singleExcitationCutState P ψ J
  unfold purity
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_option]
  have hnone : (ρ * ρ) none none = (((1 - cutProb P ψ J) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [ρ, singleExcitationCutState, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    push_cast
    ring
  have hsome : ∀ x : {x : V // P.cells x ∈ J},
      (ρ * ρ) (some x) (some x) = ((‖ψ x.1‖ ^ 2 * cutProb P ψ J : ℝ) : ℂ) := by
    intro x
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [ρ, singleExcitationCutState, Matrix.of_apply, mul_zero, zero_add]
    have hprod : ∀ y : {y : V // P.cells y ∈ J},
        (ψ x.1 * star (ψ y.1)) * (ψ y.1 * star (ψ x.1)) =
          ((‖ψ x.1‖ ^ 2 * ‖ψ y.1‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      calc (ψ x.1 * star (ψ y.1)) * (ψ y.1 * star (ψ x.1))
          = (ψ x.1 * star (ψ x.1)) * (star (ψ y.1) * ψ y.1) := by ring
        _ = ((‖ψ x.1‖ ^ 2 : ℝ) : ℂ) * ((‖ψ y.1‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq, star_mul_self_eq_norm_sq]
        _ = ((‖ψ x.1‖ ^ 2 * ‖ψ y.1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Finset.sum_congr rfl (fun y _ => hprod y), ← Complex.ofReal_sum,
      ← Finset.mul_sum, sum_subtype_cells_mem P J (fun y => ‖ψ y‖ ^ 2)]
    rfl
  have hsub : (∑ x ∈ Finset.univ.filter (fun x : V => P.cells x ∈ J), ‖ψ x‖ ^ 2) =
      cutProb P ψ J := rfl
  rw [hnone, Finset.sum_congr rfl (fun x _ => hsome x), ← Complex.ofReal_sum,
    ← Finset.sum_mul, sum_subtype_cells_mem P J (fun x => ‖ψ x‖ ^ 2), hsub,
    ← sq, ← Complex.ofReal_add, Complex.ofReal_re]
  ring

/-- Expanded purity formula `1 - 2 p_S (1 - p_S)` for `singleExcitationCutState`. -/
theorem purity_singleExcitationCutState_eq_one_sub {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (J : Finset I) :
    purity (singleExcitationCutState P ψ J) =
      1 - 2 * cutProb P ψ J * (1 - cutProb P ψ J) := by
  rw [purity_singleExcitationCutState]
  ring

omit [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I] in
/-- Purity formula for `quotientSingleExcitationCutState`:
`purity (quotientSingleExcitationCutState w J) = q_J ^ 2 + (1 - q_J) ^ 2`. -/
theorem purity_quotientSingleExcitationCutState (w : I → ℂ) (J : Finset I) :
    purity (quotientSingleExcitationCutState w J) =
      quotientCutProb w J ^ 2 + (1 - quotientCutProb w J) ^ 2 := by
  set ρ := quotientSingleExcitationCutState w J
  have hJsum : ∀ f : I → ℝ, (∑ i : {i : I // i ∈ J}, f i.1) = ∑ i ∈ J, f i := by
    intro f
    symm
    exact Finset.sum_subtype J (fun _ => Iff.rfl) f
  unfold purity
  simp only [Matrix.trace, Matrix.diag]
  rw [Fintype.sum_option]
  have hnone : (ρ * ρ) none none = (((1 - quotientCutProb w J) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [ρ, quotientSingleExcitationCutState, Matrix.of_apply, mul_zero,
      Finset.sum_const_zero, add_zero]
    push_cast
    ring
  have hsome : ∀ i : {i : I // i ∈ J},
      (ρ * ρ) (some i) (some i) = ((‖w i.1‖ ^ 2 * quotientCutProb w J : ℝ) : ℂ) := by
    intro i
    rw [Matrix.mul_apply, Fintype.sum_option]
    simp only [ρ, quotientSingleExcitationCutState, Matrix.of_apply, mul_zero, zero_add]
    have hprod : ∀ j : {j : I // j ∈ J},
        (w i.1 * star (w j.1)) * (w j.1 * star (w i.1)) =
          ((‖w i.1‖ ^ 2 * ‖w j.1‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      calc (w i.1 * star (w j.1)) * (w j.1 * star (w i.1))
          = (w i.1 * star (w i.1)) * (star (w j.1) * w j.1) := by ring
        _ = ((‖w i.1‖ ^ 2 : ℝ) : ℂ) * ((‖w j.1‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_star_self_eq_norm_sq, star_mul_self_eq_norm_sq]
        _ = ((‖w i.1‖ ^ 2 * ‖w j.1‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [Finset.sum_congr rfl (fun j _ => hprod j), ← Complex.ofReal_sum,
      ← Finset.mul_sum, hJsum (fun j => ‖w j‖ ^ 2)]
    rfl
  have hsub : (∑ i ∈ J, ‖w i‖ ^ 2) = quotientCutProb w J := rfl
  rw [hnone, Finset.sum_congr rfl (fun i _ => hsome i), ← Complex.ofReal_sum,
    ← Finset.sum_mul, hJsum (fun i => ‖w i‖ ^ 2), hsub, ← sq,
    ← Complex.ofReal_add, Complex.ofReal_re]
  ring

/-- Cell-by-cell norm-square isometry of `P.cellEmbed`: for any nonempty cell `i`,
`∑_{x : P.cells x = i} ‖(P.cellEmbed *ᵥ w) x‖² = ‖w i‖²`. -/
theorem sum_filter_cell_norm_sq_cellEmbed {G : WeightedGraph V}
    (P : EquitablePartition G I) {i : I} (hi : P.cellCard i ≠ 0) (w : I → ℂ) :
    ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x = i),
      ‖(P.cellEmbed *ᵥ w) x‖ ^ 2 = ‖w i‖ ^ 2 := by
  have hval : ∀ x ∈ Finset.univ.filter (fun x : V => P.cells x = i),
      ‖(P.cellEmbed *ᵥ w) x‖ ^ 2 = ‖w i‖ ^ 2 / P.cellCard i := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hpt : (P.cellEmbed *ᵥ w) x = w i / ((Real.sqrt (P.cellCard i) : ℝ) : ℂ) := by
      have happ := congrFun (P.cellEmbed_mulVec w) x
      rw [happ, Finset.sum_eq_single i]
      · simp [EquitablePartition.cellUniformVec, hx.2, div_eq_mul_inv]
      · intro k _ hki
        have hxk : P.cells x ≠ k := fun h => hki (hx.2 ▸ h).symm
        simp [EquitablePartition.cellUniformVec, hxk]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hpt, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (P.cellCard_nonneg i)]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter (fun x : V => P.cells x = i)).card : ℝ) = P.cellCard i :=
    rfl
  rw [hcard]
  exact mul_div_cancel₀ _ hi

/-- Isometric preservation of cut occupation probability by `P.cellEmbed`:
`cutProb P (P.cellEmbed *ᵥ w) J = ∑_{i ∈ J} ‖w i‖²`. -/
theorem cutProb_cellEmbed_mulVec {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (w : I → ℂ) (J : Finset I) :
    cutProb P (P.cellEmbed *ᵥ w) J = quotientCutProb w J := by
  unfold cutProb quotientCutProb
  have hbi : Finset.univ.filter (fun x : V => P.cells x ∈ J) =
      J.biUnion (fun i => Finset.univ.filter (fun x : V => P.cells x = i)) := by
    ext x
    simp
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl (fun i _ => sum_filter_cell_norm_sq_cellEmbed P (hne i) w)
  · intro i₁ _ i₂ _ hne_i s hs₁ hs₂ x hx
    have hx₁ := Finset.mem_filter.mp (hs₁ hx)
    have hx₂ := Finset.mem_filter.mp (hs₂ hx)
    exact absurd (hx₁.2.symm.trans hx₂.2) hne_i

/-- Isometric `ℓ²`-norm preservation of `P.cellEmbed` on the whole vertex space. -/
theorem sum_norm_sq_cellEmbed_mulVec {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) (w : I → ℂ) :
    (∑ x : V, ‖(P.cellEmbed *ᵥ w) x‖ ^ 2) = ∑ i : I, ‖w i‖ ^ 2 := by
  have h := cutProb_cellEmbed_mulVec P hne w Finset.univ
  simpa [cutProb, quotientCutProb] using h

/-- **Equitable Cut Probability Invariance**: for any cell-uniform initial state
`ψ₀ = P.cellEmbed *ᵥ w₀`, at every time `t : ℝ` the host cut occupation
probability equals the quotient cut occupation probability. -/
theorem cutProb_evolve_cellEmbed_eq {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (w₀ : I → ℂ) (J : Finset I) (t : ℝ) :
    cutProb P (G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀)) J =
      ∑ i ∈ J, ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient) *ᵥ w₀) i‖ ^ 2 := by
  rw [evolve_mulVec_cellEmbed, cutProb_cellEmbed_mulVec P hne, quotientCutProb, quotientEvolve]

/-- **Equitable Cut Entanglement Invariance**: for any cell-uniform initial state
`ψ₀ = P.cellEmbed *ᵥ w₀` (`∀ k, P.cellCard k ≠ 0`), at every time `t : ℝ`,
the host cut occupation probability, purity, linear entropy, Wootters
concurrence, and Rényi-2 entropy equal those of the `|I|`-vertex quotient walk
identically, independent of `|V|` and the cell sizes `P.cellCard i`. -/
theorem equitable_cut_entanglement_invariance {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (w₀ : I → ℂ) (J : Finset I) (t : ℝ) :
    let ψ_t := G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀)
    let w_t := NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient) *ᵥ w₀
    let ρ_host := singleExcitationCutState P ψ_t J
    let ρ_quot := quotientSingleExcitationCutState w_t J
    cutProb P ψ_t J = quotientCutProb w_t J ∧
      purity ρ_host = purity ρ_quot ∧
      linearEntropy ρ_host = linearEntropy ρ_quot ∧
      concurrenceOfProb (cutProb P ψ_t J) = concurrenceOfProb (quotientCutProb w_t J) ∧
      renyi2Entropy ρ_host = renyi2Entropy ρ_quot := by
  intro ψ_t w_t ρ_host ρ_quot
  have hp : cutProb P ψ_t J = quotientCutProb w_t J :=
    cutProb_evolve_cellEmbed_eq P hne w₀ J t
  have hpur : purity ρ_host = purity ρ_quot := by
    rw [purity_singleExcitationCutState, purity_quotientSingleExcitationCutState, hp]
  refine ⟨hp, hpur, ?_, by rw [hp], ?_⟩
  · simp [linearEntropy, hpur]
  · simp [renyi2Entropy, hpur]

/-- `(α, β)`-fractional revival on the symmetric quotient `P.symmQuotient`
between cells `i` and `j` at time `τ`. -/
def IsQuotientFR {G : WeightedGraph V} (P : EquitablePartition G I)
    (i j : I) (τ : ℝ) (α β : ℂ) : Prop :=
  Complex.normSq α + Complex.normSq β = 1 ∧
    quotientEvolve P τ i i = α ∧
    quotientEvolve P τ j i = β ∧
    ∀ k : I, k ≠ i → k ≠ j → quotientEvolve P τ k i = 0

/-- Equivalence between `IsCellUniformFR` on the host graph and `IsQuotientFR`
on `P.symmQuotient` when all cells are nonempty. -/
theorem isCellUniformFR_iff_isQuotientFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (i j : I) (τ : ℝ) (α β : ℂ) :
    IsCellUniformFR G P i j τ α β ↔ IsQuotientFR P i j τ α β := by
  have hel : ∀ k : I,
      (∑ x, ∑ y, if P.cells x = k ∧ P.cells y = i
        then G.evolve τ x y /
          ((Real.sqrt (P.cellCard k) * Real.sqrt (P.cellCard i) : ℝ) : ℂ)
        else 0) = quotientEvolve P τ k i := by
    intro k
    have hswap :
        (∑ x, ∑ y, if P.cells x = k ∧ P.cells y = i
          then G.evolve τ x y /
            ((Real.sqrt (P.cellCard k) * Real.sqrt (P.cellCard i) : ℝ) : ℂ)
          else 0) =
        (∑ y, ∑ x, if P.cells y = i ∧ P.cells x = k then G.evolve τ x y else 0) /
          ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard k) : ℂ)) := by
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases h : P.cells x = k ∧ P.cells y = i
      · simp only [h, and_self, ↓reduceIte, Complex.ofReal_mul]
        congr 1
        ring
      · have hrev : ¬ (P.cells y = i ∧ P.cells x = k) := fun hc => h ⟨hc.2, hc.1⟩
        simp [h, hrev]
    rw [hswap, P.cellUniform_matrixElement (G.evolve τ) i k, Matrix.mul_assoc,
      WeightedGraph.evolve, P.exp_smul_adj_mul_cellEmbed, ← Matrix.mul_assoc,
      P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mul, quotientEvolve]
  simp only [IsCellUniformFR, IsQuotientFR, hel]

/-- **1-Ebit Bell Cut Theorem under Fractional Revival**:
Suppose the symmetric quotient admits `(α, β)`-fractional revival between
`i ∈ J` and `j ∉ J` at time `τ`, and the host starts in the cell-uniform state
`ψ₀ = P.cellEmbed *ᵥ Pi.single i 1` (`= P.cellUniformVec i`).  Then at time `τ`,
with `ψ_τ = G.evolve τ *ᵥ ψ₀` and `ρ_τ = singleExcitationCutState P ψ_τ J`:
1. `cutProb P ψ_τ J = ‖α‖ ^ 2`,
2. `purity ρ_τ = ‖α‖ ^ 4 + ‖β‖ ^ 4 ≥ 1 / 2`,
3. `purity ρ_τ = 1 / 2 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2`,
4. `renyi2Entropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2`,
5. `concurrenceOfProb (cutProb P ψ_τ J) = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2`. -/
theorem bell_cut_one_ebit_of_isQuotientFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    {J : Finset I} {i j : I} {τ : ℝ} {α β : ℂ}
    (hi : i ∈ J) (hj : j ∉ J) (hfr : IsQuotientFR P i j τ α β) :
    let ψ_τ := G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1)
    let ρ_τ := singleExcitationCutState P ψ_τ J
    cutProb P ψ_τ J = ‖α‖ ^ 2 ∧
      purity ρ_τ = ‖α‖ ^ 4 + ‖β‖ ^ 4 ∧
      1 / 2 ≤ purity ρ_τ ∧
      (purity ρ_τ = 1 / 2 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) ∧
      (renyi2Entropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) ∧
      (concurrenceOfProb (cutProb P ψ_τ J) = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) := by
  intro ψ_τ ρ_τ
  obtain ⟨hnorm, hα, hβ, hrest⟩ := hfr
  have hsum_sq : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hnorm
  have hcol : ∀ k : I, (quotientEvolve P τ *ᵥ Pi.single i 1) k = quotientEvolve P τ k i := by
    intro k
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single i]
    · simp
    · intro x hxi
      simp [Pi.single_eq_of_ne hxi]
  have hp : cutProb P ψ_τ J = ‖α‖ ^ 2 := by
    rw [show ψ_τ = G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1) from rfl,
      cutProb_evolve_cellEmbed_eq P hne, ← quotientEvolve]
    rw [Finset.sum_eq_single i]
    · rw [hcol i, hα]
    · intro k hkJ hki
      have hkj : k ≠ j := fun h => hj (h ▸ hkJ)
      rw [hcol k, hrest k hki hkj, norm_zero, sq, mul_zero]
    · intro h; exact absurd hi h
  have hpur : purity ρ_τ = ‖α‖ ^ 4 + ‖β‖ ^ 4 := by
    rw [show ρ_τ = singleExcitationCutState P ψ_τ J from rfl,
      purity_singleExcitationCutState, hp]
    have h1mp : 1 - ‖α‖ ^ 2 = ‖β‖ ^ 2 := by linarith
    rw [h1mp]
    ring
  have hpur_ge : 1 / 2 ≤ purity ρ_τ := by
    rw [hpur]
    nlinarith [hsum_sq, sq_nonneg (‖α‖ ^ 2 - ‖β‖ ^ 2)]
  have hpur_eq_iff : purity ρ_τ = 1 / 2 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2 := by
    rw [hpur]
    constructor
    · intro heq
      have hsq0 : (‖α‖ ^ 2 - ‖β‖ ^ 2) ^ 2 = 0 := by
        nlinarith [hsum_sq, heq]
      have hab : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 0 := sq_eq_zero_iff.mp hsq0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      nlinarith
  have hrenyi_iff : renyi2Entropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2 := by
    rw [← hpur_eq_iff]
    unfold renyi2Entropy
    have hpur_pos : 0 < purity ρ_τ := by linarith
    have hhalf : Real.logb 2 (1 / 2 : ℝ) = -1 := by
      rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
    constructor
    · intro hlog
      have hlog2 : Real.logb 2 (purity ρ_τ) = Real.logb 2 (1 / 2 : ℝ) := by
        rw [hhalf]
        linarith
      exact Real.logb_injOn_pos (by norm_num) (Set.mem_Ioi.mpr hpur_pos)
        (Set.mem_Ioi.mpr (by norm_num)) hlog2
    · intro heq
      rw [heq, hhalf, neg_neg]
  have hconc_iff : concurrenceOfProb (cutProb P ψ_τ J) = 1 ↔
      ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2 := by
    rw [hp]
    unfold concurrenceOfProb
    have h1mp : 1 - ‖α‖ ^ 2 = ‖β‖ ^ 2 := by linarith
    rw [h1mp]
    have hprod_nn : 0 ≤ ‖α‖ ^ 2 * ‖β‖ ^ 2 := by positivity
    constructor
    · intro hc
      have hsq : (2 * Real.sqrt (‖α‖ ^ 2 * ‖β‖ ^ 2)) ^ 2 = 1 := by
        rw [hc, one_pow]
      have h4 : 4 * (‖α‖ ^ 2 * ‖β‖ ^ 2) = 1 := by
        calc 4 * (‖α‖ ^ 2 * ‖β‖ ^ 2)
            = 4 * (Real.sqrt (‖α‖ ^ 2 * ‖β‖ ^ 2) ^ 2) := by rw [Real.sq_sqrt hprod_nn]
          _ = (2 * Real.sqrt (‖α‖ ^ 2 * ‖β‖ ^ 2)) ^ 2 := by ring
          _ = 1 := hsq
      have hdiff0 : (‖α‖ ^ 2 - ‖β‖ ^ 2) ^ 2 = 0 := by
        nlinarith [hsum_sq, h4]
      have hab : ‖α‖ ^ 2 - ‖β‖ ^ 2 = 0 := sq_eq_zero_iff.mp hdiff0
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha, hb⟩
      have hprod : ‖α‖ ^ 2 * ‖β‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by rw [ha, hb]; ring
      rw [hprod, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      norm_num
  exact ⟨hp, hpur, hpur_ge, hpur_eq_iff, hrenyi_iff, hconc_iff⟩

/-- Host `IsCellUniformFR` version of the 1-ebit Bell cut theorem. -/
theorem bell_cut_one_ebit_of_isCellUniformFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    {J : Finset I} {i j : I} {τ : ℝ} {α β : ℂ}
    (hi : i ∈ J) (hj : j ∉ J) (hfr : IsCellUniformFR G P i j τ α β) :
    let ψ_τ := G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1)
    let ρ_τ := singleExcitationCutState P ψ_τ J
    cutProb P ψ_τ J = ‖α‖ ^ 2 ∧
      purity ρ_τ = ‖α‖ ^ 4 + ‖β‖ ^ 4 ∧
      1 / 2 ≤ purity ρ_τ ∧
      (purity ρ_τ = 1 / 2 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) ∧
      (renyi2Entropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) ∧
      (concurrenceOfProb (cutProb P ψ_τ J) = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) :=
  bell_cut_one_ebit_of_isQuotientFR P hne hi hj
    ((isCellUniformFR_iff_isQuotientFR P hne i j τ α β).mp hfr)

end EquitableIntertwiningAndCut

/-! ## 2b. Von Neumann Entropy and Quantum Mutual Information Across the Cut -/

section VonNeumannCutEntropy

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The block state `c |vac⟩⟨vac| ⊕ |φ⟩⟨φ|` on `Option T`: weight `c` on the vacuum
`none` and the rank-one operator `|φ⟩⟨φ|` on the single-excitation sector. -/
def vacuumExcitationState {T : Type*} (c : ℝ) (φ : T → ℂ) :
    Matrix (Option T) (Option T) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | none, none => (c : ℂ)
    | some x, some y => φ x * star (φ y)
    | none, some _ => 0
    | some _, none => 0

/-- The spectrum of `c |vac⟩⟨vac| ⊕ |φ⟩⟨φ|` is `{‖φ‖², c, 0, …, 0}`, so its von Neumann
entropy is `η(‖φ‖²) + η(c)`. -/
theorem vonNeumannEntropy_vacuumExcitationState {T : Type*} [Fintype T] [DecidableEq T]
    (c : ℝ) (φ : T → ℂ) :
    vonNeumannEntropy (vacuumExcitationState c φ) = eta2 (∑ x, ‖φ x‖ ^ 2) + eta2 c := by
  set q : ℝ := ∑ x, ‖φ x‖ ^ 2 with hq
  have hq0 : 0 ≤ q := Finset.sum_nonneg (fun x _ => by positivity)
  rcases hq0.eq_or_lt with hzero | hpos
  · have hφ : ∀ x, φ x = 0 := by
      intro x
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => by positivity)).mp hzero.symm x
        (Finset.mem_univ x)
      simpa using h
    have hdiag : vacuumExcitationState c φ =
        Matrix.diagonal (fun a : Option T => ((Option.elim a c (fun _ => 0) : ℝ) : ℂ)) := by
      ext a b
      cases a <;> cases b <;> simp [vacuumExcitationState, hφ, Matrix.diagonal_apply]
    rw [hdiag, vonNeumannEntropy_diagonal_real, Fintype.sum_option, ← hzero]
    simp [eta2]
  · set s : ℂ := ((Real.sqrt q : ℝ) : ℂ) with hs
    have hss : s * s = (q : ℂ) := by
      rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt hq0]
    have hs0 : s ≠ 0 := by
      rw [hs, Ne, Complex.ofReal_eq_zero]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hstar : star s = s := by
      rw [hs, Complex.star_def, Complex.conj_ofReal]
    have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    let W : Matrix (Option T) (Fin 2) ℂ := Matrix.of fun a k =>
      match a with
      | none => if k = 1 then 1 else 0
      | some x => if k = 0 then φ x / s else 0
    have hsum : ∑ x, star (φ x / s) * (φ x / s) = 1 := by
      have hterm : ∀ x, star (φ x / s) * (φ x / s) = ((‖φ x‖ ^ 2 : ℝ) : ℂ) / (q : ℂ) := by
        intro x
        rw [star_div₀, hstar, div_mul_div_comm, star_mul_self_eq_norm_sq, hss]
      rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.sum_div, ← Complex.ofReal_sum,
        ← hq, div_self hqc]
    have hW : Wᴴ * W = 1 := by
      ext k l
      rw [Matrix.mul_apply, Fintype.sum_option]
      fin_cases k <;> fin_cases l
      · simpa [W, Matrix.conjTranspose_apply] using hsum
      · simp [W, Matrix.conjTranspose_apply]
      · simp [W, Matrix.conjTranspose_apply]
      · simp [W, Matrix.conjTranspose_apply]
    have hrec : vacuumExcitationState c φ =
        W * Matrix.diagonal (fun i => ((![q, c] i : ℝ) : ℂ)) * Wᴴ := by
      ext a b
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      rcases a with _ | x <;> rcases b with _ | y
      · simp [W, vacuumExcitationState, Matrix.conjTranspose_apply]
      · simp [W, vacuumExcitationState, Matrix.conjTranspose_apply]
      · simp [W, vacuumExcitationState, Matrix.conjTranspose_apply]
      · simp only [W, vacuumExcitationState, Matrix.of_apply, Matrix.conjTranspose_apply,
          Matrix.diagonal_apply]
        simp only [Fin.isValue, ↓reduceIte, Matrix.cons_val_zero, zero_ne_one, one_ne_zero,
          mul_zero, zero_mul, add_zero, star_div₀, hstar, Complex.star_def]
        rw [← hss]
        field_simp
    rw [hrec, vonNeumannEntropy_of_isometry_diagonal _ W hW, Fin.sum_univ_two]
    simp

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I] [DecidableEq I]

theorem singleExcitationCutState_eq_vacuumExcitationState {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (J : Finset I) :
    singleExcitationCutState P ψ J =
      vacuumExcitationState (1 - cutProb P ψ J)
        (fun x : {x : V // P.cells x ∈ J} => ψ x.1) := by
  ext a b
  cases a <;> cases b <;> rfl

/-- **Von Neumann entropy across an equitable cut.**  The single-excitation reduced
state on the cell union `S` has spectrum `{p_S, 1 - p_S, 0, …}`, so its von Neumann
entropy is the binary entropy of the cut occupation probability. -/
theorem vonNeumannEntropy_singleExcitationCutState {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (J : Finset I) :
    vonNeumannEntropy (singleExcitationCutState P ψ J) = binaryEntropy (cutProb P ψ J) := by
  rw [singleExcitationCutState_eq_vacuumExcitationState,
    vonNeumannEntropy_vacuumExcitationState,
    sum_subtype_cells_mem P J (fun x => ‖ψ x‖ ^ 2)]
  rfl

/-- The reduced state on the complement of the cut carries the vacuum weight `p_S`. -/
theorem traceLeft_ketBra_singleExcitationBipartite {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (J : Finset I) :
    traceLeft (ketBra (singleExcitationBipartite P ψ J)) =
      vacuumExcitationState (cutProb P ψ J)
        (fun y : {y : V // P.cells y ∉ J} => ψ y.1) := by
  ext a b
  rw [traceLeft, Fintype.sum_option]
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [ketBra_apply, singleExcitationBipartite, vacuumExcitationState,
        Matrix.of_apply, star_zero, mul_zero, zero_add]
      rw [Finset.sum_congr rfl (fun x _ => mul_star_self_eq_norm_sq (ψ x.1)),
        ← Complex.ofReal_sum, sum_subtype_cells_mem P J (fun x => ‖ψ x‖ ^ 2)]
      rfl
    | some y =>
      simp [ketBra_apply, singleExcitationBipartite, vacuumExcitationState]
  | some x =>
    cases b with
    | none =>
      simp [ketBra_apply, singleExcitationBipartite, vacuumExcitationState]
    | some y =>
      simp [ketBra_apply, singleExcitationBipartite, vacuumExcitationState]

/-- **Quantum mutual information** `I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ_AB)` of a
bipartite operator on `A × B`. -/
noncomputable def quantumMutualInfo {A : Type*} {B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vonNeumannEntropy (traceRight ρ) + vonNeumannEntropy (traceLeft ρ) - vonNeumannEntropy ρ

/-- The bipartite single-excitation state of a unit vector is pure: `S(ρ_AB) = 0`. -/
theorem vonNeumannEntropy_ketBra_singleExcitationBipartite {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ∑ x : V, ‖ψ x‖ ^ 2 = 1) (J : Finset I) :
    vonNeumannEntropy (ketBra (singleExcitationBipartite P ψ J)) = 0 := by
  have hnorm : ∑ ab, ‖singleExcitationBipartite P ψ J ab‖ ^ 2 = 1 := by
    have htr := (singleExcitationCutState_posSemidef_and_trace P hψ J).2
    rw [← traceRight_ketBra_singleExcitationBipartite P hψ J, traceRight_trace, ketBra_trace,
      ← Complex.ofReal_sum] at htr
    exact_mod_cast htr
  exact vonNeumannEntropy_pure _ hnorm

/-- **Mutual information across an equitable cut.**  For a unit state `ψ` the two
reduced states of the bipartite single-excitation state share the spectrum
`{p_S, 1 - p_S}` and the global state is pure, so
`I(S : Sᶜ) = 2 * binaryEntropy p_S`. -/
theorem quantumMutualInfo_singleExcitationBipartite {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ∑ x : V, ‖ψ x‖ ^ 2 = 1) (J : Finset I) :
    quantumMutualInfo (ketBra (singleExcitationBipartite P ψ J)) =
      2 * binaryEntropy (cutProb P ψ J) := by
  have hcompl : ∑ y : {y : V // P.cells y ∉ J}, ‖ψ y.1‖ ^ 2 = 1 - cutProb P ψ J := by
    rw [sum_subtype_cells_not_mem P J (fun y => ‖ψ y‖ ^ 2)]
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : V => P.cells x ∈ J) (fun x : V => ‖ψ x‖ ^ 2)
    unfold cutProb
    linarith
  rw [quantumMutualInfo, traceRight_ketBra_singleExcitationBipartite P hψ J,
    vonNeumannEntropy_singleExcitationCutState, traceLeft_ketBra_singleExcitationBipartite,
    vonNeumannEntropy_vacuumExcitationState, hcompl,
    vonNeumannEntropy_ketBra_singleExcitationBipartite P hψ J, binaryEntropy]
  ring

/-- **Entanglement entropy at fractional revival.**  Under `(α, β)`-fractional revival
on the quotient across the cut (`i ∈ J`, `j ∉ J`), the von Neumann entropy of the
reduced state at time `τ` is `binaryEntropy (‖α‖²) ≤ 1`, the mutual information is
twice that, and exactly one ebit is shared iff the revival is balanced. -/
theorem vonNeumannEntropy_cut_of_isQuotientFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    {J : Finset I} {i j : I} {τ : ℝ} {α β : ℂ}
    (hi : i ∈ J) (hj : j ∉ J) (hfr : IsQuotientFR P i j τ α β) :
    let ψ_τ := G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1)
    let ρ_τ := singleExcitationCutState P ψ_τ J
    vonNeumannEntropy ρ_τ = binaryEntropy (‖α‖ ^ 2) ∧
      vonNeumannEntropy ρ_τ ≤ 1 ∧
      (vonNeumannEntropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) := by
  intro ψ_τ ρ_τ
  have hp : cutProb P ψ_τ J = ‖α‖ ^ 2 := (bell_cut_one_ebit_of_isQuotientFR P hne hi hj hfr).1
  have hsum : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    simpa [Complex.normSq_eq_norm_sq] using hfr.1
  have hα0 : 0 ≤ ‖α‖ ^ 2 := by positivity
  have hα1 : ‖α‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖β‖]
  have hS : vonNeumannEntropy ρ_τ = binaryEntropy (‖α‖ ^ 2) := by
    rw [← hp]
    exact vonNeumannEntropy_singleExcitationCutState P ψ_τ J
  refine ⟨hS, hS ▸ binaryEntropy_le_one hα0 hα1, ?_⟩
  rw [hS, binaryEntropy_eq_one_iff hα0 hα1]
  constructor
  · intro h
    exact ⟨h, by linarith⟩
  · exact fun h => h.1

/-- **One ebit at balanced fractional revival.**  If `‖α‖² = 1/2`, the cut carries
exactly one ebit of entanglement entropy. -/
theorem vonNeumannEntropy_cut_eq_one_of_balanced_isQuotientFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    {J : Finset I} {i j : I} {τ : ℝ} {α β : ℂ}
    (hi : i ∈ J) (hj : j ∉ J) (hfr : IsQuotientFR P i j τ α β) (hα : ‖α‖ ^ 2 = 1 / 2) :
    vonNeumannEntropy
      (singleExcitationCutState P (G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1)) J) = 1 := by
  have h := (vonNeumannEntropy_cut_of_isQuotientFR P hne hi hj hfr).1
  rw [h, hα]
  exact binaryEntropy_half

/-- Host `IsCellUniformFR` version of the cut entanglement entropy theorem. -/
theorem vonNeumannEntropy_cut_of_isCellUniformFR {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    {J : Finset I} {i j : I} {τ : ℝ} {α β : ℂ}
    (hi : i ∈ J) (hj : j ∉ J) (hfr : IsCellUniformFR G P i j τ α β) :
    let ψ_τ := G.evolve τ *ᵥ (P.cellEmbed *ᵥ Pi.single i 1)
    let ρ_τ := singleExcitationCutState P ψ_τ J
    vonNeumannEntropy ρ_τ = binaryEntropy (‖α‖ ^ 2) ∧
      vonNeumannEntropy ρ_τ ≤ 1 ∧
      (vonNeumannEntropy ρ_τ = 1 ↔ ‖α‖ ^ 2 = 1 / 2 ∧ ‖β‖ ^ 2 = 1 / 2) :=
  vonNeumannEntropy_cut_of_isQuotientFR P hne hi hj
    ((isCellUniformFR_iff_isQuotientFR P hne i j τ α β).mp hfr)

end VonNeumannCutEntropy

/-! ## 3. Cell Projector Decomposition and Regular-Fiber Partial Trace (`V = I × F`) -/

section CellProjectorAndRegularFiber

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Orthogonal projector `P_sym` onto the cell-uniform subspace, the cell-averaging
matrix: `(cellProjMatrix P) x y = 1/|cell x|` when `x` and `y` lie in the same cell
and `0` otherwise.  It equals `B * Bᴴ` for `B = P.cellEmbed`
(`cellProjMatrix_eq_cellEmbed_mul_conjTranspose`). -/
noncomputable def cellProjMatrix {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) : Matrix V V ℂ :=
  fun x y =>
    if P.cells x = P.cells y then
      (1 : ℂ) / ((Finset.univ.filter (fun w : V => P.cells w = P.cells x)).card : ℂ)
    else 0

/-- The cell-averaging projector factors through the cell embedding:
`cellProjMatrix P = B * Bᴴ`. -/
theorem cellProjMatrix_eq_cellEmbed_mul_conjTranspose {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) :
    cellProjMatrix P = P.cellEmbed * P.cellEmbedᴴ := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (P.cells x)]
  · have hpos : 0 < P.cellCard (P.cells x) := P.cellCard_cells_pos x
    have hsq : ((Real.sqrt (P.cellCard (P.cells x)) : ℝ) : ℂ) *
        ((Real.sqrt (P.cellCard (P.cells x)) : ℝ) : ℂ) =
        ((Finset.univ.filter (fun w : V => P.cells w = P.cells x)).card : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, EquitablePartition.cellCard,
        Complex.ofReal_natCast]
    by_cases hxy : P.cells x = P.cells y
    · simp only [cellProjMatrix, hxy, ↓reduceIte, Matrix.conjTranspose_apply,
        EquitablePartition.cellEmbed, EquitablePartition.cellUniformVec, star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal]
      rw [hxy] at hsq
      rw [div_mul_div_comm, one_mul, hsq]
    · have hyx : ¬ P.cells y = P.cells x := fun h => hxy h.symm
      simp [cellProjMatrix, hxy, hyx, Matrix.conjTranspose_apply,
        EquitablePartition.cellEmbed, EquitablePartition.cellUniformVec]
  · intro i _ hi
    have hxi : ¬ P.cells x = i := fun h => hi h.symm
    simp [EquitablePartition.cellEmbed, EquitablePartition.cellUniformVec, hxi]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Cell-uniform component `ψ_sym = B *ᵥ (Bᴴ *ᵥ ψ)` of a state `ψ : V → ℂ`. -/
noncomputable def symPart {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) : V → ℂ :=
  P.cellEmbed *ᵥ (P.cellEmbedᴴ *ᵥ ψ)

/-- Fiber-dark component `ψ_dark = ψ - ψ_sym` of a state `ψ : V → ℂ`. -/
noncomputable def darkPart {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) : V → ℂ :=
  ψ - symPart P ψ

theorem symPart_add_darkPart {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) :
    symPart P ψ + darkPart P ψ = ψ :=
  add_sub_cancel _ _

theorem cellProjMatrix_isHermitian {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) :
    (cellProjMatrix P).IsHermitian := by
  rw [cellProjMatrix_eq_cellEmbed_mul_conjTranspose, Matrix.IsHermitian,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem cellProjMatrix_idem {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) :
    cellProjMatrix P * cellProjMatrix P = cellProjMatrix P := by
  rw [cellProjMatrix_eq_cellEmbed_mul_conjTranspose]
  calc (P.cellEmbed * P.cellEmbedᴴ) * (P.cellEmbed * P.cellEmbedᴴ)
      = P.cellEmbed * (P.cellEmbedᴴ * P.cellEmbed) * P.cellEmbedᴴ := by
          simp only [Matrix.mul_assoc]
    _ = P.cellEmbed * P.cellEmbedᴴ := by
          rw [P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.mul_one]

/-- `G.adj` commutes with `cellProjMatrix P`. -/
theorem adj_comm_cellProjMatrix {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) :
    G.adj * cellProjMatrix P = cellProjMatrix P * G.adj := by
  rw [cellProjMatrix_eq_cellEmbed_mul_conjTranspose]
  calc G.adj * (P.cellEmbed * P.cellEmbedᴴ)
      = (G.adj * P.cellEmbed) * P.cellEmbedᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (P.cellEmbed * P.symmQuotient) * P.cellEmbedᴴ := by rw [P.adj_mul_cellEmbed]
    _ = P.cellEmbed * (P.symmQuotient * P.cellEmbedᴴ) := Matrix.mul_assoc _ _ _
    _ = P.cellEmbed * (P.cellEmbedᴴ * G.adj) := by rw [← cellEmbed_conjTranspose_mul_adj]
    _ = (P.cellEmbed * P.cellEmbedᴴ) * G.adj := (Matrix.mul_assoc _ _ _).symm

/-- `G.evolve t` commutes with `cellProjMatrix P` at all times `t : ℝ`. -/
theorem evolve_comm_cellProjMatrix {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (t : ℝ) :
    G.evolve t * cellProjMatrix P = cellProjMatrix P * G.evolve t := by
  rw [cellProjMatrix_eq_cellEmbed_mul_conjTranspose]
  calc G.evolve t * (P.cellEmbed * P.cellEmbedᴴ)
      = (G.evolve t * P.cellEmbed) * P.cellEmbedᴴ := (Matrix.mul_assoc _ _ _).symm
    _ = (P.cellEmbed * quotientEvolve P t) * P.cellEmbedᴴ := by
          rw [WeightedGraph.evolve, P.exp_smul_adj_mul_cellEmbed, quotientEvolve]
    _ = P.cellEmbed * (quotientEvolve P t * P.cellEmbedᴴ) := Matrix.mul_assoc _ _ _
    _ = P.cellEmbed * (P.cellEmbedᴴ * G.evolve t) := by
          rw [← cellEmbed_conjTranspose_mul_evolve]
    _ = (P.cellEmbed * P.cellEmbedᴴ) * G.evolve t := (Matrix.mul_assoc _ _ _).symm

/-- `G.evolve t` commutes with `symPart P`. -/
theorem evolve_symPart_comm {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (t : ℝ) :
    G.evolve t *ᵥ symPart P ψ = symPart P (G.evolve t *ᵥ ψ) := by
  have hsym : ∀ φ : V → ℂ, symPart P φ = cellProjMatrix P *ᵥ φ := by
    intro φ
    rw [symPart, cellProjMatrix_eq_cellEmbed_mul_conjTranspose, Matrix.mulVec_mulVec]
  rw [hsym, hsym, Matrix.mulVec_mulVec, evolve_comm_cellProjMatrix, ← Matrix.mulVec_mulVec]

/-- Explicit quotient evolution of `symPart P ψ`. -/
theorem evolve_symPart_eq_cellEmbed {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (t : ℝ) :
    G.evolve t *ᵥ symPart P ψ =
      P.cellEmbed *ᵥ (quotientEvolve P t *ᵥ (P.cellEmbedᴴ *ᵥ ψ)) := by
  unfold symPart
  exact evolve_mulVec_cellEmbed P (P.cellEmbedᴴ *ᵥ ψ) t

/-- `G.evolve t` commutes with `darkPart P`. -/
theorem evolve_darkPart_comm {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) (t : ℝ) :
    G.evolve t *ᵥ darkPart P ψ = darkPart P (G.evolve t *ᵥ ψ) := by
  unfold darkPart
  rw [Matrix.mulVec_sub, evolve_symPart_comm]

/-- When all cells are nonempty, `P.cellEmbedᴴ *ᵥ darkPart P ψ = 0`. -/
theorem cellEmbed_conjTranspose_mulVec_darkPart {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) (ψ : V → ℂ) :
    P.cellEmbedᴴ *ᵥ darkPart P ψ = 0 := by
  unfold darkPart symPart
  rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mulVec, sub_self]

/-- On `V = I × F` with `P.cells = Prod.fst`, every cell has cardinality `|F|`. -/
theorem regularFiber_cellCard_eq {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst) (i : I) :
    P.cellCard i = (Fintype.card F : ℝ) := by
  unfold EquitablePartition.cellCard
  congr 1
  have himg : Finset.univ.filter (fun p : I × F => P.cells p = i) =
      Finset.univ.image (fun f : F => (i, f)) := by
    ext ⟨j, f⟩
    simp [hcells, eq_comm]
  rw [himg, Finset.card_image_of_injective _ (fun f₁ f₂ h => (Prod.mk.inj h).2), Finset.card_univ]

/-- On `V = I × F` with `[Nonempty F]` and `P.cells = Prod.fst`, every cell is nonempty. -/
theorem regularFiber_cellCard_ne_zero {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst) (i : I) :
    P.cellCard i ≠ 0 := by
  rw [regularFiber_cellCard_eq P hcells i]
  exact_mod_cast Fintype.card_ne_zero

/-- Pointwise evaluation of `P.cellEmbed *ᵥ w` on a regular-fiber graph `I × F`:
`(P.cellEmbed *ᵥ w) (i, f) = w i / √|F|`, independent of `f : F`. -/
theorem regularFiber_cellEmbed_mulVec_apply {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst)
    (w : I → ℂ) (i : I) (f : F) :
    (P.cellEmbed *ᵥ w) (i, f) = w i / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) := by
  have happ := congrFun (P.cellEmbed_mulVec w) (i, f)
  rw [happ, Finset.sum_eq_single i]
  · have hci : P.cells (i, f) = i := by rw [hcells]
    simp only [EquitablePartition.cellUniformVec, hci, ↓reduceIte,
      regularFiber_cellCard_eq P hcells i]
    ring
  · intro k _ hki
    have hck : P.cells (i, f) ≠ k := by rw [hcells]; exact Ne.symm hki
    simp [EquitablePartition.cellUniformVec, hck]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Pointwise evaluation of `P.cellEmbedᴴ *ᵥ φ` on `I × F` with `P.cells = Prod.fst`:
`(P.cellEmbedᴴ *ᵥ φ) i = (∑_{f : F} φ (i, f)) / √|F|`. -/
theorem regularFiber_cellEmbed_conjTranspose_mulVec_apply
    {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst)
    (φ : I × F → ℂ) (i : I) :
    (P.cellEmbedᴴ *ᵥ φ) i =
      (∑ f : F, φ (i, f)) / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hrow : ∀ j : I,
      (∑ f : F, P.cellEmbedᴴ i (j, f) * φ (j, f)) =
        if j = i then (∑ f : F, φ (i, f)) / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)
        else 0 := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte, Finset.sum_div]
      refine Finset.sum_congr rfl (fun f _ => ?_)
      have hci : P.cells (j, f) = j := by rw [hcells]
      simp only [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
        EquitablePartition.cellUniformVec, hci, ↓reduceIte,
        regularFiber_cellCard_eq P hcells j, star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal]
      ring
    · simp only [hji, ↓reduceIte]
      refine Finset.sum_eq_zero (fun f _ => ?_)
      have hcj : P.cells (j, f) ≠ i := by rw [hcells]; exact hji
      simp [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
        EquitablePartition.cellUniformVec, hcj]
  simp_rw [hrow]
  simp

/-- On `I × F` (`[Nonempty F]`), `P.cellEmbedᴴ *ᵥ φ = 0` iff every fiber sum vanishes. -/
theorem regularFiber_fiberSum_eq_zero_iff {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst) (φ : I × F → ℂ) :
    (∀ i : I, ∑ f : F, φ (i, f) = 0) ↔ P.cellEmbedᴴ *ᵥ φ = 0 := by
  have hsqrt_ne : ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos))
  constructor
  · intro hsum
    ext i
    rw [Pi.zero_apply, regularFiber_cellEmbed_conjTranspose_mulVec_apply P hcells φ i,
      hsum i, zero_div]
  · intro hker i
    have hi := congrFun hker i
    rw [Pi.zero_apply, regularFiber_cellEmbed_conjTranspose_mulVec_apply P hcells φ i,
      div_eq_zero_iff] at hi
    exact hi.resolve_right hsqrt_ne

/-- Both `symPart P ψ` (cell-uniform) and `darkPart P ψ` (fiber-zero-sum) remain in
their respective sectors under `G.evolve t *ᵥ ·` at every time `t : ℝ`. -/
theorem regularFiber_sectors_evolve_invariant {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst)
    (ψ : I × F → ℂ) (t : ℝ) :
    (∀ i : I, ∑ f : F, darkPart P ψ (i, f) = 0) ∧
      (G.evolve t *ᵥ symPart P ψ =
        P.cellEmbed *ᵥ (quotientEvolve P t *ᵥ (P.cellEmbedᴴ *ᵥ ψ))) ∧
      (∀ i : I, ∑ f : F, (G.evolve t *ᵥ darkPart P ψ) (i, f) = 0) := by
  have hne := regularFiber_cellCard_ne_zero P hcells
  have hdark0 : P.cellEmbedᴴ *ᵥ darkPart P ψ = 0 :=
    cellEmbed_conjTranspose_mulVec_darkPart P hne ψ
  refine ⟨(regularFiber_fiberSum_eq_zero_iff P hcells _).mpr hdark0,
    evolve_symPart_eq_cellEmbed P ψ t, ?_⟩
  rw [evolve_darkPart_comm]
  exact (regularFiber_fiberSum_eq_zero_iff P hcells _).mpr
    (cellEmbed_conjTranspose_mulVec_darkPart P hne (G.evolve t *ᵥ ψ))

/-- **Regular-Fiber Partial Trace Cross-Term Vanishing**:
On `V = I × F` with `P.cells = Prod.fst`, for every `ψ : I × F → ℂ` and every
time `t : ℝ`, the symmetric–dark cross terms in `traceRight` cancel identically:
`traceRight (ketBra (G.evolve t *ᵥ ψ)) = traceRight (ketBra (G.evolve t *ᵥ symPart P ψ)) + traceRight (ketBra (G.evolve t *ᵥ darkPart P ψ))`. -/
theorem traceRight_ketBra_evolve_eq_add {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst)
    (ψ : I × F → ℂ) (t : ℝ) :
    traceRight (ketBra (G.evolve t *ᵥ ψ)) =
      traceRight (ketBra (G.evolve t *ᵥ symPart P ψ)) +
        traceRight (ketBra (G.evolve t *ᵥ darkPart P ψ)) := by
  obtain ⟨_, husym, hddark⟩ := regularFiber_sectors_evolve_invariant P hcells ψ t
  set u := G.evolve t *ᵥ symPart P ψ
  set d := G.evolve t *ᵥ darkPart P ψ
  set q := quotientEvolve P t *ᵥ (P.cellEmbedᴴ *ᵥ ψ)
  have hdecomp : G.evolve t *ᵥ ψ = u + d := by
    rw [← symPart_add_darkPart P ψ, Matrix.mulVec_add]
  have hu_const : ∀ (i : I) (f : F),
      u (i, f) = q i / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) := by
    intro i f
    rw [show u = P.cellEmbed *ᵥ q from husym]
    exact regularFiber_cellEmbed_mulVec_apply P hcells q i f
  rw [hdecomp]
  ext i₁ i₂
  simp only [traceRight, Matrix.add_apply, ketBra_apply, Pi.add_apply, star_add]
  have hexpand :
      (∑ f : F, (u (i₁, f) + d (i₁, f)) * (star (u (i₂, f)) + star (d (i₂, f)))) =
        (∑ f : F, u (i₁, f) * star (u (i₂, f))) +
          (∑ f : F, d (i₁, f) * star (d (i₂, f))) +
          (∑ f : F, u (i₁, f) * star (d (i₂, f))) +
          (∑ f : F, d (i₁, f) * star (u (i₂, f))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun f _ => ?_)
    ring
  have hcross₁ : (∑ f : F, u (i₁, f) * star (d (i₂, f))) = 0 := by
    simp_rw [hu_const i₁]
    rw [← Finset.mul_sum, ← star_sum, hddark i₂, star_zero, mul_zero]
  have hcross₂ : (∑ f : F, d (i₁, f) * star (u (i₂, f))) = 0 := by
    simp_rw [hu_const i₂]
    rw [← Finset.sum_mul, hddark i₁, zero_mul]
  rw [hexpand, hcross₁, hcross₂, add_zero, add_zero]

/-- On `V = I × F` with `[Nonempty F]` and `P.cells = Prod.fst`, tracing out the
fiber `F` of `ketBra (P.cellEmbed *ᵥ w)` recovers `ketBra w` on the nose. -/
theorem traceRight_ketBra_cellEmbed_mulVec {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst) (w : I → ℂ) :
    traceRight (ketBra (P.cellEmbed *ᵥ w)) = ketBra w := by
  have hF_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.card_pos
  have hF_ne : ((Fintype.card F : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsq : ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) *
      ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) = ((Fintype.card F : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hF_pos.le]
  ext i₁ i₂
  simp only [traceRight, ketBra_apply, regularFiber_cellEmbed_mulVec_apply P hcells w,
    star_div₀, Complex.star_def, Complex.conj_ofReal, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  calc (Fintype.card F : ℂ) *
        (w i₁ / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) *
          ((starRingEnd ℂ) (w i₂) / ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)))
      = ((Fintype.card F : ℝ) : ℂ) * (w i₁ * (starRingEnd ℂ) (w i₂)) /
          (((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ) *
            ((Real.sqrt (Fintype.card F : ℝ) : ℝ) : ℂ)) := by
        push_cast; ring
    _ = ((Fintype.card F : ℝ) : ℂ) * (w i₁ * (starRingEnd ℂ) (w i₂)) /
          ((Fintype.card F : ℝ) : ℂ) := by rw [hsq]
    _ = w i₁ * (starRingEnd ℂ) (w i₂) := mul_div_cancel_left₀ _ hF_ne

/-- **Zero Quotient–Fiber Entanglement for Cell-Uniform States**:
For any cell-uniform state `ψ = P.cellEmbed *ᵥ w₀` on `I × F` (`P.cells = Prod.fst`),
`traceRight (ketBra (G.evolve t *ᵥ ψ)) = ketBra (exp(-i t P.symmQuotient) *ᵥ w₀)`,
and when `∑_i ‖w₀ i‖² = 1`, its reduced purity equals `1` at **every** time `t : ℝ`. -/
theorem traceRight_ketBra_evolve_cellEmbed_and_purity_eq_one
    {I : Type u} [Fintype I] [DecidableEq I]
    {F : Type w} [Fintype F] [DecidableEq F] [Nonempty F] {G : WeightedGraph (I × F)}
    (P : EquitablePartition G I) (hcells : P.cells = Prod.fst)
    {w₀ : I → ℂ} (hw₀ : ∑ i : I, ‖w₀ i‖ ^ 2 = 1) (t : ℝ) :
    traceRight (ketBra (G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀))) =
        ketBra (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient) *ᵥ w₀) ∧
      purity (traceRight (ketBra (G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀)))) = 1 := by
  have htr : traceRight (ketBra (G.evolve t *ᵥ (P.cellEmbed *ᵥ w₀))) =
      ketBra (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient) *ᵥ w₀) := by
    rw [evolve_mulVec_cellEmbed, traceRight_ketBra_cellEmbed_mulVec P hcells, quotientEvolve]
  refine ⟨htr, ?_⟩
  rw [htr, ← quotientEvolve, ← ketBra_mulVec,
    purity_unitary_conj _ _ (quotientEvolve_unitary P t), purity_ketBra_eq_one hw₀]

end CellProjectorAndRegularFiber

/-! ## 4. Equitable Dark Subspaces as Exact Decoherence-Free Subspaces -/

section DecoherenceFreeDarkSubspaces

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type u} [Fintype V] [DecidableEq V]
  {I : Type v} [Fintype I] [DecidableEq I]

/-- The **equitable dark subspace** `darkSubspace P = ker (Bᴴ *ᵥ ·)` orthogonal to
all cell-uniform states. -/
noncomputable def darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) : Submodule ℂ (V → ℂ) :=
  LinearMap.ker P.cellEmbedᴴ.mulVecLin

@[simp]
theorem mem_darkSubspace_iff {G : WeightedGraph V}
    (P : EquitablePartition G I) (ψ : V → ℂ) :
    ψ ∈ darkSubspace P ↔ P.cellEmbedᴴ *ᵥ ψ = 0 :=
  LinearMap.mem_ker

/-- When all cells are nonempty, `ψ ∈ darkSubspace P` iff `ψ` sums to zero on every cell. -/
theorem mem_darkSubspace_iff_cell_sum_zero {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ i, P.cellCard i ≠ 0) (ψ : V → ℂ) :
    ψ ∈ darkSubspace P ↔
      ∀ i : I, ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x = i), ψ x = 0 := by
  rw [mem_darkSubspace_iff, funext_iff]
  refine forall_congr' (fun i => ?_)
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hci_pos : 0 < P.cellCard i :=
    lt_of_le_of_ne (P.cellCard_nonneg i) (Ne.symm (hne i))
  have hsqrt_ne : ((Real.sqrt (P.cellCard i) : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr hci_pos)
  have hrew : (∑ x : V, P.cellEmbedᴴ i x * ψ x) =
      (∑ x ∈ Finset.univ.filter (fun x : V => P.cells x = i), ψ x) /
        ((Real.sqrt (P.cellCard i) : ℝ) : ℂ) := by
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : P.cells x = i
    · simp only [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
        EquitablePartition.cellUniformVec, hx, ↓reduceIte, star_div₀, star_one,
        Complex.star_def, Complex.conj_ofReal]
      ring
    · simp [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
        EquitablePartition.cellUniformVec, hx]
  rw [hrew, div_eq_zero_iff]
  exact ⟨fun h => h.resolve_right hsqrt_ne, fun h => Or.inl h⟩

/-- `darkSubspace P` is invariant under `G.adj *ᵥ ·`. -/
theorem darkSubspace_adj_invariant {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ψ ∈ darkSubspace P) :
    G.adj *ᵥ ψ ∈ darkSubspace P := by
  rw [mem_darkSubspace_iff] at hψ ⊢
  rw [Matrix.mulVec_mulVec, cellEmbed_conjTranspose_mul_adj, ← Matrix.mulVec_mulVec,
    hψ, Matrix.mulVec_zero]

/-- `darkSubspace P` is invariant under `G.evolve t *ᵥ ·` at every time `t : ℝ`. -/
theorem darkSubspace_evolve_invariant {G : WeightedGraph V}
    (P : EquitablePartition G I) {ψ : V → ℂ} (hψ : ψ ∈ darkSubspace P) (t : ℝ) :
    G.evolve t *ᵥ ψ ∈ darkSubspace P := by
  rw [mem_darkSubspace_iff] at hψ ⊢
  rw [Matrix.mulVec_mulVec, cellEmbed_conjTranspose_mul_evolve, ← Matrix.mulVec_mulVec,
    hψ, Matrix.mulVec_zero]

/-- Rank–nullity dimension formula for `darkSubspace P` when all cells are nonempty:
`Module.finrank ℂ (darkSubspace P) + Fintype.card I = Fintype.card V`. -/
theorem finrank_darkSubspace_add_card {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ i, P.cellCard i ≠ 0) :
    Module.finrank ℂ (darkSubspace P) + Fintype.card I = Fintype.card V := by
  set T : (V → ℂ) →ₗ[ℂ] (I → ℂ) := P.cellEmbedᴴ.mulVecLin
  have hsurj : Function.Surjective T := by
    intro w
    refine ⟨P.cellEmbed *ᵥ w, ?_⟩
    show P.cellEmbedᴴ *ᵥ (P.cellEmbed *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mulVec]
  have hrange : LinearMap.range T = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi] at hrn
  show Module.finrank ℂ T.ker + Fintype.card I = Fintype.card V
  omega

/-- Gorini–Kossakowski–Sudarshan–Lindblad dissipator
`𝒟_L(ρ) = L ρ Lᴴ - (1 / 2) (Lᴴ L ρ + ρ Lᴴ L)`. -/
noncomputable def lindbladDissipator {W : Type*} [Fintype W] (L ρ : Matrix W W ℂ) : Matrix W W ℂ :=
  L * ρ * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * ρ + ρ * Lᴴ * L)

/-- **DFS Theorem I (Collective Cell-Bath / Measurement Decoupling)**:
If a Lindblad jump operator factors through the cell-uniform projector on the
right (`L = L * cellProjMatrix P`) and an initial density operator `ρ₀` is
supported in the orthogonal dark sector (`cellProjMatrix P * ρ₀ = 0` and
`ρ₀ * cellProjMatrix P = 0`), then under coherent walk evolution
`ρ(t) = G.evolve t * ρ₀ * (G.evolve t)ᴴ`, both `lindbladDissipator L (ρ t) = 0`
and `purity (ρ t) = purity ρ₀` hold at **all** times `t : ℝ`. -/
theorem lindbladDissipator_eq_zero_of_cellProj_zero {G : WeightedGraph V}
    (P : EquitablePartition G I) {L ρ₀ : Matrix V V ℂ}
    (hL : L = L * cellProjMatrix P)
    (hρ_left : cellProjMatrix P * ρ₀ = 0)
    (hρ_right : ρ₀ * cellProjMatrix P = 0) (t : ℝ) :
    let ρ_t := G.evolve t * ρ₀ * (G.evolve t)ᴴ
    lindbladDissipator L ρ_t = 0 ∧ purity ρ_t = purity ρ₀ := by
  intro ρ_t
  have hLH : Lᴴ = cellProjMatrix P * Lᴴ := by
    have h := congrArg Matrix.conjTranspose hL
    rwa [Matrix.conjTranspose_mul, (cellProjMatrix_isHermitian P).eq] at h
  have hP_left : cellProjMatrix P * ρ_t = 0 := by
    calc cellProjMatrix P * (G.evolve t * ρ₀ * (G.evolve t)ᴴ)
        = (cellProjMatrix P * G.evolve t) * ρ₀ * (G.evolve t)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (G.evolve t * cellProjMatrix P) * ρ₀ * (G.evolve t)ᴴ := by
            rw [← evolve_comm_cellProjMatrix]
      _ = G.evolve t * (cellProjMatrix P * ρ₀) * (G.evolve t)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hρ_left, Matrix.mul_zero, Matrix.zero_mul]
  have hP_right : ρ_t * cellProjMatrix P = 0 := by
    have hcommH : (G.evolve t)ᴴ * cellProjMatrix P = cellProjMatrix P * (G.evolve t)ᴴ := by
      rw [G.evolve_conjTranspose, evolve_comm_cellProjMatrix]
    calc (G.evolve t * ρ₀ * (G.evolve t)ᴴ) * cellProjMatrix P
        = G.evolve t * ρ₀ * ((G.evolve t)ᴴ * cellProjMatrix P) := by
            simp only [Matrix.mul_assoc]
      _ = G.evolve t * (ρ₀ * cellProjMatrix P) * (G.evolve t)ᴴ := by
            rw [hcommH]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hρ_right, Matrix.mul_zero, Matrix.zero_mul]
  have hLρ : L * ρ_t = 0 := by
    calc L * ρ_t = (L * cellProjMatrix P) * ρ_t := by rw [← hL]
      _ = L * (cellProjMatrix P * ρ_t) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hP_left, Matrix.mul_zero]
  have hρLH : ρ_t * Lᴴ = 0 := by
    calc ρ_t * Lᴴ = ρ_t * (cellProjMatrix P * Lᴴ) := by rw [← hLH]
      _ = (ρ_t * cellProjMatrix P) * Lᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hP_right, Matrix.zero_mul]
  have hdiss : lindbladDissipator L ρ_t = 0 := by
    unfold lindbladDissipator
    have h1 : L * ρ_t * Lᴴ = 0 := by rw [hLρ, Matrix.zero_mul]
    have h2 : Lᴴ * L * ρ_t = 0 := by rw [Matrix.mul_assoc, hLρ, Matrix.mul_zero]
    have h3 : ρ_t * Lᴴ * L = 0 := by rw [hρLH, Matrix.zero_mul]
    rw [h1, h2, h3, add_zero, smul_zero, sub_zero]
  have hunit : (G.evolve t)ᴴ * G.evolve t = 1 := G.evolve_unitary t
  exact ⟨hdiss, purity_unitary_conj (G.evolve t) ρ₀ hunit⟩

/-- Pure-state corollary of DFS Theorem I for any `ψ₀ ∈ darkSubspace P`. -/
theorem lindbladDissipator_ketBra_eq_zero_of_mem_darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) {L : Matrix V V ℂ}
    (hL : L = L * cellProjMatrix P)
    {ψ₀ : V → ℂ} (hψ₀ : ψ₀ ∈ darkSubspace P) (t : ℝ) :
    lindbladDissipator L (G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ) = 0 ∧
      purity (G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ) = purity (ketBra ψ₀) := by
  rw [mem_darkSubspace_iff] at hψ₀
  have hleft : cellProjMatrix P * ketBra ψ₀ = 0 := by
    ext x y
    have hpx : (cellProjMatrix P *ᵥ ψ₀) x = 0 := by
      rw [cellProjMatrix_eq_cellEmbed_mul_conjTranspose, ← Matrix.mulVec_mulVec, hψ₀, Matrix.mulVec_zero, Pi.zero_apply]
    have hexp : (cellProjMatrix P * ketBra ψ₀) x y =
        (cellProjMatrix P *ᵥ ψ₀) x * star (ψ₀ y) := by
      simp only [Matrix.mul_apply, ketBra_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      ring
    rw [hexp, hpx, zero_mul, Matrix.zero_apply]
  have hright : ketBra ψ₀ * cellProjMatrix P = 0 := by
    have h := congrArg Matrix.conjTranspose hleft
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero,
      (ketBra_isHermitian ψ₀).eq, (cellProjMatrix_isHermitian P).eq] at h
  exact lindbladDissipator_eq_zero_of_cellProj_zero P hL hleft hright t

/-- Cell `i₀` is a **module cell** (twin/blow-up cell, `arXiv:2504.11585`) of `(G, P)`
if for every external cell `j ≠ i₀`, the adjacency weight `G.adj y x` is uniform across
all `y` in cell `j` and `x` in cell `i₀`. -/
def IsModuleCell (G : WeightedGraph V) (P : EquitablePartition G I) (i₀ : I) : Prop :=
  ∀ j : I, j ≠ i₀ → ∃ w : ℂ, ∀ y x : V, P.cells y = j → P.cells x = i₀ → G.adj y x = w

/-- Zero-sum dark subspace localized strictly inside cell `i₀`:
`{ψ : V → ℂ | (∀ x, P.cells x ≠ i₀ → ψ x = 0) ∧ ∑_x ψ x = 0}`. -/
def moduleDarkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) (i₀ : I) : Submodule ℂ (V → ℂ) where
  carrier := {ψ : V → ℂ | (∀ x : V, P.cells x ≠ i₀ → ψ x = 0) ∧ ∑ x : V, ψ x = 0}
  zero_mem' := ⟨fun _ _ => rfl, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨fun x hx => by simp [ha.1 x hx, hb.1 x hx], ?_⟩
    simp [Finset.sum_add_distrib, ha.2, hb.2]
  smul_mem' := by
    intro c a ha
    refine ⟨fun x hx => by simp [ha.1 x hx], ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2, mul_zero]

/-- `moduleDarkSubspace P i₀` is a subspace of `darkSubspace P`. -/
theorem moduleDarkSubspace_le_darkSubspace {G : WeightedGraph V}
    (P : EquitablePartition G I) (i₀ : I) :
    moduleDarkSubspace P i₀ ≤ darkSubspace P := by
  intro ψ hψ
  rw [mem_darkSubspace_iff]
  ext j
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  by_cases hji : j = i₀
  · subst hji
    have hrew : (∑ x : V, P.cellEmbedᴴ j x * ψ x) =
        (∑ x : V, ψ x) / ((Real.sqrt (P.cellCard j) : ℝ) : ℂ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      by_cases hx : P.cells x = j
      · simp only [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
          EquitablePartition.cellUniformVec, hx, ↓reduceIte, star_div₀, star_one,
          Complex.star_def, Complex.conj_ofReal]
        ring
      · rw [hψ.1 x hx, mul_zero, zero_div]
    rw [hrew, hψ.2, zero_div]
  · refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hx : P.cells x = j
    · have hxi₀ : P.cells x ≠ i₀ := hx ▸ hji
      rw [hψ.1 x hxi₀, mul_zero]
    · simp [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
        EquitablePartition.cellUniformVec, hx]

/-- If `i₀` is a module cell of `(G, P)`, `moduleDarkSubspace P i₀` is `G.adj`-invariant. -/
theorem moduleDarkSubspace_adj_invariant {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    {ψ : V → ℂ} (hψ : ψ ∈ moduleDarkSubspace P i₀) :
    G.adj *ᵥ ψ ∈ moduleDarkSubspace P i₀ := by
  have hout : ∀ y : V, P.cells y ≠ i₀ → (G.adj *ᵥ ψ) y = 0 := by
    intro y hy
    obtain ⟨w, hw⟩ := hmod (P.cells y) hy
    rw [Matrix.mulVec, dotProduct]
    have hterm : ∀ x : V, G.adj y x * ψ x = w * ψ x := by
      intro x
      by_cases hx : P.cells x = i₀
      · rw [hw y x rfl hx]
      · rw [hψ.1 x hx, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum, hψ.2, mul_zero]
  refine ⟨hout, ?_⟩
  have hsum_in : (∑ y : V, (G.adj *ᵥ ψ) y) =
      ∑ y ∈ Finset.univ.filter (fun y : V => P.cells y = i₀), (G.adj *ᵥ ψ) y := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases hy : P.cells y = i₀
    · simp [hy]
    · simp [hy, hout y hy]
  rw [hsum_in]
  have hexp : ∀ y ∈ Finset.univ.filter (fun y : V => P.cells y = i₀),
      (G.adj *ᵥ ψ) y =
        ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x = i₀), G.adj y x * ψ x := by
    intro y _
    rw [Matrix.mulVec, dotProduct, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases hx : P.cells x = i₀
    · simp [hx]
    · simp [hx, hψ.1 x hx]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  have hcol : ∀ x ∈ Finset.univ.filter (fun x : V => P.cells x = i₀),
      (∑ y ∈ Finset.univ.filter (fun y : V => P.cells y = i₀), G.adj y x * ψ x) =
        star (P.quotient i₀ i₀) * ψ x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rw [← Finset.sum_mul]
    congr 1
    have hrow : P.quotient i₀ i₀ =
        ∑ y ∈ Finset.univ.filter (fun y : V => P.cells y = i₀), G.adj x y := by
      rw [P.quotient_apply i₀ i₀ x hx.2, EquitablePartition.branching, Finset.sum_filter]
    rw [hrow, star_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun G.herm y) x).symm
  have hsum_cell : ∑ x ∈ Finset.univ.filter (fun x : V => P.cells x = i₀), ψ x = 0 := by
    have h0 := hψ.2
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : V => P.cells x = i₀)] at h0
    have hnot : ∑ x ∈ Finset.univ.filter (fun x : V => ¬ P.cells x = i₀), ψ x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      exact hψ.1 x (Finset.mem_filter.mp hx).2
    rw [hnot, add_zero] at h0
    exact h0
  rw [Finset.sum_congr rfl hcol, ← Finset.mul_sum, hsum_cell, mul_zero]

/-- If `i₀` is a module cell of `(G, P)`, `moduleDarkSubspace P i₀` is invariant
under `G.evolve t *ᵥ ·` at every time `t : ℝ`. -/
theorem moduleDarkSubspace_evolve_invariant {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    {ψ : V → ℂ} (hψ : ψ ∈ moduleDarkSubspace P i₀) (t : ℝ) :
    G.evolve t *ᵥ ψ ∈ moduleDarkSubspace P i₀ := by
  set s : ℂ := -(Complex.I * (t : ℂ))
  have hpow : ∀ k : ℕ, ((s • G.adj) ^ k) *ᵥ ψ ∈ moduleDarkSubspace P i₀ := by
    intro k
    induction k with
    | zero => simpa using hψ
    | succ n ih =>
      have hstep : ((s • G.adj) ^ (n + 1)) *ᵥ ψ = s • (G.adj *ᵥ (((s • G.adj) ^ n) *ᵥ ψ)) := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
      rw [hstep]
      exact (moduleDarkSubspace P i₀).smul_mem s (moduleDarkSubspace_adj_invariant P hmod ih)
  have hexp : HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (s • G.adj) ^ k)
      (G.evolve t) := exp_series_hasSum_exp' _
  let φ : Matrix V V ℂ →+ (V → ℂ) :=
    { toFun := fun M => M *ᵥ ψ
      map_zero' := Matrix.zero_mulVec ψ
      map_add' := fun M N => Matrix.add_mulVec M N ψ }
  have hφc : Continuous φ := Continuous.matrix_mulVec continuous_id continuous_const
  have hvec := hexp.map φ hφc
  have hterm_mem : ∀ k : ℕ, (φ ((Nat.factorial k : ℂ)⁻¹ • (s • G.adj) ^ k)) ∈
      moduleDarkSubspace P i₀ := by
    intro k
    show ((Nat.factorial k : ℂ)⁻¹ • (s • G.adj) ^ k) *ᵥ ψ ∈ moduleDarkSubspace P i₀
    rw [Matrix.smul_mulVec]
    exact (moduleDarkSubspace P i₀).smul_mem _ (hpow k)
  refine ⟨fun x hx => ?_, ?_⟩
  · let evx : (V → ℂ) →+ ℂ := Pi.evalAddMonoidHom (fun _ => ℂ) x
    have hevx := hvec.map evx (continuous_apply x)
    have hzero : (evx ∘ φ ∘ fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (s • G.adj) ^ k) =
        fun _ : ℕ => (0 : ℂ) := by
      funext k
      exact (hterm_mem k).1 x hx
    rw [hzero] at hevx
    exact hevx.unique hasSum_zero
  · let sumHom : (V → ℂ) →+ ℂ :=
      { toFun := fun f => ∑ x : V, f x
        map_zero' := by simp
        map_add' := fun f g => Finset.sum_add_distrib }
    have hsumc : Continuous sumHom := by
      show Continuous (fun f : V → ℂ => ∑ x ∈ (Finset.univ : Finset V), f x)
      refine Finset.induction_on (Finset.univ : Finset V) continuous_const (fun x s hx ih => ?_)
      simp only [Finset.sum_insert hx]
      exact (continuous_apply x).add ih
    have hsum := hvec.map sumHom hsumc
    have hzero : (sumHom ∘ φ ∘ fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (s • G.adj) ^ k) =
        fun _ : ℕ => (0 : ℂ) := by
      funext k
      exact (hterm_mem k).2
    rw [hzero] at hsum
    exact hsum.unique hasSum_zero

/-- Density-matrix predicate: both the column space of `ρ` and the column space of
`ρᴴ` lie inside `moduleDarkSubspace P i₀`. -/
def SupportedOnModuleDark {G : WeightedGraph V}
    (P : EquitablePartition G I) (i₀ : I) (ρ : Matrix V V ℂ) : Prop :=
  (∀ v : V → ℂ, ρ *ᵥ v ∈ moduleDarkSubspace P i₀) ∧
    (∀ v : V → ℂ, ρᴴ *ᵥ v ∈ moduleDarkSubspace P i₀)

/-- Every pure state `ketBra ψ₀` with `ψ₀ ∈ moduleDarkSubspace P i₀` satisfies
`SupportedOnModuleDark P i₀ (ketBra ψ₀)`. -/
theorem supportedOnModuleDark_ketBra {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} {ψ₀ : V → ℂ}
    (hψ₀ : ψ₀ ∈ moduleDarkSubspace P i₀) :
    SupportedOnModuleDark P i₀ (ketBra ψ₀) := by
  have hmul : ∀ v : V → ℂ, ketBra ψ₀ *ᵥ v = (∑ y : V, star (ψ₀ y) * v y) • ψ₀ := by
    intro v
    ext x
    simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  refine ⟨fun v => ?_, fun v => ?_⟩
  · rw [hmul v]
    exact (moduleDarkSubspace P i₀).smul_mem _ hψ₀
  · rw [(ketBra_isHermitian ψ₀).eq, hmul v]
    exact (moduleDarkSubspace P i₀).smul_mem _ hψ₀

/-- **DFS Theorem II (Module-Cell Lidar–Chuang–Whaley DFS under Cell-Diagonal Dephasing, `arXiv:2504.11585`)**:
Let `i₀` be a module cell of `(G, P)`.  For **every** cell-diagonal jump operator
`L = Matrix.diagonal (fun x => c (P.cells x))` (`c : I → ℂ`) and every initial
operator `ρ₀` supported on `moduleDarkSubspace P i₀`, the coherently evolved
state `ρ(t) = G.evolve t * ρ₀ * (G.evolve t)ᴴ` remains supported on
`moduleDarkSubspace P i₀` and satisfies `lindbladDissipator L (ρ t) = 0` and
`purity (ρ t) = purity ρ₀` at **all** times `t : ℝ`. -/
theorem moduleDark_lindbladDissipator_eq_zero {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    (c : I → ℂ) {ρ₀ : Matrix V V ℂ} (hρ₀ : SupportedOnModuleDark P i₀ ρ₀) (t : ℝ) :
    let L := Matrix.diagonal (fun x : V => c (P.cells x))
    let ρ_t := G.evolve t * ρ₀ * (G.evolve t)ᴴ
    SupportedOnModuleDark P i₀ ρ_t ∧
      lindbladDissipator L ρ_t = 0 ∧
      purity ρ_t = purity ρ₀ := by
  intro L ρ_t
  have hsupp_t : SupportedOnModuleDark P i₀ ρ_t := by
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have hvec : ρ_t *ᵥ v = G.evolve t *ᵥ (ρ₀ *ᵥ ((G.evolve t)ᴴ *ᵥ v)) := by
        simp only [ρ_t, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hvec]
      exact moduleDarkSubspace_evolve_invariant P hmod (hρ₀.1 _) t
    · have hconj : ρ_tᴴ = G.evolve t * ρ₀ᴴ * (G.evolve t)ᴴ := by
        simp only [ρ_t, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hvec : ρ_tᴴ *ᵥ v = G.evolve t *ᵥ (ρ₀ᴴ *ᵥ ((G.evolve t)ᴴ *ᵥ v)) := by
        rw [hconj]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hvec]
      exact moduleDarkSubspace_evolve_invariant P hmod (hρ₀.2 _) t
  have hrow0 : ∀ x y : V, P.cells x ≠ i₀ → ρ_t x y = 0 := by
    intro x y hx
    have hm := (hsupp_t.1 (Pi.single y 1)).1 x hx
    have hcol : (ρ_t *ᵥ Pi.single y 1) x = ρ_t x y := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single y]
      · simp
      · intro z hzy; simp [Pi.single_eq_of_ne hzy]
    rwa [hcol] at hm
  have hcol0 : ∀ x y : V, P.cells y ≠ i₀ → ρ_t x y = 0 := by
    intro x y hy
    have hm := (hsupp_t.2 (Pi.single x 1)).1 y hy
    have hrow : (ρ_tᴴ *ᵥ Pi.single x 1) y = star (ρ_t x y) := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single x]
      · simp [Matrix.conjTranspose_apply]
      · intro z hzx; simp [Pi.single_eq_of_ne hzx]
    rw [hrow, star_eq_zero] at hm
    exact hm
  have hL_left : L * ρ_t = c i₀ • ρ_t := by
    ext x y
    simp only [L, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hx : P.cells x = i₀
    · rw [hx]
    · rw [hrow0 x y hx, mul_zero, mul_zero]
  have hLH_diag : Lᴴ = Matrix.diagonal (fun x : V => star (c (P.cells x))) := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp [L, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq]
    · simp [L, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hxy,
        Matrix.diagonal_apply_ne' _ hxy]
  have hLH_right : ρ_t * Lᴴ = star (c i₀) • ρ_t := by
    ext x y
    rw [hLH_diag]
    simp only [Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hy : P.cells y = i₀
    · rw [hy, mul_comm]
    · rw [hcol0 x y hy, zero_mul, mul_zero]
  have hLH_left : Lᴴ * (c i₀ • ρ_t) = (star (c i₀) * c i₀) • ρ_t := by
    ext x y
    rw [hLH_diag]
    simp only [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    by_cases hx : P.cells x = i₀
    · rw [hx]; ring
    · rw [hrow0 x y hx, mul_zero, mul_zero, mul_zero]
  have hL_right : (star (c i₀) • ρ_t) * L = (star (c i₀) * c i₀) • ρ_t := by
    ext x y
    simp only [L, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hy : P.cells y = i₀
    · rw [hy]; ring
    · rw [hcol0 x y hy, mul_zero, zero_mul, mul_zero]
  have hdiss : lindbladDissipator L ρ_t = 0 := by
    unfold lindbladDissipator
    have h1 : L * ρ_t * Lᴴ = (c i₀ * star (c i₀)) • ρ_t := by
      calc L * ρ_t * Lᴴ = (c i₀ • ρ_t) * Lᴴ := by rw [hL_left]
        _ = c i₀ • (ρ_t * Lᴴ) := Matrix.smul_mul _ _ _
        _ = c i₀ • (star (c i₀) • ρ_t) := by rw [hLH_right]
        _ = (c i₀ * star (c i₀)) • ρ_t := smul_smul _ _ _
    have h2 : Lᴴ * L * ρ_t = (star (c i₀) * c i₀) • ρ_t := by
      rw [Matrix.mul_assoc, hL_left, hLH_left]
    have h3 : ρ_t * Lᴴ * L = (star (c i₀) * c i₀) • ρ_t := by
      rw [hLH_right, hL_right]
    rw [h1, h2, h3]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.zero_apply, smul_eq_mul]
    ring
  exact ⟨hsupp_t, hdiss, purity_unitary_conj (G.evolve t) ρ₀ (G.evolve_unitary t)⟩

/-- Pure-state corollary of DFS Theorem II: for `i₀` a module cell of `(G, P)`,
any `ψ₀ ∈ moduleDarkSubspace P i₀`, and any cell-diagonal jump operator
`L = Matrix.diagonal (fun x => c (P.cells x))`, the evolved pure state
`G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ` has zero Lindblad dissipator at all `t : ℝ`. -/
theorem moduleDark_ketBra_lindbladDissipator_eq_zero {G : WeightedGraph V}
    (P : EquitablePartition G I) {i₀ : I} (hmod : IsModuleCell G P i₀)
    (c : I → ℂ) {ψ₀ : V → ℂ} (hψ₀ : ψ₀ ∈ moduleDarkSubspace P i₀) (t : ℝ) :
    lindbladDissipator (Matrix.diagonal (fun x : V => c (P.cells x)))
        (G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ) = 0 ∧
      purity (G.evolve t * ketBra ψ₀ * (G.evolve t)ᴴ) = purity (ketBra ψ₀) := by
  have h := moduleDark_lindbladDissipator_eq_zero P hmod c
    (supportedOnModuleDark_ketBra P hψ₀) t
  exact ⟨h.2.1, h.2.2⟩

end DecoherenceFreeDarkSubspaces

end Information
end Graphplay
