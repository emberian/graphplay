/-
# Graphplay.Information

**Information-theoretic content of an equitable partition.**

An equitable partition `P : EquitablePartition G I` compresses operators on `V`
onto the `|I|`-dimensional cell-uniform sector.  On top of the entropy theory of
`Graphplay.Information.Entropy` (von Neumann entropy via the continuous functional
calculus, Umegaki relative entropy, Klein's inequality, pinching) this file develops:

1. **Compression rate and the lossless sector** (`CompressionRate`,
   `isLossless_cellUniform`, `not_isLossless_outside_cellUniform`).
2. **Kraus-certified CPTP channels and Holevo information** (`QuantumChannel`,
   `holevoChi`, `holevoCapacity`): `holevoChi Φ p ρ ≤ log₂ (dim B)` for every ensemble.
3. **The quotient channel** (`quotientChannel`), the cell measurement
   `Mat_V(ℂ) → Mat_I(ℂ)`: its Holevo information is at most `log₂ |I|`
   (`quotientChannel_classical_capacity_le`), with equality on the uniform ensemble of
   cell states (`quotientChannel_capacity_saturates`), so
   `holevoCapacity (quotientChannel P) = log₂ |I|`.
4. **Cell dephasing and entropy production** (`cellDephase`, `sectorProj`,
   `dephasingGenerator`, `dephasingSemigroup`, `entropyProduction`): pinching increases
   entropy, the GKLS dephasing semigroup `exp (t • 𝓛)` relaxes exponentially onto the
   pinched state, and `ΔS(t) = S(exp (t • 𝓛) ρ) - S(ρ) ≥ 0`, with `ΔS ≡ 0` on states
   supported on the cell-uniform sector.
5. **Coherent information** (`channelCoherentInfo`, `coherentInfo`):
   `I_c(ρ, Φ) = S(Φ(ρ)) - S((Φ ⊗ id)(|ψ_ρ⟩⟨ψ_ρ|))`, bounded by `log₂ (dim B)`, equal to
   `S(ρ)` for isometric channels; the cell-uniform sector carries `I_c(σ) = S(σ)`, at
   most `log₂ |I|` and strictly less away from the maximally mixed state.
6. **Schumacher coding** (`GraphSymmetricSource`, `schumacherRate`, `TypicalSubspace`):
   the maximally mixed cell-uniform source has rate `log₂ |I|` and typical subspace
   `P.cellUniformSubspace`.
-/

import Graphplay.Information.Entropy
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST.QuotientIff

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder
open Classical

universe u v w

namespace Graphplay
namespace Information

/-! ## 1. The walk-invariant sector -/

/-- A set `S` of vertex states is **invariant under the walk** if `G.evolve t` maps `S`
into itself at all times. -/
def EvolveInvariant {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (S : Set (V → ℂ)) : Prop :=
  ∀ v ∈ S, ∀ t : ℝ, G.evolve t *ᵥ v ∈ S

/-- The cell-uniform subspace of an equitable partition is invariant under the walk. -/
theorem evolveInvariant_cellUniformSubspace {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) :
    EvolveInvariant G (P.cellUniformSubspace : Set (V → ℂ)) := by
  intro v hv t
  exact P.noLeakage_of_equitable t v hv

/-- A vector outside the cell-uniform subspace never enters it under the walk. -/
theorem evolve_notMem_cellUniformSubspace {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (v : V → ℂ) (hv : v ∉ P.cellUniformSubspace) :
    ∀ t : ℝ, G.evolve t *ᵥ v ∉ P.cellUniformSubspace := by
  intro t hmem
  apply hv
  have hback : G.evolve (-t) *ᵥ (G.evolve t *ᵥ v) ∈ P.cellUniformSubspace :=
    P.noLeakage_of_equitable (-t) _ hmem
  have hid : G.evolve (-t) *ᵥ (G.evolve t *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, ← G.evolve_add, neg_add_cancel, G.evolve_zero,
      Matrix.one_mulVec]
  rwa [hid] at hback

/-! ## 2. Kraus-certified CPTP channels and Holevo information -/

section Channels

/-- A finite-dimensional **CPTP quantum channel** `Mat_A(ℂ) → Mat_B(ℂ)`, certified by
a finite Kraus decomposition with `∑ s, (K s)ᴴ * K s = 1`. -/
structure QuantumChannel (A : Type*) (B : Type*) [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] where
  /-- Action on operators. -/
  apply : Matrix A A ℂ → Matrix B B ℂ
  /-- Complete positivity and trace preservation, via a Kraus representation. -/
  completelyPositive :
    ∃ (r : ℕ) (K : Fin r → Matrix B A ℂ),
      (∑ s : Fin r, (K s)ᴴ * K s = 1) ∧
      ∀ X : Matrix A A ℂ, apply X = ∑ s : Fin r, K s * X * (K s)ᴴ

namespace QuantumChannel

variable {A : Type*} {B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The channel with Kraus operators `K s`, indexed by any finite type. -/
noncomputable def ofKraus {κ : Type*} [Fintype κ] (K : κ → Matrix B A ℂ)
    (hK : ∑ s, (K s)ᴴ * K s = 1) : QuantumChannel A B where
  apply X := ∑ s, K s * X * (K s)ᴴ
  completelyPositive := by
    refine ⟨Fintype.card κ, fun s => K ((Fintype.equivFin κ).symm s), ?_, fun X => ?_⟩
    · rw [← hK]
      exact Equiv.sum_comp (Fintype.equivFin κ).symm (fun s => (K s)ᴴ * K s)
    · exact (Equiv.sum_comp (Fintype.equivFin κ).symm (fun s => K s * X * (K s)ᴴ)).symm

@[simp] theorem ofKraus_apply {κ : Type*} [Fintype κ] (K : κ → Matrix B A ℂ)
    (hK : ∑ s, (K s)ᴴ * K s = 1) (X : Matrix A A ℂ) :
    (ofKraus K hK).apply X = ∑ s, K s * X * (K s)ᴴ := rfl

variable (Φ : QuantumChannel A B)

/-- Trace preservation `Tr (Φ X) = Tr X`. -/
theorem trace_preserving (X : Matrix A A ℂ) : (Φ.apply X).trace = X.trace := by
  obtain ⟨r, K, hK, h⟩ := Φ.completelyPositive
  rw [h, Matrix.trace_sum]
  have hcyc : ∀ s, (K s * X * (K s)ᴴ).trace = ((K s)ᴴ * K s * X).trace := fun s => by
    rw [Matrix.trace_mul_comm (K s * X), ← Matrix.mul_assoc]
  simp_rw [hcyc]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem map_add (X Y : Matrix A A ℂ) : Φ.apply (X + Y) = Φ.apply X + Φ.apply Y := by
  obtain ⟨r, K, -, h⟩ := Φ.completelyPositive
  simp_rw [h, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem map_smul (c : ℂ) (X : Matrix A A ℂ) : Φ.apply (c • X) = c • Φ.apply X := by
  obtain ⟨r, K, -, h⟩ := Φ.completelyPositive
  simp_rw [h, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

@[simp] theorem map_zero : Φ.apply 0 = 0 := by
  simpa using Φ.map_smul 0 0

/-- The channel action as a `ℂ`-linear map. -/
noncomputable def toLinearMap : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ where
  toFun := Φ.apply
  map_add' := Φ.map_add
  map_smul' := Φ.map_smul

@[simp] theorem toLinearMap_apply (X : Matrix A A ℂ) : Φ.toLinearMap X = Φ.apply X := rfl

theorem map_sum {X : Type*} (s : Finset X) (f : X → Matrix A A ℂ) :
    Φ.apply (∑ x ∈ s, f x) = ∑ x ∈ s, Φ.apply (f x) :=
  _root_.map_sum Φ.toLinearMap f s

theorem map_real_smul (c : ℝ) (X : Matrix A A ℂ) : Φ.apply (c • X) = c • Φ.apply X := by
  have h := Φ.map_smul (c : ℂ) X
  simpa only [Complex.coe_smul] using h

/-- Channels preserve positive semidefiniteness. -/
theorem posSemidef {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) : (Φ.apply ρ).PosSemidef := by
  obtain ⟨r, K, -, h⟩ := Φ.completelyPositive
  rw [h]
  exact Matrix.posSemidef_sum Finset.univ fun s _ => hρ.mul_mul_conjTranspose_same (K s)

/-- Channels map density matrices to density matrices. -/
theorem map_isDensityMatrix {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ.apply ρ) :=
  ⟨Φ.posSemidef hρ.1, (Φ.trace_preserving ρ).trans hρ.2⟩

end QuantumChannel

/-- A convex combination of density matrices is a density matrix. -/
theorem isDensityMatrix_convexSum {n X : Type*} [Fintype n] [DecidableEq n] [Fintype X]
    (p : ProbDist X) {ρ : X → Matrix n n ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    IsDensityMatrix (∑ x, p.pmf x • ρ x) :=
  (DensityOp.convexSum p fun x => DensityOp.ofIsDensityMatrix (hρ x)).isDensityMatrix

variable {A : Type*} {B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The **Holevo information** of the ensemble `{p x, ρ x}` sent through `Φ`:
`χ(Φ, ℰ) = S(Φ(∑ x, p x • ρ x)) - ∑ x, p x * S(Φ(ρ x))`. -/
noncomputable def holevoChi {X : Type*} [Fintype X] (Φ : QuantumChannel A B)
    (p : ProbDist X) (ρ : X → Matrix A A ℂ) : ℝ :=
  vonNeumannEntropy (Φ.apply (∑ x, p.pmf x • ρ x)) -
    ∑ x, p.pmf x * vonNeumannEntropy (Φ.apply (ρ x))

theorem holevoChi_eq {X : Type*} [Fintype X] (Φ : QuantumChannel A B)
    (p : ProbDist X) (ρ : X → Matrix A A ℂ) :
    holevoChi Φ p ρ = vonNeumannEntropy (∑ x, p.pmf x • Φ.apply (ρ x)) -
      ∑ x, p.pmf x * vonNeumannEntropy (Φ.apply (ρ x)) := by
  unfold holevoChi
  rw [Φ.map_sum]
  simp_rw [Φ.map_real_smul]

/-- Holevo information is nonnegative (concavity of the von Neumann entropy). -/
theorem holevoChi_nonneg {X : Type*} [Fintype X] (Φ : QuantumChannel A B)
    (p : ProbDist X) {ρ : X → Matrix A A ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    0 ≤ holevoChi Φ p ρ := by
  rw [holevoChi_eq]
  exact sub_nonneg.mpr (vonNeumannEntropy_concave p fun x => Φ.map_isDensityMatrix (hρ x))

/-- **Holevo bound.**  No ensemble carries more than `log₂ (dim B)` bits through a
channel with output space `B`. -/
theorem holevoChi_le_logb_card {X : Type*} [Fintype X] (Φ : QuantumChannel A B)
    (p : ProbDist X) {ρ : X → Matrix A A ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoChi Φ p ρ ≤ Real.logb 2 (Fintype.card B) := by
  have h1 := vonNeumannEntropy_le_logb_card
    (Φ.map_isDensityMatrix (isDensityMatrix_convexSum p hρ))
  have h2 : 0 ≤ ∑ x, p.pmf x * vonNeumannEntropy (Φ.apply (ρ x)) :=
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (p.nonneg x) (vonNeumannEntropy_nonneg (Φ.map_isDensityMatrix (hρ x)))
  unfold holevoChi
  linarith

end Channels

/-! ## 3. The quotient channel of an equitable partition -/

section Quotient

variable {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]
  {A : Type*} {B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- **Isometric invariance along `P.cellEmbed`.**  Lifting a quotient operator to the
cell-uniform sector preserves its von Neumann entropy. -/
theorem vonNeumannEntropy_cellEmbed_conj (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {ρq : Matrix I I ℂ} (hρ : ρq.IsHermitian) :
    vonNeumannEntropy (P.cellEmbed * ρq * P.cellEmbedᴴ) = vonNeumannEntropy ρq :=
  vonNeumannEntropy_conj_isometry hρ P.cellEmbed
    (P.cellEmbed_conjTranspose_mul_cellEmbed hne)

/-- Kraus operator `|cell x⟩⟨x|` of the cell measurement. -/
def cellKraus (P : EquitablePartition G I) (x : V) : Matrix I V ℂ :=
  Matrix.single (P.cells x) x 1

theorem cellKraus_conj (P : EquitablePartition G I) (x : V) (ρ : Matrix V V ℂ) :
    cellKraus P x * ρ * (cellKraus P x)ᴴ =
      Matrix.single (P.cells x) (P.cells x) (ρ x x) := by
  rw [cellKraus, Matrix.conjTranspose_single, Matrix.single_mul_mul_single]
  simp

theorem cellKraus_complete (P : EquitablePartition G I) :
    ∑ x, (cellKraus P x)ᴴ * cellKraus P x = 1 := by
  ext a b
  simp only [cellKraus, Matrix.conjTranspose_single, Matrix.single_mul_single_same,
    Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply, star_one, mul_one]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ite_false]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hab rfl

/-- The **quotient channel** of an equitable partition: the cell measurement
`ρ ↦ ∑ x, |cell x⟩⟨x| ρ |x⟩⟨cell x|`, a CPTP map `Mat_V(ℂ) → Mat_I(ℂ)` recording which
cell a state occupies. -/
noncomputable def quotientChannel (P : EquitablePartition G I) : QuantumChannel V I :=
  QuantumChannel.ofKraus (cellKraus P) (cellKraus_complete P)

/-- The quotient channel outputs the diagonal matrix of cell masses. -/
theorem quotientChannel_apply (P : EquitablePartition G I) (ρ : Matrix V V ℂ) :
    (quotientChannel P).apply ρ =
      Matrix.diagonal fun i => ∑ x, if P.cells x = i then ρ x x else 0 := by
  rw [quotientChannel, QuantumChannel.ofKraus_apply]
  simp_rw [cellKraus_conj]
  ext i j
  rw [Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.diagonal_apply_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P.cells x = i <;> simp [hx]
  · rw [Matrix.diagonal_apply_ne _ hij]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hij rfl

/-- The quotient channel preserves positive semidefiniteness. -/
theorem quotientChannel_posSemidef_of_posSemidef (P : EquitablePartition G I)
    {ρ : Matrix V V ℂ} (hρ : ρ.PosSemidef) : ((quotientChannel P).apply ρ).PosSemidef :=
  (quotientChannel P).posSemidef hρ

/-- **Holevo bound for the quotient channel.**  Every input ensemble carries at most
`log₂ |I|` bits through `quotientChannel P`. -/
theorem quotientChannel_classical_capacity_le (P : EquitablePartition G I)
    {X : Type*} [Fintype X] (p : ProbDist X) {ρ : X → Matrix V V ℂ}
    (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoChi (quotientChannel P) p ρ ≤ Real.logb 2 (Fintype.card I) :=
  holevoChi_le_logb_card _ p hρ

/-- The pure cell-uniform state `|e_i⟩⟨e_i|` of cell `i`. -/
noncomputable def cellState (P : EquitablePartition G I) (i : I) : Matrix V V ℂ :=
  Matrix.vecMulVec (P.cellUniformVec i) (star (P.cellUniformVec i))

theorem cellUniformVec_sum_mul_star (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (i : I) :
    ∑ x, P.cellUniformVec i x * star (P.cellUniformVec i x) = 1 := by
  have h := congrFun (congrFun (P.cellEmbed_conjTranspose_mul_cellEmbed hne) i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.conjTranspose_apply, mul_comm]
  rfl

theorem cellState_isDensityMatrix (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (i : I) : IsDensityMatrix (cellState P i) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [cellState, Matrix.trace_vecMulVec]
  exact cellUniformVec_sum_mul_star P hne i

/-- The quotient channel sends the cell state of cell `i` to the basis state `|i⟩⟨i|`. -/
theorem quotientChannel_apply_cellState (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (i : I) :
    (quotientChannel P).apply (cellState P i) =
      Matrix.diagonal fun j => (((if j = i then 1 else 0 : ℝ)) : ℂ) := by
  rw [quotientChannel_apply]
  congr 1
  funext j
  by_cases hji : j = i
  · subst hji
    rw [ite_eq_left rfl, Complex.ofReal_one, ← cellUniformVec_sum_mul_star P hne j]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : P.cells x = j
    · rw [ite_eq_left hx]; rfl
    · rw [ite_eq_right hx]
      simp [EquitablePartition.cellUniformVec, hx]
  · rw [ite_eq_right hji, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : P.cells x = j
    · have hxi : P.cells x ≠ i := fun h => hji (hx.symm.trans h)
      simp [cellState, Matrix.vecMulVec_apply, EquitablePartition.cellUniformVec, hxi]
    · rw [ite_eq_right hx]

theorem vonNeumannEntropy_quotientChannel_cellState (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (i : I) :
    vonNeumannEntropy ((quotientChannel P).apply (cellState P i)) = 0 := by
  rw [quotientChannel_apply_cellState P hne, vonNeumannEntropy_diagonal_real]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hji : j = i <;> simp [hji, eta2]

/-- **Saturation of the Holevo bound.**  The uniform ensemble of the `|I|` orthogonal
cell states achieves `χ = log₂ |I|` through the quotient channel. -/
theorem quotientChannel_capacity_saturates [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    holevoChi (quotientChannel P) (ProbDist.uniform I) (cellState P) =
      Real.logb 2 (Fintype.card I) := by
  rw [holevoChi_eq]
  simp_rw [vonNeumannEntropy_quotientChannel_cellState P hne, mul_zero]
  rw [Finset.sum_const_zero, sub_zero]
  have hcard : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have havg : (∑ i, (ProbDist.uniform I).pmf i • (quotientChannel P).apply (cellState P i)) =
      Matrix.diagonal fun _ : I => (((Fintype.card I : ℝ)⁻¹ : ℝ) : ℂ) := by
    simp_rw [quotientChannel_apply_cellState P hne]
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp only [ProbDist.uniform, Matrix.smul_apply, Matrix.diagonal_apply_eq,
        Complex.real_smul]
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, Finset.sum_ite_eq]
      simp
    · simp [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hab]
  rw [havg, vonNeumannEntropy_diagonal_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    eta2_eq, Real.logb_inv]
  field_simp

/-- The **Holevo capacity** of a channel: the supremum of `holevoChi` over all finite
ensembles of density matrices. -/
noncomputable def holevoCapacity (Φ : QuantumChannel A B) : ℝ :=
  sSup {c | ∃ (k : ℕ) (p : ProbDist (Fin k)) (ρ : Fin k → Matrix A A ℂ),
    (∀ x, IsDensityMatrix (ρ x)) ∧ holevoChi Φ p ρ = c}

theorem holevoCapacity_le_logb_card (Φ : QuantumChannel A B) :
    holevoCapacity Φ ≤ Real.logb 2 (Fintype.card B) := by
  have h0 : 0 ≤ Real.logb 2 (Fintype.card B) := by
    rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
    · simp [h]
    · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)
  refine Real.sSup_le ?_ h0
  rintro c ⟨k, p, ρ, hρ, rfl⟩
  exact holevoChi_le_logb_card Φ p hρ

theorem holevoChi_le_holevoCapacity (Φ : QuantumChannel A B) {X : Type*} [Fintype X]
    (p : ProbDist X) {ρ : X → Matrix A A ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    holevoChi Φ p ρ ≤ holevoCapacity Φ := by
  let e := Fintype.equivFin X
  let q : ProbDist (Fin (Fintype.card X)) :=
    { pmf := fun k => p.pmf (e.symm k)
      nonneg := fun k => p.nonneg _
      sum_eq_one := (Equiv.sum_comp e.symm p.pmf).trans p.sum_eq_one }
  refine le_csSup ⟨Real.logb 2 (Fintype.card B), ?_⟩
    ⟨Fintype.card X, q, fun k => ρ (e.symm k), fun k => hρ _, ?_⟩
  · rintro c ⟨k, p', ρ', hρ', rfl⟩
    exact holevoChi_le_logb_card Φ p' hρ'
  · unfold holevoChi
    rw [Equiv.sum_comp e.symm (fun x => p.pmf x • ρ x),
      Equiv.sum_comp e.symm (fun x => p.pmf x * vonNeumannEntropy (Φ.apply (ρ x)))]

/-- **Holevo capacity of the quotient channel** is exactly `log₂ |I|`. -/
theorem holevoCapacity_quotientChannel [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    holevoCapacity (quotientChannel P) = Real.logb 2 (Fintype.card I) := by
  refine le_antisymm (holevoCapacity_le_logb_card _) ?_
  rw [← quotientChannel_capacity_saturates P hne]
  exact holevoChi_le_holevoCapacity _ _ (cellState_isDensityMatrix P hne)

end Quotient

/-! ## 4. Cell dephasing and thermodynamic entropy production -/

section Dephasing

variable {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]

/-- The diagonal projector onto the vertices of cell `i`. -/
def cellIndicatorProj (P : EquitablePartition G I) (i : I) : Matrix V V ℂ :=
  Matrix.diagonal fun x => if P.cells x = i then 1 else 0

theorem cellIndicatorProj_isProjectiveMeasurement (P : EquitablePartition G I) :
    IsProjectiveMeasurement (cellIndicatorProj P) where
  hermitian i := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext x
    by_cases hx : P.cells x = i <;> simp [hx]
  orthog i j := by
    unfold cellIndicatorProj
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
      congr 1
      funext x
      by_cases hx : P.cells x = i <;> simp [hx]
    · rw [ite_eq_right hij, ← Matrix.diagonal_zero]
      congr 1
      funext x
      by_cases hx : P.cells x = i
      · have hxj : P.cells x ≠ j := fun h => hij (hx.symm.trans h)
        simp [hxj]
      · simp [hx]
  sum_eq_one := by
    ext a b
    rw [Matrix.sum_apply]
    by_cases hab : a = b
    · subst hab
      simp [cellIndicatorProj]
    · simp [cellIndicatorProj, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]

/-- **Cell dephasing**: the pinching that erases all coherences between distinct cells. -/
noncomputable def cellDephase (P : EquitablePartition G I) (ρ : Matrix V V ℂ) : Matrix V V ℂ :=
  pinch (cellIndicatorProj P) ρ

theorem cellDephase_apply (P : EquitablePartition G I) (ρ : Matrix V V ℂ) (x y : V) :
    cellDephase P ρ x y = if P.cells x = P.cells y then ρ x y else 0 := by
  unfold cellDephase pinch cellIndicatorProj
  rw [Matrix.sum_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hxy : P.cells x = P.cells y
  · rw [ite_eq_left hxy, Finset.sum_eq_single (P.cells x)]
    · simp [hxy]
    · intro i _ hi
      simp [hi.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hxy]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hx : P.cells x = i
    · have hy : P.cells y ≠ i := fun h => hxy (hx.trans h.symm)
      simp [hy]
    · simp [hx]

/-- **Cell dephasing increases entropy**: `S(ρ) ≤ S(𝒫_P(ρ))`. -/
theorem vonNeumannEntropy_le_cellDephase (P : EquitablePartition G I)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (cellDephase P ρ) :=
  vonNeumannEntropy_le_pinch (cellIndicatorProj_isProjectiveMeasurement P) hρ

/-- The two-outcome measurement "inside / outside the cell-uniform sector". -/
noncomputable def sectorProj (P : EquitablePartition G I) (b : Bool) : Matrix V V ℂ :=
  if b then P.cellEmbed * P.cellEmbedᴴ else 1 - P.cellEmbed * P.cellEmbedᴴ

theorem sectorProj_isProjectiveMeasurement (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) : IsProjectiveMeasurement (sectorProj P) := by
  have hB := P.cellEmbed_conjTranspose_mul_cellEmbed hne
  have hherm : (P.cellEmbed * P.cellEmbedᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hidem : P.cellEmbed * P.cellEmbedᴴ * (P.cellEmbed * P.cellEmbedᴴ) =
      P.cellEmbed * P.cellEmbedᴴ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc P.cellEmbedᴴ, hB, Matrix.one_mul]
  refine ⟨fun b => ?_, fun b c => ?_, ?_⟩
  · cases b
    · exact Matrix.isHermitian_one.sub hherm
    · exact hherm
  · cases b <;> cases c <;>
      simp [sectorProj, Matrix.mul_sub, Matrix.sub_mul, hidem]
  · simp [sectorProj]

/-- A two-point mixture of density matrices is a density matrix. -/
theorem isDensityMatrix_mix {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    IsDensityMatrix (w • ρ + (1 - w) • σ) := by
  refine ⟨(hρ.1.smul hw0).add (hσ.1.smul (sub_nonneg.mpr hw1)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ.2, hσ.2]
  simp

/-- Two-point concavity of the von Neumann entropy. -/
theorem vonNeumannEntropy_mix_ge {n : Type*} [Fintype n] [DecidableEq n] {ρ σ : Matrix n n ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    w * vonNeumannEntropy ρ + (1 - w) * vonNeumannEntropy σ ≤
      vonNeumannEntropy (w • ρ + (1 - w) • σ) := by
  let p : ProbDist Bool :=
    { pmf := fun b => if b then w else 1 - w
      nonneg := fun b => by cases b <;> simp [hw0, hw1]
      sum_eq_one := by simp }
  have h := vonNeumannEntropy_concave p (ρ := fun b => if b then ρ else σ)
    (fun b => by cases b <;> simp [hρ, hσ])
  simpa [p, Fintype.sum_bool] using h

/-- Equality case of two-point concavity: a proper mixture has the average entropy only
when its two components coincide. -/
theorem eq_of_vonNeumannEntropy_mix_eq {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1)
    (h : vonNeumannEntropy (w • ρ + (1 - w) • σ) =
      w * vonNeumannEntropy ρ + (1 - w) * vonNeumannEntropy σ) : ρ = σ := by
  let p : ProbDist Bool :=
    { pmf := fun b => if b then w else 1 - w
      nonneg := fun b => by cases b <;> simp [hw0.le, hw1.le]
      sum_eq_one := by simp }
  have key := eq_convexSum_of_vonNeumannEntropy_concave_eq p
    (ρ := fun b => if b then ρ else σ) (fun b => by cases b <;> simp [hρ, hσ])
    (by simpa [p, Fintype.sum_bool] using h) (a := true) (by simp [p, hw0])
  have key' : ρ = w • ρ + (1 - w) • σ := by simpa [p, Fintype.sum_bool] using key
  have h2 : (1 - w) • (ρ - σ) = ρ - (w • ρ + (1 - w) • σ) := by module
  rw [← key', sub_self] at h2
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left (sub_pos.mpr hw1).ne')

open scoped Matrix.Norms.L2Operator

/-- In a Banach algebra, `exp (s • e) = 1 + (exp s - 1) • e` for an idempotent `e`. -/
theorem exp_smul_idempotent {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    {e : 𝔸} (he : e * e = e) (s : ℂ) :
    NormedSpace.exp (s • e) = 1 + (Complex.exp s - 1) • e := by
  have hpow : ∀ n : ℕ, e ^ (n + 1) = e := fun n => by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, he]
  have hterm : ∀ n : ℕ, ((n.factorial : ℂ)⁻¹) • (s • e) ^ n =
      (s ^ n / n.factorial) • e + if n = 0 then 1 - e else 0 := by
    intro n
    cases n with
    | zero => simp
    | succ k =>
      rw [smul_pow, hpow, smul_smul, ite_eq_right (Nat.succ_ne_zero k), add_zero]
      congr 1
      ring
  have h1 : HasSum (fun n : ℕ => (s ^ n / n.factorial) • e) (Complex.exp s • e) := by
    have h := NormedSpace.expSeries_div_hasSum_exp s
    rw [← Complex.exp_eq_exp_ℂ] at h
    exact h.smul_const e
  have h2 : HasSum (fun n : ℕ => if n = 0 then 1 - e else 0) (1 - e) := hasSum_ite_eq 0 (1 - e)
  rw [NormedSpace.exp_eq_tsum ℂ]
  simp_rw [hterm]
  rw [(h1.add h2).tsum_eq, sub_smul, one_smul]
  abel

variable {K : Type*} [Fintype K]

/-- Pinching is idempotent. -/
theorem pinch_pinch {Pr : K → Matrix V V ℂ} (hPr : IsProjectiveMeasurement Pr)
    (ρ : Matrix V V ℂ) : pinch Pr (pinch Pr ρ) = pinch Pr ρ := by
  unfold pinch
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkk : Pr k * Pr k = Pr k := by simpa using hPr.orthog k k
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_eq_single k]
  · rw [show Pr k * (Pr k * ρ * Pr k) * Pr k = Pr k * Pr k * ρ * (Pr k * Pr k) by
      simp only [Matrix.mul_assoc], hkk]
  · intro l _ hlk
    rw [show Pr k * (Pr l * ρ * Pr l) * Pr k = Pr k * Pr l * ρ * Pr l * Pr k by
      simp only [Matrix.mul_assoc], hPr.orthog k l, ite_eq_right hlk.symm]
    simp
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Pinching as a continuous linear map on operators. -/
noncomputable def pinchL (Pr : K → Matrix V V ℂ) : Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := pinch Pr
      map_add' := fun X Y => by
        simp [pinch, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X => by simp [pinch, Finset.smul_sum] }

@[simp] theorem pinchL_apply (Pr : K → Matrix V V ℂ) (ρ : Matrix V V ℂ) :
    pinchL Pr ρ = pinch Pr ρ := rfl

/-- The **dephasing Liouvillian** `𝓛 ρ = γ (𝒫(ρ) - ρ)` of a projective measurement. -/
noncomputable def dephasingGenerator (γ : ℝ) (Pr : K → Matrix V V ℂ) :
    Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  (γ : ℂ) • (pinchL Pr - 1)

theorem dephasingGenerator_apply (γ : ℝ) (Pr : K → Matrix V V ℂ) (ρ : Matrix V V ℂ) :
    dephasingGenerator γ Pr ρ = (γ : ℂ) • (pinch Pr ρ - ρ) := rfl

/-- The dephasing Liouvillian is the GKLS dissipator with jump operators `Pr k`. -/
theorem dephasingGenerator_eq_lindblad {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) (γ : ℝ) (ρ : Matrix V V ℂ) :
    dephasingGenerator γ Pr ρ = (γ : ℂ) • ∑ k,
      (Pr k * ρ * (Pr k)ᴴ - (1 / 2 : ℂ) • ((Pr k)ᴴ * Pr k * ρ + ρ * ((Pr k)ᴴ * Pr k))) := by
  have hkk : ∀ k, (Pr k)ᴴ * Pr k = Pr k := fun k => by
    rw [(hPr.hermitian k).eq]
    simpa using hPr.orthog k k
  simp_rw [hkk, (hPr.hermitian _).eq]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, hPr.sum_eq_one, Matrix.one_mul, Matrix.mul_one, dephasingGenerator_apply,
    ← two_smul ℂ ρ, smul_smul]
  norm_num [pinch]

/-- The **dephasing semigroup** `exp (t • 𝓛)`. -/
noncomputable def dephasingSemigroup (γ : ℝ) (Pr : K → Matrix V V ℂ) (t : ℝ) :
    Matrix V V ℂ →L[ℂ] Matrix V V ℂ :=
  NormedSpace.exp ((t : ℂ) • dephasingGenerator γ Pr)

/-- Closed form of the dephasing semigroup: exponential relaxation onto the pinched state. -/
theorem dephasingSemigroup_apply {Pr : K → Matrix V V ℂ} (hPr : IsProjectiveMeasurement Pr)
    (γ t : ℝ) (ρ : Matrix V V ℂ) :
    dephasingSemigroup γ Pr t ρ =
      Real.exp (-(γ * t)) • ρ + (1 - Real.exp (-(γ * t))) • pinch Pr ρ := by
  have hPP : pinchL Pr * pinchL Pr = pinchL Pr := by
    ext1 σ
    exact pinch_pinch hPr σ
  have hQ : (1 - pinchL Pr) * (1 - pinchL Pr) = 1 - pinchL Pr := by
    rw [mul_sub, sub_mul, sub_mul, hPP]
    simp
  have hgen : (t : ℂ) • dephasingGenerator γ Pr = (-(γ * t) : ℂ) • (1 - pinchL Pr) := by
    unfold dephasingGenerator
    rw [smul_smul, ← neg_sub (1 : Matrix V V ℂ →L[ℂ] Matrix V V ℂ) (pinchL Pr), smul_neg,
      ← neg_smul]
    congr 1
    ring
  have hexp : NormedSpace.exp ((-(γ * t) : ℂ) • (1 - pinchL Pr)) =
      1 + (Complex.exp (-(γ * t)) - 1) • (1 - pinchL Pr) :=
    exp_smul_idempotent (𝔸 := Matrix V V ℂ →L[ℂ] Matrix V V ℂ) hQ _
  rw [dephasingSemigroup, hgen, hexp]
  simp only [add_apply, smul_apply, sub_apply, one_apply_eq_self, pinchL_apply]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    Complex.real_smul]
  push_cast
  ring

/-- **Thermodynamic entropy production** `ΔS(t) = S(exp (t • 𝓛) ρ) - S(ρ)` of dephasing. -/
noncomputable def dephasingEntropyProduction (γ : ℝ) (Pr : K → Matrix V V ℂ)
    (ρ : Matrix V V ℂ) (t : ℝ) : ℝ :=
  vonNeumannEntropy (dephasingSemigroup γ Pr t ρ) - vonNeumannEntropy ρ

/-- The dephasing semigroup preserves density matrices. -/
theorem dephasingSemigroup_isDensityMatrix {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    IsDensityMatrix (dephasingSemigroup γ Pr t ρ) := by
  rw [dephasingSemigroup_apply hPr]
  exact isDensityMatrix_mix hρ (pinch_isDensityMatrix hPr hρ) (Real.exp_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ ht)))

/-- **Second law for dephasing**: entropy production is nonnegative at all times. -/
theorem dephasingEntropyProduction_nonneg {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 ≤ t) :
    0 ≤ dephasingEntropyProduction γ Pr ρ t := by
  have hw1 : Real.exp (-(γ * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hγ ht))
  have hmix := vonNeumannEntropy_mix_ge hρ (pinch_isDensityMatrix hPr hρ)
    (Real.exp_nonneg (-(γ * t))) hw1
  have hpinch := mul_le_mul_of_nonneg_left (vonNeumannEntropy_le_pinch hPr hρ)
    (sub_nonneg.mpr hw1)
  unfold dephasingEntropyProduction
  rw [dephasingSemigroup_apply hPr]
  linarith

/-- States fixed by the measurement produce no entropy. -/
theorem dephasingEntropyProduction_eq_zero_of_pinch_eq {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) {ρ : Matrix V V ℂ} (h : pinch Pr ρ = ρ) (γ t : ℝ) :
    dephasingEntropyProduction γ Pr ρ t = 0 := by
  unfold dephasingEntropyProduction
  rw [dephasingSemigroup_apply hPr, h, ← add_smul]
  simp

/-- **Sharp second law for dephasing.**  At positive rate and positive time the entropy
production vanishes exactly on the states the measurement leaves invariant. -/
theorem dephasingEntropyProduction_eq_zero_iff {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    dephasingEntropyProduction γ Pr ρ t = 0 ↔ pinch Pr ρ = ρ := by
  refine ⟨fun h => ?_, fun h => dephasingEntropyProduction_eq_zero_of_pinch_eq hPr h γ t⟩
  have hw0 : 0 < Real.exp (-(γ * t)) := Real.exp_pos _
  have hw1 : Real.exp (-(γ * t)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_neg_of_pos (mul_pos hγ ht))
  have hσ := pinch_isDensityMatrix hPr hρ
  unfold dephasingEntropyProduction at h
  rw [dephasingSemigroup_apply hPr] at h
  have hmix := vonNeumannEntropy_mix_ge hρ hσ hw0.le hw1.le
  have hp := vonNeumannEntropy_le_pinch hPr hρ
  have hle : vonNeumannEntropy (pinch Pr ρ) ≤ vonNeumannEntropy ρ := by
    by_contra hc
    have hc := not_le.mp hc
    nlinarith [mul_pos (sub_pos.mpr hw1) (sub_pos.mpr hc)]
  have heq : vonNeumannEntropy (pinch Pr ρ) = vonNeumannEntropy ρ := le_antisymm hle hp
  refine (eq_of_vonNeumannEntropy_mix_eq hρ hσ hw0 hw1 ?_).symm
  rw [heq]
  linarith

/-- A state is **supported on the cell-uniform sector** when its range lies in
`P.cellUniformSubspace`. -/
def SupportedOnCellUniform (P : EquitablePartition G I) (ρ : Matrix V V ℂ) : Prop :=
  ∀ v : V → ℂ, ρ.mulVec v ∈ P.cellUniformSubspace

theorem cellEmbed_mulVec_single (P : EquitablePartition G I) (i : I) :
    P.cellEmbed *ᵥ Pi.single i 1 = P.cellUniformVec i := by
  funext v
  simp [EquitablePartition.cellEmbed, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- The sector projector `B Bᴴ` fixes the cell-uniform subspace. -/
theorem sectorProj_mulVec_of_mem (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {w : V → ℂ} (hw : w ∈ P.cellUniformSubspace) :
    (P.cellEmbed * P.cellEmbedᴴ) *ᵥ w = w := by
  have hB := P.cellEmbed_conjTranspose_mul_cellEmbed hne
  unfold EquitablePartition.cellUniformSubspace at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← cellEmbed_mulVec_single, Matrix.mulVec_mulVec, Matrix.mul_assoc, hB, Matrix.mul_one]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add, hx, hy]
  | smul c x _ hx => rw [Matrix.mulVec_smul, hx]

theorem SupportedOnCellUniform.sectorProj_mul {P : EquitablePartition G I} {ρ : Matrix V V ℂ}
    (h : SupportedOnCellUniform P ρ) (hne : ∀ i : I, P.cellCard i ≠ 0) :
    P.cellEmbed * P.cellEmbedᴴ * ρ = ρ := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec]
  exact sectorProj_mulVec_of_mem P hne (h v)

theorem SupportedOnCellUniform.mul_sectorProj {P : EquitablePartition G I} {ρ : Matrix V V ℂ}
    (h : SupportedOnCellUniform P ρ) (hne : ∀ i : I, P.cellCard i ≠ 0) (hρ : ρ.IsHermitian) :
    ρ * (P.cellEmbed * P.cellEmbedᴴ) = ρ := by
  have h1 := congrArg Matrix.conjTranspose (h.sectorProj_mul hne)
  rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hρ.eq] at h1

theorem SupportedOnCellUniform.pinch_sectorProj {P : EquitablePartition G I}
    {ρ : Matrix V V ℂ} (h : SupportedOnCellUniform P ρ) (hne : ∀ i : I, P.cellCard i ≠ 0)
    (hρ : ρ.IsHermitian) : pinch (sectorProj P) ρ = ρ := by
  have h1 := h.sectorProj_mul hne
  have h2 := h.mul_sectorProj hne hρ
  simp [pinch, sectorProj, Matrix.sub_mul, Matrix.mul_sub, h1, h2]

/-- **Entropy production of sector dephasing** at unit rate: the GKLS relaxation that
destroys coherence between the cell-uniform sector and its orthogonal complement. -/
noncomputable def entropyProduction (P : EquitablePartition G I) (ρ : Matrix V V ℂ) (t : ℝ) : ℝ :=
  dephasingEntropyProduction 1 (sectorProj P) ρ t

/-- Sector dephasing never decreases the entropy. -/
theorem entropyProduction_nonneg (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ entropyProduction P ρ t :=
  dephasingEntropyProduction_nonneg (sectorProj_isProjectiveMeasurement P hne) hρ zero_le_one ht

/-- **Sharp second law for sector dephasing**: at positive times the entropy production
vanishes exactly on the states that are block diagonal between the cell-uniform sector and
its orthogonal complement. -/
theorem entropyProduction_eq_zero_iff (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ)
    {t : ℝ} (ht : 0 < t) :
    entropyProduction P ρ t = 0 ↔ pinch (sectorProj P) ρ = ρ :=
  dephasingEntropyProduction_eq_zero_iff (sectorProj_isProjectiveMeasurement P hne) hρ
    zero_lt_one ht

/-- **Entropy production of cell dephasing** at unit rate: the GKLS relaxation that
destroys all coherence between distinct cells. -/
noncomputable def cellEntropyProduction (P : EquitablePartition G I) (ρ : Matrix V V ℂ)
    (t : ℝ) : ℝ :=
  dephasingEntropyProduction 1 (cellIndicatorProj P) ρ t

theorem cellEntropyProduction_nonneg (P : EquitablePartition G I) {ρ : Matrix V V ℂ}
    (hρ : IsDensityMatrix ρ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ cellEntropyProduction P ρ t :=
  dephasingEntropyProduction_nonneg (cellIndicatorProj_isProjectiveMeasurement P) hρ
    zero_le_one ht

/-- **Sharp second law for cell dephasing**: at positive times the entropy production
vanishes exactly on the states with no coherence between distinct cells. -/
theorem cellEntropyProduction_eq_zero_iff (P : EquitablePartition G I) {ρ : Matrix V V ℂ}
    (hρ : IsDensityMatrix ρ) {t : ℝ} (ht : 0 < t) :
    cellEntropyProduction P ρ t = 0 ↔ cellDephase P ρ = ρ :=
  dephasingEntropyProduction_eq_zero_iff (cellIndicatorProj_isProjectiveMeasurement P) hρ
    zero_lt_one ht

/-- States supported on the cell-uniform sector are stationary under sector dephasing. -/
theorem entropyProduction_zero_on_cellUniform (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {ρ : Matrix V V ℂ} (hρ : ρ.IsHermitian)
    (hsupp : SupportedOnCellUniform P ρ) (t : ℝ) : entropyProduction P ρ t = 0 :=
  dephasingEntropyProduction_eq_zero_of_pinch_eq (sectorProj_isProjectiveMeasurement P hne)
    (hsupp.pinch_sectorProj hne hρ) 1 t

end Dephasing

/-! ## 5. Coherent information -/

section CoherentInformation

variable {A : Type*} {B : Type*} {R : Type*} [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype R] [DecidableEq R]

/-- The amplification `Φ ⊗ id_R`, acting blockwise on operators over `A × R`. -/
noncomputable def QuantumChannel.extend (Φ : QuantumChannel A B)
    (X : Matrix (A × R) (A × R) ℂ) : Matrix (B × R) (B × R) ℂ :=
  Matrix.of fun p q => Φ.apply (Matrix.of fun a a' => X (a, p.2) (a', q.2)) p.1 q.1

theorem QuantumChannel.extend_eq_kraus (Φ : QuantumChannel A B) {r : ℕ}
    {K : Fin r → Matrix B A ℂ} (h : ∀ Y, Φ.apply Y = ∑ s, K s * Y * (K s)ᴴ)
    (X : Matrix (A × R) (A × R) ℂ) :
    Φ.extend X = ∑ s, (K s ⊗ₖ (1 : Matrix R R ℂ)) * X * (K s ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  ext ⟨b, r⟩ ⟨b', r'⟩
  simp [QuantumChannel.extend, h, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, apply_ite (starRingEnd ℂ)]

omit [Fintype A] [DecidableEq B] in
theorem kraus_kronecker_complete {r : ℕ} {K : Fin r → Matrix B A ℂ}
    (hK : ∑ s, (K s)ᴴ * K s = 1) :
    ∑ s, (K s ⊗ₖ (1 : Matrix R R ℂ))ᴴ * (K s ⊗ₖ (1 : Matrix R R ℂ)) = 1 := by
  simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul]
  ext ⟨a, x⟩ ⟨a', x'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [← Finset.sum_mul, ← Matrix.sum_apply, hK]
  by_cases ha : a = a' <;> by_cases hx : x = x' <;> simp [Matrix.one_apply, ha, hx]

/-- `Φ ⊗ id_R` as a CPTP channel, with Kraus operators `K s ⊗ 1`. -/
noncomputable def QuantumChannel.extendChannel (Φ : QuantumChannel A B) (R : Type*)
    [Fintype R] [DecidableEq R] : QuantumChannel (A × R) (B × R) where
  apply := Φ.extend
  completelyPositive := by
    obtain ⟨r, K, hK, h⟩ := Φ.completelyPositive
    exact ⟨r, fun s => K s ⊗ₖ (1 : Matrix R R ℂ), kraus_kronecker_complete hK,
      Φ.extend_eq_kraus h⟩

/-- The vector in `ℂ^(B × R)` listing the entries of `M : Matrix B R ℂ`. -/
def vecOf (M : Matrix B R ℂ) : B × R → ℂ := fun p => M p.1 p.2

omit [DecidableEq A] [Fintype B] [DecidableEq B] in
theorem kronecker_one_mulVec_vecOf (K : Matrix B A ℂ) (M : Matrix A R ℂ) :
    (K ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ vecOf M = vecOf (K * M) := by
  funext ⟨b, r⟩
  simp [vecOf, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.mul_apply]

omit [DecidableEq B] [DecidableEq R] in
theorem vecOf_dotProduct_star (M : Matrix B R ℂ) :
    vecOf M ⬝ᵥ star (vecOf M) = (M * Mᴴ).trace := by
  simp [vecOf, dotProduct, Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

/-- The canonical **purification** `|ψ_ρ⟩⟨ψ_ρ|` of `ρ`, with `ψ_ρ = vec (√ρ)`. -/
noncomputable def purification (ρ : Matrix A A ℂ) : Matrix (A × A) (A × A) ℂ :=
  Matrix.vecMulVec (vecOf (CFC.sqrt ρ)) (star (vecOf (CFC.sqrt ρ)))

theorem sqrt_mul_conjTranspose_sqrt {ρ : Matrix A A ℂ} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ * (CFC.sqrt ρ)ᴴ = ρ := by
  rw [(Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq]
  exact CFC.sqrt_mul_sqrt_self ρ (Matrix.nonneg_iff_posSemidef.mpr hρ)

theorem purification_isDensityMatrix {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (purification ρ) := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star _, ?_⟩
  rw [purification, Matrix.trace_vecMulVec, vecOf_dotProduct_star,
    sqrt_mul_conjTranspose_sqrt hρ.1, hρ.2]

/-- Amplifying the purification: `(Φ ⊗ id)(|ψ_ρ⟩⟨ψ_ρ|) = ∑ s, |vec (K s √ρ)⟩⟨vec (K s √ρ)|`. -/
theorem QuantumChannel.extend_purification (Φ : QuantumChannel A B) {r : ℕ}
    {K : Fin r → Matrix B A ℂ} (h : ∀ Y, Φ.apply Y = ∑ s, K s * Y * (K s)ᴴ)
    (ρ : Matrix A A ℂ) :
    Φ.extend (purification ρ) = ∑ s,
      Matrix.vecMulVec (vecOf (K s * CFC.sqrt ρ)) (star (vecOf (K s * CFC.sqrt ρ))) := by
  rw [Φ.extend_eq_kraus h]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [purification, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    kronecker_one_mulVec_vecOf]

/-- The **coherent information** `I_c(ρ, Φ) = S(Φ(ρ)) - S((Φ ⊗ id)(|ψ_ρ⟩⟨ψ_ρ|))`. -/
noncomputable def channelCoherentInfo (Φ : QuantumChannel A B) (ρ : Matrix A A ℂ) : ℝ :=
  vonNeumannEntropy (Φ.apply ρ) - vonNeumannEntropy (Φ.extend (purification ρ))

/-- Coherent information never exceeds the output entropy. -/
theorem channelCoherentInfo_le_entropy (Φ : QuantumChannel A B) {ρ : Matrix A A ℂ}
    (hρ : IsDensityMatrix ρ) :
    channelCoherentInfo Φ ρ ≤ vonNeumannEntropy (Φ.apply ρ) := by
  have h := vonNeumannEntropy_nonneg
    ((Φ.extendChannel A).map_isDensityMatrix (purification_isDensityMatrix hρ))
  have h' : 0 ≤ vonNeumannEntropy (Φ.extend (purification ρ)) := h
  unfold channelCoherentInfo
  linarith

/-- Coherent information is bounded by the output dimension: `I_c(ρ, Φ) ≤ log₂ (dim B)`. -/
theorem channelCoherentInfo_le_logb_card (Φ : QuantumChannel A B) {ρ : Matrix A A ℂ}
    (hρ : IsDensityMatrix ρ) :
    channelCoherentInfo Φ ρ ≤ Real.logb 2 (Fintype.card B) :=
  (channelCoherentInfo_le_entropy Φ hρ).trans
    (vonNeumannEntropy_le_logb_card (Φ.map_isDensityMatrix hρ))

/-- If all but one Kraus operator annihilate `√ρ`, the amplified purification stays pure
and the coherent information equals the full output entropy. -/
theorem channelCoherentInfo_eq_entropy_of_single_kraus (Φ : QuantumChannel A B) {r : ℕ}
    {K : Fin r → Matrix B A ℂ} (h : ∀ Y, Φ.apply Y = ∑ s, K s * Y * (K s)ᴴ)
    {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) (s₀ : Fin r)
    (h0 : ∀ s, s ≠ s₀ → K s * CFC.sqrt ρ = 0) :
    channelCoherentInfo Φ ρ = vonNeumannEntropy (Φ.apply ρ) := by
  set w : B × A → ℂ := vecOf (K s₀ * CFC.sqrt ρ) with hw
  have hext : Φ.extend (purification ρ) = Matrix.vecMulVec w (star w) := by
    rw [Φ.extend_purification h, Finset.sum_eq_single s₀]
    · intro s _ hs
      rw [h0 s hs]
      exact Matrix.zero_vecMulVec _
    · intro hs
      exact absurd (Finset.mem_univ s₀) hs
  have hdm : IsDensityMatrix (Matrix.vecMulVec w (star w)) := by
    rw [← hext]
    exact (Φ.extendChannel A).map_isDensityMatrix (purification_isDensityMatrix hρ)
  have hnorm : ∑ i, ‖w i‖ ^ 2 = 1 := by
    have ht := hdm.2
    rw [Matrix.trace_vecMulVec] at ht
    have hc : ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← ht, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.ofReal_pow]
      exact (Complex.mul_conj' (w i)).symm
    exact_mod_cast hc
  unfold channelCoherentInfo
  rw [hext, vonNeumannEntropy_pure w hnorm, sub_zero]

/-- An isometric channel `ρ ↦ W ρ Wᴴ`. -/
noncomputable def isometryChannel (W : Matrix B A ℂ) (hW : Wᴴ * W = 1) : QuantumChannel A B :=
  QuantumChannel.ofKraus (fun _ : Unit => W) (by simpa using hW)

@[simp] theorem isometryChannel_apply (W : Matrix B A ℂ) (hW : Wᴴ * W = 1) (ρ : Matrix A A ℂ) :
    (isometryChannel W hW).apply ρ = W * ρ * Wᴴ := by
  simp [isometryChannel]

/-- **Isometric channels are perfectly coherent**: `I_c(ρ, W · Wᴴ) = S(ρ)`. -/
theorem channelCoherentInfo_isometryChannel (W : Matrix B A ℂ) (hW : Wᴴ * W = 1)
    {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    channelCoherentInfo (isometryChannel W hW) ρ = vonNeumannEntropy ρ := by
  have hK : ∀ Y, (isometryChannel W hW).apply Y =
      ∑ s : Fin 1, (fun _ : Fin 1 => W) s * Y * ((fun _ : Fin 1 => W) s)ᴴ := fun Y => by
    simp
  rw [channelCoherentInfo_eq_entropy_of_single_kraus _ hK hρ 0
      (fun s hs => absurd (Subsingleton.elim s 0) hs),
    isometryChannel_apply, vonNeumannEntropy_conj_isometry hρ.1.isHermitian W hW]

end CoherentInformation

/-! ## 7. Coherent transmission through the cell-uniform sector and Schumacher coding -/

section Sector

variable {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]

/-- The maximally mixed state is a density matrix. -/
theorem isDensityMatrix_maxMixed (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    IsDensityMatrix ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) := by
  have hc : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have h := (Matrix.PosSemidef.one (n := n) (R := ℂ)).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card n)) : (0 : ℝ) ≤ (Fintype.card n : ℝ)⁻¹)
    convert h using 1
    ext i j
    simp [Matrix.smul_apply]
  · rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hc]

/-- The **cell-uniform encoding channel** `σ ↦ B σ Bᴴ`, embedding quotient states
isometrically into the cell-uniform sector of the host graph. -/
noncomputable def cellEmbedChannel (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) : QuantumChannel I V :=
  isometryChannel P.cellEmbed (P.cellEmbed_conjTranspose_mul_cellEmbed hne)

theorem cellEmbed_mulVec_mem (P : EquitablePartition G I) (u : I → ℂ) :
    P.cellEmbed *ᵥ u ∈ P.cellUniformSubspace := by
  have h : P.cellEmbed *ᵥ u = ∑ i, u i • P.cellUniformVec i := by
    funext v
    simp [Matrix.mulVec, dotProduct, EquitablePartition.cellEmbed, mul_comm]
  rw [h]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Encoded states live on the cell-uniform sector. -/
theorem cellEmbedChannel_supported (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (σ : Matrix I I ℂ) :
    SupportedOnCellUniform P ((cellEmbedChannel P hne).apply σ) := by
  intro v
  rw [cellEmbedChannel, isometryChannel_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  exact cellEmbed_mulVec_mem P _

/-- The **coherent information** carried by a quotient state `σ` through the cell-uniform
sector of the host graph. -/
noncomputable def coherentInfo (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) (σ : Matrix I I ℂ) : ℝ :=
  channelCoherentInfo (cellEmbedChannel P hne) σ

/-- The cell-uniform sector transmits quantum information without loss:
`I_c(σ) = S(σ)`. -/
theorem coherentInfo_eq_entropy (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {σ : Matrix I I ℂ} (hσ : IsDensityMatrix σ) :
    coherentInfo P hne σ = vonNeumannEntropy σ :=
  channelCoherentInfo_isometryChannel _ _ hσ

theorem coherentInfo_le_logb_card (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {σ : Matrix I I ℂ} (hσ : IsDensityMatrix σ) :
    coherentInfo P hne σ ≤ Real.logb 2 (Fintype.card I) := by
  rw [coherentInfo_eq_entropy P hne hσ]
  exact vonNeumannEntropy_le_logb_card hσ

/-- **Coherent information is maximal on the maximally mixed quotient state**, where it
equals the full `log₂ |I|` qubits of the cell-uniform sector. -/
theorem coherentInfo_max_on_cellUniform [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    coherentInfo P hne ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) =
      Real.logb 2 (Fintype.card I) := by
  rw [coherentInfo_eq_entropy P hne (isDensityMatrix_maxMixed I), vonNeumannEntropy_maxMixed]

/-- **Strict decrease away from the maximally mixed state.** -/
theorem coherentInfo_lt_logb_card_of_ne [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) {σ : Matrix I I ℂ} (hσ : IsDensityMatrix σ)
    (hσne : σ ≠ (Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) :
    coherentInfo P hne σ < Real.logb 2 (Fintype.card I) := by
  refine lt_of_le_of_ne (coherentInfo_le_logb_card P hne hσ) fun h => hσne ?_
  rw [coherentInfo_eq_entropy P hne hσ] at h
  exact (vonNeumannEntropy_eq_logb_card_iff hσ).mp h

/-- The **maximally mixed cell-uniform state** `(1/|I|) ∑ i, |e_i⟩⟨e_i|`. -/
noncomputable def maxMixedCellUniform (P : EquitablePartition G I) : Matrix V V ℂ :=
  (Fintype.card I : ℂ)⁻¹ • (P.cellEmbed * P.cellEmbedᴴ)

theorem maxMixedCellUniform_eq (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    maxMixedCellUniform P =
      (cellEmbedChannel P hne).apply ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) := by
  simp [maxMixedCellUniform, cellEmbedChannel]

theorem maxMixedCellUniform_isDensityMatrix [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) : IsDensityMatrix (maxMixedCellUniform P) := by
  rw [maxMixedCellUniform_eq P hne]
  exact (cellEmbedChannel P hne).map_isDensityMatrix (isDensityMatrix_maxMixed I)

/-- The maximally mixed cell-uniform state has entropy `log₂ |I|`. -/
theorem vonNeumannEntropy_maxMixedCellUniform [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    vonNeumannEntropy (maxMixedCellUniform P) = Real.logb 2 (Fintype.card I) := by
  rw [maxMixedCellUniform_eq P hne, cellEmbedChannel, isometryChannel_apply,
    vonNeumannEntropy_cellEmbed_conj P hne (isDensityMatrix_maxMixed I).1.isHermitian,
    vonNeumannEntropy_maxMixed]

/-- A **graph-symmetric quantum source** for `P`: a density matrix on `V` invariant under
every vertex permutation that preserves the cells. -/
structure GraphSymmetricSource (P : EquitablePartition G I) where
  /-- The source state. -/
  ρ : Matrix V V ℂ
  /-- The source state is a density matrix. -/
  isDensityMatrix : IsDensityMatrix ρ
  /-- Invariance under cell-preserving permutations. -/
  cell_invariant :
    ∀ π : Equiv.Perm V, (∀ v, P.cells (π v) = P.cells v) →
      Matrix.of (fun a b => ρ (π a) (π b)) = ρ

/-- The maximally mixed cell-uniform state as a graph-symmetric source. -/
noncomputable def maxMixedCellUniformSource [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) : GraphSymmetricSource P where
  ρ := maxMixedCellUniform P
  isDensityMatrix := maxMixedCellUniform_isDensityMatrix P hne
  cell_invariant := by
    intro π hπ
    ext a b
    simp [maxMixedCellUniform, Matrix.mul_apply, EquitablePartition.cellEmbed,
      EquitablePartition.cellUniformVec, hπ]

/-- The **Schumacher rate** of a source: the qubits per signal needed to compress it. -/
noncomputable def schumacherRate {P : EquitablePartition G I} (S : GraphSymmetricSource P) : ℝ :=
  vonNeumannEntropy S.ρ

/-- The **typical subspace** of a source: the support (range) of its density matrix. -/
noncomputable def TypicalSubspace (P : EquitablePartition G I)
    (S : GraphSymmetricSource P) : Submodule ℂ (V → ℂ) :=
  LinearMap.range S.ρ.mulVecLin

/-- **Schumacher coding on the cell-uniform sector.**  The maximally mixed cell-uniform
source has rate `log₂ |I|`, and its typical subspace is exactly `P.cellUniformSubspace`. -/
theorem schumacher_rate_eq_log_card [Nonempty I] (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0) :
    schumacherRate (maxMixedCellUniformSource P hne) = Real.logb 2 (Fintype.card I) ∧
      TypicalSubspace P (maxMixedCellUniformSource P hne) = P.cellUniformSubspace := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨vonNeumannEntropy_maxMixedCellUniform P hne, le_antisymm ?_ ?_⟩
  · rintro _ ⟨v, rfl⟩
    change maxMixedCellUniform P *ᵥ v ∈ P.cellUniformSubspace
    rw [maxMixedCellUniform, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (cellEmbed_mulVec_mem P _)
  · unfold EquitablePartition.cellUniformSubspace
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨(Fintype.card I : ℂ) • P.cellUniformVec i, ?_⟩
    change maxMixedCellUniform P *ᵥ ((Fintype.card I : ℂ) • P.cellUniformVec i) =
      P.cellUniformVec i
    rw [maxMixedCellUniform, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
    exact sectorProj_mulVec_of_mem P hne (Submodule.subset_span ⟨i, rfl⟩)

end Sector

/-! ## 8. The master information theorem -/

section Master

variable {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]

/-- **Master theorem.**  For an equitable partition `P` with nonempty cells:

1. the cell-uniform subspace is `G.evolve`-invariant (lossless sector);
2. the Holevo capacity of the quotient channel is exactly `log₂ |I|`;
3. the cell-uniform sector transmits every quotient state coherently, `I_c(σ) = S(σ)`;
4. sector dephasing never decreases the entropy;
5. the maximally mixed cell-uniform source has entropy `log₂ |I|`. -/
theorem master_information_theorem [Nonempty I] (G : WeightedGraph V)
    (P : EquitablePartition G I) (hne : ∀ i : I, P.cellCard i ≠ 0) :
    EvolveInvariant G (P.cellUniformSubspace : Set (V → ℂ)) ∧
    holevoCapacity (quotientChannel P) = Real.logb 2 (Fintype.card I) ∧
    (∀ σ : Matrix I I ℂ, IsDensityMatrix σ → coherentInfo P hne σ = vonNeumannEntropy σ) ∧
    (∀ ρ : Matrix V V ℂ, IsDensityMatrix ρ → ∀ t : ℝ, 0 ≤ t → 0 ≤ entropyProduction P ρ t) ∧
    vonNeumannEntropy (maxMixedCellUniform P) = Real.logb 2 (Fintype.card I) :=
  ⟨evolveInvariant_cellUniformSubspace P, holevoCapacity_quotientChannel P hne,
    fun _ hσ => coherentInfo_eq_entropy P hne hσ,
    fun _ hρ _ ht => entropyProduction_nonneg P hne hρ ht,
    vonNeumannEntropy_maxMixedCellUniform P hne⟩

end Master

end Information
end Graphplay
