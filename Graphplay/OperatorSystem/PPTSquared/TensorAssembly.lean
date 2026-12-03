/-
# Graphplay.OperatorSystem.PPTSquared.TensorAssembly

**Tensor assembly of the parity measurements** (`openai/math` `f272`, Section 10.3,
Lemma 10.4).

Every eight-set `S` of questions carries a tensor factor `ℂ⁴`. If `S` is pairwise
orthogonal, the first six of its questions (in the order of `Finset.equivFin`)
measure the six Mermin–Peres contexts on that factor; every other question, and
every question on a nonorthogonal factor, uses the trivial measurement
(`localMeas`). The global projection of a question `q` and an outcome string `λ`
is the tensor product `P q λ = ⊗_S h_{S,q}(λ_S)` (`piTensor`).

* Two distinct questions with nonzero inner product never both act nontrivially on
  one factor, so their measurements commute (`P_comm`).
* Trace overlaps factor over the eight-sets (`trace_P_mul_P`), and every local
  factor is nonnegative. A family of labels with pairwise positive overlaps
  therefore contains no orthogonal eight-set (it would give a positive selection
  forbidden by `MagicSquare.no_positive_selection`), so it has at most
  `kappa` members (`card_le_kappa`).

`data` packages these measurements with the question vectors of
`Combinatorial` as `RectangularProjectionData`.
-/

import Graphplay.OperatorSystem.PPTSquared.Combinatorial
import Graphplay.OperatorSystem.PPTSquared.MagicSquare
import Graphplay.OperatorSystem.PPTSquared.ProjectionData

open scoped Matrix ComplexOrder

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared
namespace TensorAssembly

open Combinatorial MagicSquare

/-! ## Tensor products over a finite index type -/

section PiTensor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The tensor product `⊗_i A_i` of a family of `4 × 4` matrices. -/
def piTensor (A : ι → Matrix (Fin 4) (Fin 4) ℂ) : Matrix (ι → Fin 4) (ι → Fin 4) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq ι] in
theorem piTensor_apply (A : ι → Matrix (Fin 4) (Fin 4) ℂ) (x y : ι → Fin 4) :
    piTensor A x y = ∏ i, A i (x i) (y i) := rfl

theorem piTensor_mul (A B : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    piTensor A * piTensor B = piTensor fun i => A i * B i := by
  ext x y
  simp only [piTensor_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

omit [DecidableEq ι] in
theorem piTensor_one : piTensor (fun _ : ι => (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by
  ext x y
  simp only [piTensor_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬ ∀ i, x i = y i := fun h' => h (funext h')
    simp [h, h']

omit [DecidableEq ι] in
theorem piTensor_transpose (A : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    (piTensor A)ᵀ = piTensor fun i => (A i)ᵀ := by
  ext x y; rfl

theorem trace_piTensor (A : ι → Matrix (Fin 4) (Fin 4) ℂ) :
    (piTensor A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, piTensor_apply, Fintype.prod_sum]

theorem sum_piTensor (h : ι → Bool × Bool → Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ lam : ι → Bool × Bool, piTensor (fun i => h i (lam i)) = piTensor fun i => ∑ a, h i a := by
  ext x y
  simp only [Matrix.sum_apply, piTensor_apply, Fintype.prod_sum]

omit [DecidableEq ι] in
theorem piTensor_eq_zero {A : ι → Matrix (Fin 4) (Fin 4) ℂ} {i : ι} (h : A i = 0) :
    piTensor A = 0 := by
  ext x y
  rw [piTensor_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h, Matrix.zero_apply])

omit [DecidableEq ι] in
theorem isRealMatrix_piTensor {A : ι → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ i, IsRealMatrix (A i)) :
    IsRealMatrix (piTensor A) := by
  intro x y
  rw [piTensor_apply, star_prod]
  exact Finset.prod_congr rfl fun i _ => h i _ _

theorem piTensor_commute {A B : ι → Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ i, Commute (A i) (B i)) :
    Commute (piTensor A) (piTensor B) := by
  show piTensor A * piTensor B = piTensor B * piTensor A
  rw [piTensor_mul, piTensor_mul]
  congr 1
  funext i
  exact (h i).eq

end PiTensor

/-! ## Nonnegative trace overlaps -/

theorem trace_mul_nonneg {E F : Matrix (Fin 4) (Fin 4) ℂ}
    (hEr : IsRealMatrix E) (hEs : Eᵀ = E) (hEi : E * E = E)
    (hFr : IsRealMatrix F) (hFs : Fᵀ = F) (hFi : F * F = F) : 0 ≤ (E * F).trace := by
  have hEh : Eᴴ = E := by rw [hEr.conjTranspose_eq, hEs]
  have hFh : Fᴴ = F := by rw [hFr.conjTranspose_eq, hFs]
  have h : (E * F).trace = ((F * E)ᴴ * (F * E)).trace := by
    rw [Matrix.conjTranspose_mul, hEh, hFh,
      show E * F * (F * E) = E * (F * F) * E by simp only [Matrix.mul_assoc], hFi,
      Matrix.trace_mul_cycle, hEi]
  rw [h]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-! ## Eight-sets and slots -/

/-- The eight-element sets of questions. -/
abbrev EightSet : Type := {S : Finset Question // S.card = 8}

instance instDecidableEqEightSet : DecidableEq EightSet :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

noncomputable instance instFintypeEightSet : Fintype EightSet := Subtype.fintype _

/-- The outcome strings: one outcome on every factor. -/
abbrev Label : Type := EightSet → Bool × Bool

/-- The basis of `⊗_S ℂ⁴`. -/
abbrev Dim : Type := EightSet → Fin 4

/-- `S` is a pairwise orthogonal eight-set. -/
def IsOrthSet (S : EightSet) : Prop := ∀ q ∈ S.1, ∀ r ∈ S.1, q ≠ r → QOrth q r

open Classical in
/-- The context that question `q` measures on the factor of `S`, if any: its
position in `S`, when `S` is orthogonal and that position is below six. -/
noncomputable def slot (S : EightSet) (q : Question) : Option (Fin 6) :=
  if h : IsOrthSet S ∧ q ∈ S.1 then
    if ht : ((S.1.equivFin ⟨q, h.2⟩ : Fin S.1.card) : ℕ) < 6 then
      some ⟨(S.1.equivFin ⟨q, h.2⟩ : ℕ), ht⟩
    else none
  else none

theorem slot_spec {S : EightSet} {q : Question} {t : Fin 6} (h : slot S q = some t) :
    IsOrthSet S ∧ ∃ hq : q ∈ S.1, ((S.1.equivFin ⟨q, hq⟩ : Fin S.1.card) : ℕ) = t := by
  unfold slot at h
  split_ifs at h with h1 h2
  refine ⟨h1.1, h1.2, ?_⟩
  have := Option.some.inj h
  rw [← this]

theorem slot_inj {S : EightSet} {q r : Question} {t : Fin 6} (hq : slot S q = some t)
    (hr : slot S r = some t) : q = r := by
  obtain ⟨-, hqS, hqt⟩ := slot_spec hq
  obtain ⟨-, hrS, hrt⟩ := slot_spec hr
  have h : S.1.equivFin ⟨q, hqS⟩ = S.1.equivFin ⟨r, hrS⟩ := Fin.ext (hqt.trans hrt.symm)
  exact congrArg Subtype.val (S.1.equivFin.injective h)

theorem qOrth_of_slot {S : EightSet} {q r : Question} {s t : Fin 6} (hq : slot S q = some s)
    (hr : slot S r = some t) (hne : q ≠ r) : QOrth q r := by
  obtain ⟨hS, hqS, -⟩ := slot_spec hq
  obtain ⟨-, hrS, -⟩ := slot_spec hr
  exact hS q hqS r hrS hne

/-- The question at position `t` of an eight-set. -/
noncomputable def atSlot (S : EightSet) (t : Fin 6) : Question :=
  (S.1.equivFin.symm ⟨t, by rw [S.2]; omega⟩).1

theorem atSlot_mem (S : EightSet) (t : Fin 6) : atSlot S t ∈ S.1 :=
  (S.1.equivFin.symm _).2

theorem slot_atSlot {S : EightSet} (hS : IsOrthSet S) (t : Fin 6) :
    slot S (atSlot S t) = some t := by
  have hmem := atSlot_mem S t
  have he : S.1.equivFin ⟨atSlot S t, hmem⟩ = ⟨t, by rw [S.2]; omega⟩ := by
    rw [show (⟨atSlot S t, hmem⟩ : S.1) = S.1.equivFin.symm ⟨t, by rw [S.2]; omega⟩ from rfl,
      Equiv.apply_symm_apply]
  have hval : ((S.1.equivFin ⟨atSlot S t, hmem⟩ : Fin S.1.card) : ℕ) = t := by rw [he]
  unfold slot
  split_ifs with h1 h2
  · exact congrArg some (Fin.ext hval)
  · exact absurd (lt_of_eq_of_lt hval t.2) h2
  · exact absurd ⟨hS, hmem⟩ h1

theorem atSlot_injective (S : EightSet) : Function.Injective (atSlot S) := by
  intro s t h
  have h' := S.1.equivFin.symm.injective (Subtype.ext h)
  exact Fin.ext (Fin.mk.inj h')

/-! ## Local and global measurements -/

/-- The local measurement of question `q` on the factor of `S`. -/
noncomputable def localMeas (S : EightSet) (q : Question) : Bool × Bool → Matrix (Fin 4) (Fin 4) ℂ :=
  (slot S q).elim (trivialMeas : Bool × Bool → Matrix (Fin 4) (Fin 4) ℂ) ht

theorem localMeas_of_slot {S : EightSet} {q : Question} {t : Fin 6} (h : slot S q = some t) :
    localMeas S q = ht t := by
  simp [localMeas, h]

theorem localMeas_of_slot_none {S : EightSet} {q : Question} (h : slot S q = none) :
    localMeas S q = trivialMeas := by
  simp [localMeas, h]

theorem isRealPVM_localMeas (S : EightSet) (q : Question) : IsRealPVM (localMeas S q) := by
  cases h : slot S q with
  | none => rw [localMeas_of_slot_none h]; exact isRealPVM_trivialMeas
  | some t => rw [localMeas_of_slot h]; exact isRealPVM_ht t

/-- The global projection `P q λ = ⊗_S h_{S,q}(λ_S)`. -/
noncomputable def P (q : Question) (lam : Label) : Matrix Dim Dim ℂ :=
  piTensor fun S => localMeas S q (lam S)

theorem P_mul_P (q r : Question) (a b : Label) :
    P q a * P r b = piTensor fun S => localMeas S q (a S) * localMeas S r (b S) :=
  piTensor_mul _ _

theorem trace_P_mul_P (q r : Question) (a b : Label) :
    (P q a * P r b).trace = ∏ S, (localMeas S q (a S) * localMeas S r (b S)).trace := by
  rw [P_mul_P, trace_piTensor]

theorem P_real (q : Question) (a : Label) (x y : Dim) : (P q a x y).im = 0 :=
  Complex.conj_eq_iff_im.mp
    (isRealMatrix_piTensor (fun S => (isRealPVM_localMeas S q).real (a S)) x y)

theorem P_symm (q : Question) (a : Label) : (P q a)ᵀ = P q a := by
  rw [P, piTensor_transpose]
  congr 1
  funext S
  exact (isRealPVM_localMeas S q).symm (a S)

theorem P_idem (q : Question) (a : Label) : P q a * P q a = P q a := by
  rw [P_mul_P, P]
  congr 1
  funext S
  exact (isRealPVM_localMeas S q).idem (a S)

theorem P_orth (q : Question) (a b : Label) (hab : a ≠ b) : P q a * P q b = 0 := by
  obtain ⟨S, hS⟩ := Function.ne_iff.mp hab
  rw [P_mul_P]
  exact piTensor_eq_zero ((isRealPVM_localMeas S q).orth _ _ hS)

theorem P_sum (q : Question) : ∑ a, P q a = 1 := by
  simp only [P]
  rw [sum_piTensor (fun S => localMeas S q)]
  simp only [(isRealPVM_localMeas _ q).sum]
  exact piTensor_one

theorem P_comm (q r : Question) (a b : Label)
    (h : ∑ k, questionVec q k * questionVec r k ≠ 0) : P q a * P r b = P r b * P q a := by
  by_cases hqr : q = r
  · subst hqr
    by_cases hab : a = b
    · subst hab; rfl
    · rw [P_orth q a b hab, P_orth q b a (Ne.symm hab)]
  have hno : ¬ QOrth q r := fun ho => h ((sum_questionVec_mul_eq_zero_iff q r).mpr ho)
  refine piTensor_commute fun S => ?_
  cases hq : slot S q with
  | none => rw [localMeas_of_slot_none hq]; exact trivialMeas_commute _ _
  | some s =>
    cases hr : slot S r with
    | none => rw [localMeas_of_slot_none hr]; exact (trivialMeas_commute _ _).symm
    | some t => exact absurd (qOrth_of_slot hq hr hqr) hno

/-! ## The support bound -/

theorem localMeas_trace_nonneg (S : EightSet) (q r : Question) (a b : Bool × Bool) :
    0 ≤ (localMeas S q a * localMeas S r b).trace :=
  trace_mul_nonneg ((isRealPVM_localMeas S q).real a) ((isRealPVM_localMeas S q).symm a)
    ((isRealPVM_localMeas S q).idem a) ((isRealPVM_localMeas S r).real b)
    ((isRealPVM_localMeas S r).symm b) ((isRealPVM_localMeas S r).idem b)

/-- Positive global overlap forces positive overlap on every factor. -/
theorem local_pos_of_pos (x y : Question × Label) (h : 0 < (P x.1 x.2 * P y.1 y.2).trace)
    (S : EightSet) : 0 < (localMeas S x.1 (x.2 S) * localMeas S y.1 (y.2 S)).trace := by
  have hne : (localMeas S x.1 (x.2 S) * localMeas S y.1 (y.2 S)).trace ≠ 0 := by
    intro h0
    have hz : (P x.1 x.2 * P y.1 y.2).trace = 0 := by
      rw [trace_P_mul_P]
      exact Finset.prod_eq_zero (@Finset.mem_univ EightSet _ S) h0
    rw [hz] at h
    exact lt_irrefl 0 h
  exact lt_of_le_of_ne (localMeas_trace_nonneg S x.1 y.1 (x.2 S) (y.2 S)) (Ne.symm hne)

theorem fst_injOn (J : Finset (Question × Label))
    (hJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 0 < (P i.1 i.2 * P j.1 j.2).trace) :
    Set.InjOn Prod.fst (J : Set (Question × Label)) := by
  intro x hx y hy hxy
  have hx' : x ∈ J := by simpa using hx
  have hy' : y ∈ J := by simpa using hy
  rcases eq_or_ne x y with hxy' | hne
  · exact hxy'
  exfalso
  have h := hJ x hx' y hy' hne
  obtain ⟨q, a⟩ := x
  obtain ⟨r, b⟩ := y
  have hqr : q = r := hxy
  subst hqr
  have hab : a ≠ b := fun hab => hne (by rw [hab])
  have hz : (P q a * P q b).trace = 0 := by rw [P_orth q a b hab, Matrix.trace_zero]
  rw [hz] at h
  exact lt_irrefl 0 h

/-- **`f272` Lemma 10.4, support bound.** A family of labels with pairwise
positive trace overlaps has at most `kappa` members. -/
theorem card_le_kappa (J : Finset (Question × Label))
    (hJ : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 0 < (P i.1 i.2 * P j.1 j.2).trace) :
    (J.card : ℝ) ≤ kappa := by
  have hc : J.card = (J.image Prod.fst).card :=
    (Finset.card_image_of_injOn (s := J) (f := Prod.fst) (fst_injOn J hJ)).symm
  refine le_of_eq_of_le (congrArg (fun k : ℕ => (k : ℝ)) hc) ?_
  refine card_le_kappa_of_no_orthogonal_eight _ ?_
  rintro ⟨S, hSR, hS8, hSorth⟩
  have hS' : IsOrthSet ⟨S, hS8⟩ := fun q hq r hr hqr =>
    (sum_questionVec_mul_eq_zero_iff q r).mp (hSorth q hq r hr hqr)
  have hex : ∀ t : Fin 6, ∃ lam : Label, (atSlot ⟨S, hS8⟩ t, lam) ∈ J := by
    intro t
    obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp (hSR (atSlot_mem ⟨S, hS8⟩ t))
    refine ⟨x.2, ?_⟩
    rw [← hxq]
    exact hx
  choose lam hlam using hex
  refine no_positive_selection ⟨fun t => lam t ⟨S, hS8⟩, fun s t hst => ?_⟩
  have hne : (atSlot ⟨S, hS8⟩ s, lam s) ≠ (atSlot ⟨S, hS8⟩ t, lam t) := fun h =>
    hst (atSlot_injective ⟨S, hS8⟩ (congrArg Prod.fst h))
  have h1 := hJ _ (hlam s) _ (hlam t) hne
  have h2 := local_pos_of_pos _ _ h1 ⟨S, hS8⟩
  rw [localMeas_of_slot (slot_atSlot hS' s), localMeas_of_slot (slot_atSlot hS' t)] at h2
  exact h2

/-! ## The rectangular projection data -/

theorem card_question_pos : 0 < Fintype.card Question := by
  rcases Nat.eq_zero_or_pos (Fintype.card Question) with h | h
  · exfalso
    have h1 := kappa_mul_card_lt
    rw [h, Nat.cast_zero] at h1
    have h0 : (0 : ℝ) ≤ kappa * Fintype.card Coord :=
      mul_nonneg (by unfold kappa; exact Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact absurd h1 (not_lt.mpr h0)
  · exact h

theorem card_dim_le : Fintype.card Dim ≤ Fintype.card Question * Fintype.card Label := by
  have hD : Fintype.card Dim = 4 ^ Fintype.card EightSet := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hL : Fintype.card Label = 4 ^ Fintype.card EightSet := by
    rw [Fintype.card_fun, show Fintype.card (Bool × Bool) = 4 from rfl]
  calc Fintype.card Dim = 4 ^ Fintype.card EightSet := hD
    _ ≤ Fintype.card Question * 4 ^ Fintype.card EightSet :=
        Nat.le_mul_of_pos_left _ card_question_pos
    _ = Fintype.card Question * Fintype.card Label := by rw [hL]

/-- **`f272` Lemma 10.4.** The question vectors and the tensor-assembled parity
measurements satisfy the hypotheses of the rectangular projection criterion. -/
noncomputable def data : RectangularProjectionData Question Label Dim Coord where
  u := questionVec
  u_unit := questionVec_unit
  P := P
  P_real := P_real
  P_symm := P_symm
  P_idem := P_idem
  P_orth := P_orth
  P_sum := P_sum
  P_comm := P_comm
  κ := kappa
  κ_lt := kappa_mul_card_lt
  card_le_κ := card_le_kappa
  card_le := card_dim_le

end TensorAssembly
end PPTSquared
end OperatorSystem
end Graphplay
