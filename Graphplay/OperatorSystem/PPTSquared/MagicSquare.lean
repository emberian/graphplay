/-
# Graphplay.OperatorSystem.PPTSquared.MagicSquare

**Six parity measurements from the Mermin–Peres square** (`openai/math` `f272`,
Section 10.2).

A *context* is a pair of commuting real symmetric involutions `O₁, O₂`; its four
outcomes are the projections `h(α, β) = ½(1 + αO₁) · ½(1 + βO₂)` (`Context.proj`),
a real symmetric projective measurement (`Context.isRealPVM`) on whose ranges `O₁`
and `O₂` act by the signs `α, β` (`Context.proj_mul_O₁`, …).

The nine two-qubit observables of the Mermin–Peres square

  `X⊗I  I⊗X  X⊗X`
  `I⊗Z  Z⊗I  Z⊗Z`
  `X⊗Z  Z⊗X  Y⊗Y`

are real symmetric integer involutions (`Y ⊗ Y = -J ⊗ J`); each row multiplies to
`+1` and the columns to `+1, +1, -1`.  The three rows and three columns give six
contexts `ht : Fin 6 → Bool × Bool → M₄(ℂ)`.

**Lemma 10.3** (`no_positive_selection`): no choice of one outcome per context has
pairwise strictly positive trace overlaps across contexts.
-/

import Graphplay.OperatorSystem.PPTSquared.Kraus

open scoped Matrix ComplexOrder

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared
namespace MagicSquare

/-- The sign `±1` of a Boolean outcome. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> rfl

/-! ## Real projective measurements with four outcomes -/

section PVM

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real symmetric projective measurement with outcomes `Bool × Bool`. -/
structure IsRealPVM (h : Bool × Bool → Matrix n n ℂ) : Prop where
  real : ∀ a, IsRealMatrix (h a)
  symm : ∀ a, (h a)ᵀ = h a
  idem : ∀ a, h a * h a = h a
  orth : ∀ a b, a ≠ b → h a * h b = 0
  sum : ∑ a, h a = 1

omit [Fintype n] in
theorem isRealMatrix_one : IsRealMatrix (1 : Matrix n n ℂ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

omit [Fintype n] [DecidableEq n] in
theorem isRealMatrix_zero : IsRealMatrix (0 : Matrix n n ℂ) := by
  intro i j; simp

/-- The trivial measurement: outcome `(true, true)` with certainty. -/
def trivialMeas (a : Bool × Bool) : Matrix n n ℂ := if a = (true, true) then 1 else 0

theorem isRealPVM_trivialMeas : IsRealPVM (trivialMeas (n := n)) where
  real a := by unfold trivialMeas; split_ifs; exacts [isRealMatrix_one, isRealMatrix_zero]
  symm a := by unfold trivialMeas; split_ifs <;> simp
  idem a := by unfold trivialMeas; split_ifs <;> simp
  orth a b hab := by
    unfold trivialMeas
    split_ifs with ha hb <;> simp_all
  sum := by
    simp only [trivialMeas, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem trivialMeas_commute (a : Bool × Bool) (M : Matrix n n ℂ) :
    Commute (trivialMeas a) M := by
  unfold trivialMeas
  split_ifs
  exacts [Commute.one_left M, Commute.zero_left M]

end PVM

/-! ## Contexts of two commuting involutions -/

section Context

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral projection `½ (1 ± O)` of an involution. -/
noncomputable def half (O : Matrix n n ℂ) (a : Bool) : Matrix n n ℂ :=
  if a then (1 / 2 : ℂ) • (1 + O) else (1 / 2 : ℂ) • (1 - O)

theorem half_mul_self {O : Matrix n n ℂ} (hO : O * O = 1) (a : Bool) :
    half O a * half O a = half O a := by
  cases a <;>
  · simp only [half, Bool.false_eq_true, ite_false, ite_true, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hO]
    module

theorem half_mul_half_of_ne {O : Matrix n n ℂ} (hO : O * O = 1) {a b : Bool} (hab : a ≠ b) :
    half O a * half O b = 0 := by
  cases a <;> cases b <;> simp at hab <;>
  · simp only [half, Bool.false_eq_true, ite_false, ite_true, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hO]
    module

omit [Fintype n] in
theorem sum_half (O : Matrix n n ℂ) : ∑ a, half O a = 1 := by
  rw [Fintype.sum_bool]
  simp only [half, ite_true, Bool.false_eq_true, ite_false]
  module

theorem half_mul_self_O {O : Matrix n n ℂ} (hO : O * O = 1) (a : Bool) :
    half O a * O = ((sgn a : ℤ) : ℂ) • half O a := by
  cases a <;>
  · simp only [half, Bool.false_eq_true, ite_false, ite_true, sgn_true, sgn_false, Matrix.smul_mul,
      Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, hO, smul_smul]
    push_cast
    module

theorem O_mul_half {O : Matrix n n ℂ} (hO : O * O = 1) (a : Bool) :
    O * half O a = ((sgn a : ℤ) : ℂ) • half O a := by
  cases a <;>
  · simp only [half, Bool.false_eq_true, ite_false, ite_true, sgn_true, sgn_false, Matrix.mul_smul,
      Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, hO, smul_smul]
    push_cast
    module

theorem commute_half_right {X O : Matrix n n ℂ} (h : Commute X O) (a : Bool) :
    Commute X (half O a) := by
  cases a
  · exact ((Commute.one_right X).sub_right h).smul_right _
  · exact ((Commute.one_right X).add_right h).smul_right _

omit [Fintype n] in
theorem half_transpose {O : Matrix n n ℂ} (hO : Oᵀ = O) (a : Bool) : (half O a)ᵀ = half O a := by
  cases a <;> simp [half, Matrix.transpose_add, Matrix.transpose_sub, hO]

omit [Fintype n] in
theorem isRealMatrix_half {O : Matrix n n ℂ} (hO : IsRealMatrix O) (a : Bool) :
    IsRealMatrix (half O a) := by
  intro i j
  cases a <;>
  · simp only [half, Bool.false_eq_true, ite_false, ite_true, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, smul_eq_mul, star_mul', star_add, star_sub, hO i j]
    rw [show star (1 / 2 : ℂ) = 1 / 2 by simp]
    congr 2
    exact isRealMatrix_one i j

variable (n) in
/-- A pair of commuting real symmetric involutions. -/
structure Context where
  O₁ : Matrix n n ℂ
  O₂ : Matrix n n ℂ
  sq₁ : O₁ * O₁ = 1
  sq₂ : O₂ * O₂ = 1
  comm : Commute O₁ O₂
  symm₁ : O₁ᵀ = O₁
  symm₂ : O₂ᵀ = O₂
  real₁ : IsRealMatrix O₁
  real₂ : IsRealMatrix O₂

namespace Context

variable (C : Context n)

/-- The four outcomes `h(α, β) = ½(1 + αO₁) · ½(1 + βO₂)` of a context. -/
noncomputable def proj (a : Bool × Bool) : Matrix n n ℂ := half C.O₁ a.1 * half C.O₂ a.2

theorem half_commute (a b : Bool) : Commute (half C.O₁ a) (half C.O₂ b) :=
  commute_half_right (commute_half_right C.comm.symm a).symm b

theorem proj_mul_proj (a b : Bool × Bool) :
    C.proj a * C.proj b = (half C.O₁ a.1 * half C.O₁ b.1) * (half C.O₂ a.2 * half C.O₂ b.2) := by
  simp only [proj, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (half C.O₂ a.2), (C.half_commute b.1 a.2).symm.eq, Matrix.mul_assoc]

theorem isRealPVM : IsRealPVM C.proj where
  real a := (isRealMatrix_half C.real₁ a.1).mul (isRealMatrix_half C.real₂ a.2)
  symm a := by
    rw [proj, Matrix.transpose_mul, half_transpose C.symm₁, half_transpose C.symm₂]
    exact (C.half_commute a.1 a.2).symm.eq
  idem a := by rw [proj_mul_proj, half_mul_self C.sq₁, half_mul_self C.sq₂]; rfl
  orth a b hab := by
    rw [proj_mul_proj]
    by_cases h1 : a.1 = b.1
    · have h2 : a.2 ≠ b.2 := fun h2 => hab (Prod.ext h1 h2)
      rw [half_mul_half_of_ne C.sq₂ h2, Matrix.mul_zero]
    · rw [half_mul_half_of_ne C.sq₁ h1, Matrix.zero_mul]
  sum := by
    rw [Fintype.sum_prod_type]
    simp only [proj, ← Matrix.mul_sum, sum_half, Matrix.mul_one]

theorem proj_mul_O₁ (a : Bool × Bool) : C.proj a * C.O₁ = ((sgn a.1 : ℤ) : ℂ) • C.proj a := by
  rw [proj, Matrix.mul_assoc, ← (commute_half_right C.comm a.2).eq, ← Matrix.mul_assoc,
    half_mul_self_O C.sq₁, Matrix.smul_mul]

theorem proj_mul_O₂ (a : Bool × Bool) : C.proj a * C.O₂ = ((sgn a.2 : ℤ) : ℂ) • C.proj a := by
  rw [proj, Matrix.mul_assoc, half_mul_self_O C.sq₂, Matrix.mul_smul]

theorem O₁_mul_proj (a : Bool × Bool) : C.O₁ * C.proj a = ((sgn a.1 : ℤ) : ℂ) • C.proj a := by
  rw [proj, ← Matrix.mul_assoc, O_mul_half C.sq₁, Matrix.smul_mul]

theorem O₂_mul_proj (a : Bool × Bool) : C.O₂ * C.proj a = ((sgn a.2 : ℤ) : ℂ) • C.proj a := by
  rw [proj, ← Matrix.mul_assoc, (commute_half_right C.comm.symm a.1).eq, Matrix.mul_assoc,
    O_mul_half C.sq₂, Matrix.mul_smul]

end Context

end Context

/-! ## The Mermin–Peres square -/

/-- The nine observables `M i j` (row `i`, column `j`) as integer matrices in the
basis `|ab⟩ ↦ 2a + b`. -/
def Msq : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![![!![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
      !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0]],
    ![!![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1],
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]],
    ![!![0, 0, 1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, -1, 0, 0],
      !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
      !![0, 0, 0, -1; 0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0]]]

theorem Msq_sq : ∀ i j, Msq i j * Msq i j = 1 := by decide

theorem Msq_symm : ∀ i j, (Msq i j)ᵀ = Msq i j := by decide

theorem Msq_row_comm : ∀ i, Msq i 0 * Msq i 1 = Msq i 1 * Msq i 0 := by decide

theorem Msq_col_comm : ∀ j, Msq 0 j * Msq 1 j = Msq 1 j * Msq 0 j := by decide

/-- Every row multiplies to `+1`. -/
theorem Msq_row_prod : ∀ i, Msq i 2 = Msq i 0 * Msq i 1 := by decide

/-- The first two columns multiply to `+1`. -/
theorem Msq_col_prod_zero : Msq 2 0 = Msq 0 0 * Msq 1 0 := by decide

theorem Msq_col_prod_one : Msq 2 1 = Msq 0 1 * Msq 1 1 := by decide

/-- The last column multiplies to `-1`. -/
theorem Msq_col_prod_two : Msq 2 2 = -(Msq 0 2 * Msq 1 2) := by decide

/-- The observables as complex matrices. -/
noncomputable def Mc (i j : Fin 3) : Matrix (Fin 4) (Fin 4) ℂ := (Msq i j).map (Int.castRingHom ℂ)

theorem Mc_sq (i j : Fin 3) : Mc i j * Mc i j = 1 := by
  rw [Mc, ← Matrix.map_mul, Msq_sq, Matrix.map_one _ (map_zero _) (map_one _)]

theorem Mc_symm (i j : Fin 3) : (Mc i j)ᵀ = Mc i j := by
  rw [Mc, ← Matrix.transpose_map, Msq_symm]

theorem isRealMatrix_Mc (i j : Fin 3) : IsRealMatrix (Mc i j) := by
  intro x y; simp [Mc]

theorem Mc_row_prod (i : Fin 3) : Mc i 2 = Mc i 0 * Mc i 1 := by
  rw [Mc, Mc, Mc, ← Matrix.map_mul, Msq_row_prod]

/-- The column margins `+1, +1, -1`. -/
def colMargin : Fin 3 → ℤ := ![1, 1, -1]

theorem Mc_two_eq (j : Fin 3) : Mc 2 j = ((colMargin j : ℤ) : ℂ) • (Mc 0 j * Mc 1 j) := by
  fin_cases j
  · show Mc 2 0 = ((colMargin 0 : ℤ) : ℂ) • (Mc 0 0 * Mc 1 0)
    rw [Mc, Mc, Mc, ← Matrix.map_mul, Msq_col_prod_zero]
    simp [colMargin]
  · show Mc 2 1 = ((colMargin 1 : ℤ) : ℂ) • (Mc 0 1 * Mc 1 1)
    rw [Mc, Mc, Mc, ← Matrix.map_mul, Msq_col_prod_one]
    simp [colMargin]
  · show Mc 2 2 = ((colMargin 2 : ℤ) : ℂ) • (Mc 0 2 * Mc 1 2)
    rw [Mc, Mc, Mc, ← Matrix.map_mul, Msq_col_prod_two,
      Matrix.map_neg _ (fun a => map_neg (Int.castRingHom ℂ) a)]
    simp [colMargin]

/-- The context of row `i`. -/
noncomputable def rowCtx (i : Fin 3) : Context (Fin 4) where
  O₁ := Mc i 0
  O₂ := Mc i 1
  sq₁ := Mc_sq i 0
  sq₂ := Mc_sq i 1
  comm := by
    show Mc i 0 * Mc i 1 = Mc i 1 * Mc i 0
    rw [Mc, Mc, ← Matrix.map_mul, ← Matrix.map_mul, Msq_row_comm]
  symm₁ := Mc_symm i 0
  symm₂ := Mc_symm i 1
  real₁ := isRealMatrix_Mc i 0
  real₂ := isRealMatrix_Mc i 1

/-- The context of column `j`. -/
noncomputable def colCtx (j : Fin 3) : Context (Fin 4) where
  O₁ := Mc 0 j
  O₂ := Mc 1 j
  sq₁ := Mc_sq 0 j
  sq₂ := Mc_sq 1 j
  comm := by
    show Mc 0 j * Mc 1 j = Mc 1 j * Mc 0 j
    rw [Mc, Mc, ← Matrix.map_mul, ← Matrix.map_mul, Msq_col_comm]
  symm₁ := Mc_symm 0 j
  symm₂ := Mc_symm 1 j
  real₁ := isRealMatrix_Mc 0 j
  real₂ := isRealMatrix_Mc 1 j

/-- The six four-outcome measurements of `f272` (10.11): rows `0, 1, 2`, then
columns `3, 4, 5`. -/
noncomputable def ht (t : Fin 6) : Bool × Bool → Matrix (Fin 4) (Fin 4) ℂ :=
  Fin.addCases (m := 3) (n := 3) (fun i => (rowCtx i).proj) (fun j => (colCtx j).proj) t

theorem ht_row (i : Fin 3) : ht (Fin.castAdd 3 i) = (rowCtx i).proj := by
  rw [ht, Fin.addCases_left]

theorem ht_col (j : Fin 3) : ht (Fin.natAdd 3 j) = (colCtx j).proj := by
  rw [ht, Fin.addCases_right]

theorem isRealPVM_ht (t : Fin 6) : IsRealPVM (ht t) :=
  Fin.addCases (motive := fun t : Fin (3 + 3) => IsRealPVM (ht t))
    (fun i => by rw [ht_row]; exact (rowCtx i).isRealPVM)
    (fun j => by rw [ht_col]; exact (colCtx j).isRealPVM) t

/-! ## The parity obstruction -/

/-- The sign that row outcome `a` assigns to the observable in column `j`. -/
def rowSign (a : Bool × Bool) : Fin 3 → ℤ := ![sgn a.1, sgn a.2, sgn a.1 * sgn a.2]

/-- The sign that column outcome `b` assigns to the observable in row `i`. -/
def colSign (j : Fin 3) (b : Bool × Bool) : Fin 3 → ℤ :=
  ![sgn b.1, sgn b.2, colMargin j * sgn b.1 * sgn b.2]

theorem prod_rowSign (a : Bool × Bool) : ∏ j, rowSign a j = 1 := by
  rw [Fin.prod_univ_three]
  simp only [rowSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := sgn_mul_self a.1
  have h2 := sgn_mul_self a.2
  linear_combination (sgn a.2 * sgn a.2) * h1 + h2

theorem prod_colSign (j : Fin 3) (b : Bool × Bool) : ∏ i, colSign j b i = colMargin j := by
  rw [Fin.prod_univ_three]
  simp only [colSign, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 := sgn_mul_self b.1
  have h2 := sgn_mul_self b.2
  linear_combination (colMargin j * sgn b.2 * sgn b.2) * h1 + colMargin j * h2

theorem prod_colMargin : ∏ j, colMargin j = -1 := by
  rw [Fin.prod_univ_three]; rfl

theorem rowCtx_proj_mul_Mc (i j : Fin 3) (a : Bool × Bool) :
    (rowCtx i).proj a * Mc i j = ((rowSign a j : ℤ) : ℂ) • (rowCtx i).proj a := by
  fin_cases j
  · exact (rowCtx i).proj_mul_O₁ a
  · exact (rowCtx i).proj_mul_O₂ a
  · show (rowCtx i).proj a * Mc i 2 = _
    rw [Mc_row_prod, ← Matrix.mul_assoc]
    rw [show Mc i 0 = (rowCtx i).O₁ from rfl, show Mc i 1 = (rowCtx i).O₂ from rfl,
      (rowCtx i).proj_mul_O₁, Matrix.smul_mul, (rowCtx i).proj_mul_O₂, smul_smul]
    simp [rowSign]

theorem Mc_mul_colCtx_proj (i j : Fin 3) (b : Bool × Bool) :
    Mc i j * (colCtx j).proj b = ((colSign j b i : ℤ) : ℂ) • (colCtx j).proj b := by
  fin_cases i
  · exact (colCtx j).O₁_mul_proj b
  · exact (colCtx j).O₂_mul_proj b
  · show Mc 2 j * (colCtx j).proj b = ((colSign j b 2 : ℤ) : ℂ) • (colCtx j).proj b
    have key : (Mc 0 j * Mc 1 j) * (colCtx j).proj b =
        ((sgn b.1 * sgn b.2 : ℤ) : ℂ) • (colCtx j).proj b := by
      rw [Matrix.mul_assoc, show Mc 1 j = (colCtx j).O₂ from rfl, (colCtx j).O₂_mul_proj,
        Matrix.mul_smul, show Mc 0 j = (colCtx j).O₁ from rfl, (colCtx j).O₁_mul_proj, smul_smul]
      push_cast
      ring_nf
    rw [Mc_two_eq, Matrix.smul_mul, key, smul_smul]
    congr 1
    simp only [colSign, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    push_cast
    ring

/-- A row outcome and a column outcome with positive trace overlap agree on their
shared observable. -/
theorem rowSign_eq_colSign {i j : Fin 3} {a b : Bool × Bool}
    (h : 0 < ((rowCtx i).proj a * (colCtx j).proj b).trace) :
    rowSign a j = colSign j b i := by
  by_contra hne
  set E := (rowCtx i).proj a
  set F := (colCtx j).proj b
  have h1 : E * Mc i j * F = ((rowSign a j : ℤ) : ℂ) • (E * F) := by
    rw [rowCtx_proj_mul_Mc, Matrix.smul_mul]
  have h2 : E * Mc i j * F = ((colSign j b i : ℤ) : ℂ) • (E * F) := by
    rw [Matrix.mul_assoc, Mc_mul_colCtx_proj, Matrix.mul_smul]
  have h3 : (((rowSign a j - colSign j b i : ℤ) : ℂ)) • (E * F) = 0 := by
    rw [Int.cast_sub, sub_smul, ← h1, ← h2, sub_self]
  have hc : ((rowSign a j - colSign j b i : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr hne
  have hEF : E * F = 0 := (smul_eq_zero.mp h3).resolve_left hc
  rw [hEF] at h
  simp at h

/-- **`f272` Lemma 10.3 (parity obstruction).** No choice of one outcome from each
of the six measurements has strictly positive trace overlap between every two
chosen projections from distinct contexts. -/
theorem no_positive_selection :
    ¬ ∃ sel : Fin 6 → Bool × Bool, ∀ s t, s ≠ t →
      0 < (ht s (sel s) * ht t (sel t)).trace := by
  rintro ⟨sel, hsel⟩
  have hagree : ∀ i j : Fin 3, rowSign (sel (Fin.castAdd 3 i)) j =
      colSign j (sel (Fin.natAdd 3 j)) i := by
    intro i j
    have hne : Fin.castAdd 3 i ≠ Fin.natAdd 3 j := by
      simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
    have h := hsel _ _ hne
    rw [ht_row, ht_col] at h
    exact rowSign_eq_colSign h
  have hrows : ∏ i : Fin 3, ∏ j : Fin 3, rowSign (sel (Fin.castAdd 3 i)) j = 1 := by
    simp [prod_rowSign]
  have hcols : ∏ j : Fin 3, ∏ i : Fin 3, colSign j (sel (Fin.natAdd 3 j)) i = -1 := by
    simp only [prod_colSign, prod_colMargin]
  have heq : ∏ i : Fin 3, ∏ j : Fin 3, rowSign (sel (Fin.castAdd 3 i)) j =
      ∏ j : Fin 3, ∏ i : Fin 3, colSign j (sel (Fin.natAdd 3 j)) i := by
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => hagree i j
  rw [hrows, hcols] at heq
  exact absurd heq (by decide)

end MagicSquare
end PPTSquared
end OperatorSystem
end Graphplay
