/-
# Graphplay.OperatorSystem.BlockExpectation

**The block conditional expectation of a cell partition as an operator-system
equitable partition.**

For a partition `P` of the vertex set `Fin n` into cells, the matrices that
vanish between distinct cells form an operator system
`blockDiagonalSystem P` (in fact a `*`-subalgebra).  Cell dephasing
`Graphplay.Information.cellDephase P`, the pinching `ρ ↦ ∑ i, Π i * ρ * Π i`
by the cell indicator projections, is a unital completely positive map of
`M_n(ℂ)` onto it which fixes it pointwise.  Together with the inclusion it is a
UCP retraction of the complete operator system onto the block-diagonal one:
an `OperatorSystem.EquitablePartition` (`blockExpectationPartition`).

The map is a conditional expectation in the full sense: it is a bimodule map
over the block-diagonal matrices (`cellDephase_mul_mul`), and it is the map
whose entropy increase is `Information.vonNeumannEntropy_le_cellDephase`.
-/

import Graphplay.OperatorSystem
import Graphplay.Information

open scoped Matrix ComplexOrder

namespace Graphplay
namespace OperatorSystem

open Graphplay.Information

universe v

variable {n : ℕ} {G : WeightedGraph (Fin n)} {I : Type v} [Fintype I] [DecidableEq I]

/-- The operator system of matrices supported on the diagonal blocks of the
cell partition `P`. -/
def blockDiagonalSystem (P : Graphplay.EquitablePartition G I) : OperatorSystem n where
  carrier :=
    { carrier := {A | ∀ x y, P.cells x ≠ P.cells y → A x y = 0}
      add_mem' := fun {A B} hA hB x y h => by simp [hA x y h, hB x y h]
      zero_mem' := fun _ _ _ => rfl
      smul_mem' := fun c A hA x y h => by simp [hA x y h] }
  one_mem := fun x y h => Matrix.one_apply_ne fun hxy => h (congrArg P.cells hxy)
  star_closed := fun A hA x y h => by
    simp [Matrix.conjTranspose_apply, hA y x (Ne.symm h)]

theorem mem_blockDiagonalSystem {P : Graphplay.EquitablePartition G I}
    {A : Matrix (Fin n) (Fin n) ℂ} :
    A ∈ blockDiagonalSystem P ↔ ∀ x y, P.cells x ≠ P.cells y → A x y = 0 :=
  Iff.rfl

/-- Cell dephasing lands in the block-diagonal operator system. -/
theorem cellDephase_mem (P : Graphplay.EquitablePartition G I)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : cellDephase P ρ ∈ blockDiagonalSystem P := by
  intro x y h
  rw [cellDephase_apply, ite_eq_right h]

/-- Cell dephasing fixes exactly the block-diagonal matrices. -/
theorem cellDephase_eq_self_iff (P : Graphplay.EquitablePartition G I)
    (A : Matrix (Fin n) (Fin n) ℂ) : cellDephase P A = A ↔ A ∈ blockDiagonalSystem P := by
  constructor
  · intro h
    rw [← h]
    exact cellDephase_mem P A
  · intro hA
    ext x y
    rw [cellDephase_apply]
    by_cases h : P.cells x = P.cells y
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, hA x y h]

/-- Cell dephasing is a bimodule map over the block-diagonal matrices. -/
theorem cellDephase_mul_mul (P : Graphplay.EquitablePartition G I)
    {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ blockDiagonalSystem P)
    (hB : B ∈ blockDiagonalSystem P) (X : Matrix (Fin n) (Fin n) ℂ) :
    cellDephase P (A * X * B) = A * cellDephase P X * B := by
  ext x y
  rw [cellDephase_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, cellDephase_apply]
  by_cases h : P.cells x = P.cells y
  · rw [ite_eq_left h]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : P.cells b = P.cells y
    · congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : P.cells x = P.cells a
      · rw [ite_eq_left (ha.symm.trans (h.trans hb.symm))]
      · rw [hA x a ha, zero_mul, zero_mul]
    · rw [hB b y hb, mul_zero, mul_zero]
  · rw [ite_eq_right h]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : P.cells b = P.cells y
    · rw [Finset.sum_eq_zero, zero_mul]
      intro a _
      by_cases ha : P.cells x = P.cells a
      · rw [ite_eq_right fun hab => h (ha.trans (hab.trans hb)), mul_zero]
      · rw [hA x a ha, zero_mul]
    · rw [hB b y hb, mul_zero]

/-- Cell dephasing as a linear map. -/
noncomputable def cellDephaseLin (P : Graphplay.EquitablePartition G I) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ where
  toFun := cellDephase P
  map_add' A B := by
    ext x y
    simp only [cellDephase_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [cellDephase_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

@[simp] theorem cellDephaseLin_apply (P : Graphplay.EquitablePartition G I)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : cellDephaseLin P ρ = cellDephase P ρ :=
  rfl

/-- The Choi matrix of cell dephasing is a sum of rank-one projections, one for
each cell. -/
theorem choiMatrix_cellDephaseLin (P : Graphplay.EquitablePartition G I) :
    choiMatrix (cellDephaseLin P) =
      ∑ i : I, Matrix.vecMulVec
        (fun p : Fin n × Fin n => if p.1 = p.2 ∧ P.cells p.1 = i then (1 : ℂ) else 0)
        (star fun p : Fin n × Fin n => if p.1 = p.2 ∧ P.cells p.1 = i then (1 : ℂ) else 0) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  rw [Matrix.sum_apply]
  change cellDephase P (Matrix.single a b (1 : ℂ)) x y = _
  rw [cellDephase_apply]
  simp only [Matrix.vecMulVec_apply, Pi.star_apply]
  by_cases hax : a = x
  · subst hax
    by_cases hby : b = y
    · subst hby
      by_cases h : P.cells a = P.cells b
      · rw [ite_eq_left h, Finset.sum_eq_single (P.cells a)]
        · simp [h]
        · intro i _ hi
          simp [Ne.symm hi]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right h]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : P.cells a = i
        · have : P.cells b ≠ i := fun hb => h (hi.trans hb.symm)
          simp [this]
        · simp [hi]
    · have h0 : Matrix.single a b (1 : ℂ) a y = 0 := by
        simp [hby]
      simp [hby]
  · have h0 : Matrix.single a b (1 : ℂ) x y = 0 := by
      simp [hax]
    simp [hax]

/-- Cell dephasing is completely positive. -/
theorem isCompletelyPositive_cellDephaseLin (P : Graphplay.EquitablePartition G I) :
    IsCompletelyPositive (cellDephaseLin P) := by
  rw [isCompletelyPositive_iff_choi_posSemidef, choiMatrix_cellDephaseLin]
  exact Matrix.posSemidef_sum _ fun i _ => Matrix.posSemidef_vecMulVec_self_star _

/-- **The block conditional expectation** `M_n(ℂ) → blockDiagonalSystem P`:
cell dephasing as a unital completely positive map. -/
noncomputable def blockExpectation (P : Graphplay.EquitablePartition G I) :
    UCPMap (OperatorSystem.complete n) (blockDiagonalSystem P) where
  toLinearMap := cellDephaseLin P
  map_mem A _ := cellDephase_mem P A
  map_one := (cellDephase_eq_self_iff P 1).mpr (blockDiagonalSystem P).one_mem
  is_cp := isCompletelyPositive_cellDephaseLin P

/-- The inclusion of the block-diagonal operator system into `M_n(ℂ)`. -/
noncomputable def blockInclusion (P : Graphplay.EquitablePartition G I) :
    UCPMap (blockDiagonalSystem P) (OperatorSystem.complete n) where
  toLinearMap := LinearMap.id
  map_mem _ _ := Submodule.mem_top
  map_one := rfl
  is_cp := (UCPMap.id (OperatorSystem.complete n)).is_cp

/-- **Cell dephasing is an operator-system equitable partition.**  The block
conditional expectation retracts the complete operator system onto the
block-diagonal system of the cell partition, with section the inclusion. -/
noncomputable def blockExpectationPartition (P : Graphplay.EquitablePartition G I) :
    OperatorSystem.EquitablePartition (OperatorSystem.complete n) (blockDiagonalSystem P) where
  retract := blockExpectation P
  section_ := blockInclusion P
  retract_section A hA := (cellDephase_eq_self_iff P A).mpr hA

/-- The retraction of `blockExpectationPartition` is cell dephasing. -/
theorem blockExpectationPartition_retract_apply (P : Graphplay.EquitablePartition G I)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    (blockExpectationPartition P).retract.toLinearMap ρ = cellDephase P ρ :=
  rfl

/-- The block conditional expectation is idempotent. -/
theorem cellDephase_cellDephase (P : Graphplay.EquitablePartition G I)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : cellDephase P (cellDephase P ρ) = cellDephase P ρ :=
  (cellDephase_eq_self_iff P _).mpr (cellDephase_mem P ρ)

/-- The retraction is proper as soon as two vertices lie in distinct cells:
the block-diagonal system then omits a matrix unit, so the block conditional
expectation is not the identity retraction. -/
theorem single_notMem_blockDiagonalSystem (P : Graphplay.EquitablePartition G I)
    {x y : Fin n} (h : P.cells x ≠ P.cells y) :
    Matrix.single x y (1 : ℂ) ∉ blockDiagonalSystem P := fun hmem => by
  have := hmem x y h
  simp at this

/-- The walk generator of an equitable partition is fixed by the block
conditional expectation exactly when no edge joins distinct cells. -/
theorem cellDephase_adj_eq_iff (P : Graphplay.EquitablePartition G I) :
    cellDephase P G.adj = G.adj ↔ ∀ x y, P.cells x ≠ P.cells y → G.adj x y = 0 :=
  cellDephase_eq_self_iff P G.adj

end OperatorSystem
end Graphplay
