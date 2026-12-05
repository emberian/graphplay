/-
# Graphplay.Integrations.AttentionComplexity

**Block-constant attention applied through cell sums.**

For `n` tokens with value vectors `V : Fin n → Fin d → ℝ`, the dense attention
apply is `out[i] = ∑_j A[i][j] · V[j]`.  When the score matrix is constant on
pairs of cells, `A[i][j] = B[cell i][cell j]` for a labelling
`cell : Fin n → Fin r`, the same output is obtained from the `r` cell sums of
`V` and an `r`-term contraction per token.

* `blockAttentionApply_eq_fullAttentionApply`: the cell-sum apply equals the
  dense apply for block-constant `A`.
* `blockGrad_adjoint`: `blockGrad` is the transpose of the parameter tying
  `B ↦ (B[cell i][cell j])`, so it is the gradient with respect to the tied
  block parameters of any loss whose gradient with respect to `A` is `gradA`.

The approximate case, where `A` is block-constant only up to `ε`, is in
`Graphplay.Integrations.EpsEquitable`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Graphplay.Equitable

open scoped BigOperators

namespace Graphplay
namespace AttentionComplexity

variable {n r d : ℕ}

/-! ## 1. The two apply maps -/

/-- The **dense attention apply**: `out[i][e] = ∑_j A[i][j] · V[j][e]`. -/
def fullAttentionApply (A : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i e => ∑ j, A i j * V j e

/-- The **cell sum** of the value matrix:
`cellSum[c][e] = ∑_{j : cell j = c} V[j][e]`. -/
def cellSum (cell : Fin n → Fin r) (V : Fin n → Fin d → ℝ) : Fin r → Fin d → ℝ :=
  fun c e => ∑ j, if cell j = c then V j e else 0

/-- The **block attention apply**:
`out[i][e] = ∑_c B[cell i][c] · cellSum[c][e]`.  The `n × n` matrix is never
formed. -/
def blockAttentionApply (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r)
    (V : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  let cs := cellSum cell V
  fun i e => ∑ c, B (cell i) c * cs c e

/-! ## 2. The block apply equals the dense apply -/

/-- If `A i j = B (cell i) (cell j)` for all `i, j`, then
`blockAttentionApply B cell V = fullAttentionApply A V`: grouping the sum over
`j` by the cell of `j`, the coefficient `B (cell i) c` is constant on each fiber
and factors out, leaving `cellSum cell V c e`. -/
theorem blockAttentionApply_eq_fullAttentionApply
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (cell : Fin n → Fin r) (V : Fin n → Fin d → ℝ)
    (hblock : ∀ i j, A i j = B (cell i) (cell j)) :
    blockAttentionApply B cell V = fullAttentionApply A V := by
  funext i e
  unfold blockAttentionApply fullAttentionApply cellSum
  -- Naive sum over tokens `j`, rewritten via the block hypothesis.
  have hA : (∑ j, A i j * V j e) = ∑ j, B (cell i) (cell j) * V j e := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hblock i j]
  rw [hA]
  -- Regroup the token-sum over the fibers of `cell` (each `j` maps to `cell j`).
  rw [← Finset.sum_fiberwise_of_maps_to
        (g := cell) (t := (Finset.univ : Finset (Fin r)))
        (fun j _ => Finset.mem_univ (cell j))]
  -- Inner sum over a fiber `{j | cell j = c}`: pull out the constant block `B (cell i) c`.
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  -- On the fiber, `cell j = c`, so `B (cell i) (cell j) = B (cell i) c`; off it the
  -- guard `if cell j = c` is `0`.  Match the two sums termwise over all `j`.
  rw [show (∑ c2 ∈ Finset.univ.filter (fun j => cell j = c),
            B (cell i) (cell c2) * V c2 e)
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = c), B (cell i) c * V j e from ?_]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : cell j = c
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]

/-! ## 3. The gradient with respect to tied block parameters -/

/-- The **block gradient**: the sum of an upstream gradient `gradA` over each
block, `blockGrad[c][c'] = ∑_{cell i = c, cell j = c'} gradA[i][j]`. -/
def blockGrad (cell : Fin n → Fin r) (gradA : Fin n → Fin n → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun c c' => ∑ i, ∑ j, if cell i = c ∧ cell j = c' then gradA i j else 0

/-- **`blockGrad` is the transpose of the parameter tying.**  Pairing `gradA`
with the tied matrix `(B (cell i) (cell j))` equals pairing `blockGrad cell gradA`
with `B`.  Hence, if a loss has differential `dA ↦ ∑ᵢⱼ gradA i j · dA i j` at the
tied matrix, its differential in the block parameters is
`dB ↦ ∑_{c,c'} blockGrad cell gradA c c' · dB c c'`. -/
theorem blockGrad_adjoint (cell : Fin n → Fin r) (gradA : Fin n → Fin n → ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) :
    ∑ c, ∑ c', blockGrad cell gradA c c' * B c c'
      = ∑ i, ∑ j, gradA i j * B (cell i) (cell j) := by
  let F : Fin r → Fin r → Fin n → Fin n → ℝ :=
    fun c c' i j => (if cell i = c ∧ cell j = c' then gradA i j else 0) * B c c'
  have key : ∀ i j, ∑ c, ∑ c', F c c' i j = gradA i j * B (cell i) (cell j) := by
    intro i j
    rw [Finset.sum_eq_single (cell i)]
    · rw [Finset.sum_eq_single (cell j)]
      · show (if cell i = cell i ∧ cell j = cell j then gradA i j else 0)
            * B (cell i) (cell j) = _
        rw [ite_eq_left ⟨rfl, rfl⟩]
      · intro c' _ hc'
        show (if cell i = cell i ∧ cell j = c' then gradA i j else 0) * B (cell i) c' = 0
        rw [ite_eq_right (fun h => hc' h.2.symm), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c _ hc
      refine Finset.sum_eq_zero (fun c' _ => ?_)
      show (if cell i = c ∧ cell j = c' then gradA i j else 0) * B c c' = 0
      rw [ite_eq_right (fun h => hc h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ∑ c, ∑ c', blockGrad cell gradA c c' * B c c'
      = ∑ c, ∑ c', ∑ i, ∑ j, F c c' i j := by
        simp only [blockGrad, F, Finset.sum_mul]
    _ = ∑ c, ∑ i, ∑ c', ∑ j, F c c' i j :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_comm)
    _ = ∑ i, ∑ c, ∑ c', ∑ j, F c c' i j := Finset.sum_comm
    _ = ∑ i, ∑ c, ∑ j, ∑ c', F c c' i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ i, ∑ j, ∑ c, ∑ c', F c c' i j :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, gradA i j * B (cell i) (cell j) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))

end AttentionComplexity
end Graphplay
