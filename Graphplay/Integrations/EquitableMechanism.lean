/-
# Graphplay.Integrations.EquitableMechanism

**Block-constant part and residual of a matrix, and low-rank correction of the
residual.**

For a cell labelling `cell : Fin n → Fin r` and a block matrix `B`, a matrix `A`
splits as `A = equitablePart B cell + residual A B cell`, where the first summand
is constant on pairs of cells.

* `residual_eq_zero_iff_block`: the residual vanishes exactly when `A` is
  block-constant.
* `exists_lowRank_correction`: when the residual is real symmetric with
  eigenvalues `λ`, there is a correction `Rk` of rank at most `k` with
  `‖A − (equitablePart B cell + Rk)‖_F² = diagTailSq λ k`, the least sum of
  squares of `λ` outside an index set of size at most `k`.  The correction is the
  spectral truncation; no optimality among all rank-`k` matrices is claimed.
* `rank_le_of_eq_equitablePart_add`: if `A = equitablePart B cell + R` then
  `rank A ≤ r + rank R`, so an exact decomposition needs `r + k ≥ rank A`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Graphplay.Integrations.AttentionComplexity

open scoped BigOperators Matrix

namespace Graphplay
namespace EquitableMechanism

/-! ## Block-constant part and residual -/

variable {n r k : ℕ}

/-- The **block-constant part** induced by a cell labelling `cell : Fin n → Fin r`
and a block matrix `B`: `A_eq i j = B (cell i) (cell j)`. -/
def equitablePart (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => B (cell i) (cell j)

/-- The **residual** `A − equitablePart B cell`. -/
def residual (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (cell : Fin n → Fin r) : Matrix (Fin n) (Fin n) ℝ :=
  A - equitablePart B cell

/-- `equitablePart B cell + residual A B cell = A`. -/
theorem residual_add_equitable (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r) :
    equitablePart B cell + residual A B cell = A := by
  unfold residual
  abel

/-- The residual is `0` exactly when `A` is block-constant on the cells, which is
the hypothesis of `AttentionComplexity.blockAttentionApply_eq_fullAttentionApply`. -/
theorem residual_eq_zero_iff_block (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r) :
    residual A B cell = 0 ↔ ∀ i j, A i j = B (cell i) (cell j) := by
  unfold residual
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero] at this
    exact this
  · intro h
    ext i j
    simp only [Matrix.sub_apply, Matrix.zero_apply, sub_eq_zero]
    exact h i j

/-- The residual of a symmetric matrix against a symmetric block matrix is
symmetric, which is the hypothesis of `exists_lowRank_correction`. -/
theorem residual_isHermitian {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin r) (Fin r) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (cell : Fin n → Fin r) : (residual A B cell).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  have h1 : A j i = A i j := by simpa using hA.apply i j
  have h2 : B (cell j) (cell i) = B (cell i) (cell j) := by
    simpa using hB.apply (cell i) (cell j)
  show star (A j i - B (cell j) (cell i)) = A i j - B (cell i) (cell j)
  rw [h1, h2]
  exact star_trivial _

/-! ## Squared Frobenius norm and diagonal truncation -/

/-- The squared Frobenius norm `∑ᵢⱼ (R i j)²` of a real matrix. -/
def frobNormSq (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i, ∑ j, (R i j) ^ 2

/-- `frobNormSq` is nonnegative. -/
theorem frobNormSq_nonneg (R : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNormSq R := by
  unfold frobNormSq
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- **Diagonal truncation**: keep the diagonal entries at positions in `keep`,
zero the rest. -/
def diagTrunc (w : Fin n → ℝ) (keep : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i ∈ keep then w i else 0)

/-- `(diagTrunc w keep).rank ≤ keep.card`. -/
theorem diagTrunc_rank_le (w : Fin n → ℝ) (keep : Finset (Fin n)) :
    (diagTrunc w keep).rank ≤ keep.card := by
  unfold diagTrunc
  rw [Matrix.rank_diagonal]
  -- card {i // (if i ∈ keep then w i else 0) ≠ 0} ≤ keep.card
  rw [Fintype.card_subtype]
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
    ite_eq_right_iff, not_forall] at hi
  exact hi.1

/-- `‖diagonal w − diagTrunc w keep‖_F² = ∑_{i∉keep} (w i)²`. -/
theorem frobNormSq_diag_sub_diagTrunc (w : Fin n → ℝ) (keep : Finset (Fin n)) :
    frobNormSq (Matrix.diagonal w - diagTrunc w keep)
      = ∑ i ∈ keepᶜ, (w i) ^ 2 := by
  unfold frobNormSq diagTrunc
  have hentry : ∀ i j : Fin n,
      (Matrix.diagonal w - Matrix.diagonal (fun i => if i ∈ keep then w i else 0)) i j
        = if i = j then (if i ∈ keep then 0 else w i) else 0 := by
    intro i j
    rw [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
    split_ifs with h hk
    · subst h; simp
    · subst h; simp
    · ring
  simp_rw [hentry]
  -- ∑ i, ∑ j, (if i = j then (if i ∈ keep then 0 else w i) else 0)^2
  have : ∀ i : Fin n, (∑ j : Fin n,
      ((if i = j then (if i ∈ keep then 0 else w i) else 0) : ℝ) ^ 2)
        = (if i ∈ keep then 0 else w i) ^ 2 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [ite_eq_right (Ne.symm hj)]; ring
    · intro h; exact absurd (Finset.mem_univ i) h
  simp_rw [this]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ keep)
      (fun i => (if i ∈ keep then (0:ℝ) else w i) ^ 2)]
  have hk : ∑ i ∈ Finset.univ.filter (fun i => i ∈ keep),
      (if i ∈ keep then (0:ℝ) else w i) ^ 2 = 0 := by
    apply Finset.sum_eq_zero; intro i hi
    simp only [Finset.mem_filter] at hi; simp [hi.2]
  have hfiltercompl : Finset.univ.filter (fun i => ¬ i ∈ keep) = keepᶜ := by
    ext i; simp [Finset.mem_compl]
  have hnk : ∑ i ∈ Finset.univ.filter (fun i => ¬ i ∈ keep),
      (if i ∈ keep then (0:ℝ) else w i) ^ 2 = ∑ i ∈ keepᶜ, (w i) ^ 2 := by
    rw [hfiltercompl]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_compl] at hi
    simp [hi]
  rw [hk, hnk, zero_add]

/-- The least value of `∑_{i∉keep} (w i)²` over index sets `keep` of size at most
`k`: the sum of the `n − k` smallest squares of `w`. -/
noncomputable def diagTailSq (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ⨅ keep : {S : Finset (Fin n) // S.card ≤ k}, ∑ i ∈ (keep.1)ᶜ, (w i) ^ 2

/-- The minimum defining `diagTailSq w k` is attained by a diagonal truncation of
rank at most `k`, and every index set of size at most `k` gives an error at least
`diagTailSq w k`. -/
theorem diagTailSq_attained (w : Fin n → ℝ) (k : ℕ) :
    (∃ keep : Finset (Fin n), keep.card ≤ k ∧
      (diagTrunc w keep).rank ≤ k ∧
      frobNormSq (Matrix.diagonal w - diagTrunc w keep) = diagTailSq w k) ∧
    (∀ keep : Finset (Fin n), keep.card ≤ k →
      diagTailSq w k ≤ frobNormSq (Matrix.diagonal w - diagTrunc w keep)) := by
  -- The objective over the (finite, nonempty) type of size-≤k sets attains its inf.
  have hfin : Finite {S : Finset (Fin n) // S.card ≤ k} := by
    apply Finite.of_injective (fun x => x.1)
    intro a b h; exact Subtype.ext h
  have hne : Nonempty {S : Finset (Fin n) // S.card ≤ k} :=
    ⟨⟨∅, by simp⟩⟩
  set f : {S : Finset (Fin n) // S.card ≤ k} → ℝ :=
    fun keep => ∑ i ∈ (keep.1)ᶜ, (w i) ^ 2 with hf
  obtain ⟨best, hbest⟩ := Finite.exists_min f
  have hbdd : BddBelow (Set.range f) := Finite.bddBelow_range f
  have hinf : diagTailSq w k = ⨅ keep, f keep := rfl
  constructor
  · refine ⟨best.1, best.2, ?_, ?_⟩
    · exact (diagTrunc_rank_le w best.1).trans best.2
    · rw [frobNormSq_diag_sub_diagTrunc, hinf]
      apply le_antisymm
      · exact le_ciInf (fun keep => hbest keep)
      · exact ciInf_le hbdd best
  · intro keep hkeep
    rw [frobNormSq_diag_sub_diagTrunc, hinf]
    exact ciInf_le hbdd ⟨keep, hkeep⟩

/-- `frobNormSq M = trace (Mᵀ * M)`. -/
theorem frobNormSq_eq_trace (M : Matrix (Fin n) (Fin n) ℝ) :
    frobNormSq M = Matrix.trace (Mᵀ * M) := by
  unfold frobNormSq
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  -- trace (Mᵀ M) = ∑ i ∑ j (M j i) * (M j i) = ∑ i ∑ j (M j i)²
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- **Orthogonal invariance.**  If `Uᵀ * U = 1` then
`frobNormSq (U * M * Uᵀ) = frobNormSq M`. -/
theorem frobNormSq_conj_unitary (M U : Matrix (Fin n) (Fin n) ℝ)
    (hU : Uᵀ * U = 1) :
    frobNormSq (U * M * Uᵀ) = frobNormSq M := by
  rw [frobNormSq_eq_trace, frobNormSq_eq_trace]
  -- (U M Uᵀ)ᵀ * (U M Uᵀ) = U * (Mᵀ * ((Uᵀ * U) * (M * Uᵀ))), which on `Uᵀ U = 1`
  -- collapses to U * (Mᵀ * (M * Uᵀ)).
  have hprod : (U * M * Uᵀ)ᵀ * (U * M * Uᵀ)
      = U * (Mᵀ * (M * Uᵀ)) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    -- Right-associate everything, then cancel the central Uᵀ * U = 1.
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U (M * Uᵀ), hU, Matrix.one_mul]
  rw [hprod]
  -- trace (U * (Mᵀ * (M * Uᵀ))) = trace ((Mᵀ * (M * Uᵀ)) * U) = trace (Mᵀ * M).
  rw [Matrix.trace_mul_comm]
  -- (Mᵀ * (M * Uᵀ)) * U = Mᵀ * (M * (Uᵀ * U)) = Mᵀ * M.
  simp only [Matrix.mul_assoc]
  rw [hU, Matrix.mul_one]

/-! ## Low-rank correction of a symmetric residual -/

/-- **Spectral truncation.**  For a real symmetric `R` with eigenvector matrix `U`
and eigenvalues `λ`, the matrix `Rk = U · diagTrunc λ keep · Uᵀ` has rank at most
`keep.card` and `‖R − Rk‖_F² = ‖diagonal λ − diagTrunc λ keep‖_F²`. -/
theorem hermitian_diagTrunc_reduction {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (hHerm : R.IsHermitian) (k : ℕ) (keep : Finset (Fin n)) (hcard : keep.card ≤ k) :
    ∃ Rk : Matrix (Fin n) (Fin n) ℝ, Rk.rank ≤ k ∧
      frobNormSq (R - Rk)
        = frobNormSq (Matrix.diagonal hHerm.eigenvalues
            - diagTrunc hHerm.eigenvalues keep) := by
  set U : Matrix (Fin n) (Fin n) ℝ :=
    (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hUdef
  set w : Fin n → ℝ := hHerm.eigenvalues with hwdef
  -- `U` is orthogonal: `Uᵀ U = 1` (over ℝ, `star U = Uᵀ`).
  have hstar : star U * U = 1 := Matrix.UnitaryGroup.star_mul_self hHerm.eigenvectorUnitary
  have hUT : Uᵀ * U = 1 := by
    rwa [show (Uᵀ : Matrix (Fin n) (Fin n) ℝ) = star U from
      (Matrix.conjTranspose_eq_transpose_of_trivial U).symm]
  have hdetU : IsUnit U.det := Matrix.UnitaryGroup.det_isUnit hHerm.eigenvectorUnitary
  -- Spectral theorem in real form: `R = U · diag w · Uᵀ`.
  have hspec : R = U * Matrix.diagonal w * Uᵀ := by
    have h := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [RCLike.ofReal_real_eq_id, Function.id_comp] at h
    rw [show (star U : Matrix (Fin n) (Fin n) ℝ) = Uᵀ from
      Matrix.conjTranspose_eq_transpose_of_trivial U] at h
    exact h
  refine ⟨U * diagTrunc w keep * Uᵀ, ?_, ?_⟩
  · -- rank invariance under the unit-det conjugation.
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by rwa [Matrix.det_transpose]),
        Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdetU]
    exact (diagTrunc_rank_le w keep).trans hcard
  · -- factor the conjugation out of the difference, then unitary invariance.
    have hdiff : R - U * diagTrunc w keep * Uᵀ
        = U * (Matrix.diagonal w - diagTrunc w keep) * Uᵀ := by
      rw [hspec, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    exact frobNormSq_conj_unitary _ U hUT

/-- **Low-rank correction of the residual.**  If the residual of `A` against the
block-constant part is real symmetric with eigenvalues `λ`, there is a correction
`Rk` of rank at most `k` whose squared Frobenius error is `diagTailSq λ k`. -/
theorem exists_lowRank_correction (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r) (k : ℕ)
    (hHerm : (residual A B cell).IsHermitian) :
    ∃ Rk : Matrix (Fin n) (Fin n) ℝ, Rk.rank ≤ k ∧
      frobNormSq (A - (equitablePart B cell + Rk)) = diagTailSq hHerm.eigenvalues k := by
  obtain ⟨⟨keep, hcard, _, herrd⟩, _⟩ := diagTailSq_attained hHerm.eigenvalues k
  obtain ⟨Rk, hrank, hfrob⟩ :=
    hermitian_diagTrunc_reduction (residual A B cell) hHerm k keep hcard
  refine ⟨Rk, hrank, ?_⟩
  have hrw : A - (equitablePart B cell + Rk) = residual A B cell - Rk := by
    unfold residual; abel
  rw [hrw, hfrob, herrd]

/-! ## Rank lower bound for exact decompositions -/

/-- **Matrix rank is subadditive**: `rank (X + Y) ≤ rank X + rank Y`. -/
theorem matrix_rank_add_le (X Y : Matrix (Fin n) (Fin n) ℝ) :
    (X + Y).rank ≤ X.rank + Y.rank := by
  -- `rank` of a matrix is `finrank` of the range of its `mulVecLin`.
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  -- `range (f + g) ≤ range f ⊔ range g`, then `finrank` is monotone and subadditive on `⊔`.
  refine le_trans (Submodule.finrank_mono (LinearMap.range_add_le _ _)) ?_
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- The block-constant part is the submatrix `B.submatrix cell cell`, so its rank
is at most `r`. -/
theorem equitablePart_rank_le (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r) :
    (equitablePart B cell).rank ≤ r := by
  have hsub : equitablePart B cell = B.submatrix cell cell := by
    funext i j; rfl
  rw [hsub]
  exact (B.rank_submatrix_le cell cell).trans B.rank_le_width

/-- If `A = equitablePart B cell + R` with `rank R ≤ k`, then `rank A ≤ r + k`:
an exact decomposition into a block-constant part on `r` cells and a correction
of rank `k` requires `r + k ≥ rank A`. -/
theorem rank_le_of_eq_equitablePart_add (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r)
    (R : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (hdecomp : A = equitablePart B cell + R) (hR : R.rank ≤ k) :
    A.rank ≤ r + k := by
  calc A.rank = (equitablePart B cell + R).rank := by rw [hdecomp]
    _ ≤ (equitablePart B cell).rank + R.rank := matrix_rank_add_le _ _
    _ ≤ r + k := add_le_add (equitablePart_rank_le B cell) hR

end EquitableMechanism
end Graphplay
