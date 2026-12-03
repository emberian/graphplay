/-
# Graphplay.Integrations.EpsIntertwiner

**Perturbed intertwining calculus and Davis–Kahan eigenspace stability.**

An equitable partition is an exact intertwining `A * B = B * Q` of a host
operator `A` with its quotient `Q` through the cell embedding `B`.  A learned
operator only intertwines approximately; the defect is measured by the
**intertwining residual**

  `residual A B Q = A * B - B * Q`,     `‖residual A B Q‖ ≤ ε`

in the L²-operator norm.  This file propagates the residual through the
functional calculus and through the spectral decomposition of the host.

* **Algebra** (`residual_add`, `residual_smul`, `residual_mul`,
  `norm_residual_pow_le`, `norm_residual_polynomial_le`): the residual is
  linear, obeys the Leibniz rule
  `residual (A A') B (Q Q') = A · residual A' B Q' + residual A B Q · Q'`,
  and hence `‖A^k B − B Q^k‖ ≤ k · M^(k-1) · ε` when `‖A‖, ‖Q‖ ≤ M`.

* **Resolvents** (`norm_residual_resolvent_le`): the second resolvent identity
  `R_A B − B R_Q = R_A (A B − B Q) R_Q` gives
  `‖R_A(z) B − B R_Q(z)‖ ≤ ‖R_A(z)‖ · ‖R_Q(z)‖ · ε`.

* **Semigroups** (`norm_residual_exp_smul_le`, `norm_residual_evolve_le`):
  summing the power bounds along the exponential series,
  `‖exp(z A) B − B exp(z Q)‖ ≤ ‖z‖ · exp(‖z‖ · max ‖A‖ ‖Q‖) · ε`; for Hermitian
  generators and `z = -i t` the unitary flanks remove the exponential factor,
  `‖e^{-itH} B − B e^{-itK}‖ ≤ |t| · ε`.

* **Davis–Kahan** (`davisKahan_spectralProj_le`, `davisKahan_lift_le`): if
  `(q, μ)` is an eigenpair of `Q`, the component of the lifted vector `B q` in
  the spectral subspace of the Hermitian host `A` belonging to eigenvalues at
  distance `≥ δ` from `μ` has norm at most `‖residual A B Q *ᵥ q‖ / δ ≤ ε ‖q‖ / δ`.

* **Transport** (`pst_stability`, `mixing_stability`): quotient perfect state
  transfer at time `τ` survives in the host between the embedded cell states
  with fidelity amplitude `≥ 1 − |τ| ε`, and all cell-to-cell transition
  probabilities move by at most `2 |τ| ε`.

* **Attention** (`softmaxRow_l1_sub_softmaxBlock_le`, `fullTraj_sub_blockTraj_le`):
  `ε`-block logits give softmax attention rows within `ε` of the block template
  in `ℓ^1`, and the `L`-layer residual stream driven by the dense attention
  stays within `L · 2^(L-1) · ε · C` of the stream driven by the block
  attention, uniformly in the sequence length.

All matrix norms are the L²-operator norm.
-/

import Graphplay.PST
import Graphplay.Integrations.EpsDynamics
import Graphplay.Integrations.EpsSpectral
import Graphplay.Integrations.EpsSoftmax
import Graphplay.Integrations.EpsEquitable

open scoped Matrix Matrix.Norms.L2Operator
open WithLp

namespace Graphplay
namespace EpsIntertwiner

universe u v

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]

/-! ## 1. The intertwining residual and its algebra -/

/-- The **intertwining residual** `A * B - B * Q` of a host operator `A` and a
quotient operator `Q` through the embedding `B`. -/
def residual (A : Matrix V V ℂ) (B : Matrix V I ℂ) (Q : Matrix I I ℂ) : Matrix V I ℂ :=
  A * B - B * Q

omit [DecidableEq V] [DecidableEq I] in
theorem residual_eq_zero_iff {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ} :
    residual A B Q = 0 ↔ A * B = B * Q :=
  sub_eq_zero

@[simp] theorem residual_one (B : Matrix V I ℂ) : residual 1 B 1 = 0 := by
  simp [residual]

omit [DecidableEq V] [DecidableEq I] in
theorem residual_add (A A' : Matrix V V ℂ) (B : Matrix V I ℂ) (Q Q' : Matrix I I ℂ) :
    residual (A + A') B (Q + Q') = residual A B Q + residual A' B Q' := by
  simp only [residual, Matrix.add_mul, Matrix.mul_add]
  abel

omit [DecidableEq V] [DecidableEq I] in
theorem residual_sub (A A' : Matrix V V ℂ) (B : Matrix V I ℂ) (Q Q' : Matrix I I ℂ) :
    residual (A - A') B (Q - Q') = residual A B Q - residual A' B Q' := by
  simp only [residual, Matrix.sub_mul, Matrix.mul_sub]
  abel

omit [DecidableEq V] [DecidableEq I] in
theorem residual_smul (c : ℂ) (A : Matrix V V ℂ) (B : Matrix V I ℂ) (Q : Matrix I I ℂ) :
    residual (c • A) B (c • Q) = c • residual A B Q := by
  simp only [residual, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

omit [DecidableEq V] [DecidableEq I] in
/-- **Leibniz rule** for the intertwining residual. -/
theorem residual_mul (A A' : Matrix V V ℂ) (B : Matrix V I ℂ) (Q Q' : Matrix I I ℂ) :
    residual (A * A') B (Q * Q') = A * residual A' B Q' + residual A B Q * Q' := by
  simp only [residual, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  abel

omit [DecidableEq V] [DecidableEq I] in
theorem residual_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix V V ℂ) (B : Matrix V I ℂ)
    (Q : ι → Matrix I I ℂ) :
    residual (∑ k ∈ s, A k) B (∑ k ∈ s, Q k) = ∑ k ∈ s, residual (A k) B (Q k) := by
  simp only [residual, Matrix.sum_mul, Matrix.mul_sum, Finset.sum_sub_distrib]

omit [DecidableEq V] in
theorem norm_residual_add_le {A A' : Matrix V V ℂ} {B : Matrix V I ℂ} {Q Q' : Matrix I I ℂ}
    {ε ε' : ℝ} (h : ‖residual A B Q‖ ≤ ε) (h' : ‖residual A' B Q'‖ ≤ ε') :
    ‖residual (A + A') B (Q + Q')‖ ≤ ε + ε' := by
  rw [residual_add]
  exact (norm_add_le _ _).trans (add_le_add h h')

omit [DecidableEq V] in
theorem norm_residual_smul_le (c : ℂ) {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {ε : ℝ} (h : ‖residual A B Q‖ ≤ ε) :
    ‖residual (c • A) B (c • Q)‖ ≤ ‖c‖ * ε := by
  rw [residual_smul, norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg c)

omit [DecidableEq V] in
/-- **Linear combinations.**  The residual of `∑ cₖ Aₖ` against `∑ cₖ Qₖ` is at
most `∑ ‖cₖ‖ εₖ`. -/
theorem norm_residual_linearCombination_le {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (A : ι → Matrix V V ℂ) (B : Matrix V I ℂ) (Q : ι → Matrix I I ℂ) (ε : ι → ℝ)
    (h : ∀ k ∈ s, ‖residual (A k) B (Q k)‖ ≤ ε k) :
    ‖residual (∑ k ∈ s, c k • A k) B (∑ k ∈ s, c k • Q k)‖ ≤ ∑ k ∈ s, ‖c k‖ * ε k := by
  rw [residual_sum]
  exact norm_sum_le_of_le s fun k hk => norm_residual_smul_le (c k) (h k hk)

/-- **Products.**  `‖A A' B − B Q Q'‖ ≤ ‖A‖ ε' + ε ‖Q'‖`. -/
theorem norm_residual_mul_le {A A' : Matrix V V ℂ} {B : Matrix V I ℂ} {Q Q' : Matrix I I ℂ}
    {ε ε' : ℝ} (h : ‖residual A B Q‖ ≤ ε) (h' : ‖residual A' B Q'‖ ≤ ε') :
    ‖residual (A * A') B (Q * Q')‖ ≤ ‖A‖ * ε' + ε * ‖Q'‖ := by
  rw [residual_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left h' (norm_nonneg A))
  · exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg Q'))

/-- Powers of a matrix of L²-operator norm at most `M` have norm at most `M ^ k`
(including `k = 0`, where `‖1‖ ≤ 1`). -/
theorem l2_opNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {M : ℝ}
    (hA : ‖A‖ ≤ M) : ∀ k : ℕ, ‖A ^ k‖ ≤ M ^ k
  | 0 => by
    rw [pow_zero, pow_zero]
    exact EpsDynamics.l2_opNorm_one_le
  | k + 1 => by
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (l2_opNorm_pow_le hA k) hA (norm_nonneg A)
        (pow_nonneg ((norm_nonneg A).trans hA) k))

/-- **Powers.**  If `‖A‖, ‖Q‖ ≤ M` and `‖A B − B Q‖ ≤ ε` then
`‖A^k B − B Q^k‖ ≤ k · M^(k-1) · ε`. -/
theorem norm_residual_pow_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {M ε : ℝ} (hA : ‖A‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hε : ‖residual A B Q‖ ≤ ε) :
    ∀ k : ℕ, ‖residual (A ^ k) B (Q ^ k)‖ ≤ k * M ^ (k - 1) * ε := by
  have hM : 0 ≤ M := (norm_nonneg A).trans hA
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' A, pow_succ' Q, residual_mul]
    have h1 : ‖A * residual (A ^ k) B (Q ^ k)‖ ≤ M * (k * M ^ (k - 1) * ε) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hA ih (norm_nonneg _) hM)
    have h2 : ‖residual A B Q * Q ^ k‖ ≤ ε * M ^ k :=
      (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul hε (l2_opNorm_pow_le hQ k) (norm_nonneg _) hε0)
    have h3 : M * ((k : ℝ) * M ^ (k - 1) * ε) = k * M ^ k * ε := by
      cases k with
      | zero => simp
      | succ j =>
        rw [Nat.add_sub_cancel, pow_succ]
        ring
    calc ‖A * residual (A ^ k) B (Q ^ k) + residual A B Q * Q ^ k‖
        ≤ ‖A * residual (A ^ k) B (Q ^ k)‖ + ‖residual A B Q * Q ^ k‖ := norm_add_le _ _
      _ ≤ M * (k * M ^ (k - 1) * ε) + ε * M ^ k := add_le_add h1 h2
      _ = ((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * ε := by
        rw [h3, Nat.add_sub_cancel]
        push_cast
        ring

/-- **Contractions.**  For `‖A‖, ‖Q‖ ≤ 1` the residual of the `k`-th powers
grows at most linearly: `‖A^k B − B Q^k‖ ≤ k · ε`. -/
theorem norm_residual_pow_le_of_contraction {A : Matrix V V ℂ} {B : Matrix V I ℂ}
    {Q : Matrix I I ℂ} {ε : ℝ} (hA : ‖A‖ ≤ 1) (hQ : ‖Q‖ ≤ 1)
    (hε : ‖residual A B Q‖ ≤ ε) (k : ℕ) :
    ‖residual (A ^ k) B (Q ^ k)‖ ≤ k * ε := by
  simpa using norm_residual_pow_le hA hQ hε k

/-- **Polynomials.**  For `p(X) = ∑_{k < N} cₖ X^k`,
`‖p(A) B − B p(Q)‖ ≤ (∑_{k < N} ‖cₖ‖ · k · M^(k-1)) · ε`: the coefficient sum is
the majorant of the derivative `p'` at `M`. -/
theorem norm_residual_polynomial_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {M ε : ℝ} (hA : ‖A‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hε : ‖residual A B Q‖ ≤ ε)
    (N : ℕ) (c : ℕ → ℂ) :
    ‖residual (∑ k ∈ Finset.range N, c k • A ^ k) B (∑ k ∈ Finset.range N, c k • Q ^ k)‖
      ≤ (∑ k ∈ Finset.range N, ‖c k‖ * (k * M ^ (k - 1))) * ε := by
  refine (norm_residual_linearCombination_le (Finset.range N) c (fun k => A ^ k) B
    (fun k => Q ^ k) (fun k => k * M ^ (k - 1) * ε)
    (fun k _ => norm_residual_pow_le hA hQ hε k)).trans (le_of_eq ?_)
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-! ## 2. Inverses and resolvents -/

/-- **Second resolvent identity** for a perturbed intertwining: for a left
inverse `Ai` of `A` and a right inverse `Qi` of `Q`,
`Ai B − B Qi = −Ai (A B − B Q) Qi`. -/
theorem residual_inv_eq {A Ai : Matrix V V ℂ} {B : Matrix V I ℂ} {Q Qi : Matrix I I ℂ}
    (hA : Ai * A = 1) (hQ : Q * Qi = 1) :
    residual Ai B Qi = -(Ai * residual A B Q * Qi) := by
  have h1 : Ai * (A * B) * Qi = B * Qi := by
    rw [← Matrix.mul_assoc Ai A B, hA, Matrix.one_mul]
  have h2 : Ai * (B * Q) * Qi = Ai * B := by
    rw [Matrix.mul_assoc Ai (B * Q) Qi, Matrix.mul_assoc B Q Qi, hQ, Matrix.mul_one]
  rw [residual, residual, Matrix.mul_sub, Matrix.sub_mul, h1, h2]
  abel

theorem norm_residual_inv_le {A Ai : Matrix V V ℂ} {B : Matrix V I ℂ} {Q Qi : Matrix I I ℂ}
    {ε : ℝ} (hA : Ai * A = 1) (hQ : Q * Qi = 1) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual Ai B Qi‖ ≤ ‖Ai‖ * ‖Qi‖ * ε := by
  rw [residual_inv_eq hA hQ, norm_neg]
  calc ‖Ai * residual A B Q * Qi‖
      ≤ ‖Ai * residual A B Q‖ * ‖Qi‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Ai‖ * ‖residual A B Q‖ * ‖Qi‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ‖Ai‖ * ε * ‖Qi‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε (norm_nonneg _))
          (norm_nonneg _)
    _ = ‖Ai‖ * ‖Qi‖ * ε := by ring

/-- **Inverses.**  `‖A⁻¹ B − B Q⁻¹‖ ≤ ‖A⁻¹‖ · ‖Q⁻¹‖ · ε` for invertible `A`, `Q`. -/
theorem norm_residual_nonsing_inv_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {ε : ℝ} (hA : IsUnit A.det) (hQ : IsUnit Q.det) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual A⁻¹ B Q⁻¹‖ ≤ ‖A⁻¹‖ * ‖Q⁻¹‖ * ε :=
  norm_residual_inv_le (Matrix.nonsing_inv_mul A hA) (Matrix.mul_nonsing_inv Q hQ) hε

/-- **Resolvents.**  For `z` in both resolvent sets,
`‖(z − A)⁻¹ B − B (z − Q)⁻¹‖ ≤ ‖(z − A)⁻¹‖ · ‖(z − Q)⁻¹‖ · ε`. -/
theorem norm_residual_resolvent_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {ε : ℝ} (z : ℂ) (hA : IsUnit (z • (1 : Matrix V V ℂ) - A).det)
    (hQ : IsUnit (z • (1 : Matrix I I ℂ) - Q).det) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual (z • (1 : Matrix V V ℂ) - A)⁻¹ B (z • (1 : Matrix I I ℂ) - Q)⁻¹‖
      ≤ ‖(z • (1 : Matrix V V ℂ) - A)⁻¹‖ * ‖(z • (1 : Matrix I I ℂ) - Q)⁻¹‖ * ε := by
  refine norm_residual_nonsing_inv_le hA hQ ?_
  rw [residual_sub, residual_smul, residual_one, smul_zero, zero_sub, norm_neg]
  exact hε

/-! ## 3. Exponentials and semigroups -/

/-- **Exponential.**  If `‖A‖, ‖Q‖ ≤ M` and `‖A B − B Q‖ ≤ ε` then
`‖exp A · B − B · exp Q‖ ≤ exp M · ε`: the power bounds `k M^(k-1) ε / k!` sum
to `exp M · ε`. -/
theorem norm_residual_exp_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {M ε : ℝ} (hA : ‖A‖ ≤ M) (hQ : ‖Q‖ ≤ M) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual (NormedSpace.exp A) B (NormedSpace.exp Q)‖ ≤ Real.exp M * ε := by
  let fL : Matrix V V ℂ →+ Matrix V I ℂ :=
    { toFun := fun X => X * B
      map_zero' := Matrix.zero_mul B
      map_add' := fun X Y => Matrix.add_mul X Y B }
  let fR : Matrix I I ℂ →+ Matrix V I ℂ :=
    { toFun := fun Y => B * Y
      map_zero' := Matrix.mul_zero B
      map_add' := fun X Y => Matrix.mul_add B X Y }
  have hfL : Continuous fL := continuous_id.matrix_mul continuous_const
  have hfR : Continuous fR := continuous_const.matrix_mul continuous_id
  have hsA := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map fL hfL
  have hsQ := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Q).map fR hfR
  have hs : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • residual (A ^ k) B (Q ^ k))
      (residual (NormedSpace.exp A) B (NormedSpace.exp Q)) := by
    have h := hsA.sub hsQ
    have hfun : (fun k : ℕ => ((k.factorial : ℂ)⁻¹) • residual (A ^ k) B (Q ^ k))
        = fun k => (fL ∘ fun k : ℕ => ((k.factorial : ℂ)⁻¹) • A ^ k) k
            - (fR ∘ fun k : ℕ => ((k.factorial : ℂ)⁻¹) • Q ^ k) k := by
      funext k
      simp only [residual, Function.comp_apply, fL, fR, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    rw [hfun]
    exact h
  have hg : HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (k * M ^ (k - 1) * ε))
      (Real.exp M * ε) := by
    have hreal : HasSum (fun k : ℕ => M ^ k / (k.factorial : ℝ)) (Real.exp M) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp M
    have hshift : HasSum
        (fun k : ℕ => (((k + 1).factorial : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * ε))
        (Real.exp M * ε) := by
      have hfun : (fun k : ℕ =>
          (((k + 1).factorial : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * M ^ (k + 1 - 1) * ε))
          = fun k : ℕ => M ^ k / (k.factorial : ℝ) * ε := by
        funext k
        have hk : ((k.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel, Nat.factorial_succ]
        push_cast
        field_simp
      rw [hfun]
      exact hreal.mul_right ε
    have h := (hasSum_nat_add_iff (f := fun k : ℕ =>
      ((k.factorial : ℝ)⁻¹) * (k * M ^ (k - 1) * ε)) 1).mp hshift
    simpa using h
  refine hs.norm_le_of_bounded hg fun k => ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_residual_pow_le hA hQ hε k)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- **Semigroups.**  For any complex time `z` (heat semigroup `z = t`, unitary
group `z = -i t`),
`‖exp(z A) B − B exp(z Q)‖ ≤ ‖z‖ · exp(‖z‖ · max ‖A‖ ‖Q‖) · ε`. -/
theorem norm_residual_exp_smul_le {A : Matrix V V ℂ} {B : Matrix V I ℂ} {Q : Matrix I I ℂ}
    {ε : ℝ} (z : ℂ) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual (NormedSpace.exp (z • A)) B (NormedSpace.exp (z • Q))‖
      ≤ ‖z‖ * Real.exp (‖z‖ * max ‖A‖ ‖Q‖) * ε := by
  have hA : ‖z • A‖ ≤ ‖z‖ * max ‖A‖ ‖Q‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg z)
  have hQ : ‖z • Q‖ ≤ ‖z‖ * max ‖A‖ ‖Q‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg z)
  have h := norm_residual_exp_le hA hQ (norm_residual_smul_le z hε)
  calc ‖residual (NormedSpace.exp (z • A)) B (NormedSpace.exp (z • Q))‖
      ≤ Real.exp (‖z‖ * max ‖A‖ ‖Q‖) * (‖z‖ * ε) := h
    _ = ‖z‖ * Real.exp (‖z‖ * max ‖A‖ ‖Q‖) * ε := by ring

/-- **Real-time heat semigroup.**
`‖exp(t A) B − B exp(t Q)‖ ≤ |t| · exp(|t| · max ‖A‖ ‖Q‖) · ε`. -/
theorem norm_residual_exp_real_smul_le {A : Matrix V V ℂ} {B : Matrix V I ℂ}
    {Q : Matrix I I ℂ} {ε : ℝ} (t : ℝ) (hε : ‖residual A B Q‖ ≤ ε) :
    ‖residual (NormedSpace.exp ((t : ℂ) • A)) B (NormedSpace.exp ((t : ℂ) • Q))‖
      ≤ |t| * Real.exp (|t| * max ‖A‖ ‖Q‖) * ε := by
  have h := norm_residual_exp_smul_le (A := A) (B := B) (Q := Q) (t : ℂ) hε
  rwa [Complex.norm_real, Real.norm_eq_abs] at h

/-- **Unitary groups: linear growth.**  For Hermitian `H`, `K` the exponential
factor disappears:

  `‖e^{-itH} B − B e^{-itK}‖ ≤ |t| · ε`.

Split the evolution into `n` unitary steps of length `t / n`; the contraction
bound `norm_residual_pow_le_of_contraction` costs `n` single-step residuals,
each at most `(|t| / n) · exp(|t| m / n) · ε`, and `n → ∞` removes the
exponential. -/
theorem norm_residual_evolve_le {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ}
    {ε : ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) (t : ℝ)
    (hε : ‖residual H B K‖ ≤ ε) :
    ‖residual (NormedSpace.exp ((-(Complex.I * t)) • H)) B
        (NormedSpace.exp ((-(Complex.I * t)) • K))‖ ≤ |t| * ε := by
  set m : ℝ := max ‖H‖ ‖K‖ with hm
  have key : ∀ n : ℕ, 1 ≤ n →
      ‖residual (NormedSpace.exp ((-(Complex.I * t)) • H)) B
          (NormedSpace.exp ((-(Complex.I * t)) • K))‖
        ≤ |t| * Real.exp (|t| * m / n) * ε := by
    intro n hn
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    set w : ℂ := -(Complex.I * t) / n with hw
    have hwstar : star w = -w := by
      rw [hw, Complex.star_def]
      simp only [map_div₀, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
      ring
    have hwnorm : ‖w‖ = |t| / n := by
      rw [hw, norm_div, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
    have hsplitH : NormedSpace.exp ((-(Complex.I * t)) • H) = NormedSpace.exp (w • H) ^ n := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hw,
        mul_div_cancel₀ _ hn0]
    have hsplitK : NormedSpace.exp ((-(Complex.I * t)) • K) = NormedSpace.exp (w • K) ^ n := by
      rw [← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hw,
        mul_div_cancel₀ _ hn0]
    have hU : ‖NormedSpace.exp (w • H)‖ ≤ 1 :=
      EpsDynamics.l2_opNorm_le_one_of_unitary (EpsDynamics.exp_smul_unitary hH hwstar)
    have hW : ‖NormedSpace.exp (w • K)‖ ≤ 1 :=
      EpsDynamics.l2_opNorm_le_one_of_unitary (EpsDynamics.exp_smul_unitary hK hwstar)
    have hstep := norm_residual_exp_smul_le (A := H) (B := B) (Q := K) w hε
    rw [hwnorm, ← hm] at hstep
    have hpow := norm_residual_pow_le_of_contraction hU hW hstep n
    rw [hsplitH, hsplitK]
    refine hpow.trans (le_of_eq ?_)
    have : |t| / n * m = |t| * m / n := by ring
    rw [this]
    field_simp
  have htend : Filter.Tendsto (fun n : ℕ => |t| * Real.exp (|t| * m / n) * ε)
      Filter.atTop (nhds (|t| * ε)) := by
    have h0 : Filter.Tendsto (fun n : ℕ => Real.exp (|t| * m / n)) Filter.atTop (nhds 1) := by
      have := (Real.continuous_exp.tendsto 0).comp
        (tendsto_const_div_atTop_nhds_zero_nat (|t| * m))
      simpa [Function.comp_def] using this
    have := (h0.const_mul |t|).mul_const ε
    simpa using this
  exact ge_of_tendsto htend (Filter.eventually_atTop.2 ⟨1, fun n hn => key n hn⟩)

/-- Exact intertwining is preserved by the unitary group (the `ε = 0` case). -/
theorem evolve_mul_eq_of_mul_eq {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (t : ℝ) (h : H * B = B * K) :
    NormedSpace.exp ((-(Complex.I * t)) • H) * B
      = B * NormedSpace.exp ((-(Complex.I * t)) • K) := by
  have h0 : ‖residual H B K‖ ≤ 0 := by
    rw [residual_eq_zero_iff.mpr h, norm_zero]
  have := norm_residual_evolve_le hH hK t h0
  rw [mul_zero] at this
  exact residual_eq_zero_iff.mp (norm_le_zero_iff.mp this)

/-! ## 4. Davis–Kahan: spectral-projector stability -/

section DavisKahan

variable {A : Matrix V V ℂ} (hA : A.IsHermitian)

/-- The **spectral projector** of the Hermitian matrix `A` onto the span of the
eigenvectors indexed by `S`, applied to `x`:
`∑_{k ∈ S} ⟨eₖ, x⟩ eₖ` in the orthonormal eigenbasis `hA.eigenvectorBasis`. -/
noncomputable def spectralProj (S : Finset V) (x : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ V :=
  ∑ k ∈ S, inner ℂ (hA.eigenvectorBasis k) x • hA.eigenvectorBasis k

/-- Complementary spectral projectors resolve the identity. -/
theorem spectralProj_add_compl (S : Finset V) (x : EuclideanSpace ℂ V) :
    spectralProj hA S x + spectralProj hA Sᶜ x = x := by
  rw [spectralProj, spectralProj, Finset.sum_add_sum_compl]
  exact hA.eigenvectorBasis.sum_repr' x

/-- Pythagoras for a spectral projector: `‖P_S x‖² = ∑_{k ∈ S} |⟨eₖ, x⟩|²`. -/
theorem norm_sq_spectralProj (S : Finset V) (x : EuclideanSpace ℂ V) :
    ‖spectralProj hA S x‖ ^ 2 = ∑ k ∈ S, ‖inner ℂ (hA.eigenvectorBasis k) x‖ ^ 2 := by
  classical
  set l : V → ℂ := fun k => if k ∈ S then inner ℂ (hA.eigenvectorBasis k) x else 0 with hl
  have hsum : spectralProj hA S x = ∑ k, l k • hA.eigenvectorBasis k := by
    simp only [spectralProj, hl, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  have hcoord : ∀ i, inner ℂ (hA.eigenvectorBasis i) (∑ k, l k • hA.eigenvectorBasis k) = l i :=
    fun i => hA.eigenvectorBasis.orthonormal.inner_right_fintype l i
  have hli : ∀ i, ‖l i‖ ^ 2
      = if i ∈ S then ‖inner ℂ (hA.eigenvectorBasis i) x‖ ^ 2 else 0 := by
    intro i
    by_cases h : i ∈ S <;> simp [hl, h]
  rw [hsum, ← hA.eigenvectorBasis.sum_sq_norm_inner_right]
  simp_rw [hcoord, hli, Finset.sum_ite_mem, Finset.univ_inter]

/-- Eigencoordinates of the residual vector `A x − μ x`:
`⟨eₖ, A x − μ x⟩ = (λₖ − μ) ⟨eₖ, x⟩`. -/
theorem inner_eigenvectorBasis_residual (μ : ℂ) (x : V → ℂ) (k : V) :
    inner ℂ (hA.eigenvectorBasis k) (toLp 2 (A *ᵥ x - μ • x) : EuclideanSpace ℂ V)
      = ((hA.eigenvalues k : ℂ) - μ)
          * inner ℂ (hA.eigenvectorBasis k) (toLp 2 x : EuclideanSpace ℂ V) := by
  set e : V → ℂ := ofLp (hA.eigenvectorBasis k) with he
  have hb : (toLp 2 e : EuclideanSpace ℂ V) = hA.eigenvectorBasis k := by
    rw [he, toLp_ofLp]
  rw [← hb, EuclideanSpace.inner_toLp_toLp, EuclideanSpace.inner_toLp_toLp]
  have hAe : A *ᵥ e = hA.eigenvalues k • e := by
    rw [he]; exact hA.mulVec_eigenvectorBasis k
  have hvm : star e ᵥ* A = star (A *ᵥ e) := by
    rw [Matrix.star_mulVec, hA.eq]
  have hmain : (A *ᵥ x) ⬝ᵥ star e = (hA.eigenvalues k : ℂ) * (x ⬝ᵥ star e) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, hvm, hAe, star_smul, star_trivial,
      smul_dotProduct, dotProduct_comm, Complex.real_smul]
  rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hmain]
  ring

/-- **Davis–Kahan `sin Θ` bound, residual form.**  Let `A` be Hermitian, `μ`
real, and let `S` index eigenvectors of `A` whose eigenvalues are separated from
`μ` by a gap `δ > 0`.  Then for every vector `x`, the component of `x` in the
spectral subspace of `S` satisfies

  `‖P_S x‖ ≤ ‖A x − μ x‖ / δ`.

In the eigenbasis `‖A x − μ x‖² = ∑ₖ (λₖ − μ)² |cₖ|² ≥ δ² ∑_{k ∈ S} |cₖ|²`. -/
theorem davisKahan_spectralProj_le (μ : ℝ) {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) (x : V → ℂ) :
    ‖spectralProj hA S (toLp 2 x)‖
      ≤ ‖(toLp 2 (A *ᵥ x - (μ : ℂ) • x) : EuclideanSpace ℂ V)‖ / δ := by
  set r : EuclideanSpace ℂ V := toLp 2 (A *ᵥ x - (μ : ℂ) • x) with hr
  have hres : ‖r‖ ^ 2 = ∑ k, (hA.eigenvalues k - μ) ^ 2
      * ‖inner ℂ (hA.eigenvectorBasis k) (toLp 2 x : EuclideanSpace ℂ V)‖ ^ 2 := by
    rw [← hA.eigenvectorBasis.sum_sq_norm_inner_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hr, inner_eigenvectorBasis_residual hA (μ : ℂ) x k, norm_mul, mul_pow]
    congr 1
    have hcast : (hA.eigenvalues k : ℂ) - (μ : ℂ) = ((hA.eigenvalues k - μ : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : (δ * ‖spectralProj hA S (toLp 2 x)‖) ^ 2 ≤ ‖r‖ ^ 2 := by
    rw [mul_pow, norm_sq_spectralProj, Finset.mul_sum, hres]
    calc ∑ k ∈ S, δ ^ 2 * ‖inner ℂ (hA.eigenvectorBasis k) (toLp 2 x : EuclideanSpace ℂ V)‖ ^ 2
        ≤ ∑ k ∈ S, (hA.eigenvalues k - μ) ^ 2
            * ‖inner ℂ (hA.eigenvectorBasis k) (toLp 2 x : EuclideanSpace ℂ V)‖ ^ 2 := by
          refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [← sq_abs (hA.eigenvalues k - μ)]
          exact pow_le_pow_left₀ hδ.le (hgap k hk) 2
      _ ≤ ∑ k, (hA.eigenvalues k - μ) ^ 2
            * ‖inner ℂ (hA.eigenvectorBasis k) (toLp 2 x : EuclideanSpace ℂ V)‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
            fun k _ _ => by positivity
  have hle : δ * ‖spectralProj hA S (toLp 2 x)‖ ≤ ‖r‖ :=
    le_of_sq_le_sq hsq (norm_nonneg r)
  rw [le_div_iff₀ hδ, mul_comm]
  exact hle

/-- **Two-operator Davis–Kahan bound, vector form.**  If `v` is an eigenvector of
`B` with real eigenvalue `μ`, its component in the spectral subspace of the
Hermitian `A` separated from `μ` by the gap `δ` is at most `‖(A − B) v‖ / δ`. -/
theorem davisKahan_two_operator_mulVec_le (B : Matrix V V ℂ) (μ : ℝ) (v : V → ℂ)
    (hv : B *ᵥ v = (μ : ℂ) • v) {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) :
    ‖spectralProj hA S (toLp 2 v)‖
      ≤ ‖(toLp 2 ((A - B) *ᵥ v) : EuclideanSpace ℂ V)‖ / δ := by
  have hres : A *ᵥ v - (μ : ℂ) • v = (A - B) *ᵥ v := by
    rw [Matrix.sub_mulVec, hv]
  rw [← hres]
  exact davisKahan_spectralProj_le hA μ hδ S hgap v

/-- **Two-operator Davis–Kahan bound, `‖A − B‖ / δ` form.**  A unit eigenvector
`v` of `B` with real eigenvalue `μ` has spectral mass at most `‖A − B‖ / δ` on the
part of the spectrum of the Hermitian `A` at distance `≥ δ` from `μ`. -/
theorem davisKahan_two_operator_le (B : Matrix V V ℂ) (μ : ℝ) (v : V → ℂ)
    (hv : B *ᵥ v = (μ : ℂ) • v) (hv1 : ‖(toLp 2 v : EuclideanSpace ℂ V)‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) :
    ‖spectralProj hA S (toLp 2 v)‖ ≤ ‖A - B‖ / δ := by
  refine (davisKahan_two_operator_mulVec_le hA B μ v hv hδ S hgap).trans ?_
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have hop := Matrix.l2_opNorm_mulVec (A - B) (toLp 2 v : EuclideanSpace ℂ V)
  rw [hv1, mul_one] at hop
  exact hop

omit [DecidableEq I] in
/-- **Davis–Kahan for a perturbed intertwining.**  If `(q, μ)` is an eigenpair
of the quotient `Q`, the lifted vector `B q` has spectral mass at most
`‖(A B − B Q) q‖ / δ` on the part of the spectrum of the Hermitian host `A`
separated from `μ` by the gap `δ`. -/
theorem davisKahan_lift_residual_le {B : Matrix V I ℂ} {Q : Matrix I I ℂ} (μ : ℝ)
    (q : I → ℂ) (hq : Q *ᵥ q = (μ : ℂ) • q) {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) :
    ‖spectralProj hA S (toLp 2 (B *ᵥ q))‖
      ≤ ‖(toLp 2 (residual A B Q *ᵥ q) : EuclideanSpace ℂ V)‖ / δ := by
  have hres : A *ᵥ (B *ᵥ q) - (μ : ℂ) • (B *ᵥ q) = residual A B Q *ᵥ q := by
    rw [residual, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hq,
      Matrix.mulVec_smul]
  rw [← hres]
  exact davisKahan_spectralProj_le hA μ hδ S hgap (B *ᵥ q)

/-- **Davis–Kahan, `ε / δ` form.**  With `‖A B − B Q‖ ≤ ε`, the lift of a
quotient eigenvector `q` leaks at most `ε ‖q‖ / δ` into the spectral subspace of
`A` at distance `≥ δ` from the quotient eigenvalue. -/
theorem davisKahan_lift_le {B : Matrix V I ℂ} {Q : Matrix I I ℂ} {ε : ℝ}
    (hε : ‖residual A B Q‖ ≤ ε) (μ : ℝ) (q : I → ℂ) (hq : Q *ᵥ q = (μ : ℂ) • q)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) :
    ‖spectralProj hA S (toLp 2 (B *ᵥ q))‖
      ≤ ε * ‖(toLp 2 q : EuclideanSpace ℂ I)‖ / δ := by
  refine (davisKahan_lift_residual_le hA μ q hq hδ S hgap).trans ?_
  refine div_le_div_of_nonneg_right ?_ hδ.le
  have hop := Matrix.l2_opNorm_mulVec (residual A B Q) (toLp 2 q : EuclideanSpace ℂ I)
  exact hop.trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))

/-- **Eigenvector stability.**  The lift `B q` of a quotient eigenvector lies
within `ε ‖q‖ / δ` of its projection onto the spectral subspace of `A` whose
eigenvalues are `δ`-close to `μ` (the complement of the separated set `S`). -/
theorem davisKahan_lift_sub_proj_le {B : Matrix V I ℂ} {Q : Matrix I I ℂ} {ε : ℝ}
    (hε : ‖residual A B Q‖ ≤ ε) (μ : ℝ) (q : I → ℂ) (hq : Q *ᵥ q = (μ : ℂ) • q)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |hA.eigenvalues k - μ|) :
    ‖(toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V) - spectralProj hA Sᶜ (toLp 2 (B *ᵥ q))‖
      ≤ ε * ‖(toLp 2 q : EuclideanSpace ℂ I)‖ / δ := by
  have h := spectralProj_add_compl hA S (toLp 2 (B *ᵥ q))
  have h' : (toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V) - spectralProj hA Sᶜ (toLp 2 (B *ᵥ q))
      = spectralProj hA S (toLp 2 (B *ᵥ q)) := by
    rw [sub_eq_iff_eq_add]; exact h.symm
  rw [h']
  exact davisKahan_lift_le hA hε μ q hq hδ S hgap

end DavisKahan

/-! ## 5. Isometric embeddings: transport stability -/

omit [DecidableEq V] in
/-- An isometric embedding (`Bᴴ B = 1`) has L²-operator norm at most `1`. -/
theorem l2_opNorm_le_one_of_isometry {B : Matrix V I ℂ} (hB : Bᴴ * B = 1) : ‖B‖ ≤ 1 := by
  have hsq : ‖B‖ * ‖B‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hB]
    exact EpsDynamics.l2_opNorm_one_le
  nlinarith [norm_nonneg B]

/-- An isometric embedding preserves the Euclidean norm of quotient vectors. -/
theorem norm_mulVec_of_isometry {B : Matrix V I ℂ} (hB : Bᴴ * B = 1) (q : I → ℂ) :
    ‖(toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V)‖ = ‖(toLp 2 q : EuclideanSpace ℂ I)‖ := by
  refine le_antisymm ?_ ?_
  · have h := Matrix.l2_opNorm_mulVec B (toLp 2 q : EuclideanSpace ℂ I)
    exact h.trans (by
      simpa using mul_le_mul_of_nonneg_right (l2_opNorm_le_one_of_isometry hB)
        (norm_nonneg (toLp 2 q : EuclideanSpace ℂ I)))
  · have hrec : Bᴴ *ᵥ (B *ᵥ q) = q := by
      rw [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec]
    have hBH : ‖Bᴴ‖ ≤ 1 := by
      rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_isometry hB
    have h := Matrix.l2_opNorm_mulVec Bᴴ (toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V)
    have h2 : ‖(toLp 2 q : EuclideanSpace ℂ I)‖
        ≤ ‖Bᴴ‖ * ‖(toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V)‖ := by
      have h3 : (toLp 2 (Bᴴ *ᵥ (B *ᵥ q)) : EuclideanSpace ℂ I) = toLp 2 q := by rw [hrec]
      rw [← h3]; exact h
    exact h2.trans (by
      simpa using mul_le_mul_of_nonneg_right hBH
        (norm_nonneg (toLp 2 (B *ᵥ q) : EuclideanSpace ℂ V)))

/-- Entries of a matrix are bounded by its L²-operator norm. -/
theorem norm_apply_le_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (M : Matrix m n ℂ) (i : m) (j : n) : ‖M i j‖ ≤ ‖M‖ := by
  have h := Matrix.l2_opNorm_mulVec M (toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ n)
  have hone : ‖(toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ n)‖ = 1 := by
    have : (toLp 2 (Pi.single j (1 : ℂ)) : EuclideanSpace ℂ n) = PiLp.single 2 j (1 : ℂ) := rfl
    rw [this, PiLp.norm_single, norm_one]
  rw [hone, mul_one] at h
  have hentry : M i j = (toLp 2 (M *ᵥ Pi.single j (1 : ℂ)) : EuclideanSpace ℂ m) i := by
    simp
  rw [hentry]
  exact (PiLp.norm_apply_le _ i).trans h

/-- **Compression bound.**  For an isometric embedding `B`, the compression
`Bᴴ e^{-itH} B` of the host evolution tracks the quotient evolution `e^{-itK}`
to within `|t| · ε`. -/
theorem norm_compress_evolve_sub_le {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ}
    {ε : ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : Bᴴ * B = 1) (t : ℝ)
    (hε : ‖residual H B K‖ ≤ ε) :
    ‖Bᴴ * NormedSpace.exp ((-(Complex.I * t)) • H) * B
        - NormedSpace.exp ((-(Complex.I * t)) • K)‖ ≤ |t| * ε := by
  have heq : Bᴴ * NormedSpace.exp ((-(Complex.I * t)) • H) * B
        - NormedSpace.exp ((-(Complex.I * t)) • K)
      = Bᴴ * residual (NormedSpace.exp ((-(Complex.I * t)) • H)) B
          (NormedSpace.exp ((-(Complex.I * t)) • K)) := by
    rw [residual, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ B, hB,
      Matrix.one_mul]
  have hBH : ‖Bᴴ‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_conjTranspose]; exact l2_opNorm_le_one_of_isometry hB
  rw [heq]
  calc ‖Bᴴ * residual (NormedSpace.exp ((-(Complex.I * t)) • H)) B
          (NormedSpace.exp ((-(Complex.I * t)) • K))‖
      ≤ ‖Bᴴ‖ * ‖residual (NormedSpace.exp ((-(Complex.I * t)) • H)) B
          (NormedSpace.exp ((-(Complex.I * t)) • K))‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * (|t| * ε) :=
        mul_le_mul hBH (norm_residual_evolve_le hH hK t hε) (norm_nonneg _) zero_le_one
    _ = |t| * ε := one_mul _

/-- **Approximate perfect state transfer.**  If the quotient evolution has
perfect state transfer from `i` to `j` at time `τ`, the host transfers the
embedded state `B eᵢ` to `B eⱼ` with amplitude at least `1 − |τ| · ε`. -/
theorem pst_stability {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ}
    {ε : ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : Bᴴ * B = 1) (τ : ℝ)
    (hε : ‖residual H B K‖ ≤ ε) (i j : I)
    (hpst : ‖NormedSpace.exp ((-(Complex.I * τ)) • K) j i‖ = 1) :
    1 - |τ| * ε ≤ ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B) j i‖ := by
  have hentry := (norm_apply_le_l2_opNorm
    (Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B
      - NormedSpace.exp ((-(Complex.I * τ)) • K)) j i).trans
    (norm_compress_evolve_sub_le hH hK hB τ hε)
  rw [Matrix.sub_apply] at hentry
  have htri := norm_sub_norm_le (NormedSpace.exp ((-(Complex.I * τ)) • K) j i)
    ((Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B) j i)
  rw [norm_sub_rev] at htri
  linarith

/-- **Mixing stability.**  Every cell-to-cell transition probability of the
host, `|⟨B eⱼ, e^{-iτH} B eᵢ⟩|²`, is within `2 |τ| ε` of the quotient transition
probability `|(e^{-iτK})ⱼᵢ|²`. -/
theorem mixing_stability {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ}
    {ε : ℝ} (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : Bᴴ * B = 1) (τ : ℝ)
    (hε : ‖residual H B K‖ ≤ ε) (i j : I) :
    |‖(Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B) j i‖ ^ 2
        - ‖NormedSpace.exp ((-(Complex.I * τ)) • K) j i‖ ^ 2| ≤ 2 * (|τ| * ε) := by
  have hz : star (-(Complex.I * (τ : ℂ))) = -(-(Complex.I * (τ : ℂ))) := by
    rw [Complex.star_def]
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hUH : ‖NormedSpace.exp ((-(Complex.I * τ)) • H)‖ ≤ 1 :=
    EpsDynamics.l2_opNorm_le_one_of_unitary (EpsDynamics.exp_smul_unitary hH hz)
  have hUK : ‖NormedSpace.exp ((-(Complex.I * τ)) • K)‖ ≤ 1 :=
    EpsDynamics.l2_opNorm_le_one_of_unitary (EpsDynamics.exp_smul_unitary hK hz)
  have hB1 : ‖B‖ ≤ 1 := l2_opNorm_le_one_of_isometry hB
  have hBH : ‖Bᴴ‖ ≤ 1 := by rw [Matrix.l2_opNorm_conjTranspose]; exact hB1
  have ha : ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B) j i‖ ≤ 1 := by
    refine (norm_apply_le_l2_opNorm _ j i).trans ?_
    calc ‖Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B‖
        ≤ ‖Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H)‖ * ‖B‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Bᴴ‖ * ‖NormedSpace.exp ((-(Complex.I * τ)) • H)‖) * ‖B‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ (1 * 1) * 1 :=
          mul_le_mul (mul_le_mul hBH hUH (norm_nonneg _) zero_le_one) hB1 (norm_nonneg _)
            (by norm_num)
      _ = 1 := by norm_num
  have hb : ‖NormedSpace.exp ((-(Complex.I * τ)) • K) j i‖ ≤ 1 :=
    (norm_apply_le_l2_opNorm _ j i).trans hUK
  have hentry := (norm_apply_le_l2_opNorm
    (Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B
      - NormedSpace.exp ((-(Complex.I * τ)) • K)) j i).trans
    (norm_compress_evolve_sub_le hH hK hB τ hε)
  rw [Matrix.sub_apply] at hentry
  set a := ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * τ)) • H) * B) j i‖
  set b := ‖NormedSpace.exp ((-(Complex.I * τ)) • K) j i‖
  have hab : |a - b| ≤ |τ| * ε := (abs_norm_sub_norm_le _ _).trans hentry
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hfac : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
  rw [hfac, abs_mul, abs_of_nonneg (add_nonneg ha0 hb0)]
  nlinarith [abs_nonneg (a - b)]

/-! ### Approximately equitable weighted graphs

A weighted graph `G` within `ε` of a graph `Geq` carrying an equitable partition
`P` has intertwining residual at most `ε` against the symmetric quotient of
`P`, through the cell embedding of `P`. -/

section Graph

variable {G Geq : WeightedGraph V}

theorem norm_residual_cellEmbed_le (P : EquitablePartition Geq I)
    (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ} (hR : ‖G.adj - Geq.adj‖ ≤ ε) :
    ‖residual G.adj P.cellEmbed P.symmQuotient‖ ≤ ε := by
  have heq : residual G.adj P.cellEmbed P.symmQuotient = (G.adj - Geq.adj) * P.cellEmbed := by
    rw [residual, Matrix.sub_mul, P.adj_mul_cellEmbed]
  have hB : ‖P.cellEmbed‖ ≤ 1 :=
    l2_opNorm_le_one_of_isometry (P.cellEmbed_conjTranspose_mul_cellEmbed hne)
  rw [heq]
  calc ‖(G.adj - Geq.adj) * P.cellEmbed‖
      ≤ ‖G.adj - Geq.adj‖ * ‖P.cellEmbed‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ε * 1 := mul_le_mul hR hB (norm_nonneg _) ((norm_nonneg _).trans hR)
    _ = ε := mul_one _

/-- **Davis–Kahan for `ε`-equitable graphs.**  The cell-uniform lift of a unit
eigenvector `q` of the symmetric quotient leaks at most `ε / δ` into the
eigenspaces of `G` whose eigenvalues are at distance `≥ δ` from the quotient
eigenvalue `μ`. -/
theorem epsEquitable_davisKahan (P : EquitablePartition Geq I)
    (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ} (hR : ‖G.adj - Geq.adj‖ ≤ ε)
    (μ : ℝ) (q : I → ℂ) (hq : P.symmQuotient *ᵥ q = (μ : ℂ) • q)
    (hq1 : ‖(toLp 2 q : EuclideanSpace ℂ I)‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (S : Finset V)
    (hgap : ∀ k ∈ S, δ ≤ |G.herm.eigenvalues k - μ|) :
    ‖spectralProj G.herm S (toLp 2 (P.cellEmbed *ᵥ q))‖ ≤ ε / δ := by
  have h := davisKahan_lift_le G.herm (norm_residual_cellEmbed_le P hne hR) μ q hq hδ S hgap
  rwa [hq1, mul_one] at h

/-- **PST stability for `ε`-equitable graphs.**  Perfect state transfer between
cells `i` and `j` of the symmetric quotient at time `τ` yields cell-uniform
transfer in the perturbed host `G` with amplitude at least `1 − |τ| · ε`. -/
theorem epsEquitable_pst_stability (P : EquitablePartition Geq I)
    (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ} (hR : ‖G.adj - Geq.adj‖ ≤ ε) (τ : ℝ) (i j : I)
    (hpst : ‖NormedSpace.exp ((-(Complex.I * τ)) • P.symmQuotient) j i‖ = 1) :
    1 - |τ| * ε ≤ ‖(P.cellEmbedᴴ * G.evolve τ * P.cellEmbed) j i‖ :=
  pst_stability G.herm P.symmQuotient_isHermitian
    (P.cellEmbed_conjTranspose_mul_cellEmbed hne) τ (norm_residual_cellEmbed_le P hne hR)
    i j hpst

/-- **Mixing stability for `ε`-equitable graphs.**  Cell-to-cell transition
probabilities of the perturbed host are within `2 |τ| ε` of the quotient's. -/
theorem epsEquitable_mixing_stability (P : EquitablePartition Geq I)
    (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ} (hR : ‖G.adj - Geq.adj‖ ≤ ε) (τ : ℝ) (i j : I) :
    |‖(P.cellEmbedᴴ * G.evolve τ * P.cellEmbed) j i‖ ^ 2
        - ‖NormedSpace.exp ((-(Complex.I * τ)) • P.symmQuotient) j i‖ ^ 2|
      ≤ 2 * (|τ| * ε) :=
  mixing_stability G.herm P.symmQuotient_isHermitian
    (P.cellEmbed_conjTranspose_mul_cellEmbed hne) τ (norm_residual_cellEmbed_le P hne hR) i j

end Graph

/-! ## 6. `ε`-block logits through softmax and `L` residual layers -/

section Attention

open EpsEquitable EpsSoftmax AttentionComplexity EquitableMechanism

variable {n r d : ℕ}

/-- The **block softmax template** of block logits `T`: the softmax of the
block logit matrix `T (cell i) (cell j)` is `softmaxBlock cell T (cell i) (cell j)`. -/
noncomputable def softmaxBlock (cell : Fin n → Fin r) (T : Matrix (Fin r) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun a b => Real.exp (T a b) / ∑ k, Real.exp (T a (cell k))

theorem softmaxRow_equitablePart (cell : Fin n → Fin r) (T : Matrix (Fin r) (Fin r) ℝ)
    (i j : Fin n) :
    softmaxRow (equitablePart T cell) i j = softmaxBlock cell T (cell i) (cell j) := rfl

/-- **`ε`-block logits give `(exp(2ε) − 1)`-block attention**, with the explicit
template `softmaxBlock cell T`. -/
theorem softmaxRow_isEpsBlock {S : Matrix (Fin n) (Fin n) ℝ} {T : Matrix (Fin r) (Fin r) ℝ}
    {cell : Fin n → Fin r} {ε : ℝ} (h : IsEpsBlock S T cell ε) :
    IsEpsBlock (softmaxRow S) (softmaxBlock cell T) cell (Real.exp (2 * ε) - 1) := by
  intro i j
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h i j)
  rw [← softmaxRow_equitablePart]
  exact softmaxRow_eps_of_eps S (equitablePart T cell) ε hε (fun a b => h a b) i j

/-- One residual attention layer with dense attention matrix `A`. -/
def attnResidualStep (A : Matrix (Fin n) (Fin n) ℝ) (X : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i e => X i e + fullAttentionApply A X i e

/-- One residual attention layer run by the linear-time block algorithm. -/
def blockResidualStep (Bk : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r)
    (X : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  fun i e => X i e + blockAttentionApply Bk cell X i e

/-- A convex combination of values bounded by `c` is bounded by `c`. -/
theorem abs_rowStochastic_sum_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (i : Fin n) (f : Fin n → ℝ)
    {c : ℝ} (hf : ∀ j, |f j| ≤ c) : |∑ j, A i j * f j| ≤ c := by
  calc |∑ j, A i j * f j| ≤ ∑ j, |A i j * f j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, A i j * |f j| :=
        Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hnn i j)]
    _ ≤ ∑ j, A i j * c :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hf j) (hnn i j)
    _ = c := by rw [← Finset.sum_mul, hrow, one_mul]

/-- A residual layer with row-stochastic attention at most doubles the
per-feature sup norm of the stream. -/
theorem abs_attnResidualStep_le {A : Matrix (Fin n) (Fin n) ℝ}
    (hnn : ∀ i j, 0 ≤ A i j) (hrow : ∀ i, ∑ j, A i j = 1) (X : Fin n → Fin d → ℝ)
    (e : Fin d) {a : ℝ} (hX : ∀ i, |X i e| ≤ a) (i : Fin n) :
    |attnResidualStep A X i e| ≤ 2 * a := by
  have h := abs_rowStochastic_sum_le hnn hrow i (fun j => X j e) hX
  calc |attnResidualStep A X i e| ≤ |X i e| + |∑ j, A i j * X j e| := abs_add_le _ _
    _ ≤ a + a := add_le_add (hX i) h
    _ = 2 * a := by ring

/-- **`ε`-block logits give `ε`-block attention rows in `ℓ^1`**: each softmax row
is within `ε` in `ℓ^1` of the block template `softmaxBlock cell T`, with no
dependence on the sequence length (`EpsSoftmax.softmaxRow_l1_lipschitz`). -/
theorem softmaxRow_l1_sub_softmaxBlock_le {S : Matrix (Fin n) (Fin n) ℝ}
    {T : Matrix (Fin r) (Fin r) ℝ} {cell : Fin n → Fin r} {ε : ℝ}
    (h : IsEpsBlock S T cell ε) (i : Fin n) :
    ∑ j, |softmaxRow S i j - softmaxBlock cell T (cell i) (cell j)| ≤ ε := by
  have h1 := softmaxRow_l1_lipschitz S (equitablePart T cell) i (fun j => h i j)
  simpa only [softmaxRow_equitablePart] using h1

/-- **One-layer error propagation.**  Let the block template `Bk` be
row-stochastic on tokens and let each row of the dense attention `A` be within
`δ` of it in `ℓ^1`.  If the dense stream `X` is bounded by `a` and the block
stream `Y` is within `b` of it (feature `e`, all tokens), then after one layer
the two streams are within `2 b + δ a`:
`A X − A' Y = (A − A') X + A' (X − Y)`. -/
theorem abs_attnResidualStep_sub_blockResidualStep_le {A : Matrix (Fin n) (Fin n) ℝ}
    {Bk : Matrix (Fin r) (Fin r) ℝ} {cell : Fin n → Fin r} {δ : ℝ}
    (hnn : ∀ i j, 0 ≤ Bk (cell i) (cell j)) (hrow : ∀ i, ∑ j, Bk (cell i) (cell j) = 1)
    (hl1 : ∀ i, ∑ j, |A i j - Bk (cell i) (cell j)| ≤ δ)
    (X Y : Fin n → Fin d → ℝ) (e : Fin d) {a b : ℝ}
    (hX : ∀ i, |X i e| ≤ a) (hXY : ∀ i, |X i e - Y i e| ≤ b) (i : Fin n) :
    |attnResidualStep A X i e - blockResidualStep Bk cell Y i e| ≤ 2 * b + δ * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hX i)
  have hbk : blockAttentionApply Bk cell Y i e = ∑ j, Bk (cell i) (cell j) * Y j e := by
    rw [blockAttentionApply_eq_fullAttentionApply (equitablePart Bk cell) Bk cell Y
      (fun _ _ => rfl)]
    rfl
  have hdecomp : attnResidualStep A X i e - blockResidualStep Bk cell Y i e
      = (X i e - Y i e) + ∑ j, Bk (cell i) (cell j) * (X j e - Y j e)
        + ∑ j, (A i j - Bk (cell i) (cell j)) * X j e := by
    have hsum : ∑ j, A i j * X j e
        = ∑ j, Bk (cell i) (cell j) * (X j e - Y j e)
          + ∑ j, (A i j - Bk (cell i) (cell j)) * X j e
          + ∑ j, Bk (cell i) (cell j) * Y j e := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hfull : fullAttentionApply A X i e = ∑ j, A i j * X j e := rfl
    rw [attnResidualStep, blockResidualStep, hbk, hfull, hsum]
    ring
  have h2 : |∑ j, Bk (cell i) (cell j) * (X j e - Y j e)| ≤ b :=
    abs_rowStochastic_sum_le (A := equitablePart Bk cell) hnn hrow i
      (fun j => X j e - Y j e) hXY
  have h3 : |∑ j, (A i j - Bk (cell i) (cell j)) * X j e| ≤ δ * a := by
    calc |∑ j, (A i j - Bk (cell i) (cell j)) * X j e|
        ≤ ∑ j, |(A i j - Bk (cell i) (cell j)) * X j e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A i j - Bk (cell i) (cell j)| * a := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hX j) (abs_nonneg _)
      _ = (∑ j, |A i j - Bk (cell i) (cell j)|) * a := by rw [Finset.sum_mul]
      _ ≤ δ * a := mul_le_mul_of_nonneg_right (hl1 i) ha
  rw [hdecomp]
  calc |(X i e - Y i e) + ∑ j, Bk (cell i) (cell j) * (X j e - Y j e)
          + ∑ j, (A i j - Bk (cell i) (cell j)) * X j e|
      ≤ |X i e - Y i e| + |∑ j, Bk (cell i) (cell j) * (X j e - Y j e)|
          + |∑ j, (A i j - Bk (cell i) (cell j)) * X j e| := abs_add_three _ _ _
    _ ≤ b + b + δ * a := add_le_add (add_le_add (hXY i) h2) h3
    _ = 2 * b + δ * a := by ring

/-- The `L`-layer residual stream driven by the dense softmax attention of the
layerwise logits `S l`. -/
noncomputable def fullTraj (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → Fin d → ℝ) :
    ℕ → Fin n → Fin d → ℝ
  | 0 => X₀
  | l + 1 => attnResidualStep (softmaxRow (S l)) (fullTraj S X₀ l)

/-- The `L`-layer residual stream driven by the block softmax templates of the
layerwise block logits `T l`, each layer costing `O(n · r · d)`. -/
noncomputable def blockTraj (cell : Fin n → Fin r) (T : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (X₀ : Fin n → Fin d → ℝ) : ℕ → Fin n → Fin d → ℝ
  | 0 => X₀
  | l + 1 => blockResidualStep (softmaxBlock cell (T l)) cell (blockTraj cell T X₀ l)

/-- The dense residual stream at most doubles per layer. -/
theorem abs_fullTraj_le (S : ℕ → Matrix (Fin n) (Fin n) ℝ) (X₀ : Fin n → Fin d → ℝ)
    (e : Fin d) {C : ℝ} (hX : ∀ i, |X₀ i e| ≤ C) :
    ∀ (L : ℕ) (i : Fin n), |fullTraj S X₀ L i e| ≤ 2 ^ L * C
  | 0, i => by simpa [fullTraj] using hX i
  | L + 1, i => by
    have h := abs_attnResidualStep_le (fun i j => (softmaxRow_pos (S L) i j).le)
      (softmaxRow_rowSum (S L)) (fullTraj S X₀ L) e (abs_fullTraj_le S X₀ e hX L) i
    rw [fullTraj]
    calc _ ≤ 2 * (2 ^ L * C) := h
      _ = 2 ^ (L + 1) * C := by ring

/-- **End-to-end `L`-layer certificate.**  If at every layer the logits are
`ε`-block (`|S l i j − T l (cell i) (cell j)| ≤ ε`), then the dense softmax
residual stream and the block residual stream started from the same `X₀` with
`|X₀ i e| ≤ C` satisfy

  `|fullTraj S X₀ L i e − blockTraj cell T X₀ L i e| ≤ L · 2^(L-1) · ε · C`,

uniformly in the sequence length `n`.  The chain is: `ε`-block logits ⟹ rows
of the attention within `ε` of the block template in `ℓ^1`
(`softmaxRow_l1_sub_softmaxBlock_le`) ⟹ one-layer error `2 b + ε a` ⟹ the
closed form by induction, the factor `2^(L-1)` being the growth of the
unnormalised residual stream itself (`abs_fullTraj_le`). -/
theorem fullTraj_sub_blockTraj_le (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (cell : Fin n → Fin r) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) {ε : ℝ}
    (hblock : ∀ l, IsEpsBlock (S l) (T l) cell ε)
    (X₀ : Fin n → Fin d → ℝ) (e : Fin d) {C : ℝ} (hX : ∀ i, |X₀ i e| ≤ C) :
    ∀ (L : ℕ) (i : Fin n),
      |fullTraj S X₀ L i e - blockTraj cell T X₀ L i e| ≤ (L : ℝ) * 2 ^ (L - 1) * ε * C
  | 0, i => by simp [fullTraj, blockTraj]
  | L + 1, i => by
    have h := abs_attnResidualStep_sub_blockResidualStep_le
      (A := softmaxRow (S L)) (Bk := softmaxBlock cell (T L)) (cell := cell)
      (fun i j => (softmaxRow_pos (equitablePart (T L) cell) i j).le)
      (softmaxRow_rowSum (equitablePart (T L) cell))
      (fun i => softmaxRow_l1_sub_softmaxBlock_le (hblock L) i)
      (fullTraj S X₀ L) (blockTraj cell T X₀ L) e
      (abs_fullTraj_le S X₀ e hX L) (fullTraj_sub_blockTraj_le S cell T hblock X₀ e hX L) i
    rw [fullTraj, blockTraj]
    refine h.trans (le_of_eq ?_)
    cases L with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- Exactly block logits make the block stream exact at every depth. -/
theorem fullTraj_eq_blockTraj (S : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (cell : Fin n → Fin r) (T : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (hblock : ∀ l i j, S l i j = T l (cell i) (cell j))
    (X₀ : Fin n → Fin d → ℝ) (L : ℕ) :
    fullTraj S X₀ L = blockTraj cell T X₀ L := by
  funext i e
  have h := fullTraj_sub_blockTraj_le S cell T (ε := 0)
    (fun l => (isEpsBlock_zero_iff (S l) (T l) cell).mpr (hblock l)) X₀ e
    (C := ∑ j, |X₀ j e|)
    (fun j => Finset.single_le_sum (f := fun j => |X₀ j e|) (fun k _ => abs_nonneg _)
      (Finset.mem_univ j)) L i
  simp only [mul_zero, zero_mul] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

end Attention

end EpsIntertwiner
end Graphplay
