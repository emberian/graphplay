/-
# Graphon/CutNormDynamics.lean — Cut-Norm Dynamics, Topological Separation, and Bipartite Transport

This module establishes the analytic bridge from **cut-norm graphon convergence**
to **continuous-time quantum walk (CTQW) operator-norm dynamics**, proves the
topological separation between cut-norm / operator-norm convergence and
Hilbert–Schmidt convergence on `L²`, and proves the sharp spectral transport
pinching inequalities for dense-scaled bipartite graphons.

## Main Results

1. **Hilbert-Space Self-Adjoint Duhamel Perturbation Bound**
   (`norm_exp_sub_exp_le_of_isSelfAdjoint`, `norm_exp_sub_exp_lp_le`,
   `Graphon.norm_evolve_sub_evolve_le`):
   For self-adjoint bounded operators `A, B` on any complex Hilbert space `H`
   and any real time `τ : ℝ`,
   `‖exp(-(i τ) • A) - exp(-(i τ) • B)‖ ≤ |τ| * ‖A - B‖`,
   giving `‖W.evolve τ - U.evolve τ‖ ≤ |τ| * ‖W.op - U.op‖` for graphons.

2. **Quantitative Cut-Norm to `L²`-Operator-Norm Bound & Unconditional CTQW
   Convergence** (`Graphon.op_sub_op_norm_pow_four_le_cutNormDiff`,
   `Graphon.evolve_tendsto_of_cutNormTendsto`):
   For `[IsFiniteMeasure μ]` and graphons `W, U : Graphon Ω μ` bounded a.e. by
   `M ≥ 0`,
   `‖W.op - U.op‖ ^ 4 ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U`.
   Consequently, any uniformly essentially bounded sequence `W : ℕ → Graphon Ω μ`
   with `CutNormTendsto W Wlim` satisfies
   `Tendsto (fun n => (W n).evolve τ) atTop (nhds (Wlim.evolve τ))`
   in operator norm at every time `τ : ℝ`, with zero external assumptions.

3. **Topological Dichotomy (Cut-Norm vs. Hilbert–Schmidt Separation)**
   (`Graphon.walshStepSeq_cutNormTendsto`, `Graphon.walshStepSeq_evolve_tendsto`,
   `Graphon.walshStepSeq_kernel_l2_sq`, `Graphon.walshStepSeq_hs_evolve_lower`):
   An explicit sequence of loopless symmetric dyadic Walsh step graphons on
   `(ℝ, unitIntervalMeasure)` converges to `0` in cut norm (`CutNormTendsto`)
   and in CTQW operator norm (`‖(W k).evolve τ - 1‖ → 0`), while its
   `L²(μ₀ ⊗ μ₀)` kernel norm squared equals `1 - (1 / 2) ^ k → 1` and its
   Hilbert–Schmidt evolution distance `∑_u ‖((W k).evolve τ - 1) e_{k,u}‖²`
   stays bounded below by `τ ^ 2 / 8 > 0` for every `τ ≠ 0` and large `k`.

4. **Dense-Scaled Bipartite Graphon Quantum Transport Extremality**
   (`Graphon.bipartiteQuotient_transport`,
   `Graphon.bipartite_rankOne_transport_le`,
   `Graphon.bipartite_transport_pinching`):
   Exact CTQW transport formula `4 * (1 - cos(q * τ / 2))` for the balanced
   2-cell bipartite quotient `bipartiteQuotient q`, monotonicity up to `q = 1`
   on `[0, 2π]`, and the sharp two-sided concavity/quadratic pinching
   `4 * (1 - cos(τ * √S)) ≤ 4 * ∑ j, (1 - cos(τ * σ j)) ≤ 2 * τ ^ 2 * S`
   for any finite singular-value spectrum `σ : Fin r → ℝ` with
   `S = ∑ j, (σ j) ^ 2` and `0 ≤ τ * √S ≤ 2 * π` (Song, arXiv:2608.27235).
-/

import Graphplay.Graphon
import Graphplay.Graphon.Limit
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open scoped MeasureTheory ENNReal Complex BigOperators Matrix InnerProductSpace
open MeasureTheory

universe u

namespace Graphplay

/-! ## 1. Hilbert-Space Self-Adjoint Duhamel Perturbation Bound -/

section HilbertDuhamel

noncomputable local instance {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

/-- Purely imaginary phase helper: `i·a - i·b` is skew-conjugate. -/
private theorem star_I_mul_sub_real (a b : ℝ) :
    star (Complex.I * (a : ℂ) - Complex.I * (b : ℂ))
      = -(Complex.I * (a : ℂ) - Complex.I * (b : ℂ)) := by
  simp only [star_sub, star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  ring

/-- Left unitarity `star U * U = 1` for `U = exp(z • A)` with `A` self-adjoint
and `star z = -z`. -/
theorem exp_smul_star_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : star z = -z) :
    star (NormedSpace.exp (z • A)) * NormedSpace.exp (z • A) = 1 := by
  rw [NormedSpace.star_exp, star_smul, hA.star_eq, hz]
  have hcomm : Commute ((-z) • A) (z • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- Right unitarity `U * star U = 1` for `U = exp(z • A)` with `A` self-adjoint
and `star z = -z`. -/
theorem exp_smul_mul_star_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) {z : ℂ} (hz : star z = -z) :
    NormedSpace.exp (z • A) * star (NormedSpace.exp (z • A)) = 1 := by
  rw [NormedSpace.star_exp, star_smul, hA.star_eq, hz]
  have hcomm : Commute (z • A) ((-z) • A) :=
    ((Commute.refl A).smul_left _).smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- Any operator `U : H →L[ℂ] H` satisfying `star U * U = 1` has operator norm
at most `1`. -/
theorem opNorm_le_one_of_star_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : star U * U = 1) : ‖U‖ ≤ 1 := by
  have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self, hU, ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  nlinarith [norm_nonneg U]

/-- Left unitary invariance of the operator norm on `H →L[ℂ] H`. -/
theorem opNorm_unitary_mul {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU : star U * U = 1) (T : H →L[ℂ] H) :
    ‖U * T‖ = ‖T‖ := by
  have hle1 : ‖U‖ ≤ 1 := opNorm_le_one_of_star_mul_self hU
  have hle2 : ‖star U‖ ≤ 1 := by rwa [norm_star]
  refine le_antisymm ?_ ?_
  · calc ‖U * T‖ ≤ ‖U‖ * ‖T‖ := ContinuousLinearMap.opNorm_comp_le U T
      _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg T)
      _ = ‖T‖ := one_mul _
  · have hrec : star U * (U * T) = T := by rw [← mul_assoc, hU, one_mul]
    calc ‖T‖ = ‖star U * (U * T)‖ := by rw [hrec]
      _ ≤ ‖star U‖ * ‖U * T‖ := ContinuousLinearMap.opNorm_comp_le (star U) (U * T)
      _ ≤ 1 * ‖U * T‖ := mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
      _ = ‖U * T‖ := one_mul _

/-- Right unitary invariance of the operator norm on `H →L[ℂ] H`. -/
theorem opNorm_mul_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : H →L[ℂ] H} (hU₁ : star U * U = 1) (hU₂ : U * star U = 1)
    (T : H →L[ℂ] H) : ‖T * U‖ = ‖T‖ := by
  have hle1 : ‖U‖ ≤ 1 := opNorm_le_one_of_star_mul_self hU₁
  have hle2 : ‖star U‖ ≤ 1 := by rwa [norm_star]
  refine le_antisymm ?_ ?_
  · calc ‖T * U‖ ≤ ‖T‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le T U
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hle1 (norm_nonneg T)
      _ = ‖T‖ := mul_one _
  · have hrec : (T * U) * star U = T := by rw [mul_assoc, hU₂, mul_one]
    calc ‖T‖ = ‖(T * U) * star U‖ := by rw [hrec]
      _ ≤ ‖T * U‖ * ‖star U‖ := ContinuousLinearMap.opNorm_comp_le (T * U) (star U)
      _ ≤ ‖T * U‖ * 1 := mul_le_mul_of_nonneg_left hle2 (norm_nonneg _)
      _ = ‖T * U‖ := mul_one _

private theorem hasDerivAt_exp_comp_smul_clm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ} (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (φ u • M))
      (φ' • (NormedSpace.exp (φ s • M) * M)) s := by
  simpa only [Function.comp_def] using
    HasDerivAt.scomp (𝕜 := ℝ) s (hasDerivAt_exp_smul_const M (φ s)) hφ

private theorem hasDerivAt_exp_comp_smul_clm' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : H →L[ℂ] H) {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ} (hφ : HasDerivAt φ φ' s) :
    HasDerivAt (fun u : ℝ => NormedSpace.exp (φ u • M))
      (φ' • (M * NormedSpace.exp (φ s • M))) s := by
  simpa only [Function.comp_def] using
    HasDerivAt.scomp (𝕜 := ℝ) s (hasDerivAt_exp_smul_const' M (φ s)) hφ

/-- **Hilbert-space self-adjoint Duhamel perturbation bound.**

For self-adjoint bounded operators `A, B : H →L[ℂ] H` and any real time `τ : ℝ`,
`‖exp(-(i τ) • A) - exp(-(i τ) • B)‖ ≤ |τ| * ‖A - B‖`. -/
theorem norm_exp_sub_exp_le_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (τ : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A)
        - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B)‖
      ≤ |τ| * ‖A - B‖ := by
  have hf₁ : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => NormedSpace.exp ((Complex.I * (u : ℂ) - Complex.I * (τ : ℂ)) • A))
        (Complex.I • (NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A) * A)) s := by
    intro s
    have hc : HasDerivAt (fun u : ℝ => Complex.I * (u : ℂ) - Complex.I * (τ : ℂ)) Complex.I s := by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).sub_const
        (Complex.I * (τ : ℂ))
    exact hasDerivAt_exp_comp_smul_clm A hc
  have hf₂ : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => NormedSpace.exp (-(Complex.I * (u : ℂ)) • B))
        ((-Complex.I) • (B * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B))) s := by
    intro s
    have hc : HasDerivAt (fun u : ℝ => -(Complex.I * (u : ℂ))) (-Complex.I) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).fun_neg
    exact hasDerivAt_exp_comp_smul_clm' B hc
  have hderiv : ∀ s : ℝ,
      HasDerivAt
        (fun u : ℝ => NormedSpace.exp ((Complex.I * (u : ℂ) - Complex.I * (τ : ℂ)) • A)
          * NormedSpace.exp (-(Complex.I * (u : ℂ)) • B))
        (NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
          * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)) s := by
    intro s
    have halg : NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
          * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)
        = Complex.I • (NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A) * A)
            * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)
          + NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
            * ((-Complex.I) • (B * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B))) := by
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm, sub_eq_add_neg, add_mul,
        mul_add, smul_add, neg_mul, mul_neg, smul_neg, neg_smul]
    rw [halg]
    exact (hf₁ s).mul (hf₂ s)
  have hcont : Continuous fun s : ℝ =>
      NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
        * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B) := by
    have he₁ : Continuous fun s : ℝ =>
        NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A) :=
      continuous_iff_continuousAt.mpr fun s => (hf₁ s).continuousAt
    have he₂ : Continuous fun s : ℝ =>
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • B) :=
      continuous_iff_continuousAt.mpr fun s => (hf₂ s).continuousAt
    exact (he₁.mul continuous_const).mul he₂
  have hftc : (∫ s in (0 : ℝ)..τ,
        NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
          * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B))
      = (NormedSpace.exp ((Complex.I * (τ : ℂ) - Complex.I * (τ : ℂ)) • A)
          * NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B))
        - (NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) • A)
          * NormedSpace.exp (-(Complex.I * ((0 : ℝ) : ℂ)) • B)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable 0 τ)
  have hnorm_eq : ∀ s : ℝ,
      ‖NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
        * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)‖
        = ‖A - B‖ := by
    intro s
    have hz₁ := star_I_mul_sub_real s τ
    have hz₂ : star (-(Complex.I * (s : ℂ))) = -(-(Complex.I * (s : ℂ))) := by
      have h0 : (-(Complex.I * (s : ℂ))) = Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (s : ℂ) := by
        simp
      rw [h0]; exact star_I_mul_sub_real 0 s
    have hU₁ := exp_smul_star_mul_self hA hz₁
    have hU₂ := exp_smul_star_mul_self hB hz₂
    have hU₂' := exp_smul_mul_star_self hB hz₂
    calc ‖NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
          * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)‖
        = ‖NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
            * (Complex.I • (A - B))‖ := opNorm_mul_unitary hU₂ hU₂' _
      _ = ‖Complex.I • (A - B)‖ := opNorm_unitary_mul hU₁ _
      _ = ‖A - B‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hend_t : NormedSpace.exp ((Complex.I * (τ : ℂ) - Complex.I * (τ : ℂ)) • A)
        * NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B)
      = NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B) := by
    rw [sub_self, zero_smul, NormedSpace.exp_zero, one_mul]
  have hend_0 : NormedSpace.exp ((Complex.I * ((0 : ℝ) : ℂ) - Complex.I * (τ : ℂ)) • A)
        * NormedSpace.exp (-(Complex.I * ((0 : ℝ) : ℂ)) • B)
      = NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A) := by
    simp [NormedSpace.exp_zero]
  rw [hend_t, hend_0] at hftc
  have hdiff : NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A)
        - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B)
      = -(∫ s in (0 : ℝ)..τ,
          NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
            * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B)) := by
    rw [hftc, neg_sub]
  rw [hdiff, norm_neg]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖A - B‖)
    (f := fun s : ℝ => NormedSpace.exp ((Complex.I * (s : ℂ) - Complex.I * (τ : ℂ)) • A)
      * (Complex.I • (A - B)) * NormedSpace.exp (-(Complex.I * (s : ℂ)) • B))
    (a := 0) (b := τ) (fun s _ => le_of_eq (hnorm_eq s))
  simpa [mul_comm] using hle

/-- **Second-order Taylor remainder bound** for a self-adjoint unitary group:
`‖exp(-(i τ) • A) - 1 - (-(i τ)) • A‖ ≤ τ ^ 2 * ‖A‖ ^ 2`. -/
theorem norm_exp_sub_one_sub_smul_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjoint A) (τ : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A) - 1 - (-(Complex.I * (τ : ℂ))) • A‖
      ≤ τ ^ 2 * ‖A‖ ^ 2 := by
  have hf : ∀ s : ℝ,
      HasDerivAt (fun u : ℝ => NormedSpace.exp (-(Complex.I * (u : ℂ)) • A) - 1
          - (-(Complex.I * (u : ℂ))) • A)
        ((-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A)) s := by
    intro s
    have hc : HasDerivAt (fun u : ℝ => -(Complex.I * (u : ℂ))) (-Complex.I) s := by
      simpa using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).fun_neg
    have h₁ := (hasDerivAt_exp_comp_smul_clm A hc).sub_const (1 : H →L[ℂ] H)
    have h₂_raw := (hasDerivAt_id s).smul_const ((-Complex.I) • A)
    have hsub := h₁.sub h₂_raw
    have hfun_eq : (fun x : ℝ => (NormedSpace.exp (-(Complex.I * (x : ℂ)) • A) - 1)
          - id x • ((-Complex.I) • A))
        = (fun u : ℝ => NormedSpace.exp (-(Complex.I * (u : ℂ)) • A) - 1
            - (-(Complex.I * (u : ℂ))) • A) := by
      ext u x
      simp only [sub_apply, smul_apply, id_eq, sub_right_inj]
      have hsmul : (Complex.I * (u : ℂ)) • A x = u • (Complex.I • A x) := by
        rw [mul_comm Complex.I (u : ℂ), mul_smul,
          ← congrFun RCLike.ofReal_eq_complex_ofReal u,
          ← RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simp only [neg_smul, smul_neg, hsmul]
    have halg : (-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A)
        = (-Complex.I) • (NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) * A)
            - (1 : ℝ) • ((-Complex.I) • A) := by
      rw [one_smul, sub_mul, one_mul, smul_sub]
    rw [← hfun_eq, halg]
    exact hsub
  have hcont : Continuous fun s : ℝ =>
      (-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A) := by
    have he : Continuous fun s : ℝ => NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) := by
      refine continuous_iff_continuousAt.mpr fun s => ?_
      have hc : HasDerivAt (fun u : ℝ => -(Complex.I * (u : ℂ))) (-Complex.I) s := by
        simpa using (((hasDerivAt_id s).ofReal_comp).const_mul Complex.I).fun_neg
      exact (hasDerivAt_exp_comp_smul_clm A hc).continuousAt
    exact (continuous_const (y := (-Complex.I : ℂ))).smul
      ((he.sub (continuous_const (y := (1 : H →L[ℂ] H)))).mul (continuous_const (y := A)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
    (fun s _ => hf s) (hcont.intervalIntegrable 0 τ)
  have hzero : NormedSpace.exp (-(Complex.I * ((0 : ℝ) : ℂ)) • A) - 1
      - (-(Complex.I * ((0 : ℝ) : ℂ))) • A = 0 := by
    simp [NormedSpace.exp_zero]
  rw [hzero, sub_zero] at hftc
  rw [← hftc]
  have hpt : ∀ s ∈ Set.uIoc (0 : ℝ) τ,
      ‖(-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A)‖
        ≤ |τ| * ‖A‖ ^ 2 := by
    intro s hs
    have hs_abs : |s| ≤ |τ| := by
      rcases Set.mem_uIoc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (le_of_lt h1), abs_of_nonneg (le_trans (le_of_lt h1) h2)]
        exact h2
      · rw [abs_of_nonpos h2, abs_of_nonpos (le_of_lt (lt_of_lt_of_le h1 h2))]
        linarith
    have hexp0 : (1 : H →L[ℂ] H) = NormedSpace.exp (-(Complex.I * (s : ℂ)) • (0 : H →L[ℂ] H)) := by
      simp [NormedSpace.exp_zero]
    have hduhamel : ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1‖ ≤ |s| * ‖A‖ := by
      rw [hexp0]
      simpa using norm_exp_sub_exp_le_of_isSelfAdjoint hA (IsSelfAdjoint.zero _) s
    calc ‖(-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A)‖
        = ‖(NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A‖ := by
          rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
      _ ≤ ‖NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1‖ * ‖A‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (|s| * ‖A‖) * ‖A‖ := mul_le_mul_of_nonneg_right hduhamel (norm_nonneg A)
      _ ≤ (|τ| * ‖A‖) * ‖A‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg A)) (norm_nonneg A)
      _ = |τ| * ‖A‖ ^ 2 := by ring
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := |τ| * ‖A‖ ^ 2)
    (a := 0) (b := τ) hpt
  calc ‖∫ s in (0 : ℝ)..τ,
          (-Complex.I) • ((NormedSpace.exp (-(Complex.I * (s : ℂ)) • A) - 1) * A)‖
      ≤ (|τ| * ‖A‖ ^ 2) * |τ - 0| := hle
    _ = τ ^ 2 * ‖A‖ ^ 2 := by rw [sub_zero]; nlinarith [sq_abs τ]

/-- **`L²(μ)` self-adjoint Duhamel perturbation bound.** -/
theorem norm_exp_sub_exp_lp_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)}
    (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (τ : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A)
        - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • B)‖
      ≤ |τ| * ‖A - B‖ :=
  norm_exp_sub_exp_le_of_isSelfAdjoint hA hB τ

end HilbertDuhamel

namespace Graphon

section CutNormToOperatorNorm

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Graphon Duhamel perturbation bound.**

For any two graphons `W, U : Graphon Ω μ` on a finite measure space and any
real time `τ : ℝ`,
`‖W.evolve τ - U.evolve τ‖ ≤ |τ| * ‖W.op - U.op‖`. -/
theorem norm_evolve_sub_evolve_le [IsFiniteMeasure μ]
    (W U : Graphon Ω μ) (τ : ℝ) :
    ‖W.evolve τ - U.evolve τ‖ ≤ |τ| * ‖W.op - U.op‖ := by
  unfold Graphon.evolve
  rw [show (-Complex.I) * (τ : ℂ) = -(Complex.I * (τ : ℂ)) by ring]
  exact norm_exp_sub_exp_lp_le W.op_isSelfAdjoint U.op_isSelfAdjoint τ

/-! ## 2. Cut-Norm to `L²`-Operator-Norm Bound & Unconditional CTQW Convergence -/

/-- Uniform bound on rectangle integrals of `W.kernel - U.kernel` over a finite
measure space. -/
private theorem norm_rect_integral_sub_le [IsFiniteMeasure μ]
    (W U : Graphon Ω μ) (S T : Set Ω) :
    ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖
      ≤ (max W.essBound 0 + max U.essBound 0) * (μ Set.univ).toReal ^ 2 := by
  set B₀ : ℝ := max W.essBound 0 + max U.essBound 0
  have hB₀ : 0 ≤ B₀ := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hW_int : Integrable (Function.uncurry W.kernel) (μ.prod μ) :=
    Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded
  have hU_int : Integrable (Function.uncurry U.kernel) (μ.prod μ) :=
    Graphplay.ForMathlib.kernel_integrable U.measurable.aestronglyMeasurable U.bounded
  have hD_int : Integrable (fun p : Ω × Ω => W.kernel p.1 p.2 - U.kernel p.1 p.2) (μ.prod μ) :=
    hW_int.sub hU_int
  have hD_bdd : ∀ᵐ p ∂(μ.prod μ), ‖W.kernel p.1 p.2 - U.kernel p.1 p.2‖ ≤ B₀ := by
    filter_upwards [W.bounded, U.bounded] with p hpW hpU
    calc ‖W.kernel p.1 p.2 - U.kernel p.1 p.2‖
        ≤ ‖Function.uncurry W.kernel p‖ + ‖Function.uncurry U.kernel p‖ := norm_sub_le _ _
      _ ≤ max W.essBound 0 + max U.essBound 0 :=
          add_le_add (hpW.trans (le_max_left _ _)) (hpU.trans (le_max_left _ _))
  have hprod_eq : ∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ
      = ∫ p in S ×ˢ T, (W.kernel p.1 p.2 - U.kernel p.1 p.2) ∂(μ.prod μ) :=
    (setIntegral_prod (fun p : Ω × Ω => W.kernel p.1 p.2 - U.kernel p.1 p.2)
      hD_int.integrableOn).symm
  rw [hprod_eq]
  have hrest_bdd : ∀ᵐ p ∂(μ.prod μ).restrict (S ×ˢ T),
      ‖W.kernel p.1 p.2 - U.kernel p.1 p.2‖ ≤ B₀ :=
    ae_restrict_of_ae hD_bdd
  calc ‖∫ p in S ×ˢ T, (W.kernel p.1 p.2 - U.kernel p.1 p.2) ∂(μ.prod μ)‖
      ≤ B₀ * ((μ.prod μ).restrict (S ×ˢ T)).real Set.univ :=
        norm_integral_le_of_norm_le_const hrest_bdd
    _ ≤ B₀ * (μ.prod μ).real Set.univ := by
        refine mul_le_mul_of_nonneg_left ?_ hB₀
        simp only [measureReal_def, Measure.restrict_apply_univ]
        exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
    _ = B₀ * (μ Set.univ).toReal ^ 2 := by
        simp only [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
          ENNReal.toReal_mul, sq]

/-- `cutNormDiff W U` is nonnegative on any finite measure space. -/
theorem cutNormDiff_nonneg [IsFiniteMeasure μ] (W U : Graphon Ω μ) :
    0 ≤ cutNormDiff W U := by
  unfold cutNormDiff
  set M₀ := (max W.essBound 0 + max U.essBound 0) * (μ Set.univ).toReal ^ 2
  have hM₀ : 0 ≤ M₀ :=
    mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _)
  have hbdd_T : ∀ S : Set Ω, BddAbove (Set.range fun T : Set Ω =>
      ⨆ (_ : MeasurableSet T), ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖) := by
    intro S
    refine ⟨M₀, ?_⟩
    rintro _ ⟨T, rfl⟩
    by_cases hT : MeasurableSet T
    · have : Nonempty (MeasurableSet T) := ⟨hT⟩
      exact ciSup_le fun _ => norm_rect_integral_sub_le W U S T
    · have : IsEmpty (MeasurableSet T) := ⟨hT⟩
      simpa using hM₀
  have hbdd_S : BddAbove (Set.range fun S : Set Ω =>
      ⨆ (_ : MeasurableSet S) (T : Set Ω) (_ : MeasurableSet T),
        ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨S, rfl⟩
    by_cases hS : MeasurableSet S
    · have : Nonempty (MeasurableSet S) := ⟨hS⟩
      refine ciSup_le fun _ => ciSup_le fun T => ?_
      by_cases hT : MeasurableSet T
      · have : Nonempty (MeasurableSet T) := ⟨hT⟩
        exact ciSup_le fun _ => norm_rect_integral_sub_le W U S T
      · have : IsEmpty (MeasurableSet T) := ⟨hT⟩
        simpa using hM₀
    · have : IsEmpty (MeasurableSet S) := ⟨hS⟩
      simpa using hM₀
  calc (0 : ℝ)
      = ‖∫ x in (∅ : Set Ω), ∫ y in (∅ : Set Ω), (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ := by simp
    _ ≤ ⨆ (_ : MeasurableSet (∅ : Set Ω)),
          ‖∫ x in (∅ : Set Ω), ∫ y in (∅ : Set Ω), (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ :=
        le_ciSup ⟨M₀, by rintro _ ⟨_, rfl⟩; exact norm_rect_integral_sub_le W U ∅ ∅⟩
          MeasurableSet.empty
    _ ≤ ⨆ (T : Set Ω) (_ : MeasurableSet T),
          ‖∫ x in (∅ : Set Ω), ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ :=
        le_ciSup (hbdd_T ∅) ∅
    _ ≤ ⨆ (_ : MeasurableSet (∅ : Set Ω)) (T : Set Ω) (_ : MeasurableSet T),
          ‖∫ x in (∅ : Set Ω), ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ := by
        refine le_ciSup ⟨M₀, ?_⟩ MeasurableSet.empty
        rintro _ ⟨_, rfl⟩
        refine ciSup_le fun T => ?_
        by_cases hT : MeasurableSet T
        · have : Nonempty (MeasurableSet T) := ⟨hT⟩
          exact ciSup_le fun _ => norm_rect_integral_sub_le W U ∅ T
        · have : IsEmpty (MeasurableSet T) := ⟨hT⟩
          simpa using hM₀
    _ ≤ _ := le_ciSup hbdd_S ∅

/-- Every measurable rectangle integral of `W.kernel - U.kernel` is bounded by
`cutNormDiff W U`. -/
theorem norm_setIntegral_sub_le_cutNormDiff [IsFiniteMeasure μ]
    (W U : Graphon Ω μ) {S T : Set Ω} (hS : MeasurableSet S) (hT : MeasurableSet T) :
    ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ ≤ cutNormDiff W U := by
  unfold cutNormDiff
  set M₀ := (max W.essBound 0 + max U.essBound 0) * (μ Set.univ).toReal ^ 2
  have hM₀ : 0 ≤ M₀ :=
    mul_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _)
  have hbdd_T : BddAbove (Set.range fun T' : Set Ω =>
      ⨆ (_ : MeasurableSet T'), ‖∫ x in S, ∫ y in T', (W.kernel x y - U.kernel x y) ∂μ ∂μ‖) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨T', rfl⟩
    by_cases hT' : MeasurableSet T'
    · have : Nonempty (MeasurableSet T') := ⟨hT'⟩
      exact ciSup_le fun _ => norm_rect_integral_sub_le W U S T'
    · have : IsEmpty (MeasurableSet T') := ⟨hT'⟩
      simpa using hM₀
  have hbdd_S : BddAbove (Set.range fun S' : Set Ω =>
      ⨆ (_ : MeasurableSet S') (T' : Set Ω) (_ : MeasurableSet T'),
        ‖∫ x in S', ∫ y in T', (W.kernel x y - U.kernel x y) ∂μ ∂μ‖) := by
    refine ⟨M₀, ?_⟩
    rintro _ ⟨S', rfl⟩
    by_cases hS' : MeasurableSet S'
    · have : Nonempty (MeasurableSet S') := ⟨hS'⟩
      refine ciSup_le fun _ => ciSup_le fun T' => ?_
      by_cases hT' : MeasurableSet T'
      · have : Nonempty (MeasurableSet T') := ⟨hT'⟩
        exact ciSup_le fun _ => norm_rect_integral_sub_le W U S' T'
      · have : IsEmpty (MeasurableSet T') := ⟨hT'⟩
        simpa using hM₀
    · have : IsEmpty (MeasurableSet S') := ⟨hS'⟩
      simpa using hM₀
  calc ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖
      ≤ ⨆ (_ : MeasurableSet T), ‖∫ x in S, ∫ y in T, (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ :=
        le_ciSup ⟨M₀, by rintro _ ⟨_, rfl⟩; exact norm_rect_integral_sub_le W U S T⟩ hT
    _ ≤ ⨆ (T' : Set Ω) (_ : MeasurableSet T'),
          ‖∫ x in S, ∫ y in T', (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ :=
        le_ciSup hbdd_T T
    _ ≤ ⨆ (_ : MeasurableSet S) (T' : Set Ω) (_ : MeasurableSet T'),
          ‖∫ x in S, ∫ y in T', (W.kernel x y - U.kernel x y) ∂μ ∂μ‖ := by
        refine le_ciSup ⟨M₀, ?_⟩ hS
        rintro _ ⟨_, rfl⟩
        refine ciSup_le fun T' => ?_
        by_cases hT' : MeasurableSet T'
        · have : Nonempty (MeasurableSet T') := ⟨hT'⟩
          exact ciSup_le fun _ => norm_rect_integral_sub_le W U S T'
        · have : IsEmpty (MeasurableSet T') := ⟨hT'⟩
          simpa using hM₀
    _ ≤ _ := le_ciSup hbdd_S S

omit [MeasurableSpace Ω] in
/-- Pointwise staircase approximation of a `[0, 1]`-valued function `u`:
`u_N(x) = (1 / N) * ∑_{k < N} 1_{(k+1)/N ≤ u(x)}` equals `⌊N * u(x)⌋₊ / N`, so
`0 ≤ u_N(x) ≤ 1` and `|u(x) - u_N(x)| ≤ 1 / N`. -/
private theorem staircase_approx {u : Ω → ℝ} {x : Ω} (hu0 : 0 ≤ u x) (hu1 : u x ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    let uN : ℝ := (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ({z : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u z}.indicator (fun _ => (1 : ℝ)) x)
    (0 ≤ uN ∧ uN ≤ 1) ∧ |u x - uN| ≤ (N : ℝ)⁻¹ := by
  intro uN
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set m : ℕ := ⌊u x * (N : ℝ)⌋₊
  have hm_le_N : m ≤ N := by
    refine Nat.floor_le_of_le ?_
    calc u x * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hu1 hNR.le
      _ = (N : ℝ) := one_mul _
  have hsum_eq : (∑ k ∈ Finset.range N,
      ({z : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u z}.indicator (fun _ => (1 : ℝ)) x))
      = (m : ℝ) := by
    have hterm : ∀ k ∈ Finset.range N,
        ({z : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u z}.indicator (fun _ => (1 : ℝ)) x)
          = if k < m then (1 : ℝ) else 0 := by
      intro k _
      have hiff : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u x ↔ k < m := by
        rw [div_le_iff₀ hNR, ← Nat.le_floor_iff (mul_nonneg hu0 hNR.le)]
        exact_mod_cast Nat.succ_le_iff
      by_cases hk : k < m
      · have hmem : x ∈ {z : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u z} := hiff.mpr hk
        simp only [Set.indicator_of_mem hmem, hk, ↓reduceIte]
      · have hnmem : x ∉ {z : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u z} := fun h => hk (hiff.mp h)
        simp only [Set.indicator_of_notMem hnmem, hk, ↓reduceIte]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : (Finset.range N).filter (fun k => k < m) = Finset.range m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have huN_eq : uN = (m : ℝ) / (N : ℝ) := by
    dsimp [uN]; rw [hsum_eq, inv_mul_eq_div]
  have hm_le : (m : ℝ) ≤ u x * (N : ℝ) := Nat.floor_le (mul_nonneg hu0 hNR.le)
  have hm_gt : u x * (N : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one (u x * (N : ℝ))
  have huN_le_u : uN ≤ u x := by
    rw [huN_eq, div_le_iff₀ hNR]; exact hm_le
  have hu_sub_le : u x - uN ≤ (N : ℝ)⁻¹ := by
    rw [huN_eq, ← one_div]
    rw [le_div_iff₀ hNR, sub_mul, div_mul_cancel₀ _ hNR.ne']
    linarith
  refine ⟨⟨?_, huN_le_u.trans hu1⟩, ?_⟩
  · rw [huN_eq]; positivity
  · rw [abs_of_nonneg (sub_nonneg.mpr huN_le_u)]
    exact hu_sub_le

set_option maxHeartbeats 600000 in
/-- `[0, 1]`-valued bilinear cut-norm bound for an everywhere-bounded measurable
kernel `D`. -/
private theorem norm_integral_unit_real_le [IsFiniteMeasure μ]
    {D : Ω → Ω → ℂ} {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (_hC : 0 ≤ C)
    (hD_meas : Measurable (Function.uncurry D))
    (hD_bdd : ∀ x y, ‖D x y‖ ≤ B₀)
    (hD_rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ ≤ C)
    {u v : Ω → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv01 : ∀ y, 0 ≤ v y ∧ v y ≤ 1) :
    ‖∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ‖ ≤ C := by
  have hint_prod : ∀ (F : Ω → Ω → ℂ) (K : ℝ), 0 ≤ K →
      Measurable (Function.uncurry F) → (∀ x y, ‖F x y‖ ≤ K) →
      Integrable (fun p : Ω × Ω => D p.1 p.2 * F p.1 p.2) (μ.prod μ) := by
    intro F K _hK hFm hFb
    refine Integrable.mono' (integrable_const (B₀ * K))
      (hD_meas.mul hFm).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul (hD_bdd p.1 p.2) (hFb p.1 p.2) (norm_nonneg _) hB₀
  have hstep : ∀ n : ℕ,
      ‖∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ‖
        ≤ C + B₀ * (2 / ((n + 1 : ℕ) : ℝ)) * (μ Set.univ).toReal ^ 2 := by
    intro n
    set N : ℕ := n + 1
    have hN : 0 < N := Nat.succ_pos n
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set S : ℕ → Set Ω := fun j => {x : Ω | ((j + 1 : ℕ) : ℝ) / (N : ℝ) ≤ u x}
    set T : ℕ → Set Ω := fun k => {y : Ω | ((k + 1 : ℕ) : ℝ) / (N : ℝ) ≤ v y}
    have hS_meas : ∀ j, MeasurableSet (S j) := fun _ => hu_meas measurableSet_Ici
    have hT_meas : ∀ k, MeasurableSet (T k) := fun _ => hv_meas measurableSet_Ici
    set uN : Ω → ℝ := fun x => (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (S j).indicator (fun _ => (1 : ℝ)) x
    set vN : Ω → ℝ := fun y => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, (T k).indicator (fun _ => (1 : ℝ)) y
    have huN_meas : Measurable uN :=
      measurable_const.mul (Finset.measurable_sum (Finset.range N) fun j _ => measurable_const.indicator (hS_meas j))
    have hvN_meas : Measurable vN :=
      measurable_const.mul (Finset.measurable_sum (Finset.range N) fun k _ => measurable_const.indicator (hT_meas k))
    have hrect_int : ∀ j k, Integrable (fun p : Ω × Ω =>
        D p.1 p.2 * ((S j).indicator (fun _ => (1 : ℂ)) p.1 *
          (T k).indicator (fun _ => (1 : ℂ)) p.2)) (μ.prod μ) := by
      intro j k
      refine hint_prod
        (fun x y => (S j).indicator (fun _ => (1 : ℂ)) x * (T k).indicator (fun _ => (1 : ℂ)) y)
        1 zero_le_one ?_ (fun x y => ?_)
      · exact ((measurable_const.indicator (hS_meas j)).comp measurable_fst).mul
          ((measurable_const.indicator (hT_meas k)).comp measurable_snd)
      · rw [norm_mul]
        have h1 : ‖(S j).indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := by
          by_cases hx : x ∈ S j <;> simp [hx]
        have h2 : ‖(T k).indicator (fun _ => (1 : ℂ)) y‖ ≤ 1 := by
          by_cases hy : y ∈ T k <;> simp [hy]
        nlinarith [norm_nonneg ((S j).indicator (fun _ => (1 : ℂ)) x),
          norm_nonneg ((T k).indicator (fun _ => (1 : ℂ)) y)]
    have hrect_eq : ∀ j k,
        (∫ p : Ω × Ω, D p.1 p.2 * ((S j).indicator (fun _ => (1 : ℂ)) p.1 *
          (T k).indicator (fun _ => (1 : ℂ)) p.2) ∂(μ.prod μ))
          = ∫ x in S j, ∫ y in T k, D x y ∂μ ∂μ := by
      intro j k
      have h_ind : (fun p : Ω × Ω => D p.1 p.2 * ((S j).indicator (fun _ => (1 : ℂ)) p.1 *
          (T k).indicator (fun _ => (1 : ℂ)) p.2))
          = (S j ×ˢ T k).indicator (fun p : Ω × Ω => D p.1 p.2) := by
        ext ⟨x, y⟩
        by_cases hx : x ∈ S j <;> by_cases hy : y ∈ T k <;>
          simp [Set.mem_prod, hx, hy]
      rw [h_ind, integral_indicator ((hS_meas j).prod (hT_meas k))]
      have hD_int : Integrable (fun p : Ω × Ω => D p.1 p.2) (μ.prod μ) := by
        simpa only [mul_one] using hint_prod (fun _ _ => 1) 1 zero_le_one measurable_const (fun _ _ => by simp)
      exact setIntegral_prod (fun p : Ω × Ω => D p.1 p.2) hD_int.integrableOn
    have huN_prod_int := hint_prod (fun x y => (uN x : ℂ) * (vN y : ℂ)) 1 zero_le_one
      ((Complex.continuous_ofReal.measurable.comp (huN_meas.comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp (hvN_meas.comp measurable_snd)))
      (fun x y => by
        have hx := (staircase_approx (hu01 x).1 (hu01 x).2 hN).1
        have hy := (staircase_approx (hv01 y).1 (hv01 y).2 hN).1
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hx.1,
          Real.norm_of_nonneg hy.1]
        nlinarith)
    have h_stair_eq : (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)
        = (((N : ℝ) ^ 2)⁻¹ : ℂ) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
            ∫ x in S j, ∫ y in T k, D x y ∂μ ∂μ := by
      have hswap : (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)
          = ∫ p : Ω × Ω, D p.1 p.2 * ((uN p.1 : ℂ) * (vN p.2 : ℂ)) ∂(μ.prod μ) := by
        simp_rw [mul_assoc]
        exact (integral_prod _ huN_prod_int).symm
      rw [hswap]
      have hexpand : ∀ p : Ω × Ω,
          D p.1 p.2 * ((uN p.1 : ℂ) * (vN p.2 : ℂ))
            = (((N : ℝ) ^ 2)⁻¹ : ℂ) * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
                D p.1 p.2 * ((S j).indicator (fun _ => (1 : ℂ)) p.1 *
                  (T k).indicator (fun _ => (1 : ℂ)) p.2) := by
        intro ⟨x, y⟩
        have hSc : ∀ j, (((S j).indicator (fun _ => (1 : ℝ)) x : ℝ) : ℂ)
            = (S j).indicator (fun _ => (1 : ℂ)) x := by
          intro j; by_cases hx : x ∈ S j <;> simp [hx]
        have hTc : ∀ k, (((T k).indicator (fun _ => (1 : ℝ)) y : ℝ) : ℂ)
            = (T k).indicator (fun _ => (1 : ℂ)) y := by
          intro k; by_cases hy : y ∈ T k <;> simp [hy]
        dsimp [uN, vN]
        push_cast
        simp_rw [hSc, hTc]
        have halg : ∀ A B : ℂ, D x y * ((N : ℂ)⁻¹ * A * ((N : ℂ)⁻¹ * B))
            = ((N : ℂ) ^ 2)⁻¹ * (D x y * (A * B)) := fun _ _ => by ring
        rw [halg]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hexpand]
      rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
        integrable_finsetSum _ (fun k _ => hrect_int j k))]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finsetSum _ (fun k _ => hrect_int j k)]
      refine Finset.sum_congr rfl fun k _ => hrect_eq j k
    have h_stair_norm : ‖∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ‖ ≤ C := by
      have hNnorm : ‖(((N : ℝ) ^ 2)⁻¹ : ℂ)‖ = ((N : ℝ) ^ 2)⁻¹ := by simp
      rw [h_stair_eq, norm_mul, hNnorm]
      calc ((N : ℝ) ^ 2)⁻¹ * ‖∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              ∫ x in S j, ∫ y in T k, D x y ∂μ ∂μ‖
          ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N,
              ‖∑ k ∈ Finset.range N, ∫ x in S j, ∫ y in T k, D x y ∂μ ∂μ‖ := by
            gcongr; exact norm_sum_le _ _
        _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
              ‖∫ x in S j, ∫ y in T k, D x y ∂μ ∂μ‖ := by
            gcongr with j _; exact norm_sum_le _ _
        _ ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _j ∈ Finset.range N, ∑ _k ∈ Finset.range N, C := by
            gcongr with j _ k _
            exact hD_rect (S j) (T k) (hS_meas j) (hT_meas k)
        _ = C := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [hNR.ne']
    have hu_prod_int := hint_prod (fun x y => (u x : ℂ) * (v y : ℂ)) 1 zero_le_one
      ((Complex.continuous_ofReal.measurable.comp (hu_meas.comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp (hv_meas.comp measurable_snd)))
      (fun x y => by
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hu01 x).1, Real.norm_of_nonneg (hv01 y).1]
        calc u x * v y ≤ 1 * 1 := mul_le_mul (hu01 x).2 (hv01 y).2 (hv01 y).1 zero_le_one
          _ = 1 := one_mul 1)
    have hdiff_le : ‖(∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ)
        - (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)‖
        ≤ B₀ * (2 / (N : ℝ)) * (μ Set.univ).toReal ^ 2 := by
      have h1 : (∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ)
          = ∫ p : Ω × Ω, D p.1 p.2 * ((u p.1 : ℂ) * (v p.2 : ℂ)) ∂(μ.prod μ) := by
        simp_rw [mul_assoc]; exact (integral_prod _ hu_prod_int).symm
      have h2 : (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)
          = ∫ p : Ω × Ω, D p.1 p.2 * ((uN p.1 : ℂ) * (vN p.2 : ℂ)) ∂(μ.prod μ) := by
        simp_rw [mul_assoc]; exact (integral_prod _ huN_prod_int).symm
      rw [h1, h2, ← integral_sub hu_prod_int huN_prod_int]
      have hpt_diff : ∀ p : Ω × Ω,
          ‖D p.1 p.2 * ((u p.1 : ℂ) * (v p.2 : ℂ))
            - D p.1 p.2 * ((uN p.1 : ℂ) * (vN p.2 : ℂ))‖
            ≤ B₀ * (2 / (N : ℝ)) := by
        intro ⟨x, y⟩
        have hux := staircase_approx (hu01 x).1 (hu01 x).2 hN
        have hvy := staircase_approx (hv01 y).1 (hv01 y).2 hN
        rw [← mul_sub, norm_mul]
        have hscalar : ‖(u x : ℂ) * (v y : ℂ) - (uN x : ℂ) * (vN y : ℂ)‖ ≤ 2 / (N : ℝ) := by
          have hcast : (u x : ℂ) * (v y : ℂ) - (uN x : ℂ) * (vN y : ℂ)
              = (((u x - uN x) * v y + uN x * (v y - vN y) : ℝ) : ℂ) := by push_cast; ring
          rw [hcast, Complex.norm_real, Real.norm_eq_abs]
          calc |(u x - uN x) * v y + uN x * (v y - vN y)|
              ≤ |(u x - uN x) * v y| + |uN x * (v y - vN y)| := abs_add_le _ _
            _ = |u x - uN x| * |v y| + |uN x| * |v y - vN y| := by rw [abs_mul, abs_mul]
            _ ≤ (N : ℝ)⁻¹ * 1 + 1 * (N : ℝ)⁻¹ := by
                rw [abs_of_nonneg (hv01 y).1, abs_of_nonneg hux.1.1]
                exact add_le_add
                  (mul_le_mul hux.2 (hv01 y).2 (hv01 y).1 (by positivity))
                  (mul_le_mul hux.1.2 hvy.2 (abs_nonneg _) zero_le_one)
            _ = 2 / (N : ℝ) := by ring
        exact mul_le_mul (hD_bdd x y) hscalar (norm_nonneg _) hB₀
      calc ‖∫ p : Ω × Ω, (D p.1 p.2 * ((u p.1 : ℂ) * (v p.2 : ℂ))
              - D p.1 p.2 * ((uN p.1 : ℂ) * (vN p.2 : ℂ))) ∂(μ.prod μ)‖
          ≤ (B₀ * (2 / (N : ℝ))) * (μ.prod μ).real Set.univ :=
            norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hpt_diff)
        _ = B₀ * (2 / (N : ℝ)) * (μ Set.univ).toReal ^ 2 := by
            simp only [measureReal_def, ← Set.univ_prod_univ, Measure.prod_prod,
              ENNReal.toReal_mul, sq]
    calc ‖∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ‖
        ≤ ‖∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ‖
            + ‖(∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ)
                - (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)‖ := by
          simpa [add_sub_cancel] using norm_add_le
            (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ)
            ((∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ)
              - (∫ x, ∫ y, D x y * (uN x : ℂ) * (vN y : ℂ) ∂μ ∂μ))
      _ ≤ C + B₀ * (2 / (N : ℝ)) * (μ Set.univ).toReal ^ 2 := add_le_add h_stair_norm hdiff_le
  have htend : Filter.Tendsto
      (fun n : ℕ => C + B₀ * (2 / ((n + 1 : ℕ) : ℝ)) * (μ Set.univ).toReal ^ 2)
      Filter.atTop (nhds C) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    have h2 : Filter.Tendsto (fun n : ℕ => 2 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using hinv.const_mul (2 : ℝ)
    simpa using tendsto_const_nhds.add ((h2.const_mul B₀).mul_const ((μ Set.univ).toReal ^ 2))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hstep)

/-- `[-1, 1]`-valued real bilinear cut-norm bound: decomposing `f = f⁺ - f⁻` and
`g = g⁺ - g⁻` yields `4 * C`. -/
private theorem norm_integral_signed_real_le [IsFiniteMeasure μ]
    {D : Ω → Ω → ℂ} {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C)
    (hD_meas : Measurable (Function.uncurry D))
    (hD_bdd : ∀ x y, ‖D x y‖ ≤ B₀)
    (hD_rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ ≤ C)
    {f g : Ω → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ y, |g y| ≤ 1) :
    ‖∫ x, ∫ y, D x y * (f x : ℂ) * (g y : ℂ) ∂μ ∂μ‖ ≤ 4 * C := by
  set fP : Ω → ℝ := fun x => max (f x) 0
  set fM : Ω → ℝ := fun x => max (-f x) 0
  set gP : Ω → ℝ := fun y => max (g y) 0
  set gM : Ω → ℝ := fun y => max (-g y) 0
  have hfP_m : Measurable fP := hf_meas.max measurable_const
  have hfM_m : Measurable fM := hf_meas.neg.max measurable_const
  have hgP_m : Measurable gP := hg_meas.max measurable_const
  have hgM_m : Measurable gM := hg_meas.neg.max measurable_const
  have hfP_01 : ∀ x, 0 ≤ fP x ∧ fP x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf1 x)) zero_le_one⟩
  have hfM_01 : ∀ x, 0 ≤ fM x ∧ fM x ≤ 1 := fun x =>
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf1 x)) zero_le_one⟩
  have hgP_01 : ∀ y, 0 ≤ gP y ∧ gP y ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hg1 y)) zero_le_one⟩
  have hgM_01 : ∀ y, 0 ≤ gM y ∧ gM y ≤ 1 := fun y =>
    ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hg1 y)) zero_le_one⟩
  have hint : ∀ (u v : Ω → ℝ), Measurable u → Measurable v →
      (∀ x, 0 ≤ u x ∧ u x ≤ 1) → (∀ y, 0 ≤ v y ∧ v y ≤ 1) →
      Integrable (fun p : Ω × Ω => D p.1 p.2 * (u p.1 : ℂ) * (v p.2 : ℂ)) (μ.prod μ) := by
    intro u v hum hvm hu hv
    refine Integrable.mono' (integrable_const B₀)
      ((hD_meas.mul (Complex.continuous_ofReal.measurable.comp (hum.comp measurable_fst))).mul
        (Complex.continuous_ofReal.measurable.comp (hvm.comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hu x).1, Real.norm_of_nonneg (hv y).1]
    calc ‖D x y‖ * u x * v y ≤ B₀ * 1 * 1 :=
          mul_le_mul (mul_le_mul (hD_bdd x y) (hu x).2 (hu x).1 hB₀)
            (hv y).2 (hv y).1 (by positivity)
      _ = B₀ := by ring
  have hPP := hint fP gP hfP_m hgP_m hfP_01 hgP_01
  have hPM := hint fP gM hfP_m hgM_m hfP_01 hgM_01
  have hMP := hint fM gP hfM_m hgP_m hfM_01 hgP_01
  have hMM := hint fM gM hfM_m hgM_m hfM_01 hgM_01
  have hfg_int : Integrable (fun p : Ω × Ω => D p.1 p.2 * (f p.1 : ℂ) * (g p.2 : ℂ)) (μ.prod μ) := by
    have hsplit : (fun p : Ω × Ω => D p.1 p.2 * (f p.1 : ℂ) * (g p.2 : ℂ))
        = fun p => (D p.1 p.2 * (fP p.1 : ℂ) * (gP p.2 : ℂ)
            - D p.1 p.2 * (fP p.1 : ℂ) * (gM p.2 : ℂ))
          - (D p.1 p.2 * (fM p.1 : ℂ) * (gP p.2 : ℂ)
            - D p.1 p.2 * (fM p.1 : ℂ) * (gM p.2 : ℂ)) := by
      ext ⟨x, y⟩
      have hfx : f x = fP x - fM x := by
        dsimp [fP, fM]
        rcases le_total 0 (f x) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      have hgy : g y = gP y - gM y := by
        dsimp [gP, gM]
        rcases le_total 0 (g y) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      rw [hfx, hgy]; push_cast; ring
    rw [hsplit]
    exact (hPP.sub hPM).sub (hMP.sub hMM)
  have hsplit_fg : (fun p : Ω × Ω => D p.1 p.2 * (f p.1 : ℂ) * (g p.2 : ℂ))
      = fun p => (D p.1 p.2 * (fP p.1 : ℂ) * (gP p.2 : ℂ)
          - D p.1 p.2 * (fP p.1 : ℂ) * (gM p.2 : ℂ))
        - (D p.1 p.2 * (fM p.1 : ℂ) * (gP p.2 : ℂ)
          - D p.1 p.2 * (fM p.1 : ℂ) * (gM p.2 : ℂ)) := by
    ext ⟨x, y⟩
    have hfx : f x = fP x - fM x := by
      dsimp [fP, fM]
      rcases le_total 0 (f x) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    have hgy : g y = gP y - gM y := by
      dsimp [gP, gM]
      rcases le_total 0 (g y) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    rw [hfx, hgy]; push_cast; ring
  have hdecomp : (∫ x, ∫ y, D x y * (f x : ℂ) * (g y : ℂ) ∂μ ∂μ)
      = ((∫ x, ∫ y, D x y * (fP x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fP x : ℂ) * (gM y : ℂ) ∂μ ∂μ))
        - ((∫ x, ∫ y, D x y * (fM x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fM x : ℂ) * (gM y : ℂ) ∂μ ∂μ)) := by
    have h1 : Integrable (fun p : Ω × Ω => D p.1 p.2 * (fP p.1 : ℂ) * (gP p.2 : ℂ)
        - D p.1 p.2 * (fP p.1 : ℂ) * (gM p.2 : ℂ)) (μ.prod μ) := hPP.sub hPM
    have h2 : Integrable (fun p : Ω × Ω => D p.1 p.2 * (fM p.1 : ℂ) * (gP p.2 : ℂ)
        - D p.1 p.2 * (fM p.1 : ℂ) * (gM p.2 : ℂ)) (μ.prod μ) := hMP.sub hMM
    rw [← integral_prod _ hfg_int, ← integral_prod _ hPP, ← integral_prod _ hPM,
      ← integral_prod _ hMP, ← integral_prod _ hMM, hsplit_fg,
      integral_sub h1 h2, integral_sub hPP hPM, integral_sub hMP hMM]
  rw [hdecomp]
  have b1 := norm_integral_unit_real_le hB₀ hC hD_meas hD_bdd hD_rect hfP_m hgP_m hfP_01 hgP_01
  have b2 := norm_integral_unit_real_le hB₀ hC hD_meas hD_bdd hD_rect hfP_m hgM_m hfP_01 hgM_01
  have b3 := norm_integral_unit_real_le hB₀ hC hD_meas hD_bdd hD_rect hfM_m hgP_m hfM_01 hgP_01
  have b4 := norm_integral_unit_real_le hB₀ hC hD_meas hD_bdd hD_rect hfM_m hgM_m hfM_01 hgM_01
  calc ‖((∫ x, ∫ y, D x y * (fP x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fP x : ℂ) * (gM y : ℂ) ∂μ ∂μ))
        - ((∫ x, ∫ y, D x y * (fM x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fM x : ℂ) * (gM y : ℂ) ∂μ ∂μ))‖
      ≤ ‖(∫ x, ∫ y, D x y * (fP x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fP x : ℂ) * (gM y : ℂ) ∂μ ∂μ)‖
        + ‖(∫ x, ∫ y, D x y * (fM x : ℂ) * (gP y : ℂ) ∂μ ∂μ)
          - (∫ x, ∫ y, D x y * (fM x : ℂ) * (gM y : ℂ) ∂μ ∂μ)‖ := norm_sub_le _ _
    _ ≤ (‖∫ x, ∫ y, D x y * (fP x : ℂ) * (gP y : ℂ) ∂μ ∂μ‖
          + ‖∫ x, ∫ y, D x y * (fP x : ℂ) * (gM y : ℂ) ∂μ ∂μ‖)
        + (‖∫ x, ∫ y, D x y * (fM x : ℂ) * (gP y : ℂ) ∂μ ∂μ‖
          + ‖∫ x, ∫ y, D x y * (fM x : ℂ) * (gM y : ℂ) ∂μ ∂μ‖) :=
        add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
    _ ≤ (C + C) + (C + C) := add_le_add (add_le_add b1 b2) (add_le_add b3 b4)
    _ = 4 * C := by ring

/-- Complex bounded bilinear cut-norm bound: for measurable `φ, ψ : Ω → ℂ`
with `‖φ x‖ ≤ A` and `‖ψ y‖ ≤ B` (`0 ≤ A, B`),
`‖∫ x, ∫ y, D x y * φ x * ψ y ∂μ ∂μ‖ ≤ 16 * A * B * C`. -/
private theorem norm_integral_complex_bounded_le [IsFiniteMeasure μ]
    {D : Ω → Ω → ℂ} {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C)
    (hD_meas : Measurable (Function.uncurry D))
    (hD_bdd : ∀ x y, ‖D x y‖ ≤ B₀)
    (hD_rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ ≤ C)
    {φ ψ : Ω → ℂ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hφ_meas : Measurable φ) (hψ_meas : Measurable ψ)
    (hφ_bdd : ∀ x, ‖φ x‖ ≤ A) (hψ_bdd : ∀ y, ‖ψ y‖ ≤ B) :
    ‖∫ x, ∫ y, D x y * φ x * ψ y ∂μ ∂μ‖ ≤ 16 * A * B * C := by
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have h0 : ∀ x, φ x = 0 := fun x => norm_le_zero_iff.mp (hφ_bdd x)
    simp [h0]
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · have h0 : ∀ y, ψ y = 0 := fun y => norm_le_zero_iff.mp (hψ_bdd y)
    simp [h0]
  set φ₁ : Ω → ℂ := fun x => (A : ℂ)⁻¹ * φ x
  set ψ₁ : Ω → ℂ := fun y => (B : ℂ)⁻¹ * ψ y
  have hφ₁_m : Measurable φ₁ := measurable_const.mul hφ_meas
  have hψ₁_m : Measurable ψ₁ := measurable_const.mul hψ_meas
  have hφ₁_bdd : ∀ x, ‖φ₁ x‖ ≤ 1 := fun x => by
    dsimp [φ₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA]
    exact inv_mul_le_one_of_le₀ (hφ_bdd x) hA
  have hψ₁_bdd : ∀ y, ‖ψ₁ y‖ ≤ 1 := fun y => by
    dsimp [ψ₁]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB]
    exact inv_mul_le_one_of_le₀ (hψ_bdd y) hB
  set φR : Ω → ℝ := fun x => (φ₁ x).re
  set φI : Ω → ℝ := fun x => (φ₁ x).im
  set ψR : Ω → ℝ := fun y => (ψ₁ y).re
  set ψI : Ω → ℝ := fun y => (ψ₁ y).im
  have hφR_m : Measurable φR := Complex.continuous_re.measurable.comp hφ₁_m
  have hφI_m : Measurable φI := Complex.continuous_im.measurable.comp hφ₁_m
  have hψR_m : Measurable ψR := Complex.continuous_re.measurable.comp hψ₁_m
  have hψI_m : Measurable ψI := Complex.continuous_im.measurable.comp hψ₁_m
  have hφR_1 : ∀ x, |φR x| ≤ 1 := fun x => (Complex.abs_re_le_norm (φ₁ x)).trans (hφ₁_bdd x)
  have hφI_1 : ∀ x, |φI x| ≤ 1 := fun x => (Complex.abs_im_le_norm (φ₁ x)).trans (hφ₁_bdd x)
  have hψR_1 : ∀ y, |ψR y| ≤ 1 := fun y => (Complex.abs_re_le_norm (ψ₁ y)).trans (hψ₁_bdd y)
  have hψI_1 : ∀ y, |ψI y| ≤ 1 := fun y => (Complex.abs_im_le_norm (ψ₁ y)).trans (hψ₁_bdd y)
  have hint_real : ∀ (f g : Ω → ℝ), Measurable f → Measurable g →
      (∀ x, |f x| ≤ 1) → (∀ y, |g y| ≤ 1) →
      Integrable (fun p : Ω × Ω => D p.1 p.2 * (f p.1 : ℂ) * (g p.2 : ℂ)) (μ.prod μ) := by
    intro f g hfm hgm hf1 hg1
    refine Integrable.mono' (integrable_const B₀)
      ((hD_meas.mul (Complex.continuous_ofReal.measurable.comp (hfm.comp measurable_fst))).mul
        (Complex.continuous_ofReal.measurable.comp (hgm.comp measurable_snd))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x, y⟩ => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    calc ‖D x y‖ * |f x| * |g y| ≤ B₀ * 1 * 1 :=
          mul_le_mul (mul_le_mul (hD_bdd x y) (hf1 x) (abs_nonneg _) hB₀)
            (hg1 y) (abs_nonneg _) (by positivity)
      _ = B₀ := by ring
  have hRR := hint_real φR ψR hφR_m hψR_m hφR_1 hψR_1
  have hRI := hint_real φR ψI hφR_m hψI_m hφR_1 hψI_1
  have hIR := hint_real φI ψR hφI_m hψR_m hφI_1 hψR_1
  have hII := hint_real φI ψI hφI_m hψI_m hφI_1 hψI_1
  have hφ₁ψ₁_int : Integrable (fun p : Ω × Ω => D p.1 p.2 * φ₁ p.1 * ψ₁ p.2) (μ.prod μ) := by
    have hsplit : (fun p : Ω × Ω => D p.1 p.2 * φ₁ p.1 * ψ₁ p.2)
        = fun p => ((D p.1 p.2 * (φR p.1 : ℂ) * (ψR p.2 : ℂ)
            - D p.1 p.2 * (φI p.1 : ℂ) * (ψI p.2 : ℂ))
          + Complex.I * (D p.1 p.2 * (φR p.1 : ℂ) * (ψI p.2 : ℂ)
            + D p.1 p.2 * (φI p.1 : ℂ) * (ψR p.2 : ℂ))) := by
      ext ⟨x, y⟩
      have hx : φ₁ x = (φR x : ℂ) + Complex.I * (φI x : ℂ) := by
        simp [φR, φI, mul_comm Complex.I, Complex.re_add_im]
      have hy : ψ₁ y = (ψR y : ℂ) + Complex.I * (ψI y : ℂ) := by
        simp [ψR, ψI, mul_comm Complex.I, Complex.re_add_im]
      rw [hx, hy]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsplit]
    exact (hRR.sub hII).add ((hRI.add hIR).const_mul Complex.I)
  have hsplit_c : (fun p : Ω × Ω => D p.1 p.2 * φ₁ p.1 * ψ₁ p.2)
      = fun p => ((D p.1 p.2 * (φR p.1 : ℂ) * (ψR p.2 : ℂ)
          - D p.1 p.2 * (φI p.1 : ℂ) * (ψI p.2 : ℂ))
        + Complex.I * (D p.1 p.2 * (φR p.1 : ℂ) * (ψI p.2 : ℂ)
          + D p.1 p.2 * (φI p.1 : ℂ) * (ψR p.2 : ℂ))) := by
    ext ⟨x, y⟩
    have hx : φ₁ x = (φR x : ℂ) + Complex.I * (φI x : ℂ) := by
      simp [φR, φI, mul_comm Complex.I, Complex.re_add_im]
    have hy : ψ₁ y = (ψR y : ℂ) + Complex.I * (ψI y : ℂ) := by
      simp [ψR, ψI, mul_comm Complex.I, Complex.re_add_im]
    rw [hx, hy]; ring_nf; rw [Complex.I_sq]; ring
  have hunit_bound : ‖∫ x, ∫ y, D x y * φ₁ x * ψ₁ y ∂μ ∂μ‖ ≤ 16 * C := by
    have hdecomp : (∫ x, ∫ y, D x y * φ₁ x * ψ₁ y ∂μ ∂μ)
        = ((∫ x, ∫ y, D x y * (φR x : ℂ) * (ψR y : ℂ) ∂μ ∂μ)
            - (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψI y : ℂ) ∂μ ∂μ))
          + Complex.I * ((∫ x, ∫ y, D x y * (φR x : ℂ) * (ψI y : ℂ) ∂μ ∂μ)
            + (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψR y : ℂ) ∂μ ∂μ)) := by
      have hRe : Integrable (fun p : Ω × Ω => D p.1 p.2 * (φR p.1 : ℂ) * (ψR p.2 : ℂ)
          - D p.1 p.2 * (φI p.1 : ℂ) * (ψI p.2 : ℂ)) (μ.prod μ) := hRR.sub hII
      have hIm0 : Integrable (fun p : Ω × Ω => D p.1 p.2 * (φR p.1 : ℂ) * (ψI p.2 : ℂ)
          + D p.1 p.2 * (φI p.1 : ℂ) * (ψR p.2 : ℂ)) (μ.prod μ) := hRI.add hIR
      have hIm : Integrable (fun p : Ω × Ω => Complex.I * (D p.1 p.2 * (φR p.1 : ℂ) * (ψI p.2 : ℂ)
          + D p.1 p.2 * (φI p.1 : ℂ) * (ψR p.2 : ℂ))) (μ.prod μ) := hIm0.const_mul Complex.I
      rw [← integral_prod _ hφ₁ψ₁_int, ← integral_prod _ hRR, ← integral_prod _ hII,
        ← integral_prod _ hRI, ← integral_prod _ hIR, hsplit_c,
        integral_add hRe hIm,
        integral_sub hRR hII, integral_const_mul, integral_add hRI hIR]
    rw [hdecomp]
    have bRR := norm_integral_signed_real_le hB₀ hC hD_meas hD_bdd hD_rect hφR_m hψR_m hφR_1 hψR_1
    have bII := norm_integral_signed_real_le hB₀ hC hD_meas hD_bdd hD_rect hφI_m hψI_m hφI_1 hψI_1
    have bRI := norm_integral_signed_real_le hB₀ hC hD_meas hD_bdd hD_rect hφR_m hψI_m hφR_1 hψI_1
    have bIR := norm_integral_signed_real_le hB₀ hC hD_meas hD_bdd hD_rect hφI_m hψR_m hφI_1 hψR_1
    calc ‖((∫ x, ∫ y, D x y * (φR x : ℂ) * (ψR y : ℂ) ∂μ ∂μ)
            - (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψI y : ℂ) ∂μ ∂μ))
          + Complex.I * ((∫ x, ∫ y, D x y * (φR x : ℂ) * (ψI y : ℂ) ∂μ ∂μ)
            + (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψR y : ℂ) ∂μ ∂μ))‖
        ≤ ‖(∫ x, ∫ y, D x y * (φR x : ℂ) * (ψR y : ℂ) ∂μ ∂μ)
            - (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψI y : ℂ) ∂μ ∂μ)‖
          + ‖Complex.I * ((∫ x, ∫ y, D x y * (φR x : ℂ) * (ψI y : ℂ) ∂μ ∂μ)
            + (∫ x, ∫ y, D x y * (φI x : ℂ) * (ψR y : ℂ) ∂μ ∂μ))‖ := norm_add_le _ _
      _ ≤ (4 * C + 4 * C) + (4 * C + 4 * C) := by
          rw [norm_mul, Complex.norm_I, one_mul]
          exact add_le_add ((norm_sub_le _ _).trans (add_le_add bRR bII))
            ((norm_add_le _ _).trans (add_le_add bRI bIR))
      _ = 16 * C := by ring
  have hscale : (∫ x, ∫ y, D x y * φ x * ψ y ∂μ ∂μ)
      = ((A * B : ℝ) : ℂ) * ∫ x, ∫ y, D x y * φ₁ x * ψ₁ y ∂μ ∂μ := by
    have hAC : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hBC : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB_pos.ne'
    have hφψ_eq : (fun p : Ω × Ω => D p.1 p.2 * φ p.1 * ψ p.2)
        = fun p => ((A * B : ℝ) : ℂ) * (D p.1 p.2 * φ₁ p.1 * ψ₁ p.2) := by
      ext ⟨x, y⟩
      dsimp [φ₁, ψ₁]; push_cast
      field_simp [hAC, hBC]
    have hφψ_int : Integrable (fun p : Ω × Ω => D p.1 p.2 * φ p.1 * ψ p.2) (μ.prod μ) := by
      rw [hφψ_eq]; exact hφ₁ψ₁_int.const_mul _
    rw [← integral_prod _ hφψ_int, ← integral_prod _ hφ₁ψ₁_int, hφψ_eq, integral_const_mul]
  rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA hB)]
  calc (A * B) * ‖∫ x, ∫ y, D x y * φ₁ x * ψ₁ y ∂μ ∂μ‖
      ≤ (A * B) * (16 * C) := mul_le_mul_of_nonneg_left hunit_bound (mul_nonneg hA hB)
    _ = 16 * A * B * C := by ring

/-- Abstract C*-norm identity for a self-adjoint operator on a Hilbert space:
`‖T‖ ^ 2 = ‖T * T‖`. -/
private theorem norm_sq_eq_norm_mul_self_of_isSelfAdjoint {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ ^ 2 = ‖T * T‖ := by
  calc ‖T‖ ^ 2 = ‖T‖ * ‖T‖ := sq ‖T‖
    _ = ‖star T * T‖ := CStarRing.norm_star_mul_self.symm
    _ = ‖T * T‖ := by rw [hT.star_eq]

/-- Self-adjointness of the difference of two self-adjoint Hilbert-space
operators. -/
private theorem isSelfAdjoint_sub_clm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (A - B) :=
  hA.sub hB

set_option maxHeartbeats 800000 in
/-- **Quantitative BCLSV Cut-Norm to `L²`-Operator-Norm Bound.**

For `[IsFiniteMeasure μ]` and any two graphons `W, U : Graphon Ω μ` whose
kernels are bounded a.e. by `M ≥ 0`,
`‖W.op - U.op‖ ^ 4 ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U`. -/
theorem op_sub_op_norm_pow_four_le_cutNormDiff [IsFiniteMeasure μ]
    (W U : Graphon Ω μ) {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry W.kernel p‖ ≤ M)
    (hU : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry U.kernel p‖ ≤ M) :
    ‖W.op - U.op‖ ^ 4 ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U := by
  classical
  set D₀ : Ω → Ω → ℂ := fun x y => W.kernel x y - U.kernel x y
  have hD₀_meas : Measurable (Function.uncurry D₀) := W.measurable.sub U.measurable
  have hD₀_ae : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry D₀ p‖ ≤ 2 * M := by
    filter_upwards [hW, hU] with p hpW hpU
    calc ‖W.kernel p.1 p.2 - U.kernel p.1 p.2‖
        ≤ ‖Function.uncurry W.kernel p‖ + ‖Function.uncurry U.kernel p‖ := norm_sub_le _ _
      _ ≤ M + M := add_le_add hpW hpU
      _ = 2 * M := (two_mul M).symm
  obtain ⟨D, hD_meas, hD_bdd, hD_ae, hD_rect⟩ :
      ∃ D : Ω → Ω → ℂ,
        Measurable (Function.uncurry D) ∧
        (∀ x y, ‖D x y‖ ≤ 2 * M) ∧
        (Function.uncurry D =ᵐ[μ.prod μ] Function.uncurry D₀) ∧
        (∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
          ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ ≤ cutNormDiff W U) := by
    set D_raw : Ω → Ω → ℂ := fun x y => if ‖D₀ x y‖ ≤ 2 * M then D₀ x y else 0
    have hD_raw_meas : Measurable (Function.uncurry D_raw) := by
      have hset : MeasurableSet {p : Ω × Ω | ‖Function.uncurry D₀ p‖ ≤ 2 * M} :=
        hD₀_meas.norm measurableSet_Iic
      exact Measurable.ite hset hD₀_meas measurable_const
    have hD_raw_bdd : ∀ x y, ‖D_raw x y‖ ≤ 2 * M := by
      intro x y
      dsimp [D_raw]
      by_cases h : ‖D₀ x y‖ ≤ 2 * M
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte, norm_zero]; positivity
    have hD_raw_ae : Function.uncurry D_raw =ᵐ[μ.prod μ] Function.uncurry D₀ := by
      filter_upwards [hD₀_ae] with p hp
      show (if ‖D₀ p.1 p.2‖ ≤ 2 * M then D₀ p.1 p.2 else 0) = D₀ p.1 p.2
      have hp' : ‖D₀ p.1 p.2‖ ≤ 2 * M := hp
      simp only [hp', ↓reduceIte]
    have hD_raw_rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
        ‖∫ x in S, ∫ y in T, D_raw x y ∂μ ∂μ‖ ≤ cutNormDiff W U := by
      intro S T hS hT
      have hD_int : Integrable (Function.uncurry D_raw) (μ.prod μ) :=
        Integrable.mono' (integrable_const (2 * M)) hD_raw_meas.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => hD_raw_bdd p.1 p.2)
      have hD₀_int : Integrable (Function.uncurry D₀) (μ.prod μ) :=
        (Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded).sub
          (Graphplay.ForMathlib.kernel_integrable U.measurable.aestronglyMeasurable U.bounded)
      have heq : (∫ x in S, ∫ y in T, D_raw x y ∂μ ∂μ)
          = ∫ x in S, ∫ y in T, D₀ x y ∂μ ∂μ := by
        rw [← setIntegral_prod (fun p : Ω × Ω => D_raw p.1 p.2) hD_int.integrableOn,
          ← setIntegral_prod (fun p : Ω × Ω => D₀ p.1 p.2) hD₀_int.integrableOn]
        exact setIntegral_congr_ae (hS.prod hT) (hD_raw_ae.mono fun p hp _ => hp)
      rw [heq]
      exact norm_setIntegral_sub_le_cutNormDiff W U hS hT
    exact ⟨D_raw, hD_raw_meas, hD_raw_bdd, hD_raw_ae, hD_raw_rect⟩
  obtain ⟨K₂, hK₂_def⟩ : ∃ K₂ : Ω → Ω → ℂ, K₂ = fun x z => ∫ y, D x y * D y z ∂μ := ⟨_, rfl⟩
  have hK₂_app : ∀ x z, K₂ x z = ∫ y, D x y * D y z ∂μ := fun x z => by rw [hK₂_def]
  have hF_meas : Measurable (fun q : (Ω × Ω) × Ω => D q.1.1 q.2 * D q.2 q.1.2) :=
    (hD_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hD_meas.comp (measurable_snd.prodMk measurable_fst.snd))
  have hK₂_meas : Measurable (Function.uncurry K₂) := by
    rw [hK₂_def]
    exact (hF_meas.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hK₂_bdd : ∀ x z, ‖K₂ x z‖ ≤ 4 * M ^ 2 * (μ Set.univ).toReal := by
    intro x z
    rw [hK₂_app x z]
    calc ‖∫ y, D x y * D y z ∂μ‖
        ≤ ((2 * M) * (2 * M)) * μ.real Set.univ := by
          refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun y => ?_)
          rw [norm_mul]
          exact mul_le_mul (hD_bdd x y) (hD_bdd y z) (norm_nonneg _) (by positivity)
      _ = 4 * M ^ 2 * (μ Set.univ).toReal := by
          rw [measureReal_def]; ring
  set T : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) := W.op - U.op
  have hT_ae : ∀ g : Lp ℂ 2 μ,
      ((T g : Lp ℂ 2 μ) : Ω → ℂ) =ᵐ[μ] Graphplay.ForMathlib.kernelIntegralFun (μ := μ) D (g : Ω → ℂ) := by
    intro g
    have hsub : ((T g : Lp ℂ 2 μ) : Ω → ℂ)
        =ᵐ[μ] ((W.op g : Lp ℂ 2 μ) : Ω → ℂ) - ((U.op g : Lp ℂ 2 μ) : Ω → ℂ) :=
      Lp.coeFn_sub (W.op g) (U.op g)
    have hW_fn : ((W.op g : Lp ℂ 2 μ) : Ω → ℂ)
        =ᵐ[μ] Graphplay.ForMathlib.kernelIntegralFun (μ := μ) W.kernel (g : Ω → ℂ) :=
      MemLp.coeFn_toLp (W.opFun_memLp g)
    have hU_fn : ((U.op g : Lp ℂ 2 μ) : Ω → ℂ)
        =ᵐ[μ] Graphplay.ForMathlib.kernelIntegralFun (μ := μ) U.kernel (g : Ω → ℂ) :=
      MemLp.coeFn_toLp (U.opFun_memLp g)
    have hD₀_fn := Graphplay.ForMathlib.kernelIntegralFun_sub_ae (μ := μ)
      W.kernel U.kernel W.measurable.aestronglyMeasurable U.measurable.aestronglyMeasurable
      W.bounded U.bounded g
    have hD_slice : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, D x y = D₀ x y := Measure.ae_ae_of_ae_prod hD_ae
    have hDD₀ : Graphplay.ForMathlib.kernelIntegralFun (μ := μ) D₀ (g : Ω → ℂ)
        =ᵐ[μ] Graphplay.ForMathlib.kernelIntegralFun (μ := μ) D (g : Ω → ℂ) := by
      filter_upwards [hD_slice] with x hx
      refine integral_congr_ae ?_
      filter_upwards [hx] with y hy
      rw [hy]
    exact hsub.trans ((hW_fn.sub hU_fn).trans (hD₀_fn.trans hDD₀))
  have hTT_ae : ∀ f : Lp ℂ 2 μ,
      (((T * T) f : Lp ℂ 2 μ) : Ω → ℂ)
        =ᵐ[μ] Graphplay.ForMathlib.kernelIntegralFun (μ := μ) K₂ (f : Ω → ℂ) := by
    intro f
    have h1 := hT_ae (T f)
    have h2 := hT_ae f
    have hf_int : Integrable (f : Ω → ℂ) μ :=
      (Lp.memLp f).integrable one_le_two
    have hswap_x : ∀ x : Ω,
        (∫ y, D x y * Graphplay.ForMathlib.kernelIntegralFun (μ := μ) D (f : Ω → ℂ) y ∂μ)
          = Graphplay.ForMathlib.kernelIntegralFun (μ := μ) K₂ (f : Ω → ℂ) x := by
      intro x
      have hyz_int : Integrable (Function.uncurry fun y z => D x y * (D y z * (f : Ω → ℂ) z))
          (μ.prod μ) := by
        have hdom : Integrable (fun p : Ω × Ω => ((2 * M) * (2 * M)) * ‖(f : Ω → ℂ) p.2‖)
            (μ.prod μ) :=
          (integrable_const ((2 * M) * (2 * M))).mul_prod hf_int.norm
        have hm_yz : AEStronglyMeasurable
            (Function.uncurry fun y z => D x y * (D y z * (f : Ω → ℂ) z)) (μ.prod μ) := by
          have hmD₁ : AEStronglyMeasurable (fun p : Ω × Ω => D x p.1) (μ.prod μ) :=
            (hD_meas.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable
          have hmD₂ : AEStronglyMeasurable (fun p : Ω × Ω => D p.1 p.2) (μ.prod μ) :=
            hD_meas.aestronglyMeasurable
          have hmf : AEStronglyMeasurable (fun p : Ω × Ω => (f : Ω → ℂ) p.2) (μ.prod μ) :=
            (Lp.aestronglyMeasurable f).comp_snd
          exact hmD₁.mul (hmD₂.mul hmf)
        refine Integrable.mono' hdom hm_yz (Filter.Eventually.of_forall fun ⟨y, z⟩ => ?_)
        dsimp [Function.uncurry]
        rw [norm_mul, norm_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hD_bdd x y) (hD_bdd y z) (norm_nonneg _) (by positivity))
          (norm_nonneg _)
      calc (∫ y, D x y * (∫ z, D y z * (f : Ω → ℂ) z ∂μ) ∂μ)
          = ∫ y, ∫ z, D x y * (D y z * (f : Ω → ℂ) z) ∂μ ∂μ := by
            congr 1; ext y; exact (integral_const_mul (D x y) _).symm
        _ = ∫ z, ∫ y, D x y * (D y z * (f : Ω → ℂ) z) ∂μ ∂μ :=
            integral_integral_swap hyz_int
        _ = ∫ z, K₂ x z * (f : Ω → ℂ) z ∂μ := by
            congr 1; ext z
            rw [hK₂_app x z]
            simp_rw [← mul_assoc]
            exact integral_mul_const ((f : Ω → ℂ) z) _
    filter_upwards [h1] with x hx
    change ((T (T f) : Lp ℂ 2 μ) : Ω → ℂ) x = _
    rw [hx]
    have hcongr : (fun y => D x y * ((T f : Lp ℂ 2 μ) : Ω → ℂ) y)
        =ᵐ[μ] fun y => D x y * Graphplay.ForMathlib.kernelIntegralFun (μ := μ) D (f : Ω → ℂ) y := by
      filter_upwards [h2] with y hy
      rw [hy]
    exact (integral_congr_ae hcongr).trans (hswap_x x)
  set HS_sq : ℝ := ∫ p : Ω × Ω, ‖Function.uncurry K₂ p‖ ^ 2 ∂(μ.prod μ)
  have hHS_nonneg : 0 ≤ HS_sq := integral_nonneg fun _ => sq_nonneg _
  have hK₂_sq_int : Integrable (fun p : Ω × Ω => ‖Function.uncurry K₂ p‖ ^ 2) (μ.prod μ) := by
    refine Integrable.mono' (integrable_const ((4 * M ^ 2 * (μ Set.univ).toReal) ^ 2))
      (hK₂_meas.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ⟨x, z⟩ => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK₂_bdd x z) 2
  have hHS_eLp : (eLpNorm (Function.uncurry K₂) 2 (μ.prod μ) ^ 2).toReal = HS_sq := by
    rw [Graphplay.ForMathlib.eLpNorm_two_sq hK₂_meas.aestronglyMeasurable]
    have heq : (∫⁻ p : Ω × Ω, ‖Function.uncurry K₂ p‖ₑ ^ 2 ∂(μ.prod μ))
        = ENNReal.ofReal HS_sq := by
      rw [ofReal_integral_eq_lintegral_ofReal hK₂_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      refine lintegral_congr fun p => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ENNReal.toReal_ofReal hHS_nonneg]
  have hK₂_eLp_fin : eLpNorm (Function.uncurry K₂) 2 (μ.prod μ) ≠ ∞ := by
    refine (MemLp.of_bound hK₂_meas.aestronglyMeasurable (4 * M ^ 2 * (μ Set.univ).toReal)
      (Filter.Eventually.of_forall fun p => hK₂_bdd p.1 p.2)).eLpNorm_ne_top
  have hTT_norm_le : ‖T * T‖ ≤ Real.sqrt HS_sq := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    have hnorm_eq : ‖(T * T) f‖ = (eLpNorm (Graphplay.ForMathlib.kernelIntegralFun (μ := μ) K₂ (f : Ω → ℂ)) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hTT_ae f)]
    rw [hnorm_eq]
    have hle := Graphplay.ForMathlib.kernelIntegralFun_eLpNorm_le_hs (μ := μ) K₂ (f : Ω → ℂ)
      hK₂_meas.aestronglyMeasurable (Lp.aestronglyMeasurable f)
    have hf_fin : eLpNorm (f : Ω → ℂ) 2 μ ≠ ∞ := Lp.eLpNorm_ne_top f
    have hprod_fin : eLpNorm (Function.uncurry K₂) 2 (μ.prod μ) * eLpNorm (f : Ω → ℂ) 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top hK₂_eLp_fin hf_fin
    have htoReal := ENNReal.toReal_mono hprod_fin hle
    rw [ENNReal.toReal_mul, ← Lp.norm_def] at htoReal
    have hsqrt_eq : (eLpNorm (Function.uncurry K₂) 2 (μ.prod μ)).toReal = Real.sqrt HS_sq := by
      rw [← hHS_eLp, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]
    rwa [hsqrt_eq] at htoReal
  have hslice_z : ∀ z : Ω,
      (∫ x, ‖K₂ x z‖ ^ 2 ∂μ) ≤ 128 * M ^ 3 * (μ Set.univ).toReal * cutNormDiff W U := by
    intro z
    have h1_meas : Measurable (fun x : Ω => (x, z)) :=
      measurable_id.prodMk (measurable_const : Measurable fun _ : Ω => z)
    have hK₂z_meas : Measurable (fun x : Ω => K₂ x z) := hK₂_meas.comp h1_meas
    have hKz_meas : Measurable (fun x : Ω => star (K₂ x z)) :=
      Complex.continuous_conj.measurable.comp hK₂z_meas
    have hDz_meas : Measurable (fun y : Ω => D y z) := hD_meas.comp h1_meas
    have hid_x : ∀ x : Ω,
        ((‖K₂ x z‖ ^ 2 : ℝ) : ℂ) = ∫ y, D x y * star (K₂ x z) * D y z ∂μ := by
      intro x
      have hmul_conj : K₂ x z * star (K₂ x z) = ((‖K₂ x z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hmul_conj, hK₂_app x z, ← integral_mul_const]
      congr 1; ext y; ring
    have hint_int : (∫ x, ‖K₂ x z‖ ^ 2 ∂μ) = ‖∫ x, ∫ y, D x y * star (K₂ x z) * D y z ∂μ ∂μ‖ := by
      have hnonneg : 0 ≤ ∫ x, ‖K₂ x z‖ ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have hcast : (((∫ x, ‖K₂ x z‖ ^ 2 ∂μ) : ℝ) : ℂ)
          = ∫ x, ∫ y, D x y * star (K₂ x z) * D y z ∂μ ∂μ := by
        rw [← congrFun RCLike.ofReal_eq_complex_ofReal (∫ x, ‖K₂ x z‖ ^ 2 ∂μ), ← integral_ofReal]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        rw [congrFun RCLike.ofReal_eq_complex_ofReal (‖K₂ x z‖ ^ 2)]
        exact hid_x x
      rw [← hcast, Complex.norm_real, Real.norm_of_nonneg hnonneg]
    rw [hint_int]
    have hbound := norm_integral_complex_bounded_le (μ := μ)
      (B₀ := 2 * M) (C := cutNormDiff W U) (by positivity) (cutNormDiff_nonneg W U)
      hD_meas hD_bdd hD_rect
      (A := 4 * M ^ 2 * (μ Set.univ).toReal) (B := 2 * M)
      (by positivity) (by positivity) hKz_meas hDz_meas
      (fun x => by rw [norm_star]; exact hK₂_bdd x z)
      (fun y => hD_bdd y z)
    calc ‖∫ x, ∫ y, D x y * star (K₂ x z) * D y z ∂μ ∂μ‖
        ≤ 16 * (4 * M ^ 2 * (μ Set.univ).toReal) * (2 * M) * cutNormDiff W U := hbound
      _ = 128 * M ^ 3 * (μ Set.univ).toReal * cutNormDiff W U := by ring
  have hHS_le : HS_sq ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U := by
    have hprod_swap : HS_sq = ∫ z, ∫ x, ‖K₂ x z‖ ^ 2 ∂μ ∂μ := by
      dsimp [HS_sq]
      rw [integral_prod _ hK₂_sq_int]
      exact integral_integral_swap hK₂_sq_int
    rw [hprod_swap]
    have hz_int : Integrable (fun z => ∫ x, ‖K₂ x z‖ ^ 2 ∂μ) μ :=
      hK₂_sq_int.swap.integral_prod_left
    calc (∫ z, ∫ x, ‖K₂ x z‖ ^ 2 ∂μ ∂μ)
        ≤ ∫ _z, (128 * M ^ 3 * (μ Set.univ).toReal * cutNormDiff W U) ∂μ :=
          integral_mono hz_int (integrable_const _) hslice_z
      _ = 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U := by
          rw [integral_const, smul_eq_mul, measureReal_def]; ring
  have hT_sa : IsSelfAdjoint T := isSelfAdjoint_sub_clm W.op_isSelfAdjoint U.op_isSelfAdjoint
  have hpow4 : ‖T‖ ^ 4 = ‖T * T‖ ^ 2 := by
    calc ‖T‖ ^ 4 = (‖T‖ ^ 2) ^ 2 := by ring
      _ = ‖T * T‖ ^ 2 := by rw [norm_sq_eq_norm_mul_self_of_isSelfAdjoint hT_sa]
  calc ‖T‖ ^ 4 = ‖T * T‖ ^ 2 := hpow4
    _ ≤ (Real.sqrt HS_sq) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hTT_norm_le 2
    _ = HS_sq := Real.sq_sqrt hHS_nonneg
    _ ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff W U := hHS_le

/-- **Cut-norm convergence implies `L²`-operator-norm convergence** for any
uniformly essentially bounded sequence of graphons on a finite measure space. -/
theorem op_tendsto_of_cutNormTendsto [IsFiniteMeasure μ]
    {W : ℕ → Graphon Ω μ} {Wlim : Graphon Ω μ} {M : ℝ}
    (hbdd : ∀ n, (W n).essBound ≤ M)
    (hcut : CutNormTendsto W Wlim) :
    Filter.Tendsto (fun n => (W n).op) Filter.atTop (nhds Wlim.op) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set M' : ℝ := max (max M Wlim.essBound) 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hWn : ∀ n, ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry (W n).kernel p‖ ≤ M' := by
    intro n
    filter_upwards [(W n).bounded] with p hp
    exact hp.trans ((hbdd n).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hWlim : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry Wlim.kernel p‖ ≤ M' := by
    filter_upwards [Wlim.bounded] with p hp
    exact hp.trans ((le_max_right M Wlim.essBound).trans (le_max_left _ _))
  set K : ℝ := 128 * M' ^ 3 * (μ Set.univ).toReal ^ 2
  have hpow4_le : ∀ n, ‖(W n).op - Wlim.op‖ ^ 4 ≤ K * cutNormDiff (W n) Wlim :=
    fun n => op_sub_op_norm_pow_four_le_cutNormDiff (W n) Wlim hM' (hWn n) hWlim
  have h_rpow_le : ∀ n, ‖(W n).op - Wlim.op‖ ≤ (K * cutNormDiff (W n) Wlim) ^ ((1 : ℝ) / 4) := by
    intro n
    have hn0 : 0 ≤ ‖(W n).op - Wlim.op‖ := norm_nonneg _
    calc ‖(W n).op - Wlim.op‖
        = (‖(W n).op - Wlim.op‖ ^ (4 : ℕ)) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]
          norm_num
      _ ≤ (K * cutNormDiff (W n) Wlim) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (pow_nonneg hn0 4) (hpow4_le n) (by norm_num)
  have hrhs : Filter.Tendsto (fun n => (K * cutNormDiff (W n) Wlim) ^ ((1 : ℝ) / 4))
      Filter.atTop (nhds 0) := by
    have h0 := (hcut.const_mul K).rpow_const (p := (1 : ℝ) / 4) (Or.inr (by positivity))
    simpa using h0
  exact squeeze_zero (fun _ => norm_nonneg _) h_rpow_le hrhs

/-- **Unconditional CTQW Operator-Norm Convergence under Cut-Norm Convergence.**

If `W : ℕ → Graphon Ω μ` has uniformly bounded essential bounds `(W n).essBound ≤ M`
and converges to `Wlim` in cut norm (`CutNormTendsto W Wlim`), then at every
time `τ : ℝ`, `(W n).evolve τ → Wlim.evolve τ` in the `L²(μ)` operator norm. -/
theorem evolve_tendsto_of_cutNormTendsto [IsFiniteMeasure μ]
    {W : ℕ → Graphon Ω μ} {Wlim : Graphon Ω μ} {M : ℝ}
    (hbdd : ∀ n, (W n).essBound ≤ M)
    (hcut : CutNormTendsto W Wlim) (τ : ℝ) :
    Filter.Tendsto (fun n => (W n).evolve τ) Filter.atTop (nhds (Wlim.evolve τ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hop := tendsto_iff_norm_sub_tendsto_zero.mp (op_tendsto_of_cutNormTendsto hbdd hcut)
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => norm_evolve_sub_evolve_le (W n) Wlim τ)
    (by simpa using hop.const_mul |τ|)

end CutNormToOperatorNorm

/-! ## 3. Topological Dichotomy: Cut-Norm Convergence vs. Hilbert–Schmidt Separation -/

section TopologicalDichotomy

/-- Probability measure `μ₀` supported on `(0, 1] ⊆ ℝ`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Ioc (0 : ℝ) 1)

instance unitIntervalMeasure_isProbability : IsProbabilityMeasure unitIntervalMeasure where
  measure_univ := by
    simp [unitIntervalMeasure, Real.volume_Ioc]

/-- Left endpoint of the dyadic subinterval of `(0, 1]` indexed by `v : Fin k → Bool`. -/
noncomputable def dyadicLeft : ∀ {k : ℕ}, (Fin k → Bool) → ℝ
  | 0, _ => 0
  | n + 1, v =>
      let a := dyadicLeft (Fin.tail v)
      if v 0 then a + (1 / 2 : ℝ) ^ (n + 1) else a

/-- Half-open dyadic cell `(a, a + 2⁻ᵏ] ⊆ (0, 1]` indexed by `v : Fin k → Bool`. -/
noncomputable def dyadicCell (k : ℕ) (v : Fin k → Bool) : Set ℝ :=
  Set.Ioc (dyadicLeft v) (dyadicLeft v + (1 / 2 : ℝ) ^ k)

private theorem dyadicLeft_bounds : ∀ {k : ℕ} (v : Fin k → Bool),
    0 ≤ dyadicLeft v ∧ dyadicLeft v + (1 / 2 : ℝ) ^ k ≤ 1
  | 0, _ => by simp [dyadicLeft]
  | k + 1, v => by
      obtain ⟨h0, h1⟩ := dyadicLeft_bounds (Fin.tail v)
      dsimp [dyadicLeft]
      rcases Bool.dichotomy (v 0) with hv | hv
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        refine ⟨h0, ?_⟩
        have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ k)
        linarith
      · simp only [hv, eq_self, ↓reduceIte]
        refine ⟨by positivity, ?_⟩
        calc dyadicLeft (Fin.tail v) + (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1)
            = dyadicLeft (Fin.tail v) + (1 / 2 : ℝ) ^ k := by ring
          _ ≤ 1 := h1

private theorem dyadicCell_subset (k : ℕ) (v : Fin k → Bool) :
    dyadicCell k v ⊆ Set.Ioc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := dyadicLeft_bounds v
  exact Set.Ioc_subset_Ioc h0 h1

private theorem dyadicCell_measurableSet (k : ℕ) (v : Fin k → Bool) :
    MeasurableSet (dyadicCell k v) :=
  measurableSet_Ioc

private theorem dyadicCell_disjoint : ∀ {k : ℕ} {u v : Fin k → Bool},
    u ≠ v → Disjoint (dyadicCell k u) (dyadicCell k v)
  | 0, u, v, hne => absurd (Subsingleton.elim u v) hne
  | k + 1, u, v, hne => by
      by_cases htail : Fin.tail u = Fin.tail v
      · have h0 : u 0 ≠ v 0 := by
          intro h0
          apply hne
          ext i
          refine Fin.cases ?_ ?_ i
          · exact h0
          · intro j; exact congrFun htail j
        rw [Set.disjoint_iff]
        rintro x ⟨hxu, hxv⟩
        dsimp [dyadicCell, dyadicLeft] at hxu hxv
        rw [htail] at hxu
        cases hu0 : u 0 <;> cases hv0 : v 0
        · exact h0 (hu0.trans hv0.symm)
        · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioc] at hxu hxv
          linarith
        · simp only [hu0, hv0, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioc] at hxu hxv
          linarith
        · exact h0 (hu0.trans hv0.symm)
      · have hdisj := dyadicCell_disjoint htail
        have hsub : ∀ w : Fin (k + 1) → Bool, dyadicCell (k + 1) w ⊆ dyadicCell k (Fin.tail w) := by
          intro w y hy
          dsimp [dyadicCell, dyadicLeft] at hy ⊢
          have hpow : (1 / 2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k := by ring
          have hp1 : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
          rcases Bool.dichotomy (w 0) with hw | hw
          · rw [hw] at hy
            simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_Ioc] at hy ⊢
            exact ⟨hy.1, by linarith⟩
          · rw [hw] at hy
            simp only [↓reduceIte, Set.mem_Ioc] at hy ⊢
            exact ⟨by linarith, by linarith⟩
        exact hdisj.mono (hsub u) (hsub v)

private theorem dyadicCell_measure (k : ℕ) (v : Fin k → Bool) :
    unitIntervalMeasure (dyadicCell k v) = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  rw [unitIntervalMeasure, Measure.restrict_apply (dyadicCell_measurableSet k v),
    Set.inter_eq_self_of_subset_left (dyadicCell_subset k v), dyadicCell, Real.volume_Ioc]
  ring_nf

/-- Walsh–Sylvester sign `(-1)^{∑_i u_i v_i} ∈ {-1, 1}` as a real number. -/
def walshSign (k : ℕ) (u v : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if u i && v i then (-1 : ℝ) else 1

private theorem walshSign_symm (k : ℕ) (u v : Fin k → Bool) :
    walshSign k u v = walshSign k v u := by
  unfold walshSign
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Bool.and_comm]

private theorem walshSign_sq (k : ℕ) (u v : Fin k → Bool) :
    walshSign k u v ^ 2 = 1 := by
  unfold walshSign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  cases u i <;> cases v i <;> norm_num

/-- Walsh orthogonality: `∑_y walshSign k u y * walshSign k y w = 2^k · δ_{u,w}`. -/
theorem walshSign_orthog (k : ℕ) (u w : Fin k → Bool) :
    (∑ y : Fin k → Bool, walshSign k u y * walshSign k y w)
      = if u = w then (2 : ℝ) ^ k else 0 := by
  have hprod : (∑ y : Fin k → Bool, walshSign k u y * walshSign k y w)
      = ∏ i : Fin k, ∑ b : Bool,
          (if u i && b then (-1 : ℝ) else 1) * (if b && w i then (-1 : ℝ) else 1) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold walshSign
    rw [← Finset.prod_mul_distrib]
  rw [hprod]
  by_cases huw : u = w
  · subst huw
    simp only [↓reduceIte]
    have hfac : ∀ i : Fin k,
        (∑ b : Bool, (if u i && b then (-1 : ℝ) else 1) * (if b && u i then (-1 : ℝ) else 1))
          = (2 : ℝ) := by
      intro i
      cases u i
      · simp
      · simp; norm_num
    simp_rw [hfac]
    simp
  · simp only [huw, ↓reduceIte]
    have hex : ∃ i : Fin k, u i ≠ w i := by
      by_contra hall
      apply huw; ext i
      by_contra hi
      exact hall ⟨i, hi⟩
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases Bool.dichotomy (u i₀) with hu | hu <;> rcases Bool.dichotomy (w i₀) with hw | hw
    · exact absurd (hu.trans hw.symm) hi₀
    · rw [hu, hw]; simp
    · rw [hu, hw]; simp
    · exact absurd (hu.trans hw.symm) hi₀

/-- The zero graphon on any measure space. -/
def zeroGraphon {α : Type u} [MeasurableSpace α] (ν : Measure α) : Graphon α ν where
  kernel := fun _ _ => 0
  measurable := measurable_const
  herm := fun _ _ => by simp
  essBound := 0
  bounded := Filter.Eventually.of_forall fun _ => by simp [Function.uncurry]
  loopless := fun _ => rfl

@[simp] theorem zeroGraphon_op {α : Type u} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] : (zeroGraphon ν).op = 0 := by
  refine norm_le_zero_iff.mp ?_
  simpa [zeroGraphon] using (zeroGraphon ν).op_norm_le (measure_ne_top ν Set.univ)

@[simp] theorem zeroGraphon_evolve {α : Type u} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] (τ : ℝ) : (zeroGraphon ν).evolve τ = 1 := by
  unfold Graphon.evolve
  rw [zeroGraphon_op]
  have hz : ((-Complex.I) * (τ : ℂ)) • (0 : (Lp ℂ 2 ν) →L[ℂ] (Lp ℂ 2 ν)) = 0 := by
    ext g; simp
  rw [hz, NormedSpace.exp_zero]

/-- Stage-`k` loopless dyadic Walsh step kernel on `(0, 1]`. -/
noncomputable def walshStepKernel (k : ℕ) (x y : ℝ) : ℂ :=
  ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
    if u = v then 0
    else ((dyadicCell k u).indicator (fun _ => (1 : ℝ)) x
      * (dyadicCell k v).indicator (fun _ => (1 : ℝ)) y * walshSign k u v : ℝ)

private theorem walshStepKernel_eval_le_one (k : ℕ) (x y : ℝ) :
    ‖walshStepKernel k x y‖ ≤ 1 := by
  classical
  by_cases hux : ∃ u : Fin k → Bool, x ∈ dyadicCell k u
  · obtain ⟨u₀, hu₀⟩ := hux
    by_cases hvy : ∃ v : Fin k → Bool, y ∈ dyadicCell k v
    · obtain ⟨v₀, hv₀⟩ := hvy
      have hsum_u : walshStepKernel k x y
          = if u₀ = v₀ then 0 else (walshSign k u₀ v₀ : ℂ) := by
        unfold walshStepKernel
        rw [Finset.sum_eq_single u₀]
        · rw [Finset.sum_eq_single v₀]
          · simp [Set.indicator_of_mem hu₀, Set.indicator_of_mem hv₀]
          · intro v _ hne
            have hny : y ∉ dyadicCell k v :=
              Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hv₀
            simp [Set.indicator_of_notMem hny]
          · intro h; exact absurd (Finset.mem_univ v₀) h
        · intro u _ hne
          refine Finset.sum_eq_zero fun v _ => ?_
          have hnx : x ∉ dyadicCell k u :=
            Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hu₀
          simp [Set.indicator_of_notMem hnx]
        · intro h; exact absurd (Finset.mem_univ u₀) h
      rw [hsum_u]
      by_cases heq : u₀ = v₀
      · simp [heq]
      · simp only [heq, ↓reduceIte, Complex.norm_real]
        have hsq := walshSign_sq k u₀ v₀
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, hsq]
    · have h0 : walshStepKernel k x y = 0 := by
        unfold walshStepKernel
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hny : y ∉ dyadicCell k v := fun hy => hvy ⟨v, hy⟩
        simp [Set.indicator_of_notMem hny]
      simp [h0]
  · have h0 : walshStepKernel k x y = 0 := by
      unfold walshStepKernel
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      have hnx : x ∉ dyadicCell k u := fun hx => hux ⟨u, hx⟩
      simp [Set.indicator_of_notMem hnx]
    simp [h0]

/-- Sequence of loopless symmetric dyadic Walsh step graphons on `(ℝ, μ₀)`. -/
noncomputable def walshStepSeq (k : ℕ) : Graphon ℝ unitIntervalMeasure where
  kernel := walshStepKernel k
  measurable := by
    refine Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun v _ => ?_
    by_cases huv : u = v
    · simp [huv, measurable_const]
    · simp only [huv, ↓reduceIte]
      refine Complex.continuous_ofReal.measurable.comp ?_
      exact (((measurable_const.indicator (dyadicCell_measurableSet k u)).comp measurable_fst).mul
        ((measurable_const.indicator (dyadicCell_measurableSet k v)).comp measurable_snd)).mul
        measurable_const
  herm := by
    intro x y
    unfold walshStepKernel
    rw [Complex.star_def, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Complex.star_def]
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, hvu, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
      rw [walshSign_symm k v u]
      congr 1; ring
  essBound := 1
  bounded := Filter.Eventually.of_forall fun p => walshStepKernel_eval_le_one k p.1 p.2
  loopless := by
    intro x
    unfold walshStepKernel
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
    by_cases huv : u = v
    · simp [huv]
    · by_cases hx : x ∈ dyadicCell k u
      · have hnx : x ∉ dyadicCell k v := Set.disjoint_left.mp (dyadicCell_disjoint huv) hx
        simp [Set.indicator_of_notMem hnx]
      · simp [Set.indicator_of_notMem hx]

/-- **Exact `L²(μ₀ ⊗ μ₀)` kernel norm squared** of `walshStepSeq k`:
it equals `1 - (1 / 2) ^ k`, hence converges to `1 ≠ 0` as `k → ∞`. -/
theorem walshStepSeq_kernel_l2_sq (k : ℕ) :
    (∫ p : ℝ × ℝ, ‖Function.uncurry (walshStepSeq k).kernel p‖ ^ 2
        ∂(unitIntervalMeasure.prod unitIntervalMeasure))
      = 1 - (1 / 2 : ℝ) ^ k := by
  classical
  have hpt : ∀ p : ℝ × ℝ,
      ‖Function.uncurry (walshStepSeq k).kernel p‖ ^ 2
        = ∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
            if u = v then (0 : ℝ)
            else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) p := by
    rintro ⟨x, y⟩
    dsimp [Function.uncurry, walshStepSeq]
    by_cases hux : ∃ u : Fin k → Bool, x ∈ dyadicCell k u
    · obtain ⟨u₀, hu₀⟩ := hux
      by_cases hvy : ∃ v : Fin k → Bool, y ∈ dyadicCell k v
      · obtain ⟨v₀, hv₀⟩ := hvy
        have hlhs : walshStepKernel k x y = if u₀ = v₀ then 0 else (walshSign k u₀ v₀ : ℂ) := by
          unfold walshStepKernel
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single v₀]
            · simp [Set.indicator_of_mem hu₀, Set.indicator_of_mem hv₀]
            · intro v _ hne
              simp [Set.indicator_of_notMem (Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hv₀)]
            · intro h; exact absurd (Finset.mem_univ v₀) h
          · intro u _ hne
            refine Finset.sum_eq_zero fun v _ => ?_
            simp [Set.indicator_of_notMem (Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hu₀)]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        have hrhs : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
            if u = v then (0 : ℝ)
            else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) (x, y))
            = if u₀ = v₀ then 0 else 1 := by
          rw [Finset.sum_eq_single u₀]
          · rw [Finset.sum_eq_single v₀]
            · have hmem : (x, y) ∈ dyadicCell k u₀ ×ˢ dyadicCell k v₀ := ⟨hu₀, hv₀⟩
              simp [Set.indicator_of_mem hmem]
            · intro v _ hne
              have hnmem : (x, y) ∉ dyadicCell k u₀ ×ˢ dyadicCell k v := fun h =>
                Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hv₀ h.2
              simp [Set.indicator_of_notMem hnmem]
            · intro h; exact absurd (Finset.mem_univ v₀) h
          · intro u _ hne
            refine Finset.sum_eq_zero fun v _ => ?_
            have hnmem : (x, y) ∉ dyadicCell k u ×ˢ dyadicCell k v := fun h =>
              Set.disjoint_left.mp (dyadicCell_disjoint hne.symm) hu₀ h.1
            simp [Set.indicator_of_notMem hnmem]
          · intro h; exact absurd (Finset.mem_univ u₀) h
        rw [hlhs, hrhs]
        by_cases heq : u₀ = v₀
        · simp [heq]
        · simp [heq, Complex.norm_real, walshSign_sq]
      · have hlhs : walshStepKernel k x y = 0 := by
          unfold walshStepKernel
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          simp [Set.indicator_of_notMem (fun hy => hvy ⟨v, hy⟩)]
        have hrhs : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
            if u = v then (0 : ℝ)
            else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) (x, y)) = 0 := by
          refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
          have hnmem : (x, y) ∉ dyadicCell k u ×ˢ dyadicCell k v := fun h => hvy ⟨v, h.2⟩
          simp [Set.indicator_of_notMem hnmem]
        simp [hlhs, hrhs]
    · have hlhs : walshStepKernel k x y = 0 := by
        unfold walshStepKernel
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        simp [Set.indicator_of_notMem (fun hx => hux ⟨u, hx⟩)]
      have hrhs : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
          if u = v then (0 : ℝ)
          else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) (x, y)) = 0 := by
        refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
        have hnmem : (x, y) ∉ dyadicCell k u ×ˢ dyadicCell k v := fun h => hux ⟨u, h.1⟩
        simp [Set.indicator_of_notMem hnmem]
      simp [hlhs, hrhs]
  simp_rw [hpt]
  have hint_rect : ∀ u v : Fin k → Bool,
      Integrable (fun p : ℝ × ℝ =>
        if u = v then (0 : ℝ)
        else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) p)
      (unitIntervalMeasure.prod unitIntervalMeasure) := by
    intro u v
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      exact (integrable_const 1).indicator ((dyadicCell_measurableSet k u).prod (dyadicCell_measurableSet k v))
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hint_rect u v))]
  have hsum_u : ∀ u : Fin k → Bool,
      (∫ p : ℝ × ℝ, (∑ v : Fin k → Bool,
          if u = v then (0 : ℝ)
          else (dyadicCell k u ×ˢ dyadicCell k v).indicator (fun _ => (1 : ℝ)) p)
        ∂(unitIntervalMeasure.prod unitIntervalMeasure))
        = ∑ v : Fin k → Bool, if u = v then (0 : ℝ) else (1 / 4 : ℝ) ^ k := by
    intro u
    rw [integral_finsetSum _ (fun v _ => hint_rect u v)]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      rw [integral_indicator ((dyadicCell_measurableSet k u).prod (dyadicCell_measurableSet k v)),
        integral_const, smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply_univ,
        Measure.prod_prod, dyadicCell_measure, dyadicCell_measure,
        ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity), ← mul_pow]
      norm_num
  simp_rw [hsum_u]
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have hinner : ∀ u : Fin k → Bool,
      (∑ v : Fin k → Bool, if u = v then (0 : ℝ) else (1 / 4 : ℝ) ^ k)
        = ((2 : ℝ) ^ k - 1) * (1 / 4 : ℝ) ^ k := by
    intro u
    have hsplit : (∑ v : Fin k → Bool, if u = v then (0 : ℝ) else (1 / 4 : ℝ) ^ k)
        + (∑ v : Fin k → Bool, if u = v then (1 / 4 : ℝ) ^ k else 0)
        = ∑ _v : Fin k → Bool, (1 / 4 : ℝ) ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v <;> simp [huv]
    have hsingle : (∑ v : Fin k → Bool, if u = v then (1 / 4 : ℝ) ^ k else 0) = (1 / 4 : ℝ) ^ k := by
      simp
    have htot : (∑ _v : Fin k → Bool, (1 / 4 : ℝ) ^ k) = (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by
      simp [Finset.sum_const, hcard, nsmul_eq_mul]
    linarith
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h24 : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  calc (2 : ℝ) ^ k * (((2 : ℝ) ^ k - 1) * (1 / 4 : ℝ) ^ k)
      = (2 : ℝ) ^ k * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) - (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k := by ring
    _ = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k := by rw [h24]
    _ = 1 - (1 / 2 : ℝ) ^ k := by
        rw [← mul_pow]; norm_num

/-- Normalized dyadic cell basis vector `e_{k,u} = (√2)^k · 1_{dyadicCell k u}` in `L²(μ₀)`. -/
noncomputable def walshBasisVec (k : ℕ) (u : Fin k → Bool) : Lp ℂ 2 unitIntervalMeasure :=
  (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) •
    indicatorConstLp 2 (dyadicCell_measurableSet k u) (measure_ne_top _ _) (1 : ℂ)

/-- Pairwise inner products of `walshBasisVec k`: `⟪e_u, e_v⟫ = δ_{u,v}`. -/
theorem walshBasisVec_inner (k : ℕ) (u v : Fin k → Bool) :
    ⟪walshBasisVec k u, walshBasisVec k v⟫_ℂ = if u = v then 1 else 0 := by
  unfold walshBasisVec
  rw [inner_smul_left (𝕜 := ℂ), inner_smul_right (𝕜 := ℂ),
    L2.inner_indicatorConstLp_one_indicatorConstLp_one]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, Set.inter_self, measureReal_def, dyadicCell_measure,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k),
      RCLike.ofReal_eq_complex_ofReal, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    exact_mod_cast (calc (Real.sqrt 2) ^ k * ((Real.sqrt 2) ^ k * (1 / 2 : ℝ) ^ k)
        = ((Real.sqrt 2 * Real.sqrt 2) * (1 / 2 : ℝ)) ^ k := by ring
      _ = 1 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num)
  · simp only [huv, ↓reduceIte]
    have hdisj : dyadicCell k u ∩ dyadicCell k v = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (dyadicCell_disjoint huv)
    simp [hdisj]

theorem walshBasisVec_norm (k : ℕ) (u : Fin k → Bool) :
    ‖walshBasisVec k u‖ = 1 := by
  have hsq : ‖walshBasisVec k u‖ ^ 2 = 1 := by
    have hi := walshBasisVec_inner k u u
    simp only [↓reduceIte] at hi
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    simp
  nlinarith [norm_nonneg (walshBasisVec k u)]

/-- Pythagoras identity for finite combinations of `walshBasisVec k`. -/
private theorem walshBasisVec_norm_sum_sq (k : ℕ) (c : (Fin k → Bool) → ℂ) :
    ‖∑ u : Fin k → Bool, c u • walshBasisVec k u‖ ^ 2
      = ∑ u : Fin k → Bool, ‖c u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, walshBasisVec_inner]
  have hcollapse : (∑ u : Fin k → Bool, ∑ v : Fin k → Bool,
      starRingEnd ℂ (c u) * (c v * if u = v then (1 : ℂ) else 0))
      = ∑ u : Fin k → Bool, ((‖c u‖ ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, mul_one]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro v _ hne
      have huv : u ≠ v := Ne.symm hne
      simp [huv]
    · intro h; exact absurd (Finset.mem_univ u) h
  rw [hcollapse]
  norm_cast

/-- Bessel's inequality for `walshBasisVec k`: `∑_u ‖⟪e_u, f⟫‖² ≤ ‖f‖²`. -/
private theorem walshBasisVec_bessel (k : ℕ) (f : Lp ℂ 2 unitIntervalMeasure) :
    (∑ u : Fin k → Bool, ‖⟪walshBasisVec k u, f⟫_ℂ‖ ^ 2) ≤ ‖f‖ ^ 2 := by
  set P : Lp ℂ 2 unitIntervalMeasure :=
    ∑ u : Fin k → Bool, ⟪walshBasisVec k u, f⟫_ℂ • walshBasisVec k u
  have hP_sq : ‖P‖ ^ 2 = ∑ u : Fin k → Bool, ‖⟪walshBasisVec k u, f⟫_ℂ‖ ^ 2 :=
    walshBasisVec_norm_sum_sq k _
  have hinner_fP : RCLike.re ⟪f, P⟫_ℂ = ∑ u : Fin k → Bool, ‖⟪walshBasisVec k u, f⟫_ℂ‖ ^ 2 := by
    dsimp [P]
    rw [inner_sum]
    have hterm : ∀ u : Fin k → Bool,
        ⟪f, ⟪walshBasisVec k u, f⟫_ℂ • walshBasisVec k u⟫_ℂ
          = ((‖⟪walshBasisVec k u, f⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      intro u
      rw [inner_smul_right (𝕜 := ℂ), ← inner_conj_symm f (walshBasisVec k u),
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    norm_cast
  have hnonneg : 0 ≤ ‖f - P‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq (𝕜 := ℂ), hP_sq, hinner_fP] at hnonneg
  linarith

/-- Exact expansion of `(walshStepSeq k).op f` in the orthonormal cell basis `walshBasisVec k`. -/
theorem walshStepSeq_op_eq_sum (k : ℕ) (f : Lp ℂ 2 unitIntervalMeasure) :
    (walshStepSeq k).op f
      = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • ∑ u : Fin k → Bool,
          (∑ v : Fin k → Bool,
            if u = v then (0 : ℂ) else (walshSign k u v : ℂ) * ⟪walshBasisVec k v, f⟫_ℂ)
          • walshBasisVec k u := by
  have h_inner_set : ∀ v : Fin k → Bool,
      ∫ y in dyadicCell k v, (f : ℝ → ℂ) y ∂unitIntervalMeasure
        = (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) * ⟪walshBasisVec k v, f⟫_ℂ := by
    intro v
    unfold walshBasisVec
    rw [inner_smul_left (𝕜 := ℂ), L2.inner_indicatorConstLp_one, Complex.conj_ofReal, ← mul_assoc]
    have h1 : (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) = 1 := by
      norm_cast
      rw [← mul_pow, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr (by norm_num)), one_pow]
    rw [h1, one_mul]
  -- Compare a.e. representatives on `(0, 1]`.
  rw [Lp.ext_iff]
  have hLHS : (((walshStepSeq k).op f : Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ)
      =ᵐ[unitIntervalMeasure] (walshStepSeq k).opFun (f : ℝ → ℂ) :=
    MemLp.coeFn_toLp ((walshStepSeq k).opFun_memLp f)
  -- Pointwise value of `(walshStepSeq k).opFun f x`.
  have hf_int : Integrable (f : ℝ → ℂ) unitIntervalMeasure := (Lp.memLp f).integrable one_le_two
  have hopFun_eq : ∀ x : ℝ,
      (walshStepSeq k).opFun (f : ℝ → ℂ) x
        = ∑ u : Fin k → Bool,
            (dyadicCell k u).indicator (fun _ =>
              (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) *
                ∑ v : Fin k → Bool,
                  if u = v then (0 : ℂ) else (walshSign k u v : ℂ) * ⟪walshBasisVec k v, f⟫_ℂ) x := by
    intro x
    unfold Graphon.opFun walshStepSeq walshStepKernel
    have hterm_int : ∀ u v : Fin k → Bool,
        Integrable (fun y => (if u = v then (0 : ℂ)
          else (((dyadicCell k u).indicator (fun _ => (1 : ℝ)) x
            * (dyadicCell k v).indicator (fun _ => (1 : ℝ)) y * walshSign k u v : ℝ) : ℂ))
          * (f : ℝ → ℂ) y) unitIntervalMeasure := by
      intro u v
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ↓reduceIte]
        have hrew : (fun y => (((dyadicCell k u).indicator (fun _ => (1 : ℝ)) x
            * (dyadicCell k v).indicator (fun _ => (1 : ℝ)) y * walshSign k u v : ℝ) : ℂ) * (f : ℝ → ℂ) y)
            = fun y => (((dyadicCell k u).indicator (fun _ => (1 : ℝ)) x * walshSign k u v : ℝ) : ℂ)
                * (dyadicCell k v).indicator (f : ℝ → ℂ) y := by
          ext y
          by_cases hy : y ∈ dyadicCell k v <;> simp [hy]
        rw [hrew]
        exact (hf_int.indicator (dyadicCell_measurableSet k v)).const_mul _
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hterm_int u v))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_finsetSum _ (fun v _ => hterm_int u v)]
    by_cases hx : x ∈ dyadicCell k u
    · simp only [Set.indicator_of_mem hx, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · simp [huv]
      · simp only [huv, ↓reduceIte, one_mul]
        have hrew : (fun y => (((dyadicCell k v).indicator (fun _ => (1 : ℝ)) y * walshSign k u v : ℝ) : ℂ) * (f : ℝ → ℂ) y)
            = fun y => (walshSign k u v : ℂ) * (dyadicCell k v).indicator (f : ℝ → ℂ) y := by
          ext y; by_cases hy : y ∈ dyadicCell k v <;> simp [hy]
        rw [hrew, integral_const_mul, integral_indicator (dyadicCell_measurableSet k v), h_inner_set v]
        ring
    · simp only [Set.indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases huv : u = v <;> simp [huv]
  -- Compare with `coeFn` of the RHS finite sum.
  have hRHS_each : ∀ u : Fin k → Bool,
      ((walshBasisVec k u : Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ)
        =ᵐ[unitIntervalMeasure]
          (dyadicCell k u).indicator (fun _ => (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) := by
    intro u
    unfold walshBasisVec
    have hind_ae : ((indicatorConstLp 2 (dyadicCell_measurableSet k u) (measure_ne_top _ _) (1 : ℂ) :
        Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ) =ᵐ[unitIntervalMeasure]
          (dyadicCell k u).indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)
      (indicatorConstLp 2 (dyadicCell_measurableSet k u) (measure_ne_top _ _) (1 : ℂ)),
      hind_ae] with x hx1 hx2
    rw [hx1, Pi.smul_apply, hx2]
    by_cases hx : x ∈ dyadicCell k u <;> simp [hx]
  -- Push `coeFn` through scalar multiplication and finite sum.
  set coeff : (Fin k → Bool) → ℂ := fun u =>
    ∑ v : Fin k → Bool, if u = v then (0 : ℂ) else (walshSign k u v : ℂ) * ⟪walshBasisVec k v, f⟫_ℂ
  have hsum_ae : (((∑ u : Fin k → Bool, coeff u • walshBasisVec k u : Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ))
      =ᵐ[unitIntervalMeasure] fun x =>
        ∑ u : Fin k → Bool, coeff u * (dyadicCell k u).indicator (fun _ => (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) x := by
    classical
    have h_finset : ∀ s : Finset (Fin k → Bool),
        (((∑ u ∈ s, coeff u • walshBasisVec k u : Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ))
          =ᵐ[unitIntervalMeasure] fun x =>
            ∑ u ∈ s, coeff u * (dyadicCell k u).indicator (fun _ => (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) x := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          exact Lp.coeFn_zero ℂ 2 unitIntervalMeasure
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (coeff a • walshBasisVec k a) (∑ u ∈ s, coeff u • walshBasisVec k u),
            Lp.coeFn_smul (coeff a) (walshBasisVec k a), hRHS_each a, ih] with x hx_add hx_smul hxa hxs
          rw [Finset.sum_insert ha, hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, hxa, hxs, smul_eq_mul]
    exact h_finset Finset.univ
  have hRHS : ((((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) • ∑ u : Fin k → Bool, coeff u • walshBasisVec k u :
        Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ))
      =ᵐ[unitIntervalMeasure] (walshStepSeq k).opFun (f : ℝ → ℂ) := by
    filter_upwards [Lp.coeFn_smul (((1 / 2 : ℝ) ^ k : ℝ) : ℂ)
      (∑ u : Fin k → Bool, coeff u • walshBasisVec k u), hsum_ae] with x hx_smul hx_sum
    rw [hx_smul, Pi.smul_apply, hx_sum, smul_eq_mul, hopFun_eq x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hx : x ∈ dyadicCell k u
    · simp only [Set.indicator_of_mem hx]
      have hscale : (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)
          = (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) := by
        norm_cast
        rw [← mul_pow]
        congr 1
        have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
        have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
        calc (1 / 2 : ℝ) * Real.sqrt 2 = (1 / (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt 2 := by rw [← h2]
          _ = 1 / Real.sqrt 2 := by field_simp [hs2]
      calc (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (coeff u * (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ))
          = ((((1 / 2 : ℝ) ^ k : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ)) * coeff u := by ring
        _ = (((1 / Real.sqrt 2 : ℝ) ^ k : ℝ) : ℂ) * coeff u := by rw [hscale]
    · simp [Set.indicator_of_notMem hx]
  exact hLHS.trans hRHS.symm

/-- **Operator-norm bound on `walshStepSeq k`**:
`‖(walshStepSeq k).op‖ ≤ (1 / √2) ^ k + (1 / 2) ^ k`. -/
theorem walshStepSeq_op_norm_le (k : ℕ) :
    ‖(walshStepSeq k).op‖ ≤ (1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_
  set a : (Fin k → Bool) → ℂ := fun v => ⟪walshBasisVec k v, f⟫_ℂ
  set bFull : (Fin k → Bool) → ℂ := fun u => ∑ v : Fin k → Bool, (walshSign k u v : ℂ) * a v
  set bDiag : (Fin k → Bool) → ℂ := fun u => (walshSign k u u : ℂ) * a u
  have hbessel : (∑ v : Fin k → Bool, ‖a v‖ ^ 2) ≤ ‖f‖ ^ 2 := walshBasisVec_bessel k f
  -- Full Walsh sum `∑_u ‖bFull u‖² = 2^k ∑_v ‖a v‖²` by `walshSign_orthog`.
  have hbFull_sq : (∑ u : Fin k → Bool, ‖bFull u‖ ^ 2) = (2 : ℝ) ^ k * ∑ v : Fin k → Bool, ‖a v‖ ^ 2 := by
    have h_each : ∀ u : Fin k → Bool,
        ((‖bFull u‖ ^ 2 : ℝ) : ℂ)
          = ∑ v₁ : Fin k → Bool, ∑ v₂ : Fin k → Bool,
              (walshSign k u v₁ : ℂ) * (walshSign k u v₂ : ℂ) * (a v₁ * star (a v₂)) := by
      intro u
      have hmc : bFull u * star (bFull u) = ((‖bFull u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← hmc]
      dsimp [bFull]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₂ _ => ?_
      simp only [map_mul, Complex.conj_ofReal]
      ring
    have hsum_c : (((∑ u : Fin k → Bool, ‖bFull u‖ ^ 2) : ℝ) : ℂ)
        = (((2 : ℝ) ^ k * ∑ v : Fin k → Bool, ‖a v‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
        Complex.ofReal_sum]
      simp_rw [h_each]
      rw [Finset.sum_comm]
      have hswap2 : (∑ v₁ : Fin k → Bool, ∑ u : Fin k → Bool, ∑ v₂ : Fin k → Bool,
          (walshSign k u v₁ : ℂ) * (walshSign k u v₂ : ℂ) * (a v₁ * star (a v₂)))
          = ∑ v₁ : Fin k → Bool, ∑ v₂ : Fin k → Bool,
              (∑ u : Fin k → Bool, (walshSign k v₁ u : ℂ) * (walshSign k u v₂ : ℂ))
                * (a v₁ * star (a v₂)) := by
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [walshSign_symm k u v₁]
      rw [hswap2]
      have horth : ∀ v₁ v₂ : Fin k → Bool,
          (∑ u : Fin k → Bool, (walshSign k v₁ u : ℂ) * (walshSign k u v₂ : ℂ))
            = if v₁ = v₂ then ((2 : ℂ) ^ k) else 0 := by
        intro v₁ v₂
        have hr := walshSign_orthog k v₁ v₂
        by_cases hv : v₁ = v₂
        · subst hv; simp only [↓reduceIte] at hr ⊢; exact_mod_cast hr
        · simp only [hv, ↓reduceIte] at hr ⊢; exact_mod_cast hr
      simp_rw [horth]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v₁ _ => ?_
      rw [Finset.sum_eq_single v₁]
      · simp only [↓reduceIte, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro v₂ _ hne
        have hv : v₁ ≠ v₂ := Ne.symm hne
        simp [hv]
      · intro h; exact absurd (Finset.mem_univ v₁) h
    exact Complex.ofReal_injective hsum_c
  have hbDiag_sq : (∑ u : Fin k → Bool, ‖bDiag u‖ ^ 2) = ∑ u : Fin k → Bool, ‖a u‖ ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp [bDiag]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, walshSign_sq, one_mul]
  -- Split `(walshStepSeq k).op f = (1/2)^k • (sum bFull - sum bDiag)`.
  have hsplit_op : (walshStepSeq k).op f
      = (((1 / 2 : ℝ) ^ k : ℝ) : ℂ) •
          ((∑ u : Fin k → Bool, bFull u • walshBasisVec k u)
            - (∑ u : Fin k → Bool, bDiag u • walshBasisVec k u)) := by
    rw [walshStepSeq_op_eq_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← sub_smul]
    congr 1
    dsimp [bFull, bDiag]
    have hsplit_v : (∑ v : Fin k → Bool, (walshSign k u v : ℂ) * a v)
        = (∑ v : Fin k → Bool, if u = v then (0 : ℂ) else (walshSign k u v : ℂ) * a v)
          + (walshSign k u u : ℂ) * a u := by
      have hsingle : (walshSign k u u : ℂ) * a u
          = ∑ v : Fin k → Bool, if u = v then (walshSign k u v : ℂ) * a v else 0 := by
        simp
      rw [hsingle, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v <;> simp [huv]
    linear_combination -hsplit_v
  have hnorm_full : ‖∑ u : Fin k → Bool, bFull u • walshBasisVec k u‖ ≤ (Real.sqrt 2) ^ k * ‖f‖ := by
    have hsq : ‖∑ u : Fin k → Bool, bFull u • walshBasisVec k u‖ ^ 2 ≤ ((Real.sqrt 2) ^ k * ‖f‖) ^ 2 := by
      rw [walshBasisVec_norm_sum_sq, hbFull_sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
        Real.sq_sqrt (by norm_num)]
      exact mul_le_mul_of_nonneg_left hbessel (by positivity)
    exact le_of_sq_le_sq hsq (by positivity)
  have hnorm_diag : ‖∑ u : Fin k → Bool, bDiag u • walshBasisVec k u‖ ≤ ‖f‖ := by
    have hsq : ‖∑ u : Fin k → Bool, bDiag u • walshBasisVec k u‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [walshBasisVec_norm_sum_sq, hbDiag_sq]; exact hbessel
    exact le_of_sq_le_sq hsq (norm_nonneg f)
  rw [hsplit_op, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (1 / 2 : ℝ) ^ k * ‖(∑ u : Fin k → Bool, bFull u • walshBasisVec k u)
          - (∑ u : Fin k → Bool, bDiag u • walshBasisVec k u)‖
      ≤ (1 / 2 : ℝ) ^ k * (‖∑ u : Fin k → Bool, bFull u • walshBasisVec k u‖
          + ‖∑ u : Fin k → Bool, bDiag u • walshBasisVec k u‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ (1 / 2 : ℝ) ^ k * ((Real.sqrt 2) ^ k * ‖f‖ + ‖f‖) :=
        mul_le_mul_of_nonneg_left (add_le_add hnorm_full hnorm_diag) (by positivity)
    _ = ((1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k) * ‖f‖ := by
        have hhalf : (1 / 2 : ℝ) ^ k * (Real.sqrt 2) ^ k = (1 / Real.sqrt 2) ^ k := by
          rw [← mul_pow]
          congr 1
          have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
          have h2 : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt (by norm_num)).symm
          calc (1 / 2 : ℝ) * Real.sqrt 2 = (1 / (Real.sqrt 2 * Real.sqrt 2)) * Real.sqrt 2 := by rw [← h2]
            _ = 1 / Real.sqrt 2 := by field_simp [hs2]
        calc (1 / 2 : ℝ) ^ k * ((Real.sqrt 2) ^ k * ‖f‖ + ‖f‖)
            = ((1 / 2 : ℝ) ^ k * (Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k) * ‖f‖ := by ring
          _ = ((1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k) * ‖f‖ := by rw [hhalf]

/-- **Cut-norm decay of `walshStepSeq k`**:
`cutNormDiff (walshStepSeq k) (zeroGraphon unitIntervalMeasure) ≤ (1 / √2) ^ k + (1 / 2) ^ k`. -/
theorem walshStepSeq_cutNormDiff_le (k : ℕ) :
    cutNormDiff (walshStepSeq k) (zeroGraphon unitIntervalMeasure)
      ≤ (1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k := by
  -- Every measurable rectangle integral equals `⟪1_S, (walshStepSeq k).op 1_T⟫`.
  have hrect : ∀ S T : Set ℝ, MeasurableSet S → MeasurableSet T →
      ‖∫ x in S, ∫ y in T, ((walshStepSeq k).kernel x y - (zeroGraphon unitIntervalMeasure).kernel x y)
          ∂unitIntervalMeasure ∂unitIntervalMeasure‖
        ≤ (1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k := by
    intro S T hS hT
    set indS : Lp ℂ 2 unitIntervalMeasure :=
      indicatorConstLp 2 hS (measure_ne_top _ _) (1 : ℂ)
    set indT : Lp ℂ 2 unitIntervalMeasure :=
      indicatorConstLp 2 hT (measure_ne_top _ _) (1 : ℂ)
    have hnormS : ‖indS‖ ≤ 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, one_div]
      have hμle : (unitIntervalMeasure S).toReal ≤ 1 := by
        have h1 : unitIntervalMeasure S ≤ 1 := by
          calc unitIntervalMeasure S ≤ unitIntervalMeasure Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      calc (unitIntervalMeasure S).toReal ^ (2 : ℝ)⁻¹ ≤ (1 : ℝ) ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg hμle (by norm_num)
        _ = 1 := by norm_num
    have hnormT : ‖indT‖ ≤ 1 := by
      rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul, one_div]
      have hμle : (unitIntervalMeasure T).toReal ≤ 1 := by
        have h1 : unitIntervalMeasure T ≤ 1 := by
          calc unitIntervalMeasure T ≤ unitIntervalMeasure Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h1
      calc (unitIntervalMeasure T).toReal ^ (2 : ℝ)⁻¹ ≤ (1 : ℝ) ^ (2 : ℝ)⁻¹ :=
            Real.rpow_le_rpow ENNReal.toReal_nonneg hμle (by norm_num)
        _ = 1 := by norm_num
    have hinter : ⟪indS, (walshStepSeq k).op indT⟫_ℂ
        = ∫ x in S, ∫ y in T, ((walshStepSeq k).kernel x y - (zeroGraphon unitIntervalMeasure).kernel x y)
            ∂unitIntervalMeasure ∂unitIntervalMeasure := by
      rw [L2.inner_indicatorConstLp_one hS (measure_ne_top _ _) ((walshStepSeq k).op indT)]
      have hop_ae : (((walshStepSeq k).op indT : Lp ℂ 2 unitIntervalMeasure) : ℝ → ℂ)
          =ᵐ[unitIntervalMeasure] (walshStepSeq k).opFun (indT : ℝ → ℂ) :=
        MemLp.coeFn_toLp ((walshStepSeq k).opFun_memLp indT)
      have hindT_ae : (indT : ℝ → ℂ) =ᵐ[unitIntervalMeasure] T.indicator (fun _ => (1 : ℂ)) :=
        indicatorConstLp_coeFn
      rw [setIntegral_congr_ae hS (hop_ae.mono fun x hx _ => hx)]
      refine setIntegral_congr_ae hS (Filter.Eventually.of_forall fun x _ => ?_)
      unfold Graphon.opFun zeroGraphon
      have hcongr_y : (fun y => (walshStepSeq k).kernel x y * (indT : ℝ → ℂ) y)
          =ᵐ[unitIntervalMeasure] T.indicator (fun y => (walshStepSeq k).kernel x y) := by
        filter_upwards [hindT_ae] with y hy
        rw [hy]
        by_cases hyT : y ∈ T <;> simp [hyT]
      rw [integral_congr_ae hcongr_y, integral_indicator hT]
      simp
    rw [← hinter]
    calc ‖⟪indS, (walshStepSeq k).op indT⟫_ℂ‖
        ≤ ‖indS‖ * ‖(walshStepSeq k).op indT‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖(walshStepSeq k).op‖ * ‖indT‖) :=
          mul_le_mul hnormS (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (((1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k) * 1) := by
          rw [one_mul, one_mul]
          exact mul_le_mul (walshStepSeq_op_norm_le k) hnormT (norm_nonneg _) (by positivity)
      _ = (1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k := by ring
  unfold cutNormDiff
  have hC : 0 ≤ (1 / Real.sqrt 2) ^ k + (1 / 2 : ℝ) ^ k := by positivity
  refine ciSup_le fun S => ?_
  by_cases hS : MeasurableSet S
  · have : Nonempty (MeasurableSet S) := ⟨hS⟩
    refine ciSup_le fun _ => ciSup_le fun T => ?_
    by_cases hT : MeasurableSet T
    · have : Nonempty (MeasurableSet T) := ⟨hT⟩
      exact ciSup_le fun _ => hrect S T hS hT
    · have : IsEmpty (MeasurableSet T) := ⟨hT⟩
      simpa using hC
  · have : IsEmpty (MeasurableSet S) := ⟨hS⟩
    simpa using hC

/-- **`walshStepSeq` converges to `zeroGraphon` in cut norm.** -/
theorem walshStepSeq_cutNormTendsto :
    CutNormTendsto walshStepSeq (zeroGraphon unitIntervalMeasure) := by
  have h1 : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have ht1 : Filter.Tendsto (fun k : ℕ => (1 / Real.sqrt 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h1
  have ht2 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact squeeze_zero (fun k => cutNormDiff_nonneg (walshStepSeq k) _)
    walshStepSeq_cutNormDiff_le (by simpa using ht1.add ht2)

/-- **`walshStepSeq` CTQW converges to `1` in `L²` operator norm at every time `τ`.** -/
theorem walshStepSeq_evolve_tendsto (τ : ℝ) :
    Filter.Tendsto (fun k => (walshStepSeq k).evolve τ) Filter.atTop (nhds 1) := by
  simpa [zeroGraphon_evolve] using
    evolve_tendsto_of_cutNormTendsto (M := 1) (fun _ => le_rfl) walshStepSeq_cutNormTendsto τ

/-- Action of `(walshStepSeq k).op` on each orthonormal basis vector `walshBasisVec k v₀`:
`‖(walshStepSeq k).op (walshBasisVec k v₀)‖² = (1 / 2)^k * (1 - (1 / 2)^k)`. -/
theorem walshStepSeq_op_basis_norm_sq (k : ℕ) (v₀ : Fin k → Bool) :
    ‖(walshStepSeq k).op (walshBasisVec k v₀)‖ ^ 2
      = (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) := by
  rw [walshStepSeq_op_eq_sum, norm_smul, mul_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), walshBasisVec_norm_sum_sq]
  have hcoeff : ∀ u : Fin k → Bool,
      ‖∑ v : Fin k → Bool,
          if u = v then (0 : ℂ) else (walshSign k u v : ℂ) * ⟪walshBasisVec k v, walshBasisVec k v₀⟫_ℂ‖ ^ 2
        = if u = v₀ then (0 : ℝ) else 1 := by
    intro u
    simp_rw [walshBasisVec_inner]
    rw [Finset.sum_eq_single v₀]
    · by_cases huv₀ : u = v₀
      · simp [huv₀]
      · simp [huv₀, Complex.norm_real, walshSign_sq]
    · intro v _ hne
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ v₀) h
  simp_rw [hcoeff]
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  have hsum : (∑ u : Fin k → Bool, if u = v₀ then (0 : ℝ) else 1) = (2 : ℝ) ^ k - 1 := by
    have hsplit : (∑ u : Fin k → Bool, if u = v₀ then (0 : ℝ) else 1)
        + (∑ u : Fin k → Bool, if u = v₀ then (1 : ℝ) else 0)
        = ∑ _u : Fin k → Bool, (1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : u = v₀ <;> simp [hu]
    have h1 : (∑ u : Fin k → Bool, if u = v₀ then (1 : ℝ) else 0) = 1 := by simp
    have h2 : (∑ _u : Fin k → Bool, (1 : ℝ)) = (2 : ℝ) ^ k := by
      simp [Finset.sum_const, hcard]
    linarith
  rw [hsum]
  calc ((1 / 2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ k - 1)
      = (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k - (1 / 2 : ℝ) ^ k) := by ring
    _ = (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ k) := by
        rw [← mul_pow]; norm_num

/-- **Hilbert–Schmidt Evolution Separation (`walshStepSeq_hs_evolve_lower`).**

Although `(walshStepSeq k).evolve τ → 1` in `L²` operator norm and
`walshStepSeq` converges to `0` in cut norm, for every nonzero time `τ ≠ 0` there
exists `K : ℕ` such that for all `k ≥ K`, the Hilbert–Schmidt squared distance
across the orthonormal dyadic basis satisfies
`τ ^ 2 / 8 ≤ ∑ v : Fin k → Bool, ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ ^ 2`. -/
theorem walshStepSeq_hs_evolve_lower {τ : ℝ} (hτ : τ ≠ 0) :
    ∃ K : ℕ, ∀ k ≥ K,
      τ ^ 2 / 8 ≤ ∑ v : Fin k → Bool,
        ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ ^ 2 := by
  -- Choose `K ≥ 1` large enough that `(1 / √2)^k ≤ min (1 / 4) (1 / (16 * |τ|))`.
  have h_r : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
    have : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  have htend : Filter.Tendsto (fun k : ℕ => (1 / Real.sqrt 2 : ℝ) ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h_r
  have hε_pos : 0 < min (1 / 4 : ℝ) (1 / (16 * |τ|)) := by
    positivity [abs_pos.mpr hτ]
  obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend) _ hε_pos
  refine ⟨max K₀ 1, fun k hk => ?_⟩
  have hk0 : K₀ ≤ k := (le_max_left K₀ 1).trans hk
  have hk1 : 1 ≤ k := (le_max_right K₀ 1).trans hk
  have hrk_lt : (1 / Real.sqrt 2 : ℝ) ^ k < min (1 / 4 : ℝ) (1 / (16 * |τ|)) := by
    have hd := hK₀ k hk0
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
  have hrk_tau : 4 * τ ^ 2 * (1 / 2 : ℝ) ^ k ≤ (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := by
    have hrk_bound : (1 / Real.sqrt 2 : ℝ) ^ k ≤ 1 / (16 * |τ|) :=
      hrk_lt.le.trans (min_le_right _ _)
    have hsq_r : (1 / 2 : ℝ) ^ k = (1 / Real.sqrt 2 : ℝ) ^ k * (1 / Real.sqrt 2 : ℝ) ^ k := by
      rw [← mul_pow]
      congr 1
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    have h16 : 4 * |τ| * (1 / Real.sqrt 2 : ℝ) ^ k ≤ 1 / 4 := by
      have hpos : 0 < 16 * |τ| := by positivity [abs_pos.mpr hτ]
      have := mul_le_mul_of_nonneg_left hrk_bound (by positivity : 0 ≤ 4 * |τ|)
      calc 4 * |τ| * (1 / Real.sqrt 2 : ℝ) ^ k ≤ 4 * |τ| * (1 / (16 * |τ|)) := this
        _ = 1 / 4 := by field_simp [abs_ne_zero.mpr hτ]; ring
    rw [hsq_r, ← sq_abs τ]
    calc 4 * |τ| ^ 2 * ((1 / Real.sqrt 2 : ℝ) ^ k * (1 / Real.sqrt 2 : ℝ) ^ k)
        = |τ| * (4 * |τ| * (1 / Real.sqrt 2 : ℝ) ^ k) * (1 / Real.sqrt 2 : ℝ) ^ k := by ring
      _ ≤ |τ| * (1 / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h16 (abs_nonneg τ)) (by positivity)
      _ = (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := by ring
  -- Lower bound each basis vector contribution.
  have hper_v : ∀ v : Fin k → Bool,
      ((|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2
        ≤ ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ ^ 2 := by
    intro v
    set A := (walshStepSeq k).op
    set R := (walshStepSeq k).evolve τ - 1 - (-(Complex.I * (τ : ℂ))) • A
    have hR_norm : ‖R‖ ≤ 4 * τ ^ 2 * (1 / 2 : ℝ) ^ k := by
      have hev_eq : (walshStepSeq k).evolve τ = NormedSpace.exp (-(Complex.I * (τ : ℂ)) • A) := by
        unfold Graphon.evolve
        rw [show (-Complex.I) * (τ : ℂ) = -(Complex.I * (τ : ℂ)) by ring]
      have hrem : ‖R‖ ≤ τ ^ 2 * ‖A‖ ^ 2 := by
        dsimp [R]; rw [hev_eq]
        exact norm_exp_sub_one_sub_smul_le (walshStepSeq k).op_isSelfAdjoint τ
      have hA_le : ‖A‖ ≤ 2 * (1 / Real.sqrt 2 : ℝ) ^ k := by
        have hhalf_le : (1 / 2 : ℝ) ^ k ≤ (1 / Real.sqrt 2 : ℝ) ^ k := by
          gcongr
          have : Real.sqrt 2 ≤ 2 := by
            have : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
            nlinarith [Real.sqrt_nonneg 2]
          exact this
        linarith [walshStepSeq_op_norm_le k]
      have hAsq : ‖A‖ ^ 2 ≤ 4 * (1 / 2 : ℝ) ^ k := by
        calc ‖A‖ ^ 2 ≤ (2 * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg A) hA_le 2
          _ = 4 * ((1 / Real.sqrt 2 : ℝ) ^ 2) ^ k := by ring
          _ = 4 * (1 / 2 : ℝ) ^ k := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      calc ‖R‖ ≤ τ ^ 2 * ‖A‖ ^ 2 := hrem
        _ ≤ τ ^ 2 * (4 * (1 / 2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hAsq (sq_nonneg τ)
        _ = 4 * τ ^ 2 * (1 / 2 : ℝ) ^ k := by ring
    have hRv_le : ‖R (walshBasisVec k v)‖ ≤ (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := by
      calc ‖R (walshBasisVec k v)‖
          ≤ ‖R‖ * ‖walshBasisVec k v‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖R‖ := by rw [walshBasisVec_norm, mul_one]
        _ ≤ 4 * τ ^ 2 * (1 / 2 : ℝ) ^ k := hR_norm
        _ ≤ (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := hrk_tau
    have hAv_ge : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) ^ k ≤ ‖A (walshBasisVec k v)‖ := by
      have h12 : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
        calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
          _ = 1 / 2 := pow_one _
      have hsq : ((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2
          ≤ ‖A (walshBasisVec k v)‖ ^ 2 := by
        rw [walshStepSeq_op_basis_norm_sq, mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hrr : ((1 / Real.sqrt 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        rw [hrr]
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    -- Reverse triangle inequality on `(evolve τ - 1) e_v = (-i τ • A) e_v + R e_v`.
    have hdecomp_v : (-(Complex.I * (τ : ℂ)) • A) (walshBasisVec k v)
        = ((walshStepSeq k).evolve τ - 1) (walshBasisVec k v) - R (walshBasisVec k v) := by
      dsimp [R]; simp [sub_apply]
    have htri : ‖(-(Complex.I * (τ : ℂ)) • A) (walshBasisVec k v)‖
        ≤ ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ + ‖R (walshBasisVec k v)‖ := by
      rw [hdecomp_v]; exact norm_sub_le _ _
    have hmain_sig : ‖(-(Complex.I * (τ : ℂ)) • A) (walshBasisVec k v)‖
        = |τ| * ‖A (walshBasisVec k v)‖ := by
      rw [smul_apply, norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs]
    have hsqrt2_le : (1 : ℝ) / 4 ≤ 1 / Real.sqrt 2 - 1 / (2 * Real.sqrt 2) := by
      have : Real.sqrt 2 ≤ 2 := by
        have : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg 2]
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hdiff : 1 / Real.sqrt 2 - 1 / (2 * Real.sqrt 2) = 1 / (2 * Real.sqrt 2) := by ring
      rw [hdiff]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have h_lower : (|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k
        ≤ ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ := by
      have hsig_ge : |τ| * (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) ^ k
          ≤ ‖(-(Complex.I * (τ : ℂ)) • A) (walshBasisVec k v)‖ := by
        rw [hmain_sig, mul_assoc]
        exact mul_le_mul_of_nonneg_left hAv_ge (abs_nonneg τ)
      have hgap : (|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k
            + (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k
          ≤ |τ| * (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) ^ k := by
        have hcoef : |τ| / (2 * Real.sqrt 2) + |τ| / 4 ≤ |τ| * (1 / Real.sqrt 2) := by
          have hnum : 1 / (2 * Real.sqrt 2) + 1 / 4 ≤ 1 / Real.sqrt 2 := by linarith
          calc |τ| / (2 * Real.sqrt 2) + |τ| / 4
              = |τ| * (1 / (2 * Real.sqrt 2) + 1 / 4) := by ring
            _ ≤ |τ| * (1 / Real.sqrt 2) := mul_le_mul_of_nonneg_left hnum (abs_nonneg τ)
        calc (|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k
              + (|τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k
            = (|τ| / (2 * Real.sqrt 2) + |τ| / 4) * (1 / Real.sqrt 2 : ℝ) ^ k := by ring
          _ ≤ (|τ| * (1 / Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
      linarith
    exact pow_le_pow_left₀ (by positivity) h_lower 2
  have hcard : Fintype.card (Fin k → Bool) = 2 ^ k := by simp
  calc τ ^ 2 / 8
      = (2 : ℝ) ^ k * (((|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2) := by
        have hrr : ((1 / Real.sqrt 2 : ℝ) ^ k) ^ 2 = (1 / 2 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hsq2 : (2 * Real.sqrt 2) ^ 2 = 8 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        have h2half : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        calc τ ^ 2 / 8 = (|τ| ^ 2 / (2 * Real.sqrt 2) ^ 2) * 1 := by
              rw [sq_abs, hsq2, mul_one]
          _ = (|τ| ^ 2 / (2 * Real.sqrt 2) ^ 2) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by rw [h2half]
          _ = (2 : ℝ) ^ k * ((|τ| / (2 * Real.sqrt 2)) ^ 2 * ((1 / Real.sqrt 2 : ℝ) ^ k) ^ 2) := by
              rw [hrr, div_pow]; ring
          _ = (2 : ℝ) ^ k * (((|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2) := by
              rw [mul_pow]
    _ = ∑ _v : Fin k → Bool, (((|τ| / (2 * Real.sqrt 2)) * (1 / Real.sqrt 2 : ℝ) ^ k) ^ 2) := by
        simp [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ ∑ v : Fin k → Bool, ‖((walshStepSeq k).evolve τ - 1) (walshBasisVec k v)‖ ^ 2 :=
        Finset.sum_le_sum fun v _ => hper_v v

end TopologicalDichotomy

/-! ## 4. Dense-Scaled Bipartite Graphon Quantum Transport Extremality (Song, arXiv:2608.27235) -/

section BipartiteTransport

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Balanced 2-cell bipartite symmetric quotient matrix `!![0, q/2; q/2, 0]` for
edge density `q : ℝ`. -/
noncomputable def bipartiteQuotient (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ((q / 2 : ℝ) : ℂ); ((q / 2 : ℝ) : ℂ), 0]

theorem bipartiteQuotient_isHermitian (q : ℝ) :
    (bipartiteQuotient q).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bipartiteQuotient, Complex.conj_ofReal]

set_option backward.isDefEq.respectTransparency false in
/-- Exact dense-scaled CTQW transport of `bipartiteQuotient q`:
`2 * Re Tr(1 - exp(-(i τ) • bipartiteQuotient q)) = 4 * (1 - cos(q * τ / 2))`. -/
theorem bipartiteQuotient_transport (q τ : ℝ) :
    2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ)
        - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • bipartiteQuotient q)).trace.re
      = 4 * (1 - Real.cos (q * τ / 2)) := by
  -- Diagonalize `bipartiteQuotient q` by the `2 × 2` Hadamard involution `H₂`.
  set s2 : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set H₂ : Matrix (Fin 2) (Fin 2) ℂ := s2 • !![(1 : ℂ), 1; 1, -1]
  have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := by
    dsimp [s2]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hs2_sq' : s2 ^ 2 = (2 : ℂ)⁻¹ := by rw [sq, hs2_sq]
  have hH₂_sq : H₂ * H₂ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [H₂, Matrix.mul_apply, Fin.sum_univ_two]; rw [hs2_sq]; norm_num
    · simp [H₂, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [H₂, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [H₂, Matrix.mul_apply, Fin.sum_univ_two]; rw [hs2_sq]; norm_num
  let uH : (Matrix (Fin 2) (Fin 2) ℂ)ˣ := ⟨H₂, H₂, hH₂_sq, hH₂_sq⟩
  set θ : ℂ := -(Complex.I * ((q * τ / 2 : ℝ) : ℂ))
  have hdiag_eq : Matrix.diagonal ![θ, -θ] = !![θ, 0; 0, -θ] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hconj : -(Complex.I * (τ : ℂ)) • bipartiteQuotient q
      = (uH : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![θ, -θ] * (↑uH⁻¹ : Matrix (Fin 2) (Fin 2) ℂ) := by
    change -(Complex.I * (τ : ℂ)) • bipartiteQuotient q = H₂ * Matrix.diagonal ![θ, -θ] * H₂
    rw [hdiag_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [H₂, bipartiteQuotient, θ, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [H₂, bipartiteQuotient, θ, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; rw [hs2_sq']; ring
    · simp [H₂, bipartiteQuotient, θ, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; rw [hs2_sq']; ring
    · simp [H₂, bipartiteQuotient, θ, Matrix.mul_apply, Fin.sum_univ_two]
  have hexp_trace : (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • bipartiteQuotient q)).trace
      = ((2 * Real.cos (q * τ / 2) : ℝ) : ℂ) := by
    rw [hconj, NormedSpace.exp_units_conj, Matrix.trace_mul_cycle, uH.inv_mul, one_mul,
      Matrix.exp_diagonal, Pi.exp_def]
    simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diagonal_apply_eq]
    change NormedSpace.exp θ + NormedSpace.exp (-θ) = ((2 * Real.cos (q * τ / 2) : ℝ) : ℂ)
    have hcos : Complex.exp θ + Complex.exp (-θ) = 2 * Complex.cos ((q * τ / 2 : ℝ) : ℂ) := by
      dsimp [θ]
      rw [Complex.cos]
      ring_nf
    rw [← Complex.exp_eq_exp_ℂ, hcos, ← Complex.ofReal_cos]
    push_cast; ring
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by
    simp [Matrix.trace]
  rw [Matrix.trace_sub, htr1, hexp_trace]
  norm_cast
  ring

/-- **Rank-1 Bipartite Transport Monotonicity**:
for any singular value `0 ≤ σ ≤ 1 / 2` and any time `0 ≤ τ ≤ 2 * π`,
`4 * (1 - cos(τ * σ)) ≤ 4 * (1 - cos(τ / 2))`, with equality at `σ = 1 / 2`
(the complete balanced bipartite graphon `q = 1`). -/
theorem bipartite_rankOne_transport_le {σ τ : ℝ}
    (hσ0 : 0 ≤ σ) (hσ : σ ≤ 1 / 2) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 2 * Real.pi) :
    4 * (1 - Real.cos (τ * σ)) ≤ 4 * (1 - Real.cos (τ / 2)) := by
  have hu_le : τ * σ ≤ τ / 2 := by
    calc τ * σ ≤ τ * (1 / 2) := mul_le_mul_of_nonneg_left hσ hτ0
      _ = τ / 2 := by ring
  have hcos : Real.cos (τ / 2) ≤ Real.cos (τ * σ) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨mul_nonneg hτ0 hσ0, hu_le.trans (by linarith)⟩
      ⟨by positivity, by linarith⟩ hu_le
  linarith

/-- Elementary chord-vs-tangent inequality `1 - cos u ≤ u ^ 2 / 2` for all `u : ℝ`. -/
theorem one_sub_cos_le_sq_div_two (u : ℝ) :
    1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hdouble : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
    simpa [mul_div_cancel₀ u (two_ne_zero' ℝ)] using Real.cos_two_mul_eq_one_sub (u / 2)
  have hsin : |Real.sin (u / 2)| ≤ |u / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
  linarith

/-- Concavity comparison `u ^ 2 * (1 - cos v) ≤ v ^ 2 * (1 - cos u)` for
`0 ≤ u ≤ v ≤ 2 * π`, derived from concavity of `sin` on `[0, π]`. -/
theorem sq_mul_one_sub_cos_le {u v : ℝ}
    (hu0 : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2 * Real.pi) :
    u ^ 2 * (1 - Real.cos v) ≤ v ^ 2 * (1 - Real.cos u) := by
  rcases eq_or_lt_of_le (hu0.trans huv) with hv0 | hv_pos
  · have hu_eq : u = 0 := le_antisymm (huv.trans hv0.symm.le) hu0
    rw [hu_eq, ← hv0]
  · have hcos_u : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul_eq_one_sub (u / 2)
      rw [mul_div_cancel₀ u (two_ne_zero' ℝ)] at this
      linarith
    have hcos_v : 1 - Real.cos v = 2 * Real.sin (v / 2) ^ 2 := by
      have := Real.cos_two_mul_eq_one_sub (v / 2)
      rw [mul_div_cancel₀ v (two_ne_zero' ℝ)] at this
      linarith
    -- Concavity of `sin` on `[0, π]` at `0` and `v / 2` with weight `α = u / v`.
    set α : ℝ := u / v
    have hα0 : 0 ≤ α := div_nonneg hu0 hv_pos.le
    have hα1 : α ≤ 1 := (div_le_one hv_pos).mpr huv
    have hconc := strictConcaveOn_sin_Icc.concaveOn.2
      (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show v / 2 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith⟩)
      (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero] at hconc
    have harg : α * (v / 2) = u / 2 := by
      dsimp [α]; field_simp [hv_pos.ne']
    rw [harg] at hconc
    -- Multiply `(u / v) * sin(v / 2) ≤ sin(u / 2)` by `v > 0` and square.
    have hlin : u * Real.sin (v / 2) ≤ v * Real.sin (u / 2) := by
      have := mul_le_mul_of_nonneg_left hconc hv_pos.le
      have hmul : v * (α * Real.sin (v / 2)) = u * Real.sin (v / 2) := by
        dsimp [α]; field_simp [hv_pos.ne']
      linarith
    have hsin_v_nn : 0 ≤ Real.sin (v / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have hsq : (u * Real.sin (v / 2)) ^ 2 ≤ (v * Real.sin (u / 2)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu0 hsin_v_nn) hlin 2
    rw [hcos_u, hcos_v]
    nlinarith

/-- **Two-Sided Bipartite Graphon Quantum Transport Pinching Theorem**
(Song, arXiv:2608.27235).

For any finite singular-value spectrum `σ : Fin r → ℝ` with spectral energy
`S = ∑ j, (σ j) ^ 2` and any time `0 ≤ τ` satisfying `τ * √S ≤ 2 * π`:
1. **Lower bound** (attained by rank-1 concentrated spectrum):
   `4 * (1 - cos(τ * √S)) ≤ 4 * ∑ j, (1 - cos(τ * σ j))`.
2. **Upper bound** (attained in the quasirandom / many-small-singular-values
   limit):
   `4 * ∑ j, (1 - cos(τ * σ j)) ≤ 2 * τ ^ 2 * S`. -/
theorem bipartite_transport_pinching {r : ℕ} (σ : Fin r → ℝ) {τ : ℝ}
    (hτ0 : 0 ≤ τ)
    (hτS : τ * Real.sqrt (∑ j : Fin r, (σ j) ^ 2) ≤ 2 * Real.pi) :
    let S : ℝ := ∑ j : Fin r, (σ j) ^ 2
    4 * (1 - Real.cos (τ * Real.sqrt S)) ≤ 4 * ∑ j : Fin r, (1 - Real.cos (τ * σ j)) ∧
      4 * ∑ j : Fin r, (1 - Real.cos (τ * σ j)) ≤ 2 * τ ^ 2 * S := by
  intro S
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (σ j)
  constructor
  · -- Lower bound via `sq_mul_one_sub_cos_le` at `u = τ * |σ j|` and `v = τ * √S`.
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.sqrt_zero, mul_zero, Real.cos_zero, sub_self, mul_zero]
      exact mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (Real.cos_le_one _))
    · rcases eq_or_lt_of_le hτ0 with rfl | hτ_pos
      · simp
      · have hterm : ∀ j : Fin r,
            (σ j) ^ 2 * (1 - Real.cos (τ * Real.sqrt S))
              ≤ S * (1 - Real.cos (τ * σ j)) := by
          intro j
          have hj_le : |σ j| ≤ Real.sqrt S := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_le_sqrt
              (Finset.single_le_sum (fun k _ => sq_nonneg (σ k)) (Finset.mem_univ j))
          have hineq := sq_mul_one_sub_cos_le
            (mul_nonneg hτ0 (abs_nonneg (σ j)))
            (mul_le_mul_of_nonneg_left hj_le hτ0) hτS

          have hcos_abs' : Real.cos (τ * |σ j|) = Real.cos (τ * σ j) := by
            rcases abs_cases (σ j) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]
            · rw [h, mul_neg, Real.cos_neg]
          rw [hcos_abs', mul_pow, sq_abs, mul_pow, Real.sq_sqrt hS_nn] at hineq
          have hτ2_pos : 0 < τ ^ 2 := sq_pos_of_pos hτ_pos
          exact le_of_mul_le_mul_left (by linarith) hτ2_pos
        have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
        rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum
        have h1 : 1 - Real.cos (τ * Real.sqrt S) ≤ ∑ j : Fin r, (1 - Real.cos (τ * σ j)) :=
          le_of_mul_le_mul_left (by simpa [mul_comm] using hsum) hS_pos
        linarith
  · -- Upper bound via `one_sub_cos_le_sq_div_two`.
    have hsum_le : (∑ j : Fin r, (1 - Real.cos (τ * σ j)))
        ≤ ∑ j : Fin r, (τ * σ j) ^ 2 / 2 :=
      Finset.sum_le_sum fun j _ => one_sub_cos_le_sq_div_two (τ * σ j)
    have hfactor : (∑ j : Fin r, (τ * σ j) ^ 2 / 2) = (τ ^ 2 / 2) * S := by
      dsimp [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith

/-- Mantel-regime corollary (`∑ (σ j) ^ 2 ≤ 1 / 4`, e.g. triangle-free /
bipartite graphons bounded in `[0, 1]`): the dense-scaled quantum transport is
universally bounded above by `τ ^ 2 / 2`. -/
theorem bipartite_transport_le_mantel {r : ℕ} (σ : Fin r → ℝ) (τ : ℝ)
    (hS : (∑ j : Fin r, (σ j) ^ 2) ≤ 1 / 4) :
    4 * ∑ j : Fin r, (1 - Real.cos (τ * σ j)) ≤ τ ^ 2 / 2 := by
  have hsum_le : (∑ j : Fin r, (1 - Real.cos (τ * σ j)))
      ≤ ∑ j : Fin r, (τ * σ j) ^ 2 / 2 :=
    Finset.sum_le_sum fun j _ => one_sub_cos_le_sq_div_two (τ * σ j)
  have hfactor : (∑ j : Fin r, (τ * σ j) ^ 2 / 2) = (τ ^ 2 / 2) * ∑ j : Fin r, (σ j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hmul : (τ ^ 2 / 2) * (∑ j : Fin r, (σ j) ^ 2) ≤ (τ ^ 2 / 2) * (1 / 4) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  linarith

end BipartiteTransport

end Graphon

end Graphplay
