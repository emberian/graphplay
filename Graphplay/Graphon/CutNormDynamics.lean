/-
# Graphon/CutNormDynamics.lean — Cut-Norm Dynamics, Counting Lemma, and Bipartite Spectral Transport

This module establishes the analytic bridge from **cut-norm graphon convergence**
to **continuous-time quantum walk (CTQW) operator-norm dynamics**, proves the
topological separation between cut-norm / operator-norm convergence and
Hilbert–Schmidt convergence on `L²`, develops step graphons, homomorphism
densities and the counting lemma on probability spaces, and proves Song's sharp
bipartite spectral transport theorem for dense-scaled quantum transport on graphons
   (Song, arXiv:2608.27235).  The triangle-free-to-bipartite reduction (Song
   Theorem 1.2) is not formalised; only bipartite graphons/graphs are treated.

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

4. **Step graphons, homomorphism densities and the counting lemma**
   (`Graphon.stepGraphon`, `Graphon.stepGraphonPartition_symmQuotient`,
   `Graphon.graphonHomDensity`, `Graphon.graphonHomDensity_stepGraphonOfSimpleGraph`,
   `Graphon.abs_graphonHomDensity_sub_le`, `Graphon.norm_quotient_sub_le`):
   the step graphon of a weighted graph on `Fin n` over `(ℝ, unitIntervalMeasure)`
   with uniform cells, whose symmetric cell quotient is `(1 / n) • G.adj`; the
   homomorphism density `t(F, W)` with `t(F, W_G) = t(F, G)`; the
   Borgs–Chayes–Lovász–Sós–Vesztergombi counting lemma
   `|t(F, W) - t(F, U)| ≤ e(F) * cutNormDiff W U`; Lipschitz cut-continuity of
   cell quotients; and Sidorenko's inequality for `P₃` and `K_{2,s}`.

5. **Song's bipartite spectral transport theorem** (arXiv:2608.27235)
   (`Graphon.songTransport`, `Graphon.songTransport_le_bipartiteGraphon`,
   `Graphon.songTransport_bipartiteGraphon`, `Graphon.songTransport_le_turan`,
   `Graphon.exists_bipartiteGraphon_songTransport_gt_turan`):
   Song's functional `Φ_τ(W) = τ² t(K₂, W) − Tr L(τ T_W)`,
   `L(z) = z² − 2 (1 − cos z)`, on `Graphon`; at fixed edge density `p` the
   balanced bipartite graphon `B_{2p}` maximises `Φ_τ` over bipartite graphons
   (Proposition 6.2); `Φ_τ(B_q) = (τ²/2) q (1 − q) + 4 (1 − cos (τ q / 2))`
   (Proposition 4.1); for `0 ≤ τ ≤ τ_c`, with `τ_c ∈ (π, 2π)` the unique root of
   `τ = 4 sin (τ / 2)`, the Turán graphon `B_1` attains the sharp maximum
   `4 (1 − cos (τ / 2))` over bipartite graphons with `|W| ≤ 1`, and for every
   `τ > τ_c` a fractional `B_q`, `0 < q < 1`, strictly beats it (the value and
   attainment parts of Theorem 6.3).  Of the uniqueness part we prove that
   `q = 1` is the unique maximiser among the `B_q`, `q ≤ 1`, and that every
   maximiser has edge density `1/2`
   (`Graphon.edgeDensity_eq_half_of_songTransport_eq_turan`); uniqueness up to
   weak isomorphism and the equation for the supercritical `q_τ` are not
   formalised.  `τ_c` is the only positive root, with `3.79 < τ_c < 3.80`
   (`Graphon.eq_songCriticalTime_of_pos`, `Graphon.songCriticalTime_bracket`).

6. **Finite-graph quantum walks** (Song, Eq. (15))
   (`Graphon.songTransport_stepGraphon`,
   `Graphon.songTransport_stepGraphonOfSimpleGraph`,
   `Graphon.simpleGraph_transport_le_turan`):
   for a weighted graph `G` on `n` vertices,
   `Φ_τ(W_G) = τ² (t(K₂, W_G) − ∫∫ |W_G|²) + 2 Re Tr (1 − exp(−i (τ/n) A))`;
   for a simple graph the first term vanishes, and for a bipartite simple graph
   and `0 ≤ τ ≤ τ_c` the walk at time `τ / n` satisfies
   `2 Re Tr (1 − exp(−i (τ/n) A_G)) ≤ 4 (1 − cos (τ / 2))`.
-/

import Graphplay.Graphon
import Graphplay.Graphon.Limit
import Graphplay.Graphon.Spectrum
import Graphplay.Chiral
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Graphplay.Mixing

open scoped MeasureTheory ENNReal Complex BigOperators Matrix InnerProductSpace
open MeasureTheory

universe u v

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

/-! ## 4. Step graphons, homomorphism densities and the counting lemma -/

/-! ## Uniform cells of the unit interval -/

section UnitCells

variable {n : ℕ} [NeZero n]

/-- The index of the uniform cell `(i / n, (i + 1) / n]` of `(0, 1]` containing `x`
(clamped to `Fin n` outside `(0, 1]`). -/
noncomputable def unitCellIndex (n : ℕ) [NeZero n] (x : ℝ) : Fin n :=
  ⟨min (⌈(n : ℝ) * x⌉₊ - 1) (n - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos n) one_pos)⟩

theorem measurable_unitCellIndex : Measurable (unitCellIndex n) := by
  have h : Measurable fun x : ℝ => ⌈(n : ℝ) * x⌉₊ :=
    Nat.measurable_ceil.comp (measurable_const.mul measurable_id)
  exact (Measurable.of_discrete (f := fun m : ℕ => (⟨min (m - 1) (n - 1),
    lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt (NeZero.pos n) one_pos)⟩ : Fin n))).comp h

theorem unitCellIndex_preimage_inter (i : Fin n) :
    unitCellIndex n ⁻¹' {i} ∩ Set.Ioc 0 1 = Set.Ioc ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
  constructor
  · rintro ⟨hx, hx0, hx1⟩
    have hpos : 0 < ⌈(n : ℝ) * x⌉₊ := Nat.ceil_pos.mpr (mul_pos hn hx0)
    have hle : ⌈(n : ℝ) * x⌉₊ ≤ n := Nat.ceil_le.mpr (by nlinarith)
    have hval : min (⌈(n : ℝ) * x⌉₊ - 1) (n - 1) = (i : ℕ) := congrArg Fin.val hx
    have hceil : ⌈(n : ℝ) * x⌉₊ = (i : ℕ) + 1 := by omega
    have := (Nat.ceil_eq_iff (show (i : ℕ) + 1 ≠ 0 by omega)).mp hceil
    simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one] at this
    exact ⟨by rw [div_lt_iff₀ hn]; linarith [this.1], by rw [le_div_iff₀ hn]; linarith [this.2]⟩
  · rintro ⟨h1, h2⟩
    rw [div_lt_iff₀ hn] at h1
    rw [le_div_iff₀ hn] at h2
    have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
    have hceil : ⌈(n : ℝ) * x⌉₊ = (i : ℕ) + 1 := by
      rw [Nat.ceil_eq_iff (show (i : ℕ) + 1 ≠ 0 by omega)]
      simp only [Nat.add_one_sub_one, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · apply Fin.ext
      change min (⌈(n : ℝ) * x⌉₊ - 1) (n - 1) = (i : ℕ)
      have := i.isLt
      omega
    · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
      nlinarith
    · nlinarith

theorem unitIntervalMeasure_unitCell (i : Fin n) :
    unitIntervalMeasure (unitCellIndex n ⁻¹' {i}) = ENNReal.ofReal (1 / n) := by
  rw [unitIntervalMeasure,
    Measure.restrict_apply (measurable_unitCellIndex (measurableSet_singleton i)),
    unitCellIndex_preimage_inter, Real.volume_Ioc]
  congr 1
  ring

theorem unitIntervalMeasure_real_unitCell (i : Fin n) :
    unitIntervalMeasure.real (unitCellIndex n ⁻¹' {i}) = 1 / n := by
  rw [measureReal_def, unitIntervalMeasure_unitCell, ENNReal.toReal_ofReal (by positivity)]

end UnitCells

/-! ## Step graphons on the unit interval -/

section StepGraphon

variable {n : ℕ} [NeZero n]

/-- The **step graphon** of a weighted graph on `Fin n`: the kernel on `(0, 1]²` equal to
`G.adj i j` on the product of the uniform cells `(i / n, (i + 1) / n] × (j / n, (j + 1) / n]`. -/
noncomputable def stepGraphon (G : WeightedGraph (Fin n)) : Graphon ℝ unitIntervalMeasure where
  kernel x y := G.adj (unitCellIndex n x) (unitCellIndex n y)
  measurable :=
    (Measurable.of_discrete (f := fun p : Fin n × Fin n => G.adj p.1 p.2)).comp
      ((measurable_unitCellIndex.comp measurable_fst).prodMk
        (measurable_unitCellIndex.comp measurable_snd))
  herm _ _ := (G.herm.apply _ _).symm
  essBound := ∑ i, ∑ j, ‖G.adj i j‖
  bounded := Filter.Eventually.of_forall fun p =>
    (Finset.single_le_sum (f := fun j => ‖G.adj (unitCellIndex n p.1) j‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (unitCellIndex n p.2))).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖G.adj i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ (unitCellIndex n p.1)))
  loopless _ := G.loopless _

@[simp] theorem stepGraphon_kernel (G : WeightedGraph (Fin n)) (x y : ℝ) :
    (stepGraphon G).kernel x y = G.adj (unitCellIndex n x) (unitCellIndex n y) := rfl

/-- The uniform cells form an equitable partition of the step graphon. -/
noncomputable def stepGraphonPartition (G : WeightedGraph (Fin n)) :
    @GraphonEquitablePartition ℝ _ unitIntervalMeasure (Fin n) _ _ (stepGraphon G) where
  cells := unitCellIndex n
  measurable_cells := measurable_unitCellIndex
  cell_pos i := by
    rw [unitIntervalMeasure_unitCell]
    exact ENNReal.ofReal_pos.mpr (by have := NeZero.pos n; positivity)
  cell_finite i := by
    rw [unitIntervalMeasure_unitCell]
    exact ENNReal.ofReal_lt_top
  uniform i j x y hx hy := by
    simp only [stepGraphon_kernel, hx, hy]

theorem stepGraphonPartition_cellMass (G : WeightedGraph (Fin n)) (i : Fin n) :
    (stepGraphonPartition G).cellMass i = 1 / n :=
  unitIntervalMeasure_real_unitCell i

/-- The quotient of the step graphon by its uniform cells is `(1 / n) • G.adj`. -/
theorem stepGraphonPartition_quotient (G : WeightedGraph (Fin n)) :
    (stepGraphonPartition G).quotient = (1 / (n : ℂ)) • G.adj := by
  ext i j
  obtain ⟨x, hx⟩ : ((stepGraphonPartition G).cell i).Nonempty :=
    nonempty_of_measure_ne_zero ((stepGraphonPartition G).cell_pos i).ne'
  have hxi : unitCellIndex n x = i := hx
  rw [(stepGraphonPartition G).quotient_apply_of_mem i j hx]
  have hfun : (fun z : ℝ => if (stepGraphonPartition G).cells z = j
      then (stepGraphon G).kernel x z else 0)
      = (unitCellIndex n ⁻¹' {j}).indicator fun _ => G.adj i j := by
    funext z
    by_cases hz : unitCellIndex n z = j
    · have : (stepGraphonPartition G).cells z = j := hz
      simp [this, hz, hxi]
    · have : ¬ (stepGraphonPartition G).cells z = j := hz
      simp [this, hz]
  rw [hfun, integral_indicator_const _ (measurable_unitCellIndex (measurableSet_singleton j)),
    unitIntervalMeasure_real_unitCell]
  simp [Matrix.smul_apply]

/-- The symmetric quotient of the step graphon by its uniform cells is `(1 / n) • G.adj`:
the step graphon operator restricted to cell-constant functions is the scaled adjacency
matrix. -/
theorem stepGraphonPartition_symmQuotient (G : WeightedGraph (Fin n)) :
    (stepGraphonPartition G).symmQuotient = (1 / (n : ℂ)) • G.adj := by
  have hn : (0 : ℝ) < 1 / n := by have := NeZero.pos n; positivity
  have hsqrt : ((Real.sqrt (1 / n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hn).ne'
  ext i j
  simp only [GraphonEquitablePartition.symmQuotient, stepGraphonPartition_cellMass,
    stepGraphonPartition_quotient]
  field_simp

/-- The 0/1 step graphon of a simple graph on `Fin n`. -/
noncomputable def stepGraphonOfSimpleGraph (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] : Graphon ℝ unitIntervalMeasure :=
  stepGraphon (Graphplay.SimpleGraph.toWeighted G)

theorem stepGraphonOfSimpleGraph_kernel (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x y : ℝ) :
    (stepGraphonOfSimpleGraph G).kernel x y
      = if G.Adj (unitCellIndex n x) (unitCellIndex n y) then 1 else 0 := by
  simp [stepGraphonOfSimpleGraph, Graphplay.SimpleGraph.toWeighted,
    _root_.SimpleGraph.adjMatrix_apply]

end StepGraphon

/-! ## Homomorphism densities -/

section HomDensity

/-- The number of graph homomorphisms `F → G`. -/
noncomputable def homCount {V V' : Type*}
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph V') : ℕ :=
  Nat.card {hom : V → V' // ∀ a b, F.Adj a b → G.Adj (hom a) (hom b)}

/-- The homomorphism density `t(F, G) = hom(F, G) / |V(G)| ^ |V(F)|`. -/
noncomputable def homDensity {V V' : Type*}
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph V') : ℝ :=
  (homCount F G : ℝ) / (Nat.card V' : ℝ) ^ Nat.card V

variable {k : ℕ}

/-- The edges of a graph on `Fin k`, each listed once as the ordered pair `(a, b)` with
`a < b`. -/
def orderedEdges (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ F.Adj p.1 p.2

theorem mem_orderedEdges {F : _root_.SimpleGraph (Fin k)} [DecidableRel F.Adj]
    {p : Fin k × Fin k} : p ∈ orderedEdges F ↔ p.1 < p.2 ∧ F.Adj p.1 p.2 := by
  simp [orderedEdges]

theorem card_orderedEdges (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj] :
    (orderedEdges F).card = F.edgeFinset.card := by
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet]
    exact (mem_orderedEdges.mp hp).2
  · rintro ⟨a, b⟩ hp ⟨c, d⟩ hq h
    have hab := (mem_orderedEdges.mp hp).1
    have hcd := (mem_orderedEdges.mp hq).1
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · simp only at hab hcd h1 h2
      subst h1 h2
      exact absurd hab (lt_asymm hcd)
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [_root_.SimpleGraph.mem_edgeFinset, _root_.SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with hlt | hgt
      · exact ⟨(a, b), mem_orderedEdges.mpr ⟨hlt, he⟩, rfl⟩
      · exact ⟨(b, a), mem_orderedEdges.mpr ⟨hgt, he.symm⟩, Sym2.eq_swap⟩

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The **homomorphism density** `t(F, W) = ∫ ∏_{ab ∈ E(F)} W(x_a, x_b) ∏_a dμ(x_a)` of a
finite graph `F` in a graphon `W`.  The real part of a graphon kernel is symmetric, so each
edge is evaluated once, at its increasing orientation. -/
noncomputable def graphonHomDensity (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (W : Graphon Ω μ) : ℝ :=
  ∫ x : Fin k → Ω, ∏ p ∈ orderedEdges F, (W.kernel (x p.1) (x p.2)).re
    ∂(Measure.pi fun _ => μ)

/-- A graphon is **unit-valued** if its kernel is real and takes values in `[0, 1]`
everywhere: a graphon in the sense of Lovász–Szegedy. -/
def IsUnitValued (W : Graphon Ω μ) : Prop :=
  ∀ x y, (W.kernel x y).im = 0 ∧ 0 ≤ (W.kernel x y).re ∧ (W.kernel x y).re ≤ 1

theorem kernel_re_symm (W : Graphon Ω μ) (x y : Ω) :
    (W.kernel y x).re = (W.kernel x y).re := by
  rw [W.herm x y]; simp

theorem measurable_kernel_re (W : Graphon Ω μ) :
    Measurable fun p : Ω × Ω => (W.kernel p.1 p.2).re :=
  Complex.measurable_re.comp W.measurable

theorem integrable_kernel_re [IsFiniteMeasure μ] (W : Graphon Ω μ) :
    Integrable (fun p : Ω × Ω => (W.kernel p.1 p.2).re) (μ.prod μ) :=
  (Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded).re

theorem orderedEdges_top_two :
    orderedEdges (⊤ : _root_.SimpleGraph (Fin 2)) = {(0, 1)} := by
  decide

/-- The edge density `t(K₂, W)` is the mean of the kernel. -/
theorem graphonHomDensity_top_two [IsFiniteMeasure μ] (W : Graphon Ω μ) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W
      = ∫ x, ∫ y, (W.kernel x y).re ∂μ ∂μ := by
  rw [graphonHomDensity, orderedEdges_top_two]
  simp only [Finset.prod_singleton]
  rw [← integral_prod _ W.integrable_kernel_re]
  exact (measurePreserving_finTwoArrow μ).integral_comp'
    (f := MeasurableEquiv.finTwoArrow) fun p : Ω × Ω => (W.kernel p.1 p.2).re

/-- The edge density `t(K₂, W)` is the real part of the mean of the kernel. -/
theorem edgeDensity_eq [IsFiniteMeasure μ] (W : Graphon Ω μ) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W
      = (∫ x, ∫ y, W.kernel x y ∂μ ∂μ).re := by
  have hint : Integrable (fun p : Ω × Ω => W.kernel p.1 p.2) (μ.prod μ) :=
    Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded
  rw [graphonHomDensity_top_two, ← integral_prod _ W.integrable_kernel_re,
    ← integral_prod (fun p : Ω × Ω => W.kernel p.1 p.2) hint]
  exact Complex.reCLM.integral_comp_comm hint

end HomDensity

/-! ## The finite-to-graphon bridge -/

section FiniteBridge

variable {n : ℕ} [NeZero n] {k : ℕ}

/-- Integrating a function of the cell indices over the unit cube is averaging over
`Fin k → Fin n`. -/
theorem integral_comp_unitCellIndex (φ : (Fin k → Fin n) → ℝ) :
    ∫ x : Fin k → ℝ, φ (fun a => unitCellIndex n (x a))
        ∂(Measure.pi fun _ : Fin k => unitIntervalMeasure)
      = (∑ h, φ h) / (n : ℝ) ^ k := by
  set ν : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k => unitIntervalMeasure
  have hm : Measurable fun (x : Fin k → ℝ) (a : Fin k) => unitCellIndex n (x a) :=
    Measurable.of_eval fun a => measurable_unitCellIndex.comp (measurable_pi_apply a)
  have hmap : ∫ x, φ (fun a => unitCellIndex n (x a)) ∂ν
      = ∫ h, φ h ∂(ν.map fun (x : Fin k → ℝ) (a : Fin k) => unitCellIndex n (x a)) :=
    (integral_map hm.aemeasurable (Measurable.of_discrete.aestronglyMeasurable)).symm
  rw [hmap, integral_fintype Integrable.of_finite, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hpre : (fun (x : Fin k → ℝ) (a : Fin k) => unitCellIndex n (x a)) ⁻¹' {h}
      = Set.pi Set.univ fun a => unitCellIndex n ⁻¹' {h a} := by
    ext x
    simp [funext_iff]
  rw [measureReal_def, Measure.map_apply hm (measurableSet_singleton h), hpre, Measure.pi_pi]
  simp only [unitIntervalMeasure_unitCell, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (show (0 : ℝ) ≤ 1 / n by positivity), smul_eq_mul]
  rw [one_div, inv_pow]
  ring

theorem isUnitValued_stepGraphonOfSimpleGraph (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] : (stepGraphonOfSimpleGraph G).IsUnitValued := fun x y => by
  rw [stepGraphonOfSimpleGraph_kernel]
  split_ifs <;> simp

/-- **Finite-to-graphon bridge**: the homomorphism density of `F` in the step graphon of a
finite simple graph `G` is the homomorphism density of `F` in `G`. -/
theorem graphonHomDensity_stepGraphonOfSimpleGraph
    (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj]
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    graphonHomDensity F (stepGraphonOfSimpleGraph G) = homDensity F G := by
  have hpt : ∀ x : Fin k → ℝ,
      ∏ p ∈ orderedEdges F, ((stepGraphonOfSimpleGraph G).kernel (x p.1) (x p.2)).re
        = if ∀ a b, F.Adj a b → G.Adj (unitCellIndex n (x a)) (unitCellIndex n (x b))
            then 1 else 0 := by
    intro x
    have hterm : ∀ p : Fin k × Fin k,
        ((stepGraphonOfSimpleGraph G).kernel (x p.1) (x p.2)).re
          = if G.Adj (unitCellIndex n (x p.1)) (unitCellIndex n (x p.2)) then (1 : ℝ) else 0 := by
      intro p
      rw [stepGraphonOfSimpleGraph_kernel]
      split_ifs <;> simp
    split_ifs with H
    · refine Finset.prod_eq_one fun p hp => ?_
      have := H _ _ (mem_orderedEdges.mp hp).2
      rw [hterm]
      simp [this]
    · push Not at H
      obtain ⟨a, b, hab, hn⟩ := H
      rcases lt_or_gt_of_ne hab.ne with hlt | hgt
      · refine Finset.prod_eq_zero (i := (a, b)) (mem_orderedEdges.mpr ⟨hlt, hab⟩) ?_
        rw [hterm]
        simp [hn]
      · have hn' : ¬ G.Adj (unitCellIndex n (x b)) (unitCellIndex n (x a)) := fun h => hn h.symm
        refine Finset.prod_eq_zero (i := (b, a)) (mem_orderedEdges.mpr ⟨hgt, hab.symm⟩) ?_
        rw [hterm]
        simp [hn']
  rw [graphonHomDensity]
  simp only [hpt]
  rw [integral_comp_unitCellIndex
    (fun h : Fin k → Fin n => if ∀ a b, F.Adj a b → G.Adj (h a) (h b) then (1 : ℝ) else 0)]
  rw [homDensity, homCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole,
    Nat.card_fin, Nat.card_fin]

end FiniteBridge

/-! ## Marginalising one coordinate of a product probability measure -/

section Marginal

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Resampling one coordinate preserves a product of probability measures. -/
theorem measurePreserving_update [IsProbabilityMeasure μ] (i : ι) :
    MeasurePreserving (fun p : (ι → Ω) × Ω => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ) (Measure.pi fun _ : ι => μ) := by
  refine ⟨measurable_update', (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun p : (ι → Ω) × Ω => Function.update p.1 i p.2) ⁻¹' Set.pi Set.univ s
      = (Set.pi Set.univ (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, t⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
    Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem integrable_comp_update [IsProbabilityMeasure μ] (i : ι) {h : (ι → Ω) → ℝ}
    (hh : Integrable h (Measure.pi fun _ : ι => μ)) :
    Integrable (fun p : (ι → Ω) × Ω => h (Function.update p.1 i p.2))
      ((Measure.pi fun _ : ι => μ).prod μ) := by
  have mp := measurePreserving_update (μ := μ) i
  have hh' : Integrable h (Measure.map (fun p : (ι → Ω) × Ω => Function.update p.1 i p.2)
      ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [mp.map_eq]; exact hh
  exact hh'.comp_measurable mp.measurable

theorem integrable_integral_update [IsProbabilityMeasure μ] (i : ι) {h : (ι → Ω) → ℝ}
    (hh : Integrable h (Measure.pi fun _ : ι => μ)) :
    Integrable (fun x : ι → Ω => ∫ s, h (Function.update x i s) ∂μ)
      (Measure.pi fun _ : ι => μ) :=
  (integrable_comp_update i hh).integral_prod_left

/-- An integral over a product of probability measures is unchanged by first averaging over
one coordinate. -/
theorem integral_pi_update [IsProbabilityMeasure μ] (i : ι) {h : (ι → Ω) → ℝ}
    (hh : Integrable h (Measure.pi fun _ : ι => μ)) :
    ∫ x, h x ∂(Measure.pi fun _ : ι => μ)
      = ∫ x, ∫ s, h (Function.update x i s) ∂μ ∂(Measure.pi fun _ : ι => μ) := by
  have mp := measurePreserving_update (μ := μ) i
  calc ∫ x, h x ∂(Measure.pi fun _ : ι => μ)
      = ∫ x, h x ∂(Measure.map (fun p : (ι → Ω) × Ω => Function.update p.1 i p.2)
          ((Measure.pi fun _ : ι => μ).prod μ)) := by rw [mp.map_eq]
    _ = ∫ p, h (Function.update p.1 i p.2) ∂((Measure.pi fun _ : ι => μ).prod μ) :=
        integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact hh.aestronglyMeasurable)
    _ = _ := integral_prod _ (integrable_comp_update i hh)

omit [MeasurableSpace Ω] [Fintype ι] in
theorem update_update_apply_of_ne {x : ι → Ω} {a b c : ι} (hc : c ≠ a) (s t : Ω) :
    Function.update (Function.update x a s) b t c = Function.update x b t c := by
  by_cases hcb : c = b
  · subst hcb; simp
  · simp [hcb, hc]

theorem integrable_of_measurable_of_abs_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    Integrable f ν :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hC x)

end Marginal

/-! ## The cut norm against `[0, 1]`-valued test functions -/

section CutNormBilinear

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If every set integral of `φ` is bounded by `c` in absolute value, so is the integral of
`φ` against any `[0, 1]`-valued weight. -/
theorem abs_integral_mul_le_of_setIntegral_le {φ f : Ω → ℝ} {c : ℝ}
    (hφ : Integrable φ μ) (hφm : Measurable φ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hc : ∀ S, MeasurableSet S → |∫ x in S, φ x ∂μ| ≤ c) :
    |∫ x, φ x * f x ∂μ| ≤ c := by
  have hint : Integrable (fun x => φ x * f x) μ := by
    refine hφ.norm.mono' (hφm.mul hf).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hf0 x)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf1 x)
  have hP : MeasurableSet {x | 0 ≤ φ x} := measurableSet_le measurable_const hφm
  have hN : MeasurableSet {x | φ x < 0} := measurableSet_lt hφm measurable_const
  rw [abs_le]
  constructor
  · calc -c ≤ ∫ x in {x | φ x < 0}, φ x ∂μ := (abs_le.mp (hc _ hN)).1
      _ = ∫ x, Set.indicator {x | φ x < 0} φ x ∂μ := (integral_indicator hN).symm
      _ ≤ ∫ x, φ x * f x ∂μ := by
          refine integral_mono (hφ.indicator hN) hint fun x => ?_
          change Set.indicator {x | φ x < 0} φ x ≤ φ x * f x
          by_cases hx : φ x < 0
          · rw [Set.indicator_of_mem (show x ∈ {x | φ x < 0} from hx)]
            nlinarith [hf0 x, hf1 x]
          · rw [Set.indicator_of_notMem (show x ∉ {x | φ x < 0} from hx)]
            exact mul_nonneg (not_lt.mp hx) (hf0 x)
  · calc ∫ x, φ x * f x ∂μ ≤ ∫ x, Set.indicator {x | 0 ≤ φ x} φ x ∂μ := by
          refine integral_mono hint (hφ.indicator hP) fun x => ?_
          change φ x * f x ≤ Set.indicator {x | 0 ≤ φ x} φ x
          by_cases hx : 0 ≤ φ x
          · rw [Set.indicator_of_mem (show x ∈ {x | 0 ≤ φ x} from hx)]
            nlinarith [hf0 x, hf1 x]
          · rw [Set.indicator_of_notMem (show x ∉ {x | 0 ≤ φ x} from hx)]
            exact mul_nonpos_of_nonpos_of_nonneg (not_le.mp hx).le (hf0 x)
      _ = ∫ x in {x | 0 ≤ φ x}, φ x ∂μ := integral_indicator hP
      _ ≤ c := (le_abs_self _).trans (hc _ hP)

/-- The cut norm controls the bilinear form of the kernel difference against any pair of
`[0, 1]`-valued test functions, not only indicators. -/
theorem abs_integral_kernel_sub_mul_mul_le_cutNormDiff [IsFiniteMeasure μ] (W U : Graphon Ω μ)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∫ s, ∫ t, ((W.kernel s t).re - (U.kernel s t).re) * f s * g t ∂μ ∂μ|
      ≤ cutNormDiff W U := by
  set D : Ω → Ω → ℝ := fun s t => (W.kernel s t).re - (U.kernel s t).re with hD
  change |∫ s, ∫ t, D s t * f s * g t ∂μ ∂μ| ≤ cutNormDiff W U
  have hDm : Measurable fun z : Ω × Ω => D z.1 z.2 :=
    W.measurable_kernel_re.sub U.measurable_kernel_re
  have hDi : Integrable (fun z : Ω × Ω => D z.1 z.2) (μ.prod μ) :=
    W.integrable_kernel_re.sub U.integrable_kernel_re
  have hres : ∀ {G : Ω × Ω → ℝ}, Integrable G (μ.prod μ) → ∀ S T : Set Ω,
      Integrable G ((μ.restrict S).prod (μ.restrict T)) := fun hG S T => by
    rw [Measure.prod_restrict]; exact hG.integrableOn
  have hres' : ∀ {G : Ω × Ω → ℝ}, Integrable G (μ.prod μ) → ∀ S : Set Ω,
      Integrable G ((μ.restrict S).prod μ) := fun hG S => by
    simpa using hres hG S Set.univ
  have hcx : Integrable (fun z : Ω × Ω => W.kernel z.1 z.2 - U.kernel z.1 z.2) (μ.prod μ) :=
    (Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded).sub
      (Graphplay.ForMathlib.kernel_integrable U.measurable.aestronglyMeasurable U.bounded)
  have hrect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      |∫ s in S, ∫ t in T, D s t ∂μ ∂μ| ≤ cutNormDiff W U := by
    intro S T hS hT
    have e1 : ∫ z in S ×ˢ T, D z.1 z.2 ∂μ.prod μ = ∫ s in S, ∫ t in T, D s t ∂μ ∂μ :=
      setIntegral_prod (fun z : Ω × Ω => D z.1 z.2) hDi.integrableOn
    have e2 : ∫ z in S ×ˢ T, (W.kernel z.1 z.2 - U.kernel z.1 z.2) ∂μ.prod μ
        = ∫ s in S, ∫ t in T, (W.kernel s t - U.kernel s t) ∂μ ∂μ :=
      setIntegral_prod (fun z : Ω × Ω => W.kernel z.1 z.2 - U.kernel z.1 z.2) hcx.integrableOn
    have e3 : ∫ z in S ×ˢ T, D z.1 z.2 ∂μ.prod μ
        = (∫ z in S ×ˢ T, (W.kernel z.1 z.2 - U.kernel z.1 z.2) ∂μ.prod μ).re := by
      have := Complex.reCLM.integral_comp_comm (μ := (μ.prod μ).restrict (S ×ˢ T))
        hcx.integrableOn
      simpa [hD, Complex.sub_re] using this
    rw [← e1, e3, e2]
    exact (Complex.abs_re_le_norm _).trans (norm_setIntegral_sub_le_cutNormDiff W U hS hT)
  have hA : ∀ S : Set Ω, MeasurableSet S →
      |∫ t, (∫ s in S, D s t ∂μ) * g t ∂μ| ≤ cutNormDiff W U := by
    intro S hS
    refine abs_integral_mul_le_of_setIntegral_le (hres' hDi S).integral_prod_right
      (hDm.stronglyMeasurable.integral_prod_left (μ := μ.restrict S)).measurable
      hg hg0 hg1 fun T hT => ?_
    rw [← integral_integral_swap (f := fun s t => D s t) (hres hDi S T)]
    exact hrect S T hS hT
  have hDg : Integrable (fun z : Ω × Ω => D z.1 z.2 * g z.2) (μ.prod μ) := by
    refine hDi.norm.mono' (hDm.mul (hg.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 z.2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 z.2)
  have hφm : Measurable fun s => ∫ t, D s t * g t ∂μ :=
    ((hDm.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right
      (f := fun s t => D s t * g t) (ν := μ)).measurable
  have hinner : ∀ s, ∫ t, D s t * f s * g t ∂μ = (∫ t, D s t * g t ∂μ) * f s := fun s => by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  simp only [hinner]
  refine abs_integral_mul_le_of_setIntegral_le hDg.integral_prod_left hφm hf hf0 hf1 fun S hS => ?_
  have hswap : ∫ s in S, (∫ t, D s t * g t ∂μ) ∂μ = ∫ t, (∫ s in S, D s t ∂μ) * g t ∂μ := by
    rw [integral_integral_swap (f := fun s t => D s t * g t) (hres' hDg S)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => integral_mul_const _ _)
  rw [hswap]
  exact hA S hS

end CutNormBilinear

/-! ## The counting lemma -/

section CountingLemma

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℕ}

/-- A product of edge factors, with a possibly different graphon on each edge. -/
noncomputable def edgeProd (K : Fin k × Fin k → Graphon Ω μ) (E : Finset (Fin k × Fin k))
    (x : Fin k → Ω) : ℝ :=
  ∏ q ∈ E, ((K q).kernel (x q.1) (x q.2)).re

theorem measurable_edgeFactor (W : Graphon Ω μ) (c d : Fin k) :
    Measurable fun x : Fin k → Ω => (W.kernel (x c) (x d)).re :=
  show Measurable ((fun p : Ω × Ω => (W.kernel p.1 p.2).re) ∘ fun x : Fin k → Ω => (x c, x d))
    from W.measurable_kernel_re.comp ((measurable_pi_apply c).prodMk (measurable_pi_apply d))

theorem measurable_edgeProd (K : Fin k × Fin k → Graphon Ω μ) (E : Finset (Fin k × Fin k)) :
    Measurable (edgeProd K E) :=
  Finset.measurable_prod E fun q _ => measurable_edgeFactor (K q) q.1 q.2

theorem edgeProd_nonneg {K : Fin k × Fin k → Graphon Ω μ} (hK : ∀ q, (K q).IsUnitValued)
    (E : Finset (Fin k × Fin k)) (x : Fin k → Ω) : 0 ≤ edgeProd K E x :=
  Finset.prod_nonneg fun q _ => (hK q _ _).2.1

theorem edgeProd_le_one {K : Fin k × Fin k → Graphon Ω μ} (hK : ∀ q, (K q).IsUnitValued)
    (E : Finset (Fin k × Fin k)) (x : Fin k → Ω) : edgeProd K E x ≤ 1 :=
  (Finset.prod_le_prod₀ (fun q _ => (hK q _ _).2.1) fun q _ => (hK q _ _).2.2).trans_eq
    Finset.prod_const_one

theorem integrable_edgeProd [IsFiniteMeasure μ] {K : Fin k × Fin k → Graphon Ω μ}
    (hK : ∀ q, (K q).IsUnitValued) (E : Finset (Fin k × Fin k)) :
    Integrable (edgeProd K E) (Measure.pi fun _ : Fin k => μ) :=
  integrable_of_measurable_of_abs_le (measurable_edgeProd K E) (C := 1) fun x => by
    rw [abs_of_nonneg (edgeProd_nonneg hK E x)]; exact edgeProd_le_one hK E x

theorem abs_sub_mul_le_one {a b c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) : |(a - b) * c| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg hc0]
  have h : |a - b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  nlinarith [abs_nonneg (a - b)]

/-- Replacing `W` by `U` on a single edge, with arbitrary unit-valued graphons on the
remaining edges, changes the integral by at most the cut norm. -/
theorem abs_integral_edge_sub_mul_edgeProd_le [IsProbabilityMeasure μ] {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued)
    {K : Fin k × Fin k → Graphon Ω μ} (hK : ∀ q, (K q).IsUnitValued)
    {R : Finset (Fin k × Fin k)} (hR : ∀ q ∈ R, q.1 < q.2)
    {p : Fin k × Fin k} (hp : p.1 < p.2) (hpR : p ∉ R) :
    |∫ x, ((W.kernel (x p.1) (x p.2)).re - (U.kernel (x p.1) (x p.2)).re) * edgeProd K R x
        ∂(Measure.pi fun _ : Fin k => μ)| ≤ cutNormDiff W U := by
  obtain ⟨a, b⟩ := p
  simp only at hp ⊢
  have hne : a ≠ b := hp.ne
  set ν : Measure (Fin k → Ω) := Measure.pi fun _ : Fin k => μ
  set h : (Fin k → Ω) → ℝ := fun x =>
    ((W.kernel (x a) (x b)).re - (U.kernel (x a) (x b)).re) * edgeProd K R x with hh
  have hhm : Measurable h :=
    ((measurable_edgeFactor W a b).sub (measurable_edgeFactor U a b)).mul (measurable_edgeProd K R)
  have hhi : Integrable h ν :=
    integrable_of_measurable_of_abs_le hhm (C := 1) fun x =>
      abs_sub_mul_le_one (hW _ _).2.1 (hW _ _).2.2 (hU _ _).2.1 (hU _ _).2.2
        (edgeProd_nonneg hK R x) (edgeProd_le_one hK R x)
  rw [integral_pi_update (μ := μ) b hhi,
    integral_pi_update (μ := μ) a (integrable_integral_update b hhi)]
  have hpt : ∀ x : Fin k → Ω,
      |∫ s, ∫ t, h (Function.update (Function.update x a s) b t) ∂μ ∂μ| ≤ cutNormDiff W U := by
    intro x
    set f : Ω → ℝ := fun s => ∏ q ∈ R.filter (fun q => q.1 = a ∨ q.2 = a),
      ((K q).kernel (Function.update x a s q.1) (Function.update x a s q.2)).re with hf
    set g : Ω → ℝ := fun t => ∏ q ∈ R.filter (fun q => ¬ (q.1 = a ∨ q.2 = a)),
      ((K q).kernel (Function.update x b t q.1) (Function.update x b t q.2)).re with hg
    have hfm : Measurable f := Finset.measurable_prod _ fun q _ =>
      (measurable_edgeFactor (K q) q.1 q.2).comp (measurable_update x)
    have hgm : Measurable g := Finset.measurable_prod _ fun q _ =>
      (measurable_edgeFactor (K q) q.1 q.2).comp (measurable_update x)
    have hfg : ∀ s t, h (Function.update (Function.update x a s) b t)
        = ((W.kernel s t).re - (U.kernel s t).re) * f s * g t := by
      intro s t
      have ya : Function.update (Function.update x a s) b t a = s := by
        rw [Function.update_of_ne hne, Function.update_self]
      have yb : Function.update (Function.update x a s) b t b = t := Function.update_self ..
      simp only [hh, hf, hg, edgeProd]
      rw [ya, yb, mul_assoc]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not R (fun q => q.1 = a ∨ q.2 = a)]
      congr 1
      · refine Finset.prod_congr rfl fun q hq => ?_
        obtain ⟨hqR, hqa⟩ := Finset.mem_filter.mp hq
        have hlt := hR q hqR
        have hq1 : q.1 ≠ b := by
          rcases hqa with h1 | h2
          · rw [h1]; exact hne
          · intro h1
            rw [h1, h2] at hlt
            exact lt_asymm hp hlt
        have hq2 : q.2 ≠ b := by
          rcases hqa with h1 | h2
          · intro h2
            have hqab : q = (a, b) := Prod.ext h1 h2
            exact hpR (hqab ▸ hqR)
          · rw [h2]; exact hne
        rw [Function.update_of_ne hq1, Function.update_of_ne hq2]
      · refine Finset.prod_congr rfl fun q hq => ?_
        obtain ⟨-, hqa⟩ := Finset.mem_filter.mp hq
        push Not at hqa
        rw [update_update_apply_of_ne hqa.1, update_update_apply_of_ne hqa.2]
    simp only [hfg]
    exact abs_integral_kernel_sub_mul_mul_le_cutNormDiff W U hfm hgm
      (fun s => Finset.prod_nonneg fun q _ => (hK q _ _).2.1)
      (fun s => (Finset.prod_le_prod₀ (fun q _ => (hK q _ _).2.1) fun q _ => (hK q _ _).2.2).trans_eq
        Finset.prod_const_one)
      (fun t => Finset.prod_nonneg fun q _ => (hK q _ _).2.1)
      (fun t => (Finset.prod_le_prod₀ (fun q _ => (hK q _ _).2.1) fun q _ => (hK q _ _).2.2).trans_eq
        Finset.prod_const_one)
  have hfin := norm_integral_le_of_norm_le_const (μ := ν) (C := cutNormDiff W U)
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).le.trans (hpt x))
  rw [Real.norm_eq_abs] at hfin
  simpa using hfin

/-- Telescoping form of the counting lemma: replacing `W` by `U` on the edge set `E`, in the
presence of arbitrary unit-valued factors on a disjoint edge set `R`, costs at most
`|E| · ‖W - U‖_□`. -/
theorem abs_integral_edgeProd_sub_mul_edgeProd_le [IsProbabilityMeasure μ] {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued) (E : Finset (Fin k × Fin k)) :
    ∀ (R : Finset (Fin k × Fin k)) (K : Fin k × Fin k → Graphon Ω μ),
      (∀ q, (K q).IsUnitValued) → (∀ q ∈ E, q.1 < q.2) → (∀ q ∈ R, q.1 < q.2) → Disjoint E R →
      |∫ x, (edgeProd (fun _ => W) E x - edgeProd (fun _ => U) E x) * edgeProd K R x
          ∂(Measure.pi fun _ : Fin k => μ)| ≤ E.card * cutNormDiff W U := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    intro R K _ _ _ _
    simp [edgeProd]
  | insert p E hp ih =>
    intro R K hK hE hR hdisj
    have hpR : p ∉ R := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self p E)
    have hER : Disjoint E R := hdisj.mono_left (Finset.subset_insert p E)
    set K₁ : Fin k × Fin k → Graphon Ω μ := fun q => if q ∈ E then W else K q with hK₁def
    set K₂ : Fin k × Fin k → Graphon Ω μ := fun q => if q = p then U else K q with hK₂def
    have hK₁ : ∀ q, (K₁ q).IsUnitValued := fun q => by
      simp only [hK₁def]; split_ifs
      · exact hW
      · exact hK q
    have hK₂ : ∀ q, (K₂ q).IsUnitValued := fun q => by
      simp only [hK₂def]; split_ifs
      · exact hU
      · exact hK q
    have e1 : ∀ x, edgeProd K₁ (E ∪ R) x = edgeProd (fun _ => W) E x * edgeProd K R x := by
      intro x
      simp only [edgeProd]
      rw [Finset.prod_union hER]
      congr 1
      · exact Finset.prod_congr rfl fun q hq => by simp [hK₁def, hq]
      · exact Finset.prod_congr rfl fun q hq => by
          simp [hK₁def, Finset.disjoint_right.mp hER hq]
    have e2 : ∀ x, edgeProd K₂ (insert p R) x
        = (U.kernel (x p.1) (x p.2)).re * edgeProd K R x := by
      intro x
      simp only [edgeProd]
      rw [Finset.prod_insert hpR]
      congr 1
      · simp [hK₂def]
      · exact Finset.prod_congr rfl fun q hq => by
          have : q ≠ p := fun h => hpR (h ▸ hq)
          simp [hK₂def, this]
    have hsplit : ∀ x,
        (edgeProd (fun _ => W) (insert p E) x - edgeProd (fun _ => U) (insert p E) x)
            * edgeProd K R x
          = ((W.kernel (x p.1) (x p.2)).re - (U.kernel (x p.1) (x p.2)).re)
              * edgeProd K₁ (E ∪ R) x
            + (edgeProd (fun _ => W) E x - edgeProd (fun _ => U) E x)
              * edgeProd K₂ (insert p R) x := by
      intro x
      rw [e1, e2]
      simp only [edgeProd, Finset.prod_insert hp]
      ring
    have hi1 : Integrable (fun x : Fin k → Ω =>
        ((W.kernel (x p.1) (x p.2)).re - (U.kernel (x p.1) (x p.2)).re) * edgeProd K₁ (E ∪ R) x)
        (Measure.pi fun _ : Fin k => μ) :=
      integrable_of_measurable_of_abs_le
        (((measurable_edgeFactor W p.1 p.2).sub (measurable_edgeFactor U p.1 p.2)).mul
          (measurable_edgeProd K₁ _)) (C := 1) fun x =>
        abs_sub_mul_le_one (hW _ _).2.1 (hW _ _).2.2 (hU _ _).2.1 (hU _ _).2.2
          (edgeProd_nonneg hK₁ _ x) (edgeProd_le_one hK₁ _ x)
    have hi2 : Integrable (fun x : Fin k → Ω =>
        (edgeProd (fun _ => W) E x - edgeProd (fun _ => U) E x) * edgeProd K₂ (insert p R) x)
        (Measure.pi fun _ : Fin k => μ) :=
      integrable_of_measurable_of_abs_le
        (((measurable_edgeProd _ E).sub (measurable_edgeProd _ E)).mul
          (measurable_edgeProd K₂ _)) (C := 1) fun x =>
        abs_sub_mul_le_one (edgeProd_nonneg (fun _ => hW) E x) (edgeProd_le_one (fun _ => hW) E x)
          (edgeProd_nonneg (fun _ => hU) E x) (edgeProd_le_one (fun _ => hU) E x)
          (edgeProd_nonneg hK₂ _ x) (edgeProd_le_one hK₂ _ x)
    have hT := abs_integral_edge_sub_mul_edgeProd_le hW hU hK₁ (R := E ∪ R)
      (fun q hq => (Finset.mem_union.mp hq).elim (fun h => hE q (Finset.mem_insert_of_mem h))
        (hR q)) (hE p (Finset.mem_insert_self p E))
      (fun h => (Finset.mem_union.mp h).elim hp hpR)
    have hI := ih (insert p R) K₂ hK₂ (fun q hq => hE q (Finset.mem_insert_of_mem hq))
      (fun q hq => (Finset.mem_insert.mp hq).elim
        (fun h => h ▸ hE p (Finset.mem_insert_self p E)) (hR q))
      (Finset.disjoint_insert_right.mpr ⟨hp, hER⟩)
    simp only [hsplit]
    rw [integral_add hi1 hi2, Finset.card_insert_of_notMem hp]
    push_cast
    exact (abs_add_le _ _).trans (by linarith)

/-- **Counting lemma** (Borgs–Chayes–Lovász–Sós–Vesztergombi): on a probability space,
homomorphism densities of unit-valued graphons are Lipschitz in the cut norm, with constant
the number of edges. -/
theorem abs_graphonHomDensity_sub_le [IsProbabilityMeasure μ]
    (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj] {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued) :
    |graphonHomDensity F W - graphonHomDensity F U| ≤ F.edgeFinset.card * cutNormDiff W U := by
  have h := abs_integral_edgeProd_sub_mul_edgeProd_le hW hU (orderedEdges F) ∅ (fun _ => W)
    (fun _ => hW) (fun q hq => (mem_orderedEdges.mp hq).1) (by simp)
    (Finset.disjoint_empty_right _)
  rw [card_orderedEdges] at h
  have hsub : graphonHomDensity F W - graphonHomDensity F U
      = ∫ x, (edgeProd (fun _ => W) (orderedEdges F) x - edgeProd (fun _ => U) (orderedEdges F) x)
          * edgeProd (fun _ => W) ∅ x ∂(Measure.pi fun _ : Fin k => μ) := by
    have h1 : ∀ x : Fin k → Ω, edgeProd (fun _ => W) (∅ : Finset (Fin k × Fin k)) x = 1 :=
      fun x => Finset.prod_empty
    simp only [h1, mul_one]
    exact (integral_sub (integrable_edgeProd (fun _ => hW) _)
      (integrable_edgeProd (fun _ => hU) _)).symm
  rw [hsub]
  exact h

end CountingLemma

/-! ## Cut-continuity of cell quotients -/

section QuotientContinuity

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type v} [Fintype I] [DecidableEq I]

/-- The cross mass of two cells is the integral of the kernel over their product. -/
theorem crossMass_eq_setIntegral {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W) (i j : I) :
    P.crossMass i j = ∫ x in P.cell i, ∫ z in P.cell j, W.kernel x z ∂μ ∂μ := by
  unfold GraphonEquitablePartition.crossMass
  rw [← integral_indicator (P.measurableSet_cell i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : P.cells x = i
  · have hx' : x ∈ P.cell i := hx
    simp only [Set.indicator_of_mem hx', hx, true_and]
    rw [← integral_indicator (P.measurableSet_cell j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : P.cells z = j
    · have hz' : z ∈ P.cell j := hz
      simp [hz, Set.indicator_of_mem hz']
    · have hz' : z ∉ P.cell j := hz
      simp [hz, Set.indicator_of_notMem hz']
  · have hx' : x ∉ P.cell i := hx
    simp [Set.indicator_of_notMem hx', hx]

/-- **Cut-continuity of cross masses**: for two graphons carrying the same cells, the cell
cross masses differ by at most the cut norm. -/
theorem norm_crossMass_sub_le_cutNormDiff [IsFiniteMeasure μ] {W U : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (P' : @GraphonEquitablePartition Ω _ μ I _ _ U) (hc : P.cells = P'.cells) (i j : I) :
    ‖P.crossMass i j - P'.crossMass i j‖ ≤ cutNormDiff W U := by
  have hcell : ∀ l, P'.cell l = P.cell l := fun l => by
    unfold GraphonEquitablePartition.cell; rw [hc]
  have hWi : Integrable (fun z : Ω × Ω => W.kernel z.1 z.2) (μ.prod μ) :=
    Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded
  have hUi : Integrable (fun z : Ω × Ω => U.kernel z.1 z.2) (μ.prod μ) :=
    Graphplay.ForMathlib.kernel_integrable U.measurable.aestronglyMeasurable U.bounded
  have e1 : ∫ z in P.cell i ×ˢ P.cell j, W.kernel z.1 z.2 ∂μ.prod μ
      = ∫ x in P.cell i, ∫ z in P.cell j, W.kernel x z ∂μ ∂μ :=
    setIntegral_prod (fun z : Ω × Ω => W.kernel z.1 z.2) hWi.integrableOn
  have e2 : ∫ z in P.cell i ×ˢ P.cell j, U.kernel z.1 z.2 ∂μ.prod μ
      = ∫ x in P.cell i, ∫ z in P.cell j, U.kernel x z ∂μ ∂μ :=
    setIntegral_prod (fun z : Ω × Ω => U.kernel z.1 z.2) hUi.integrableOn
  have e3 : ∫ z in P.cell i ×ˢ P.cell j, (W.kernel z.1 z.2 - U.kernel z.1 z.2) ∂μ.prod μ
      = ∫ x in P.cell i, ∫ z in P.cell j, (W.kernel x z - U.kernel x z) ∂μ ∂μ :=
    setIntegral_prod (fun z : Ω × Ω => W.kernel z.1 z.2 - U.kernel z.1 z.2)
      (hWi.sub hUi).integrableOn
  rw [crossMass_eq_setIntegral, crossMass_eq_setIntegral, hcell, hcell, ← e1, ← e2,
    ← integral_sub hWi.integrableOn hUi.integrableOn, e3]
  exact norm_setIntegral_sub_le_cutNormDiff W U (P.measurableSet_cell i) (P.measurableSet_cell j)

/-- **Cut-continuity of cell quotients**: for two graphons carrying the same cells, the
quotient matrices differ entrywise by at most the cut norm divided by the cell mass. -/
theorem norm_quotient_sub_le [IsFiniteMeasure μ] {W U : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (P' : @GraphonEquitablePartition Ω _ μ I _ _ U) (hc : P.cells = P'.cells) (i j : I) :
    ‖P.quotient i j - P'.quotient i j‖ ≤ cutNormDiff W U / P.cellMass i := by
  have hm := P.cellMass_pos i
  have hm' : P'.cellMass i = P.cellMass i := by
    unfold GraphonEquitablePartition.cellMass GraphonEquitablePartition.cell; rw [hc]
  have h := norm_crossMass_sub_le_cutNormDiff P P' hc i j
  rw [P.crossMass_eq_cellMass_mul_quotient i j, P'.crossMass_eq_cellMass_mul_quotient i j, hm',
    ← smul_sub, norm_smul, Complex.norm_real, Real.norm_of_nonneg hm.le] at h
  rw [le_div_iff₀ hm]
  linarith

end QuotientContinuity

/-! ## Sidorenko's inequality for `P₃` -/

section Sidorenko

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

theorem sq_integral_le_integral_sq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν)
    (hf2 : Integrable (fun x => f x ^ 2) ν) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set m : ℝ := ∫ x, f x ∂ν with hm
  have h0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have e : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - m ^ 2 := by
    have hfun : (fun x => (f x - m) ^ 2) = fun x => f x ^ 2 - 2 * m * f x + m ^ 2 := by
      funext x; ring
    have i1 : Integrable (fun x => 2 * m * f x) ν := hf.const_mul _
    have i2 : Integrable (fun x => f x ^ 2 - 2 * m * f x) ν := hf2.sub i1
    rw [hfun, integral_add i2 (integrable_const _), integral_sub hf2 i1, integral_const_mul,
      integral_const, ← hm]
    simp
    ring
  linarith

theorem integral_comp_eval {ι : Type*} [Fintype ι] [DecidableEq ι] [IsProbabilityMeasure μ]
    (i : ι) {φ : Ω → ℝ} (hφ : Integrable (fun x : ι → Ω => φ (x i)) (Measure.pi fun _ : ι => μ)) :
    ∫ x : ι → Ω, φ (x i) ∂(Measure.pi fun _ : ι => μ) = ∫ y, φ y ∂μ := by
  rw [integral_pi_update i hφ]
  simp

/-- The degree function `d_W(x) = ∫ W(x, y) dμ(y)` of a graphon. -/
noncomputable def degree (W : Graphon Ω μ) (x : Ω) : ℝ := ∫ y, (W.kernel x y).re ∂μ

theorem measurable_degree [SFinite μ] (W : Graphon Ω μ) : Measurable W.degree :=
  (W.measurable_kernel_re.stronglyMeasurable.integral_prod_right
    (f := fun x y => (W.kernel x y).re) (ν := μ)).measurable

theorem degree_nonneg {W : Graphon Ω μ} (hW : W.IsUnitValued) (x : Ω) : 0 ≤ W.degree x :=
  integral_nonneg fun y => (hW x y).2.1

theorem degree_le_one [IsProbabilityMeasure μ] {W : Graphon Ω μ} (hW : W.IsUnitValued) (x : Ω) :
    W.degree x ≤ 1 := by
  have hm : Measurable fun y => (W.kernel x y).re :=
    W.measurable_kernel_re.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (fun y => (W.kernel x y).re) μ :=
    integrable_of_measurable_of_abs_le hm (C := 1) fun y => by
      rw [abs_of_nonneg (hW x y).2.1]; exact (hW x y).2.2
  exact (integral_mono hi (integrable_const 1) fun y => (hW x y).2.2).trans_eq (by simp)

theorem graphonHomDensity_top_two_eq_integral_degree [IsFiniteMeasure μ] (W : Graphon Ω μ) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W = ∫ x, W.degree x ∂μ :=
  graphonHomDensity_top_two W

theorem orderedEdges_pathGraph_three [DecidableRel (_root_.SimpleGraph.pathGraph 3).Adj] :
    orderedEdges (_root_.SimpleGraph.pathGraph 3) = {(0, 1), (1, 2)} := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> simp [mem_orderedEdges, _root_.SimpleGraph.pathGraph_adj]

/-- `t(P₃, W) = ∫ d_W²`. -/
theorem graphonHomDensity_pathGraph_three [IsProbabilityMeasure μ]
    [DecidableRel (_root_.SimpleGraph.pathGraph 3).Adj] {W : Graphon Ω μ} (hW : W.IsUnitValued) :
    graphonHomDensity (_root_.SimpleGraph.pathGraph 3) W = ∫ y, W.degree y ^ 2 ∂μ := by
  rw [graphonHomDensity, orderedEdges_pathGraph_three]
  simp only [Finset.prod_pair (show ((0 : Fin 3), (1 : Fin 3)) ≠ (1, 2) by decide)]
  set h : (Fin 3 → Ω) → ℝ := fun x =>
    (W.kernel (x 0) (x 1)).re * (W.kernel (x 1) (x 2)).re with hh
  have hhi : Integrable h (Measure.pi fun _ : Fin 3 => μ) :=
    integrable_of_measurable_of_abs_le
      ((measurable_edgeFactor W 0 1).mul (measurable_edgeFactor W 1 2)) (C := 1) fun x => by
        rw [abs_of_nonneg (mul_nonneg (hW _ _).2.1 (hW _ _).2.1)]
        exact (mul_le_mul (hW _ _).2.2 (hW _ _).2.2 (hW _ _).2.1 zero_le_one).trans_eq (one_mul 1)
  rw [integral_pi_update (μ := μ) 2 hhi,
    integral_pi_update (μ := μ) 0 (integrable_integral_update 2 hhi)]
  have key : ∀ x : Fin 3 → Ω,
      ∫ s, ∫ t, h (Function.update (Function.update x 0 s) 2 t) ∂μ ∂μ = W.degree (x 1) ^ 2 := by
    intro x
    have e : ∀ s t, h (Function.update (Function.update x 0 s) 2 t)
        = (W.kernel s (x 1)).re * (W.kernel (x 1) t).re := by
      intro s t
      simp [hh]
    simp only [e]
    simp_rw [integral_const_mul, integral_mul_const]
    rw [show (∫ s, (W.kernel s (x 1)).re ∂μ) = W.degree (x 1) from
      integral_congr_ae (Filter.Eventually.of_forall fun s => W.kernel_re_symm (x 1) s), sq]
    rfl
  simp only [key]
  refine integral_comp_eval (ι := Fin 3) 1 (φ := fun y => W.degree y ^ 2) ?_
  exact integrable_of_measurable_of_abs_le
    ((W.measurable_degree.comp (measurable_pi_apply 1)).pow_const 2) (C := 1) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (degree_nonneg hW _) (degree_le_one hW _)

/-- **Sidorenko's inequality for the path `P₃`**: `t(K₂, W)² ≤ t(P₃, W)`. -/
theorem sq_edgeDensity_le_graphonHomDensity_pathGraph_three [IsProbabilityMeasure μ]
    [DecidableRel (_root_.SimpleGraph.pathGraph 3).Adj] {W : Graphon Ω μ} (hW : W.IsUnitValued) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ 2
      ≤ graphonHomDensity (_root_.SimpleGraph.pathGraph 3) W := by
  rw [graphonHomDensity_top_two_eq_integral_degree, graphonHomDensity_pathGraph_three hW]
  have hb : ∀ x, |W.degree x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (degree_nonneg hW x)]; exact degree_le_one hW x
  exact sq_integral_le_integral_sq
    (integrable_of_measurable_of_abs_le W.measurable_degree hb)
    (integrable_of_measurable_of_abs_le (W.measurable_degree.pow_const 2) (C := 1) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (degree_nonneg hW _) (degree_le_one hW _))

end Sidorenko

/-! ## Sidorenko's inequality for `K_{2,s}` -/

section SidorenkoCompleteBipartite

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The complete bipartite graph `K_{2,s}` on `Fin (s + 2)`: the vertices `0, 1` are joined
to each of the vertices `2, …, s + 1`. -/
def completeBipartiteTwo (s : ℕ) : _root_.SimpleGraph (Fin (s + 2)) where
  Adj a b := (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

instance (s : ℕ) : DecidableRel (completeBipartiteTwo s).Adj := fun a b =>
  inferInstanceAs (Decidable ((a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val)))

theorem completeBipartiteTwo_adj {s : ℕ} {a b : Fin (s + 2)} :
    (completeBipartiteTwo s).Adj a b ↔ (a.val < 2 ∧ 2 ≤ b.val) ∨ (b.val < 2 ∧ 2 ≤ a.val) :=
  Iff.rfl

theorem orderedEdges_completeBipartiteTwo (s : ℕ) :
    orderedEdges (completeBipartiteTwo s)
      = ({0, 1} : Finset (Fin (s + 2))) ×ˢ (Finset.univ.image fun j : Fin s => j.succ.succ) := by
  ext ⟨a, b⟩
  rw [mem_orderedEdges, completeBipartiteTwo_adj]
  simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hlt, h⟩
    have hlt' : a.val < b.val := hlt
    have ha : a.val < 2 := by omega
    have hb : 2 ≤ b.val := by omega
    refine ⟨?_, ⟨⟨b.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩⟩
    have : a.val = 0 ∨ a.val = 1 := by omega
    exact this.imp (fun h => Fin.ext (by simpa using h)) fun h => Fin.ext (by simpa using h)
  · rintro ⟨ha, j, rfl⟩
    have hj : (j.succ.succ : Fin (s + 2)).val = j.val + 2 := by simp
    have ha' : a.val < 2 := by
      rcases ha with rfl | rfl <;> simp
    exact ⟨Fin.lt_def.mpr (by omega), Or.inl ⟨ha', by omega⟩⟩

theorem prod_orderedEdges_completeBipartiteTwo (s : ℕ) (g : Fin (s + 2) × Fin (s + 2) → ℝ) :
    ∏ p ∈ orderedEdges (completeBipartiteTwo s), g p
      = ∏ j : Fin s, g (0, j.succ.succ) * g (1, j.succ.succ) := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin s)), ∀ b ∈ (Finset.univ : Finset (Fin s)),
      a.succ.succ = b.succ.succ → a = b :=
    fun a _ b _ h => Fin.succ_injective _ (Fin.succ_injective _ h)
  rw [orderedEdges_completeBipartiteTwo, Finset.prod_product,
    Finset.prod_pair (Fin.zero_ne_one : (0 : Fin (s + 2)) ≠ 1), Finset.prod_image hinj,
    Finset.prod_image hinj, Finset.prod_mul_distrib]

/-- Peeling the first coordinate off an integral over a finite product. -/
theorem integral_pi_cons [SigmaFinite μ] {m : ℕ} {F : (Fin (m + 1) → Ω) → ℝ}
    (hF : Integrable F (Measure.pi fun _ : Fin (m + 1) => μ)) :
    ∫ x, F x ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      = ∫ u, ∫ x', F (Fin.cons u x') ∂(Measure.pi fun _ : Fin m => μ) ∂μ := by
  have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
  have hs := MeasurePreserving.symm _ mp
  have h1 := hs.integral_comp' F
  have hint : Integrable
      (fun p => F ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) 0).symm p))
      (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
    (hs.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hF
  rw [← h1, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u =>
    integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_))
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem pow_integral_le_integral_pow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) (s : ℕ) : (∫ x, f x ∂ν) ^ s ≤ ∫ x, f x ^ s ∂ν :=
  (convexOn_pow s).map_integral_le (continuous_pow s).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun x => h0 x)
    (integrable_of_measurable_of_abs_le hf (C := 1) fun x => by
      rw [abs_of_nonneg (h0 x)]; exact h1 x)
    (integrable_of_measurable_of_abs_le (hf.pow_const s) (C := 1) fun x => by
      change |f x ^ s| ≤ 1
      rw [abs_of_nonneg (pow_nonneg (h0 x) s)]; exact pow_le_one₀ (h0 x) (h1 x))

/-- The codegree function `c_W(u, v) = ∫ W(u, t) W(v, t) dμ(t)` of a graphon. -/
noncomputable def codegree (W : Graphon Ω μ) (u v : Ω) : ℝ :=
  ∫ t, (W.kernel u t).re * (W.kernel v t).re ∂μ

theorem measurable_kernel_re_comp (W : Graphon Ω μ) {α : Type*} [MeasurableSpace α]
    {a b : α → Ω} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => (W.kernel (a x) (b x)).re :=
  show Measurable ((fun p : Ω × Ω => (W.kernel p.1 p.2).re) ∘ fun x => (a x, b x))
    from W.measurable_kernel_re.comp (ha.prodMk hb)

theorem measurable_codegree [SFinite μ] (W : Graphon Ω μ) :
    Measurable fun p : Ω × Ω => W.codegree p.1 p.2 := by
  have hm : Measurable fun q : (Ω × Ω) × Ω => (W.kernel q.1.1 q.2).re * (W.kernel q.1.2 q.2).re :=
    (W.measurable_kernel_re_comp (measurable_fst.comp measurable_fst) measurable_snd).mul
      (W.measurable_kernel_re_comp (measurable_snd.comp measurable_fst) measurable_snd)
  exact (hm.stronglyMeasurable.integral_prod_right
    (f := fun (p : Ω × Ω) t => (W.kernel p.1 t).re * (W.kernel p.2 t).re) (ν := μ)).measurable

theorem codegree_nonneg {W : Graphon Ω μ} (hW : W.IsUnitValued) (u v : Ω) :
    0 ≤ W.codegree u v :=
  integral_nonneg fun t => mul_nonneg (hW u t).2.1 (hW v t).2.1

theorem codegree_le_one [IsProbabilityMeasure μ] {W : Graphon Ω μ} (hW : W.IsUnitValued)
    (u v : Ω) : W.codegree u v ≤ 1 := by
  have hb : ∀ t, (W.kernel u t).re * (W.kernel v t).re ≤ 1 := fun t =>
    (mul_le_mul (hW u t).2.2 (hW v t).2.2 (hW v t).2.1 zero_le_one).trans_eq (one_mul 1)
  have hi : Integrable (fun t => (W.kernel u t).re * (W.kernel v t).re) μ :=
    integrable_of_measurable_of_abs_le
      ((W.measurable_kernel_re_comp measurable_const measurable_id).mul
        (W.measurable_kernel_re_comp measurable_const measurable_id)) (C := 1) fun t => by
      rw [abs_of_nonneg (mul_nonneg (hW u t).2.1 (hW v t).2.1)]; exact hb t
  exact (integral_mono hi (integrable_const 1) hb).trans_eq (by simp)

/-- `t(K_{2,s}, W) = ∫∫ c_W(u, v)^s`. -/
theorem graphonHomDensity_completeBipartiteTwo [IsProbabilityMeasure μ] {W : Graphon Ω μ}
    (hW : W.IsUnitValued) (s : ℕ) :
    graphonHomDensity (completeBipartiteTwo s) W = ∫ u, ∫ v, W.codegree u v ^ s ∂μ ∂μ := by
  have hbd : ∀ {m : ℕ} (a b : Fin s → (Fin m → Ω) → Ω) (c : Fin s → (Fin m → Ω) → Ω)
      (e : Fin s → (Fin m → Ω) → Ω), (∀ j, Measurable (a j)) → (∀ j, Measurable (b j)) →
      (∀ j, Measurable (c j)) → (∀ j, Measurable (e j)) →
      Integrable (fun x : Fin m → Ω => ∏ j : Fin s,
        (W.kernel (a j x) (b j x)).re * (W.kernel (c j x) (e j x)).re)
        (Measure.pi fun _ : Fin m => μ) := by
    intro m a b c e ha hb hc he
    refine integrable_of_measurable_of_abs_le (Finset.measurable_prod _ fun j _ =>
      (W.measurable_kernel_re_comp (ha j) (hb j)).mul (W.measurable_kernel_re_comp (hc j) (he j)))
      (C := 1) fun x => ?_
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ => mul_nonneg (hW _ _).2.1 (hW _ _).2.1)]
    exact (Finset.prod_le_prod₀ (fun j _ => mul_nonneg (hW _ _).2.1 (hW _ _).2.1) fun j _ =>
      (mul_le_mul (hW _ _).2.2 (hW _ _).2.2 (hW _ _).2.1 zero_le_one).trans_eq
        (one_mul 1)).trans_eq Finset.prod_const_one
  rw [graphonHomDensity]
  simp only [prod_orderedEdges_completeBipartiteTwo]
  refine (integral_pi_cons (hbd (fun _ x => x 0) (fun j x => x j.succ.succ) (fun _ x => x 1)
    (fun j x => x j.succ.succ) (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _)
    (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
  refine (integral_pi_cons (hbd (fun _ _ => u) (fun j x => x j.succ) (fun _ x => x 0)
    (fun j x => x j.succ) (fun _ => measurable_const) (fun _ => measurable_pi_apply _)
    (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin s) t => (W.kernel u t).re * (W.kernel v t).re)]
  simp [codegree]

/-- **Sidorenko's inequality for `K_{2,s}`**: `t(K₂, W)^{2s} ≤ t(K_{2,s}, W)`. -/
theorem edgeDensity_pow_le_graphonHomDensity_completeBipartiteTwo [IsProbabilityMeasure μ]
    {W : Graphon Ω μ} (hW : W.IsUnitValued) (s : ℕ) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ (2 * s)
      ≤ graphonHomDensity (completeBipartiteTwo s) W := by
  rw [graphonHomDensity_completeBipartiteTwo hW, graphonHomDensity_top_two_eq_integral_degree,
    pow_mul]
  have hw0 : ∀ a b, 0 ≤ (W.kernel a b).re := fun a b => (hW a b).2.1
  have hw1 : ∀ a b, (W.kernel a b).re ≤ 1 := fun a b => (hW a b).2.2
  have hmul1 : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → |a * b| ≤ 1 :=
    fun ha0 ha1 hb0 hb1 => by
      rw [abs_of_nonneg (mul_nonneg ha0 hb0)]
      exact (mul_le_mul ha1 hb1 hb0 zero_le_one).trans_eq (one_mul 1)
  have hdb : ∀ x, |W.degree x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (degree_nonneg hW x)]; exact degree_le_one hW x
  -- the mean codegree is the second moment of the degree
  have hAu : ∀ u, ∫ v, W.codegree u v ∂μ = ∫ t, (W.kernel u t).re * W.degree t ∂μ := by
    intro u
    have hi : Integrable (fun z : Ω × Ω => (W.kernel u z.2).re * (W.kernel z.1 z.2).re)
        (μ.prod μ) :=
      integrable_of_measurable_of_abs_le
        ((W.measurable_kernel_re_comp measurable_const measurable_snd).mul
          (W.measurable_kernel_re_comp measurable_fst measurable_snd)) (C := 1) fun z =>
        hmul1 (hw0 _ _) (hw1 _ _) (hw0 _ _) (hw1 _ _)
    change ∫ v, ∫ t, (W.kernel u t).re * (W.kernel v t).re ∂μ ∂μ = _
    rw [integral_integral_swap (f := fun v t => (W.kernel u t).re * (W.kernel v t).re) hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change ∫ v, (W.kernel u t).re * (W.kernel v t).re ∂μ = _
    rw [integral_const_mul]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun v => W.kernel_re_symm t v)
  have hA : ∫ u, ∫ v, W.codegree u v ∂μ ∂μ = ∫ t, W.degree t ^ 2 ∂μ := by
    simp only [hAu]
    have hi : Integrable (fun z : Ω × Ω => (W.kernel z.1 z.2).re * W.degree z.2) (μ.prod μ) :=
      integrable_of_measurable_of_abs_le
        ((W.measurable_kernel_re_comp measurable_fst measurable_snd).mul
          (W.measurable_degree.comp measurable_snd)) (C := 1) fun z =>
        hmul1 (hw0 _ _) (hw1 _ _) (degree_nonneg hW _) (degree_le_one hW _)
    rw [integral_integral_swap (f := fun u t => (W.kernel u t).re * W.degree t) hi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change ∫ u, (W.kernel u t).re * W.degree t ∂μ = W.degree t ^ 2
    rw [integral_mul_const, sq]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => W.kernel_re_symm t u)
  have hcm : ∀ u, Measurable fun v => W.codegree u v := fun u =>
    W.measurable_codegree.comp (measurable_const.prodMk measurable_id)
  have hAm : Measurable fun u => ∫ v, W.codegree u v ∂μ :=
    (W.measurable_codegree.stronglyMeasurable.integral_prod_right
      (f := fun u v => W.codegree u v) (ν := μ)).measurable
  have hA0 : ∀ u, 0 ≤ ∫ v, W.codegree u v ∂μ := fun u =>
    integral_nonneg fun v => codegree_nonneg hW u v
  have hci : ∀ u, Integrable (fun v => W.codegree u v) μ := fun u =>
    integrable_of_measurable_of_abs_le (hcm u) (C := 1) fun v => by
      rw [abs_of_nonneg (codegree_nonneg hW u v)]; exact codegree_le_one hW u v
  have hA1 : ∀ u, ∫ v, W.codegree u v ∂μ ≤ 1 := fun u =>
    (integral_mono (hci u) (integrable_const 1) fun v => codegree_le_one hW u v).trans_eq
      (by simp)
  have hpm : Measurable fun u => ∫ v, W.codegree u v ^ s ∂μ :=
    ((W.measurable_codegree.pow_const s).stronglyMeasurable.integral_prod_right
      (f := fun u v => W.codegree u v ^ s) (ν := μ)).measurable
  have hp0 : ∀ u, 0 ≤ ∫ v, W.codegree u v ^ s ∂μ := fun u =>
    integral_nonneg fun v => pow_nonneg (codegree_nonneg hW u v) s
  have hp1 : ∀ u, ∫ v, W.codegree u v ^ s ∂μ ≤ 1 := fun u =>
    (integral_mono
      (integrable_of_measurable_of_abs_le ((hcm u).pow_const s) (C := 1) fun v => by
        rw [abs_of_nonneg (pow_nonneg (codegree_nonneg hW u v) s)]
        exact pow_le_one₀ (codegree_nonneg hW u v) (codegree_le_one hW u v))
      (integrable_const 1) fun v =>
        pow_le_one₀ (codegree_nonneg hW u v) (codegree_le_one hW u v)).trans_eq (by simp)
  calc ((∫ x, W.degree x ∂μ) ^ 2) ^ s
      ≤ (∫ t, W.degree t ^ 2 ∂μ) ^ s :=
        pow_le_pow_left₀ (sq_nonneg _)
          (sq_integral_le_integral_sq
            (integrable_of_measurable_of_abs_le W.measurable_degree hdb)
            (integrable_of_measurable_of_abs_le (W.measurable_degree.pow_const 2) (C := 1)
              fun x => by
                rw [abs_of_nonneg (sq_nonneg _)]
                exact pow_le_one₀ (degree_nonneg hW _) (degree_le_one hW _))) s
    _ = (∫ u, ∫ v, W.codegree u v ∂μ ∂μ) ^ s := by rw [hA]
    _ ≤ ∫ u, (∫ v, W.codegree u v ∂μ) ^ s ∂μ := pow_integral_le_integral_pow hAm hA0 hA1 s
    _ ≤ ∫ u, ∫ v, W.codegree u v ^ s ∂μ ∂μ :=
        integral_mono
          (integrable_of_measurable_of_abs_le (hAm.pow_const s) (C := 1) fun u => by
            rw [abs_of_nonneg (pow_nonneg (hA0 u) s)]; exact pow_le_one₀ (hA0 u) (hA1 u))
          (integrable_of_measurable_of_abs_le hpm (C := 1) fun u => by
            rw [abs_of_nonneg (hp0 u)]; exact hp1 u)
          fun u => pow_integral_le_integral_pow (hcm u) (codegree_nonneg hW u)
            (codegree_le_one hW u) s

end SidorenkoCompleteBipartite

/-! ## 5. Song's bipartite spectral transport theorem (arXiv:2608.27235) -/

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

/-- Exact dense-scaled CTQW transport of `bipartiteQuotient q`:
`2 * Re Tr(1 - exp(-(i τ) • bipartiteQuotient q)) = 4 * (1 - cos(q * τ / 2))`. -/
theorem bipartiteQuotient_transport (q τ : ℝ) :
    2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ)
        - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • bipartiteQuotient q)).trace.re
      = 4 * (1 - Real.cos (q * τ / 2)) := by
  -- `bipartiteQuotient q = (q / 2) • J` for the swap involution `J`.
  set J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  have hJ : J * J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  set w : ℂ := -(((q * τ / 2 : ℝ) : ℂ) * Complex.I)
  have hsplit : -(Complex.I * (τ : ℂ)) • bipartiteQuotient q = w • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [J, w, bipartiteQuotient] <;> ring
  have hcosh : Complex.cosh w = ((Real.cos (q * τ / 2) : ℝ) : ℂ) := by
    rw [show w = ((-(q * τ / 2) : ℝ) : ℂ) * Complex.I by simp [w],
      Complex.cosh_mul_I, ← Complex.ofReal_cos, Real.cos_neg]
  have htrJ : J.trace = 0 := by simp [J, Matrix.trace, Fin.sum_univ_two]
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace = 2 := by simp [Matrix.trace]
  rw [hsplit, chiralExpSmulInvolution w J hJ, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, htr1, htrJ, hcosh]
  simp only [smul_eq_mul, mul_zero, add_zero]
  norm_cast
  ring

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

end BipartiteTransport

section SongScalar

/-- Song's scalar defect `L(z) = z² − 2(1 − cos z)` (arXiv:2608.27235, Eq. (28)). -/
noncomputable def songL (z : ℝ) : ℝ := z ^ 2 - 2 * (1 - Real.cos z)

@[simp] theorem songL_zero : songL 0 = 0 := by simp [songL]

theorem songL_neg (z : ℝ) : songL (-z) = songL z := by simp [songL]

theorem songL_abs (z : ℝ) : songL |z| = songL z := by
  rcases abs_choice z with h | h <;> rw [h]
  exact songL_neg z

theorem continuous_songL : Continuous songL := by
  unfold songL; fun_prop

theorem hasDerivAt_songL (z : ℝ) : HasDerivAt songL (2 * z - 2 * Real.sin z) z := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have h : HasDerivAt (fun y : ℝ => y ^ 2 - 2 * (1 - Real.cos y))
      (2 * z - 2 * (0 - -Real.sin z)) z :=
    h1.sub (((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_cos z)).const_mul 2)
  have h2 : (2 * z - 2 * (0 - -Real.sin z)) = 2 * z - 2 * Real.sin z := by ring
  rw [h2] at h
  exact h

theorem songL_nonneg (z : ℝ) : 0 ≤ songL z := by
  have h := one_sub_cos_le_sq_div_two z
  unfold songL; linarith

/-- `L` is nondecreasing on `[0, ∞)`. -/
theorem songL_monotoneOn : MonotoneOn songL (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) continuous_songL.continuousOn
    (fun x _ => (hasDerivAt_songL x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_songL x).deriv]
  have := Real.sin_le hx.le
  linarith

theorem songL_le_of_abs_le {x y : ℝ} (h : |x| ≤ |y|) : songL x ≤ songL y := by
  rw [← songL_abs x, ← songL_abs y]
  exact songL_monotoneOn (abs_nonneg x) (abs_nonneg y) h

/-- Tangent-line inequality for the convex function `L`. -/
theorem songL_tangent (a x : ℝ) :
    songL a + (2 * a - 2 * Real.sin a) * (x - a) ≤ songL x := by
  -- `g y = L y − L a − L'(a) (y − a)` has `g a = 0`, `g' a = 0` and `g'' ≥ 0`.
  set g : ℝ → ℝ := fun y => songL y - songL a - (2 * a - 2 * Real.sin a) * (y - a) with hg
  have hg' : ∀ y, HasDerivAt g ((2 * y - 2 * Real.sin y) - (2 * a - 2 * Real.sin a)) y := by
    intro y
    have h : HasDerivAt (fun y => songL y - songL a - (2 * a - 2 * Real.sin a) * (y - a))
        ((2 * y - 2 * Real.sin y) - (2 * a - 2 * Real.sin a) * 1) y :=
      ((hasDerivAt_songL y).sub_const (songL a)).sub
        (((hasDerivAt_id' y).sub_const a).const_mul (2 * a - 2 * Real.sin a))
    rw [mul_one] at h
    exact h
  have hmono : Monotone fun y : ℝ => 2 * y - 2 * Real.sin y := by
    refine monotone_of_deriv_nonneg (by fun_prop) ?_
    intro y
    have h : HasDerivAt (fun y : ℝ => 2 * y - 2 * Real.sin y) (2 * 1 - 2 * Real.cos y) y :=
      ((hasDerivAt_id y).const_mul 2).sub ((Real.hasDerivAt_sin y).const_mul 2)
    rw [h.deriv]
    linarith [Real.cos_le_one y]
  have hgcont : Continuous g := by
    rw [hg]; exact ((continuous_songL.sub continuous_const).sub (by fun_prop))
  have hga : g a = 0 := by simp [hg]
  have hnn : 0 ≤ g x := by
    rcases le_total a x with hax | hxa
    · have hmonoOn : MonotoneOn g (Set.Ici a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici a) hgcont.continuousOn
          (fun y _ => (hg' y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Ici] at hy
        rw [(hg' y).deriv]
        linarith [hmono hy.le]
      have := hmonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hax) hax
      linarith
    · have hantiOn : AntitoneOn g (Set.Iic a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic a) hgcont.continuousOn
          (fun y _ => (hg' y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Iic] at hy
        rw [(hg' y).deriv]
        linarith [hmono hy.le]
      have := hantiOn (Set.mem_Iic.mpr hxa) (Set.mem_Iic.mpr le_rfl) hxa
      linarith
  have := hnn
  simp only [hg] at this
  linarith

end SongScalar

section OrthoTrace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The trace of a positive operator as the supremum of its finite orthonormal
partial traces `∑ i, re ⟪e i, A (e i)⟫`. -/
noncomputable def orthoTrace (A : H →L[ℂ] H) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (e : Fin n → H) (_ : Orthonormal ℂ e),
    ENNReal.ofReal (∑ i, (⟪e i, A (e i)⟫_ℂ).re)

theorem le_orthoTrace (A : H →L[ℂ] H) {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e) :
    ENNReal.ofReal (∑ i, (⟪e i, A (e i)⟫_ℂ).re) ≤ orthoTrace A :=
  le_iSup_of_le n <| le_iSup_of_le e <| le_iSup_of_le he le_rfl

theorem orthoTrace_le {A : H →L[ℂ] H} {c : ℝ≥0∞}
    (h : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e →
      ENNReal.ofReal (∑ i, (⟪e i, A (e i)⟫_ℂ).re) ≤ c) :
    orthoTrace A ≤ c :=
  iSup_le fun n => iSup_le fun e => iSup_le fun he => h n e he

variable [CompleteSpace H]

/-- The positive operator `L(τ T) = (τ T)² − 2 (1 − cos (τ T))` of a self-adjoint `T`,
by continuous functional calculus. -/
noncomputable def songDefectOp (τ : ℝ) (T : H →L[ℂ] H) : H →L[ℂ] H :=
  cfc (fun t : ℝ => songL (τ * t)) T

/-- **Operator Jensen inequality for `L`.**  For a self-adjoint `T` and a unit
vector `u`, `L(τ ⟪u, T u⟫) ≤ ⟪u, L(τ T) u⟫`. -/
theorem songL_le_re_inner_cfc {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {u : H} (hu : ‖u‖ = 1) :
    songL (τ * (⟪u, T u⟫_ℂ).re)
      ≤ (⟪u, cfc (fun t : ℝ => songL (τ * t)) T u⟫_ℂ).re := by
  set m : ℝ := (⟪u, T u⟫_ℂ).re with hm
  set a : ℝ := τ * m with ha
  set c₁ : ℝ := (2 * a - 2 * Real.sin a) * τ with hc₁
  set c₀ : ℝ := songL a - c₁ * m with hc₀
  have hle : cfc (fun t : ℝ => c₀ + c₁ * t) T ≤ cfc (fun t : ℝ => songL (τ * t)) T := by
    refine cfc_mono (fun t _ => ?_) (by fun_prop) (continuous_songL.comp (by fun_prop)).continuousOn
    have h := songL_tangent a (τ * t)
    have he : c₀ + c₁ * t = songL a + (2 * a - 2 * Real.sin a) * (τ * t - a) := by
      rw [hc₀, hc₁, ha]; ring
    rw [he]; exact h
  have haff : cfc (fun t : ℝ => c₀ + c₁ * t) T = algebraMap ℝ (H →L[ℂ] H) c₀ + c₁ • T := by
    rw [cfc_const_add c₀ (fun t => c₁ * t) T, cfc_const_mul_id c₁ T]
  rw [haff, ContinuousLinearMap.le_def] at hle
  have hpos : 0 ≤ (⟪u, (cfc (fun t : ℝ => songL (τ * t)) T
      - (algebraMap ℝ (H →L[ℂ] H) c₀ + c₁ • T)) u⟫_ℂ).re := hle.re_inner_nonneg_right u
  have hinner_u : (⟪u, u⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have hexp : (⟪u, (cfc (fun t : ℝ => songL (τ * t)) T
        - (algebraMap ℝ (H →L[ℂ] H) c₀ + c₁ • T)) u⟫_ℂ).re
      = (⟪u, cfc (fun t : ℝ => songL (τ * t)) T u⟫_ℂ).re - (c₀ + c₁ * m) := by
    rw [sub_apply, add_apply, inner_sub_right,
      inner_add_right, Algebra.algebraMap_eq_smul_one, smul_apply,
      smul_apply, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ) c₀ u, RCLike.real_smul_eq_coe_smul (K := ℂ) c₁ (T u),
      inner_smul_right, inner_smul_right]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
      Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hinner_u,
      mul_one]
    rw [hm]
  rw [hexp] at hpos
  have : c₀ + c₁ * m = songL a := by rw [hc₀]; ring
  linarith

theorem songDefectOp_nonneg (τ : ℝ) (T : H →L[ℂ] H) : 0 ≤ songDefectOp τ T :=
  cfc_nonneg fun _ _ => songL_nonneg _

/-- Lower bound for the trace of `L(τ T)` by any finite orthonormal family. -/
theorem sum_songL_le_orthoTrace {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {n : ℕ} (e : Fin n → H) (he : Orthonormal ℂ e) :
    ENNReal.ofReal (∑ i, songL (τ * (⟪e i, T (e i)⟫_ℂ).re))
      ≤ orthoTrace (songDefectOp τ T) :=
  (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ =>
    songL_le_re_inner_cfc hT τ (he.1 i))).trans (le_orthoTrace _ e he)

/-- **Trace of an even function of a rank-two hopping operator.**  If
`T f = s (⟪v₂, f⟫ v₁ + ⟪v₁, f⟫ v₂)` for an orthonormal pair `v₁, v₂`, then `T` has
nonzero spectrum `{s, -s}` and, for every even continuous `g ≥ 0` vanishing at `0`,
`Tr g(T) = 2 g(s)`. -/
theorem orthoTrace_cfc_hopping {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v₁ v₂ : H}
    (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) (h₁₂ : ⟪v₁, v₂⟫_ℂ = 0) (s : ℝ)
    (hTf : ∀ f, T f = (s : ℂ) • (⟪v₂, f⟫_ℂ • v₁ + ⟪v₁, f⟫_ℂ • v₂))
    {g : ℝ → ℝ} (hg0 : g 0 = 0) (hgeven : ∀ t, g (-t) = g t)
    (hgnn : ∀ t, 0 ≤ g t) :
    orthoTrace (cfc g T) = ENNReal.ofReal (2 * g s) := by
  have h11 : ⟪v₁, v₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₁]; simp
  have h22 : ⟪v₂, v₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, h₂]; simp
  have h21 : ⟪v₂, v₁⟫_ℂ = 0 := inner_eq_zero_symm.mp h₁₂
  have hv1T : ∀ f, ⟪v₁, T f⟫_ℂ = (s : ℂ) * ⟪v₂, f⟫_ℂ := by
    intro f
    rw [hTf f, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, h11, h₁₂]
    ring
  have hv2T : ∀ f, ⟪v₂, T f⟫_ℂ = (s : ℂ) * ⟪v₁, f⟫_ℂ := by
    intro f
    rw [hTf f, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, h22, h21]
    ring
  have hT2 : ∀ f, T (T f) = ((s : ℂ) ^ 2) • (⟪v₁, f⟫_ℂ • v₁ + ⟪v₂, f⟫_ℂ • v₂) := by
    intro f
    rw [hTf (T f), hv1T f, hv2T f]
    module
  have hT3 : T ^ 3 = (s ^ 2 : ℝ) • T := by
    ext f
    have h3 : (T ^ 3) f = T (T (T f)) := rfl
    rw [h3, hT2 (T f), hv1T f, hv2T f, smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), hTf f]
    push_cast
    module
  -- Every point of the spectrum satisfies `t ^ 3 = s ^ 2 * t`.
  have hspec : ∀ t ∈ spectrum ℝ T, t ^ 3 = s ^ 2 * t := by
    have hcfc : cfc (fun t : ℝ => t ^ 3 - s ^ 2 * t) T = cfc (fun _ : ℝ => (0 : ℝ)) T := by
      rw [cfc_sub (fun t : ℝ => t ^ 3) (fun t : ℝ => s ^ 2 * t) T, cfc_pow_id T 3,
        cfc_const_mul_id (s ^ 2) T, hT3, sub_self]
      exact (cfc_zero ℝ T).symm
    intro t ht
    have := (cfc_eq_cfc_iff_eqOn (a := T) (f := fun t : ℝ => t ^ 3 - s ^ 2 * t)
      (g := fun _ : ℝ => (0 : ℝ))).mp hcfc ht
    simp only at this
    linarith
  set κ : ℝ := g s / s ^ 2 with hκ
  have hgκ : ∀ t ∈ spectrum ℝ T, g t = κ * t ^ 2 := by
    intro t ht
    have h3 := hspec t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [hg0]
    · have hsq : t ^ 2 = s ^ 2 := by
        have : t * (t ^ 2 - s ^ 2) = 0 := by ring_nf; ring_nf at h3; linarith
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h ht0
        · linarith
      have hs0 : s ≠ 0 := by
        rintro rfl
        exact ht0 ((pow_eq_zero_iff (two_ne_zero)).mp (by simpa using hsq))
      have hgt : g t = g s := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · rw [h]
        · rw [h, hgeven]
      rw [hgt, hκ, hsq]
      field_simp
  have hcfcg : cfc g T = κ • T ^ 2 := by
    rw [cfc_congr hgκ, cfc_const_mul κ (fun t : ℝ => t ^ 2) T, cfc_pow_id T 2]
  have hκs : κ * s ^ 2 = g s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [hg0]
    · rw [hκ]; field_simp
  have hquad : ∀ f : H, (⟪f, cfc g T f⟫_ℂ).re
      = g s * (‖⟪v₁, f⟫_ℂ‖ ^ 2 + ‖⟪v₂, f⟫_ℂ‖ ^ 2) := by
    intro f
    have h2 : (T ^ 2) f = T (T f) := rfl
    rw [hcfcg, smul_apply, h2, hT2 f, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right,
      inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      ← inner_conj_symm f v₁, ← inner_conj_symm f v₂, Complex.mul_conj, Complex.mul_conj,
      ← hκs]
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      ← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    ring
  refine le_antisymm (orthoTrace_le fun n e he => ENNReal.ofReal_le_ofReal ?_) ?_
  · have hb1 : ∑ i, ‖⟪v₁, e i⟫_ℂ‖ ^ 2 ≤ 1 := by
      have := he.sum_inner_products_le (x := v₁) (s := Finset.univ)
      simp only [h₁, one_pow] at this
      simpa only [norm_inner_symm v₁] using this
    have hb2 : ∑ i, ‖⟪v₂, e i⟫_ℂ‖ ^ 2 ≤ 1 := by
      have := he.sum_inner_products_le (x := v₂) (s := Finset.univ)
      simp only [h₂, one_pow] at this
      simpa only [norm_inner_symm v₂] using this
    simp_rw [hquad]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    nlinarith [hgnn s]
  · have he : Orthonormal ℂ ![v₁, v₂] := by
      refine ⟨fun i => by fin_cases i <;> simp [h₁, h₂], fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_orthoTrace (cfc g T) _ he)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hquad, h11, h22,
      h₁₂, h21]
    simp
    linarith

/-- Quadratic form of a self-adjoint operator on a real combination of two vectors. -/
theorem re_inner_comb_self {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x y : H) (α β : ℝ) :
    (⟪(α : ℂ) • x + (β : ℂ) • y, T ((α : ℂ) • x + (β : ℂ) • y)⟫_ℂ).re
      = α ^ 2 * (⟪x, T x⟫_ℂ).re + β ^ 2 * (⟪y, T y⟫_ℂ).re + 2 * α * β * (⟪x, T y⟫_ℂ).re := by
  have hsym : ⟪y, T x⟫_ℂ = (starRingEnd ℂ) ⟪x, T y⟫_ℂ := by
    rw [inner_conj_symm]
    exact ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) y x).symm
  rw [map_add, map_smul, map_smul]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, hsym, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Two-block lower bound for the trace of `L(τ T)`.**  If the self-adjoint `T`
has vanishing diagonal blocks on two orthogonal vectors `x, y` with
`‖x‖² + ‖y‖² = 1`, then `Tr L(τ T) ≥ 2 L(τ p)` for `p = 2 re ⟪x, T y⟫`. -/
theorem two_mul_songL_le_orthoTrace {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {x y : H} (hxy : ⟪x, y⟫_ℂ = 0) (hnorm : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1)
    (hxx : ⟪x, T x⟫_ℂ = 0) (hyy : ⟪y, T y⟫_ℂ = 0) :
    ENNReal.ofReal (2 * songL (τ * (2 * (⟪x, T y⟫_ℂ).re)))
      ≤ orthoTrace (songDefectOp τ T) := by
  set c : ℝ := (⟪x, T y⟫_ℂ).re with hc
  rcases eq_or_ne c 0 with hc0 | hc0
  · simp [hc0]
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hc0 (by simp [hc])
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hc0 (by simp [hc])
  set a : ℝ := ‖x‖ ^ 2 with ha
  set b : ℝ := ‖y‖ ^ 2 with hb
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  set α : ℝ := (Real.sqrt (2 * a))⁻¹ with hα
  set β : ℝ := (Real.sqrt (2 * b))⁻¹ with hβ
  have hα_pos : 0 < α := by positivity
  have hβ_pos : 0 < β := by positivity
  have hα2 : α ^ 2 * a = 1 / 2 := by
    rw [hα, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hβ2 : β ^ 2 * b = 1 / 2 := by
    rw [hβ, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hαβ : 1 ≤ α * β := by
    rw [hα, hβ, ← mul_inv, ← Real.sqrt_mul (by positivity)]
    refine (one_le_inv₀ (Real.sqrt_pos.mpr (by positivity))).mpr ?_
    calc Real.sqrt (2 * a * (2 * b)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a - b)])
      _ = 1 := Real.sqrt_one
  have hxxn : ⟪x, x⟫_ℂ = (a : ℂ) := by rw [inner_self_eq_norm_sq_to_K, ha]; simp
  have hyyn : ⟪y, y⟫_ℂ = (b : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hb]; simp
  have hyx : ⟪y, x⟫_ℂ = 0 := inner_eq_zero_symm.mp hxy
  have hinner : ∀ α₁ β₁ α₂ β₂ : ℝ,
      ⟪(α₁ : ℂ) • x + (β₁ : ℂ) • y, (α₂ : ℂ) • x + (β₂ : ℂ) • y⟫_ℂ
        = ((α₁ * α₂ * a + β₁ * β₂ * b : ℝ) : ℂ) := by
    intro α₁ β₁ α₂ β₂
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, hxxn, hyyn, hxy, hyx]
    push_cast; ring
  set e : Fin 2 → H := ![(α : ℂ) • x + (β : ℂ) • y, (α : ℂ) • x + ((-β : ℝ) : ℂ) • y] with he
  have horth : Orthonormal ℂ e := by
    have h00 : α * α * a + β * β * b = 1 := by nlinarith
    have h01 : α * α * a + β * (-β) * b = 0 := by nlinarith
    have h10 : α * α * a + (-β) * β * b = 0 := by nlinarith
    have h11 : α * α * a + (-β) * (-β) * b = 1 := by nlinarith
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · change ⟪(α : ℂ) • x + (β : ℂ) • y, (α : ℂ) • x + (β : ℂ) • y⟫_ℂ = _
      rw [hinner, h00]; simp
    · change ⟪(α : ℂ) • x + (β : ℂ) • y, (α : ℂ) • x + ((-β : ℝ) : ℂ) • y⟫_ℂ = _
      rw [hinner, h01]; simp
    · change ⟪(α : ℂ) • x + ((-β : ℝ) : ℂ) • y, (α : ℂ) • x + (β : ℂ) • y⟫_ℂ = _
      rw [hinner, h10]; simp
    · change ⟪(α : ℂ) • x + ((-β : ℝ) : ℂ) • y, (α : ℂ) • x + ((-β : ℝ) : ℂ) • y⟫_ℂ = _
      rw [hinner, h11]; simp
  have hq0 : (⟪e 0, T (e 0)⟫_ℂ).re = α * β * (2 * c) := by
    simp only [he, Matrix.cons_val_zero]
    rw [re_inner_comb_self hT, hxx, hyy]; simp; ring
  have hq1 : (⟪e 1, T (e 1)⟫_ℂ).re = -(α * β * (2 * c)) := by
    change (⟪(α : ℂ) • x + ((-β : ℝ) : ℂ) • y, T ((α : ℂ) • x + ((-β : ℝ) : ℂ) • y)⟫_ℂ).re = _
    rw [re_inner_comb_self hT, hxx, hyy]; simp; ring
  have hbound := sum_songL_le_orthoTrace hT τ e horth
  rw [Fin.sum_univ_two, hq0, hq1] at hbound
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hbound
  have habs : |τ * (2 * c)| ≤ |τ * (α * β * (2 * c))| := by
    have hre : τ * (α * β * (2 * c)) = (α * β) * (τ * (2 * c)) := by ring
    rw [hre, abs_mul (α * β), abs_of_pos (mul_pos hα_pos hβ_pos)]
    exact le_mul_of_one_le_left (abs_nonneg _) hαβ
  have h1 := songL_le_of_abs_le habs
  have h2 : songL (τ * -(α * β * (2 * c))) = songL (τ * (α * β * (2 * c))) := by
    rw [mul_neg, songL_neg]
  rw [h2]
  linarith

/-- `Tr L(τ T) = 2 L(τ s)` for the rank-two hopping operator of strength `s`. -/
theorem orthoTrace_songDefectOp_hopping {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v₁ v₂ : H}
    (h₁ : ‖v₁‖ = 1) (h₂ : ‖v₂‖ = 1) (h₁₂ : ⟪v₁, v₂⟫_ℂ = 0) (s : ℝ)
    (hTf : ∀ f, T f = (s : ℂ) • (⟪v₂, f⟫_ℂ • v₁ + ⟪v₁, f⟫_ℂ • v₂)) (τ : ℝ) :
    orthoTrace (songDefectOp τ T) = ENNReal.ofReal (2 * songL (τ * s)) :=
  orthoTrace_cfc_hopping hT h₁ h₂ h₁₂ s hTf (by simp)
    (fun t => by rw [mul_neg, songL_neg]) (fun _ => songL_nonneg _)

/-- `Tr L(τ T) ≤ τ² ‖T‖²_HS`: the defect operator of a Hilbert–Schmidt `T` is trace class. -/
theorem orthoTrace_songDefectOp_le {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ) {N : ℝ}
    (hN : ∀ (n : ℕ) (e : Fin n → H), Orthonormal ℂ e → ∑ i, ‖T (e i)‖ ^ 2 ≤ N) :
    orthoTrace (songDefectOp τ T) ≤ ENNReal.ofReal (τ ^ 2 * N) := by
  have hle : songDefectOp τ T ≤ (τ ^ 2) • T ^ 2 := by
    unfold songDefectOp
    calc cfc (fun t : ℝ => songL (τ * t)) T
        ≤ cfc (fun t : ℝ => τ ^ 2 * t ^ 2) T :=
          cfc_mono (fun t _ => by
            unfold songL; nlinarith [Real.cos_le_one (τ * t)])
            (continuous_songL.comp (by fun_prop)).continuousOn (by fun_prop)
      _ = (τ ^ 2) • T ^ 2 := by
          rw [cfc_const_mul (τ ^ 2) (fun t : ℝ => t ^ 2) T, cfc_pow_id T 2]
  rw [ContinuousLinearMap.le_def] at hle
  have hpt : ∀ u : H, (⟪u, songDefectOp τ T u⟫_ℂ).re ≤ τ ^ 2 * ‖T u‖ ^ 2 := by
    intro u
    have hpos : 0 ≤ (⟪u, ((τ ^ 2) • T ^ 2 - songDefectOp τ T) u⟫_ℂ).re :=
      hle.re_inner_nonneg_right u
    have h2 : (T ^ 2) u = T (T u) := rfl
    have hsym : ⟪u, T (T u)⟫_ℂ = ⟪T u, T u⟫_ℂ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT) u (T u)).symm
    rw [sub_apply, inner_sub_right, smul_apply, h2, RCLike.real_smul_eq_coe_smul (K := ℂ),
      inner_smul_right, hsym, inner_self_eq_norm_sq_to_K] at hpos
    simp only [Complex.sub_re, Complex.mul_re, Complex.coe_algebraMap, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, ← Complex.ofReal_pow] at hpos
    linarith
  refine orthoTrace_le fun n e he => ENNReal.ofReal_le_ofReal ?_
  calc ∑ i, (⟪e i, songDefectOp τ T (e i)⟫_ℂ).re
      ≤ ∑ i, τ ^ 2 * ‖T (e i)‖ ^ 2 := Finset.sum_le_sum fun i _ => hpt (e i)
    _ = τ ^ 2 * ∑ i, ‖T (e i)‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ τ ^ 2 * N := mul_le_mul_of_nonneg_left (hN n e he) (sq_nonneg τ)

end OrthoTrace

section SongGraphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Edge density `t(K₂, W) = ∫∫ W`. -/
noncomputable def edgeDensity (W : Graphon Ω μ) : ℝ :=
  (∫ x, ∫ y, W.kernel x y ∂μ ∂μ).re

/-- The positive operator `L(τ T_W) = (τ T_W)² − 2 (1 − cos (τ T_W))`, by continuous
functional calculus on the self-adjoint graphon operator `T_W`. -/
noncomputable def transportDefectOp [IsFiniteMeasure μ] (τ : ℝ) (W : Graphon Ω μ) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  songDefectOp τ W.op

/-- **Song's dense-scaled quantum transport functional** (arXiv:2608.27235, Eq. (3)
in the spectral form of Proposition 3.1):
`Φ_τ(W) = τ² t(K₂, W) − ∑ⱼ L(τ λⱼ) = τ² t(K₂, W) − Tr L(τ T_W)`,
the sum running over the eigenvalues `λⱼ` of `T_W`.  The trace is finite
(`orthoTrace_transportDefectOp_ne_top`). -/
noncomputable def songTransport [IsFiniteMeasure μ] (τ : ℝ) (W : Graphon Ω μ) : ℝ :=
  τ ^ 2 * W.edgeDensity - (orthoTrace (W.transportDefectOp τ)).toReal

/-- A graphon is **bipartite** if it vanishes almost everywhere on `X × X` and
`Xᶜ × Xᶜ` for some measurable `X`. -/
def IsBipartite (W : Graphon Ω μ) : Prop :=
  ∃ X : Set Ω, MeasurableSet X ∧
    ∀ᵐ p ∂(μ.prod μ), (p.1 ∈ X ↔ p.2 ∈ X) → W.kernel p.1 p.2 = 0

theorem op_coeFn [IsFiniteMeasure μ] (W : Graphon Ω μ) (f : Lp ℂ 2 μ) :
    ⇑(W.op f) =ᵐ[μ] W.opFun f :=
  MemLp.coeFn_toLp (W.opFun_memLp f)

theorem opFun_indicatorConstLp [IsFiniteMeasure μ] (W : Graphon Ω μ) {B : Set Ω}
    (hB : MeasurableSet B) (x : Ω) :
    W.opFun (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ) : Ω → ℂ) x
      = ∫ y in B, W.kernel x y ∂μ := by
  unfold Graphon.opFun
  rw [← integral_indicator hB]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hB)
    (hμs := measure_ne_top μ B) (c := (1 : ℂ))] with y hy
  rw [hy]
  by_cases h : y ∈ B <;> simp [h]

/-- Matrix elements of the graphon operator between indicator functions. -/
theorem inner_indicator_op_indicator [IsFiniteMeasure μ] (W : Graphon Ω μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ⟪indicatorConstLp 2 hA (measure_ne_top μ A) (1 : ℂ),
        W.op (indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ))⟫_ℂ
      = ∫ x in A, ∫ y in B, W.kernel x y ∂μ ∂μ := by
  rw [L2.inner_indicatorConstLp_one]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (W.op_coeFn _)] with x hx
  rw [hx, W.opFun_indicatorConstLp hB x]

theorem setIntegral_block_eq_zero [SFinite μ] (W : Graphon Ω μ) {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (h : ∀ᵐ p ∂(μ.prod μ), p.1 ∈ A → p.2 ∈ B → W.kernel p.1 p.2 = 0) :
    ∫ x in A, ∫ y in B, W.kernel x y ∂μ ∂μ = 0 := by
  have h' := Measure.ae_ae_of_ae_prod h
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  rw [Filter.EventuallyEq, ae_restrict_iff' hA]
  filter_upwards [h'] with x hx hxA
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  rw [Filter.EventuallyEq, ae_restrict_iff' hB]
  filter_upwards [hx] with y hy hyB using hy hxA hyB

/-- The edge density in terms of the block matrix elements of `T_W` for a
measurable bipartition `X ⊔ Xᶜ`. -/
theorem edgeDensity_eq_blocks [IsFiniteMeasure μ] (W : Graphon Ω μ) {X : Set Ω}
    (hX : MeasurableSet X) :
    W.edgeDensity
      = (⟪indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ),
            W.op (indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ))⟫_ℂ).re
        + (⟪indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ),
            W.op (indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ))⟫_ℂ).re
        + 2 * (⟪indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ),
            W.op (indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ))⟫_ℂ).re := by
  have hall := W.inner_indicator_op_indicator (hX.union hX.compl) (hX.union hX.compl)
  rw [indicatorConstLp_disjoint_union hX hX.compl (measure_ne_top μ X) (measure_ne_top μ Xᶜ)
    disjoint_compl_right (1 : ℂ)] at hall
  simp only [Set.union_compl_self, Measure.restrict_univ] at hall
  have hquad := re_inner_comb_self W.op_isSelfAdjoint
    (indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ))
    (indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ)) 1 1
  simp only [Complex.ofReal_one, one_smul, one_pow, one_mul, mul_one] at hquad
  unfold edgeDensity
  rw [← hall, hquad]

/-- The squared `L²` norm as an integral. -/
theorem Lp_two_norm_sq_eq_integral (g : Lp ℂ 2 μ) : ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  have h1 : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h2 : ⟪g, g⟫_ℂ = ∫ x, ((‖g x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change ⟪g x, g x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h3 : ((‖g‖ ^ 2 : ℝ) : ℂ) = ((∫ x, ‖g x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [← h1, h2]
    exact integral_ofReal
  exact_mod_cast h3

/-- **Hilbert–Schmidt Bessel inequality** for the graphon operator: for every
finite orthonormal family, `∑ᵢ ‖T_W eᵢ‖² ≤ ∫∫ |W|²`. -/
theorem sum_norm_op_sq_le [IsFiniteMeasure μ] (W : Graphon Ω μ) {n : ℕ}
    (e : Fin n → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    ∑ i, ‖W.op (e i)‖ ^ 2 ≤ ∫ x, ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ ∂μ := by
  have hslice : ∀ᵐ x ∂μ,
      ∑ i, ‖W.opFun (e i) x‖ ^ 2 ≤ ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ := by
    filter_upwards [Measure.ae_ae_of_ae_prod W.bounded] with x hx
    have hmeas : AEStronglyMeasurable (fun y => (starRingEnd ℂ) (W.kernel x y)) μ :=
      (Complex.continuous_conj.measurable.comp
        (W.measurable.comp measurable_prodMk_left)).aestronglyMeasurable
    have hmem : MemLp (fun y => (starRingEnd ℂ) (W.kernel x y)) 2 μ :=
      MemLp.of_bound hmeas W.essBound (by
        filter_upwards [hx] with y hy
        simpa [Function.uncurry] using hy)
    set k : Lp ℂ 2 μ := hmem.toLp _ with hk
    have hinner : ∀ f : Lp ℂ 2 μ, ⟪k, f⟫_ℂ = W.opFun f x := by
      intro f
      rw [L2.inner_def]
      unfold Graphon.opFun
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
      simp [mul_comm]
    have hknorm : ‖k‖ ^ 2 = ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ := by
      rw [Lp_two_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
      simp
    calc ∑ i, ‖W.opFun (e i) x‖ ^ 2 = ∑ i, ‖⟪e i, k⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← hinner (e i), norm_inner_symm]
      _ ≤ ‖k‖ ^ 2 := he.sum_inner_products_le (x := k) (s := Finset.univ)
      _ = ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ := hknorm
  have hop : ∀ i, ‖W.op (e i)‖ ^ 2 = ∫ x, ‖W.opFun (e i) x‖ ^ 2 ∂μ := by
    intro i
    rw [Lp_two_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [W.op_coeFn (e i)] with x hx
    rw [hx]
  have hint_i : ∀ i, Integrable (fun x => ‖W.opFun (e i) x‖ ^ 2) μ := fun i =>
    (W.opFun_memLp (e i)).norm.integrable_sq
  have hg : Integrable (fun x => ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ) μ := by
    have hprod : Integrable (fun p : Ω × Ω => ‖W.kernel p.1 p.2‖ ^ 2) (μ.prod μ) := by
      refine Integrable.of_bound (W.measurable.norm.pow_const 2).aestronglyMeasurable
        (W.essBound ^ 2) ?_
      filter_upwards [W.bounded] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) hp 2
    exact hprod.integral_prod_left
  simp_rw [hop]
  rw [← integral_finsetSum _ (fun i _ => hint_i i)]
  exact integral_mono_ae (integrable_finsetSum _ fun i _ => hint_i i) hg hslice

/-- The defect operator `L(τ T_W)` is trace class: `Tr L(τ T_W) ≤ τ² ∫∫ |W|²`. -/
theorem orthoTrace_transportDefectOp_le [IsFiniteMeasure μ] (τ : ℝ) (W : Graphon Ω μ) :
    orthoTrace (W.transportDefectOp τ)
      ≤ ENNReal.ofReal (τ ^ 2 * ∫ x, ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ ∂μ) :=
  orthoTrace_songDefectOp_le W.op_isSelfAdjoint τ fun _ e he => W.sum_norm_op_sq_le e he

theorem orthoTrace_transportDefectOp_ne_top [IsFiniteMeasure μ] (τ : ℝ) (W : Graphon Ω μ) :
    orthoTrace (W.transportDefectOp τ) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (W.orthoTrace_transportDefectOp_le τ)

/-- **Song, Proposition 6.2** (arXiv:2608.27235): at edge density `p`, every
bipartite graphon satisfies `Φ_τ(W) ≤ τ² p − 2 L(τ p)`. -/
theorem songTransport_le_of_isBipartite [IsProbabilityMeasure μ] (τ : ℝ)
    (W : Graphon Ω μ) (hW : W.IsBipartite) :
    W.songTransport τ ≤ τ ^ 2 * W.edgeDensity - 2 * songL (τ * W.edgeDensity) := by
  obtain ⟨X, hX, hbip⟩ := hW
  set xv : Lp ℂ 2 μ := indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ) with hxv
  set yv : Lp ℂ 2 μ := indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ) with hyv
  have hxx : ⟪xv, W.op xv⟫_ℂ = 0 := by
    rw [hxv, W.inner_indicator_op_indicator hX hX]
    refine W.setIntegral_block_eq_zero hX hX ?_
    filter_upwards [hbip] with p hp h1 h2 using hp ⟨fun _ => h2, fun _ => h1⟩
  have hyy : ⟪yv, W.op yv⟫_ℂ = 0 := by
    rw [hyv, W.inner_indicator_op_indicator hX.compl hX.compl]
    refine W.setIntegral_block_eq_zero hX.compl hX.compl ?_
    filter_upwards [hbip] with p hp h1 h2
      using hp ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  have hxy : ⟪xv, yv⟫_ℂ = 0 := by
    rw [hxv, hyv, L2.inner_indicatorConstLp_one_indicatorConstLp_one hX hX.compl]
    simp
  have hnx : ‖xv‖ ^ 2 = μ.real X := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ) hX hX
    rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
    exact_mod_cast h
  have hny : ‖yv‖ ^ 2 = μ.real Xᶜ := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ)
      hX.compl hX.compl
    rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
    exact_mod_cast h
  have hnorm : ‖xv‖ ^ 2 + ‖yv‖ ^ 2 = 1 := by
    rw [hnx, hny, measureReal_add_measureReal_compl hX]; simp
  have hp : W.edgeDensity = 2 * (⟪xv, W.op yv⟫_ℂ).re := by
    rw [W.edgeDensity_eq_blocks hX, ← hxv, ← hyv, hxx, hyy]; simp
  have hbound := two_mul_songL_le_orthoTrace W.op_isSelfAdjoint τ hxy hnorm hxx hyy
  rw [← hp] at hbound
  have hbound' : ENNReal.ofReal (2 * songL (τ * W.edgeDensity))
      ≤ orthoTrace (W.transportDefectOp τ) := hbound
  have hreal := (ENNReal.ofReal_le_iff_le_toReal
    (W.orthoTrace_transportDefectOp_ne_top τ)).mp hbound'
  unfold songTransport
  linarith

/-- Lower bound from the Hilbert–Schmidt estimate (one half of Song's
Proposition 3.1): `τ² (t(K₂, W) − ∫∫ |W|²) ≤ Φ_τ(W)`. -/
theorem le_songTransport [IsFiniteMeasure μ] (τ : ℝ) (W : Graphon Ω μ) :
    τ ^ 2 * (W.edgeDensity - ∫ x, ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ ∂μ) ≤ W.songTransport τ := by
  have hN : 0 ≤ ∫ x, ∫ y, ‖W.kernel x y‖ ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg τ) hN)
    (W.orthoTrace_transportDefectOp_le τ)
  unfold songTransport
  linarith

/-- The **complete bipartite graphon** on the bipartition `X ⊔ Xᶜ` with constant
cross weight `q`. -/
noncomputable def bipartiteGraphonOn (μ : Measure Ω) (X : Set Ω) (hX : MeasurableSet X)
    (q : ℝ) : Graphon Ω μ where
  kernel x y :=
    ((q * (X.indicator (fun _ => (1 : ℝ)) x * Xᶜ.indicator (fun _ => (1 : ℝ)) y
      + Xᶜ.indicator (fun _ => (1 : ℝ)) x * X.indicator (fun _ => (1 : ℝ)) y) : ℝ) : ℂ)
  measurable := by
    refine Complex.measurable_ofReal.comp (measurable_const.mul ?_)
    exact (((measurable_const.indicator hX).comp measurable_fst).mul
      ((measurable_const.indicator hX.compl).comp measurable_snd)).add
      (((measurable_const.indicator hX.compl).comp measurable_fst).mul
        ((measurable_const.indicator hX).comp measurable_snd))
  herm x y := by
    rw [Complex.star_def, Complex.conj_ofReal]
    congr 1
    ring
  essBound := |q|
  bounded := Filter.Eventually.of_forall fun p => by
    simp only [Function.uncurry, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    by_cases h1 : p.1 ∈ X <;> by_cases h2 : p.2 ∈ X <;> simp [h1, h2]
  loopless x := by
    by_cases h : x ∈ X <;> simp [h]

theorem bipartiteGraphonOn_isBipartite (μ : Measure Ω) (X : Set Ω) (hX : MeasurableSet X)
    (q : ℝ) : (bipartiteGraphonOn μ X hX q).IsBipartite := by
  refine ⟨X, hX, Filter.Eventually.of_forall fun p hp => ?_⟩
  by_cases h1 : p.1 ∈ X
  · have h2 : p.2 ∈ X := hp.mp h1
    simp [bipartiteGraphonOn, h1, h2]
  · have h2 : p.2 ∉ X := fun h => h1 (hp.mpr h)
    simp [bipartiteGraphonOn, h1, h2]

theorem bipartiteGraphonOn_opFun [IsFiniteMeasure μ] (X : Set Ω) (hX : MeasurableSet X)
    (q : ℝ) (f : Lp ℂ 2 μ) (x : Ω) :
    (bipartiteGraphonOn μ X hX q).opFun f x
      = (q : ℂ) * (X.indicator (fun _ => (1 : ℂ)) x * ∫ y in Xᶜ, f y ∂μ
          + Xᶜ.indicator (fun _ => (1 : ℂ)) x * ∫ y in X, f y ∂μ) := by
  unfold Graphon.opFun
  by_cases hx : x ∈ X
  · have hfun : (fun y => (bipartiteGraphonOn μ X hX q).kernel x y * f y)
        = fun y => (q : ℂ) * Xᶜ.indicator (f : Ω → ℂ) y := by
      funext y
      by_cases hy : y ∈ X <;> simp [bipartiteGraphonOn, hx, hy]
    rw [hfun, integral_const_mul, integral_indicator hX.compl]
    simp [hx]
  · have hfun : (fun y => (bipartiteGraphonOn μ X hX q).kernel x y * f y)
        = fun y => (q : ℂ) * X.indicator (f : Ω → ℂ) y := by
      funext y
      by_cases hy : y ∈ X <;> simp [bipartiteGraphonOn, hx, hy]
    rw [hfun, integral_const_mul, integral_indicator hX]
    simp [hx]

/-- The operator of the complete bipartite graphon is the rank-two hopping operator
between the indicators of the two sides. -/
theorem bipartiteGraphonOn_op [IsFiniteMeasure μ] (X : Set Ω) (hX : MeasurableSet X)
    (q : ℝ) (f : Lp ℂ 2 μ) :
    (bipartiteGraphonOn μ X hX q).op f
      = (q : ℂ) •
        (⟪indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ), f⟫_ℂ
            • indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ)
          + ⟪indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ), f⟫_ℂ
            • indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ)) := by
  set xv : Lp ℂ 2 μ := indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ) with hxv
  set yv : Lp ℂ 2 μ := indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ) with hyv
  apply Lp.ext
  filter_upwards [(bipartiteGraphonOn μ X hX q).op_coeFn f,
    Lp.coeFn_smul (q : ℂ) (⟪yv, f⟫_ℂ • xv + ⟪xv, f⟫_ℂ • yv),
    Lp.coeFn_add (⟪yv, f⟫_ℂ • xv) (⟪xv, f⟫_ℂ • yv),
    Lp.coeFn_smul ⟪yv, f⟫_ℂ xv, Lp.coeFn_smul ⟪xv, f⟫_ℂ yv,
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hX) (hμs := measure_ne_top μ X)
      (c := (1 : ℂ)),
    indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hX.compl) (hμs := measure_ne_top μ Xᶜ)
      (c := (1 : ℂ))] with x h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, Pi.smul_apply, h3, Pi.add_apply, h4, h5, Pi.smul_apply, Pi.smul_apply, h6, h7,
    bipartiteGraphonOn_opFun, hxv, hyv, L2.inner_indicatorConstLp_one,
    L2.inner_indicatorConstLp_one]
  by_cases hx : x ∈ X <;> simp [hx]

/-- **Song, Proposition 4.1** for an arbitrary bipartition: the defect trace of the
complete bipartite graphon with side masses `a, b > 0` and cross weight `q` is
`2 L(τ q √a √b)`. -/
theorem orthoTrace_transportDefectOp_bipartiteGraphonOn [IsFiniteMeasure μ] (X : Set Ω)
    (hX : MeasurableSet X) (q τ : ℝ) (ha : 0 < μ.real X) (hb : 0 < μ.real Xᶜ) :
    orthoTrace ((bipartiteGraphonOn μ X hX q).transportDefectOp τ)
      = ENNReal.ofReal
          (2 * songL (τ * (q * (Real.sqrt (μ.real X) * Real.sqrt (μ.real Xᶜ))))) := by
  set a : ℝ := μ.real X with ha'
  set b : ℝ := μ.real Xᶜ with hb'
  set xv : Lp ℂ 2 μ := indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ) with hxv
  set yv : Lp ℂ 2 μ := indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ) with hyv
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hxy : ⟪xv, yv⟫_ℂ = 0 := by
    rw [hxv, hyv, L2.inner_indicatorConstLp_one_indicatorConstLp_one hX hX.compl]
    simp
  have hnx : ‖xv‖ = Real.sqrt a := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ) hX hX
    rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
    have h' : ‖xv‖ ^ 2 = a := by exact_mod_cast h
    rw [← h', Real.sqrt_sq (norm_nonneg _)]
  have hny : ‖yv‖ = Real.sqrt b := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ)
      hX.compl hX.compl
    rw [inner_self_eq_norm_sq_to_K, Set.inter_self] at h
    have h' : ‖yv‖ ^ 2 = b := by exact_mod_cast h
    rw [← h', Real.sqrt_sq (norm_nonneg _)]
  set v₁ : Lp ℂ 2 μ := (((Real.sqrt a)⁻¹ : ℝ) : ℂ) • xv with hv₁
  set v₂ : Lp ℂ 2 μ := (((Real.sqrt b)⁻¹ : ℝ) : ℂ) • yv with hv₂
  have h₁ : ‖v₁‖ = 1 := by
    rw [hv₁, norm_smul, hnx, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsa),
      inv_mul_cancel₀ hsa.ne']
  have h₂ : ‖v₂‖ = 1 := by
    rw [hv₂, norm_smul, hny, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsb),
      inv_mul_cancel₀ hsb.ne']
  have h₁₂ : ⟪v₁, v₂⟫_ℂ = 0 := by
    rw [hv₁, hv₂, inner_smul_left, inner_smul_right, hxy]; simp
  have hTf : ∀ f, (bipartiteGraphonOn μ X hX q).op f
      = ((q * (Real.sqrt a * Real.sqrt b) : ℝ) : ℂ)
          • (⟪v₂, f⟫_ℂ • v₁ + ⟪v₁, f⟫_ℂ • v₂) := by
    intro f
    rw [bipartiteGraphonOn_op, ← hxv, ← hyv, hv₁, hv₂, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal]
    simp only [smul_add, smul_smul]
    have hca : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsa.ne'
    have hcb : ((Real.sqrt b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsb.ne'
    congr 1
    · congr 1; push_cast; field_simp
    · congr 1; push_cast; field_simp
  exact orthoTrace_songDefectOp_hopping (bipartiteGraphonOn μ X hX q).op_isSelfAdjoint
    h₁ h₂ h₁₂ _ hTf τ

theorem edgeDensity_bipartiteGraphonOn [IsFiniteMeasure μ] (X : Set Ω)
    (hX : MeasurableSet X) (q : ℝ) :
    (bipartiteGraphonOn μ X hX q).edgeDensity = 2 * q * (μ.real X * μ.real Xᶜ) := by
  set xv : Lp ℂ 2 μ := indicatorConstLp 2 hX (measure_ne_top μ X) (1 : ℂ) with hxv
  set yv : Lp ℂ 2 μ := indicatorConstLp 2 hX.compl (measure_ne_top μ Xᶜ) (1 : ℂ) with hyv
  have hxy : ⟪xv, yv⟫_ℂ = 0 := by
    rw [hxv, hyv, L2.inner_indicatorConstLp_one_indicatorConstLp_one hX hX.compl]
    simp
  have hyx : ⟪yv, xv⟫_ℂ = 0 := inner_eq_zero_symm.mp hxy
  have hxx : ⟪xv, xv⟫_ℂ = (μ.real X : ℂ) := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ) hX hX
    rwa [Set.inter_self] at h
  have hyy : ⟪yv, yv⟫_ℂ = (μ.real Xᶜ : ℂ) := by
    have h := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ) (μ := μ)
      hX.compl hX.compl
    rwa [Set.inter_self] at h
  have hTx : (bipartiteGraphonOn μ X hX q).op xv = (q : ℂ) • ((μ.real X : ℂ) • yv) := by
    rw [bipartiteGraphonOn_op, ← hxv, ← hyv, hyx, hxx, zero_smul, zero_add]
  have hTy : (bipartiteGraphonOn μ X hX q).op yv = (q : ℂ) • ((μ.real Xᶜ : ℂ) • xv) := by
    rw [bipartiteGraphonOn_op, ← hxv, ← hyv, hyy, hxy, zero_smul, add_zero]
  rw [edgeDensity_eq_blocks _ hX, ← hxv, ← hyv, hTx, hTy]
  simp only [inner_smul_right, hxy, hyx, hxx, mul_zero, Complex.zero_re, zero_add]
  simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  ring

end SongGraphon

section SongCritical

/-- The closed form `Φ_τ(B_q) = (τ²/2) q (1 − q) + 4 (1 − cos (τ q / 2))` of Song's
functional on the balanced bipartite graphon of cross weight `q`. -/
noncomputable def songBipartiteValue (τ q : ℝ) : ℝ :=
  τ ^ 2 / 2 * (q * (1 - q)) + 4 * (1 - Real.cos (τ * q / 2))

theorem songBipartiteValue_eq (τ q : ℝ) :
    songBipartiteValue τ q = τ ^ 2 * (q / 2) - 2 * songL (τ * (q / 2)) := by
  unfold songBipartiteValue songL
  rw [show τ * (q / 2) = τ * q / 2 by ring]
  ring

theorem hasDerivAt_songBipartiteValue (τ q : ℝ) :
    HasDerivAt (songBipartiteValue τ)
      (τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2)) q := by
  have h1 : HasDerivAt (fun q : ℝ => q * (1 - q)) (1 * (1 - q) + q * (0 - 1)) q :=
    (hasDerivAt_id' q).mul ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id' q))
  have h2 : HasDerivAt (fun q : ℝ => τ * q / 2) (τ / 2) q := by
    have := ((hasDerivAt_id' q).const_mul τ).div_const 2
    simpa using this
  have h3 : HasDerivAt (fun q : ℝ => Real.cos (τ * q / 2))
      (-Real.sin (τ * q / 2) * (τ / 2)) q := (Real.hasDerivAt_cos _).comp q h2
  have h := (h1.const_mul (τ ^ 2 / 2)).add
    (((hasDerivAt_const q (1 : ℝ)).sub h3).const_mul 4)
  have he : τ ^ 2 / 2 * (1 * (1 - q) + q * (0 - 1)) + 4 * (0 - -Real.sin (τ * q / 2) * (τ / 2))
      = τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) := by ring
  rw [he] at h
  exact h

/-- The derivative of `q ↦ Φ_τ(B_q)` is antitone: the map is concave. -/
theorem songBipartiteDeriv_antitone (τ : ℝ) :
    Antitone fun q : ℝ => τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) := by
  have hd : ∀ q : ℝ, HasDerivAt
      (fun q : ℝ => τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2))
      (τ ^ 2 / 2 * (0 - 2 * 1) + 2 * τ * (Real.cos (τ * q / 2) * (τ / 2))) q := by
    intro q
    have h2 : HasDerivAt (fun q : ℝ => τ * q / 2) (τ / 2) q := by
      have := ((hasDerivAt_id' q).const_mul τ).div_const 2
      simpa using this
    exact (((hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id' q).const_mul 2)).const_mul
      (τ ^ 2 / 2)).add (((Real.hasDerivAt_sin _).comp q h2).const_mul (2 * τ))
  refine antitone_of_deriv_nonpos (fun q => (hd q).differentiableAt) fun q => ?_
  rw [(hd q).deriv]
  nlinarith [Real.cos_le_one (τ * q / 2), sq_nonneg τ]

/-- `ψ(τ) = 4 sin(τ/2) − τ ≥ 0` on `[0, π]`. -/
theorem four_sin_half_sub_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (hπ : τ ≤ Real.pi) :
    0 ≤ 4 * Real.sin (τ / 2) - τ := by
  have h := Real.mul_le_sin (x := τ / 2) (by linarith) (by linarith)
  have hπ4 : Real.pi ≤ 4 := Real.pi_le_four
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have : τ / Real.pi ≤ Real.sin (τ / 2) := by
    calc τ / Real.pi = 2 / Real.pi * (τ / 2) := by field_simp
      _ ≤ Real.sin (τ / 2) := h
  have h2 : τ / 4 ≤ τ / Real.pi := div_le_div_of_nonneg_left h0 hπ0 hπ4
  linarith

/-- `ψ(τ) = 4 sin(τ/2) − τ` is strictly decreasing on `[π, 2π]`. -/
theorem four_sin_half_sub_strictAntiOn :
    StrictAntiOn (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) (Set.Icc Real.pi (2 * Real.pi)) := by
  have hd : ∀ τ : ℝ, HasDerivAt (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ)
      (4 * (Real.cos (τ / 2) * (1 / 2)) - 1) τ := by
    intro τ
    have h2 : HasDerivAt (fun τ : ℝ => τ / 2) (1 / 2) τ := (hasDerivAt_id' τ).div_const 2
    exact (((Real.hasDerivAt_sin _).comp τ h2).const_mul 4).sub (hasDerivAt_id' τ)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun τ _ => (hd τ).continuousAt.continuousWithinAt) fun τ hτ => ?_
  rw [interior_Icc] at hτ
  rw [(hd τ).deriv]
  have hcos : Real.cos (τ / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hτ.1]) (by linarith [hτ.2, Real.pi_pos])
  linarith

/-- **Song's critical time** (arXiv:2608.27235, Eq. (2)): the equation
`τ = 4 sin(τ/2)` has exactly one solution in `(π, 2π)`. -/
theorem existsUnique_songCriticalTime :
    ∃! τc : ℝ, Real.pi < τc ∧ τc < 2 * Real.pi ∧ τc = 4 * Real.sin (τc / 2) := by
  have hπ3 : 3 < Real.pi := Real.pi_gt_three
  have hπ4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hcont : ContinuousOn (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ)
      (Set.Icc Real.pi (2 * Real.pi)) := by fun_prop
  have hleft : (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) Real.pi = 4 - Real.pi := by
    simp [Real.sin_pi_div_two]
  have hright : (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) (2 * Real.pi) = -(2 * Real.pi) := by
    simp [mul_div_cancel_left₀]
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) (2 * Real.pi))
      ((fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) Real.pi) := by
    rw [hleft, hright]; constructor <;> linarith
  obtain ⟨τc, hτc, hroot⟩ := intermediate_value_Ioo' (by linarith) hcont hmem
  refine ⟨τc, ⟨hτc.1, hτc.2, by simp only at hroot; linarith⟩, ?_⟩
  rintro τ' ⟨h1, h2, h3⟩
  by_contra hne
  have hroot' : (fun τ : ℝ => 4 * Real.sin (τ / 2) - τ) τ' = 0 := by simp only; linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := four_sin_half_sub_strictAntiOn ⟨h1.le, h2.le⟩ ⟨hτc.1.le, hτc.2.le⟩ hlt
    rw [hroot, hroot'] at this
    exact lt_irrefl _ this
  · have := four_sin_half_sub_strictAntiOn ⟨hτc.1.le, hτc.2.le⟩ ⟨h1.le, h2.le⟩ hgt
    rw [hroot, hroot'] at this
    exact lt_irrefl _ this

/-- Song's critical time `τ_c ≈ 3.79099`, the root of `τ = 4 sin(τ/2)` in `(π, 2π)`. -/
noncomputable def songCriticalTime : ℝ := Classical.choose existsUnique_songCriticalTime

theorem pi_lt_songCriticalTime : Real.pi < songCriticalTime :=
  (Classical.choose_spec existsUnique_songCriticalTime).1.1

theorem songCriticalTime_lt_two_pi : songCriticalTime < 2 * Real.pi :=
  (Classical.choose_spec existsUnique_songCriticalTime).1.2.1

theorem songCriticalTime_eq : songCriticalTime = 4 * Real.sin (songCriticalTime / 2) :=
  (Classical.choose_spec existsUnique_songCriticalTime).1.2.2

theorem four_sin_half_sub_nonneg_of_le_critical {τ : ℝ} (h0 : 0 ≤ τ)
    (hτ : τ ≤ songCriticalTime) : 0 ≤ 4 * Real.sin (τ / 2) - τ := by
  rcases le_total τ Real.pi with hπ | hπ
  · exact four_sin_half_sub_nonneg h0 hπ
  · have h := four_sin_half_sub_strictAntiOn.antitoneOn
      ⟨hπ, hτ.trans songCriticalTime_lt_two_pi.le⟩
      ⟨pi_lt_songCriticalTime.le, songCriticalTime_lt_two_pi.le⟩ hτ
    have hc := songCriticalTime_eq
    beta_reduce at h
    linarith

theorem four_sin_half_sub_neg_of_critical_lt {τ : ℝ} (hτ : songCriticalTime < τ) :
    4 * Real.sin (τ / 2) - τ < 0 := by
  rcases le_or_gt τ (2 * Real.pi) with h2 | h2
  · have h := four_sin_half_sub_strictAntiOn
      ⟨pi_lt_songCriticalTime.le, songCriticalTime_lt_two_pi.le⟩
      ⟨pi_lt_songCriticalTime.le.trans hτ.le, h2⟩ hτ
    have hc := songCriticalTime_eq
    beta_reduce at h
    linarith
  · have := Real.sin_le_one (τ / 2)
    linarith [Real.pi_gt_three]

/-- For `0 ≤ τ ≤ τ_c`, `q ↦ Φ_τ(B_q)` is maximised over `q ≤ 1` at the Turán
graphon `q = 1`. -/
theorem songBipartiteValue_le_one {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ songCriticalTime)
    {q : ℝ} (hq : q ≤ 1) : songBipartiteValue τ q ≤ songBipartiteValue τ 1 := by
  have hψ := four_sin_half_sub_nonneg_of_le_critical h0 hτ
  have hmono : MonotoneOn (songBipartiteValue τ) (Set.Iic 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic 1)
      (fun x _ => (hasDerivAt_songBipartiteValue τ x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_songBipartiteValue τ x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_songBipartiteValue τ x).deriv]
    have hx' : x ≤ 1 := le_of_lt hx
    have h1 : τ ^ 2 / 2 * (1 - 2 * 1) + 2 * τ * Real.sin (τ * 1 / 2)
        ≤ τ ^ 2 / 2 * (1 - 2 * x) + 2 * τ * Real.sin (τ * x / 2) :=
      songBipartiteDeriv_antitone τ hx'
    have h2 : τ ^ 2 / 2 * (1 - 2 * 1) + 2 * τ * Real.sin (τ * 1 / 2)
        = τ / 2 * (4 * Real.sin (τ / 2) - τ) := by
      rw [show τ * 1 / 2 = τ / 2 by ring]; ring
    have h3 : 0 ≤ τ / 2 * (4 * Real.sin (τ / 2) - τ) := mul_nonneg (by linarith) hψ
    linarith
  exact hmono (Set.mem_Iic.mpr hq) (Set.mem_Iic.mpr le_rfl) hq

/-- **Song's phase transition.**  For every `τ > τ_c` some fractional cross weight
`q ∈ (0, 1)` strictly beats the Turán graphon `q = 1`. -/
theorem exists_songBipartiteValue_gt_one {τ : ℝ} (hτ : songCriticalTime < τ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ songBipartiteValue τ 1 < songBipartiteValue τ q := by
  have hτpos : 0 < τ := lt_trans (lt_trans Real.pi_pos pi_lt_songCriticalTime) hτ
  have hψ := four_sin_half_sub_neg_of_critical_lt hτ
  set d : ℝ → ℝ := fun q => τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) with hd
  have hd1 : d 1 < 0 := by
    have h2 : d 1 = τ / 2 * (4 * Real.sin (τ / 2) - τ) := by
      simp only [hd]; rw [show τ * 1 / 2 = τ / 2 by ring]; ring
    rw [h2]
    exact mul_neg_of_pos_of_neg (by linarith) hψ
  have hdcont : Continuous d := by rw [hd]; fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    (hdcont.continuousAt.eventually (gt_mem_nhds hd1))
  set q₀ : ℝ := max (1 - ε / 2) (1 / 2) with hq₀
  have hq₀_lt : q₀ < 1 := max_lt (by linarith) (by norm_num)
  have hq₀_pos : 0 < q₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hq₀_ge : 1 - ε / 2 ≤ q₀ := le_max_left _ _
  have hanti : StrictAntiOn (songBipartiteValue τ) (Set.Icc q₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun x _ => (hasDerivAt_songBipartiteValue τ x).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_songBipartiteValue τ x).deriv]
    refine hball ?_
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact ⟨q₀, hq₀_pos, hq₀_lt,
    hanti (Set.left_mem_Icc.mpr hq₀_lt.le) (Set.right_mem_Icc.mpr hq₀_lt.le) hq₀_lt⟩

end SongCritical

section SongBipartite

/-- The balanced bipartite graphon `B_q` on `(0, 1]`: cross weight `q` between
`(0, 1/2]` and `(1/2, 1]`, zero inside each half (arXiv:2608.27235, §1.2).
`B_1` is the Turán graphon, the limit of `K_{n/2,n/2}`. -/
noncomputable def bipartiteGraphon (q : ℝ) : Graphon ℝ unitIntervalMeasure :=
  bipartiteGraphonOn unitIntervalMeasure (Set.Ioc 0 (1 / 2)) measurableSet_Ioc q

theorem bipartiteGraphon_isBipartite (q : ℝ) : (bipartiteGraphon q).IsBipartite :=
  bipartiteGraphonOn_isBipartite _ _ _ q

theorem unitIntervalMeasure_real_Ioc_half :
    unitIntervalMeasure.real (Set.Ioc (0 : ℝ) (1 / 2)) = 1 / 2 := by
  have h : Set.Ioc (0 : ℝ) (1 / 2) ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
    rw [Set.inter_eq_left]
    exact Set.Ioc_subset_Ioc_right (by norm_num)
  rw [Measure.real, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ioc, h,
    Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

theorem unitIntervalMeasure_real_Ioc_half_compl :
    unitIntervalMeasure.real (Set.Ioc (0 : ℝ) (1 / 2))ᶜ = 1 / 2 := by
  have h := measureReal_add_measureReal_compl (μ := unitIntervalMeasure)
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) (1 / 2)))
  rw [unitIntervalMeasure_real_Ioc_half, probReal_univ] at h
  linarith

theorem edgeDensity_bipartiteGraphon (q : ℝ) : (bipartiteGraphon q).edgeDensity = q / 2 := by
  unfold bipartiteGraphon
  rw [edgeDensity_bipartiteGraphonOn, unitIntervalMeasure_real_Ioc_half,
    unitIntervalMeasure_real_Ioc_half_compl]
  ring

/-- **Song, Proposition 4.1** (arXiv:2608.27235, Eq. (27)):
`Φ_τ(B_q) = (τ²/2) q (1 − q) + 4 (1 − cos (τ q / 2))`. -/
theorem songTransport_bipartiteGraphon (τ q : ℝ) :
    (bipartiteGraphon q).songTransport τ = songBipartiteValue τ q := by
  have hhalf : Real.sqrt (1 / 2) * Real.sqrt (1 / 2) = 1 / 2 :=
    Real.mul_self_sqrt (by norm_num)
  have hL : 0 ≤ 2 * songL (τ * (q * (1 / 2))) := by
    have := songL_nonneg (τ * (q * (1 / 2))); linarith
  unfold songTransport
  rw [edgeDensity_bipartiteGraphon]
  unfold bipartiteGraphon
  rw [orthoTrace_transportDefectOp_bipartiteGraphonOn _ _ _ _
      (by rw [unitIntervalMeasure_real_Ioc_half]; norm_num)
      (by rw [unitIntervalMeasure_real_Ioc_half_compl]; norm_num),
    unitIntervalMeasure_real_Ioc_half, unitIntervalMeasure_real_Ioc_half_compl, hhalf,
    ENNReal.toReal_ofReal hL, songBipartiteValue_eq,
    show q * (1 / 2) = q / 2 by ring]

/-- The Turán graphon attains `Φ_τ(B_1) = 4 (1 − cos (τ / 2))`. -/
theorem songTransport_bipartiteGraphon_one (τ : ℝ) :
    (bipartiteGraphon 1).songTransport τ = 4 * (1 - Real.cos (τ / 2)) := by
  rw [songTransport_bipartiteGraphon]
  unfold songBipartiteValue
  rw [show τ * 1 / 2 = τ / 2 by ring]; ring

/-- **Song, Proposition 6.2** (arXiv:2608.27235): among bipartite graphons of edge
density `p`, the balanced graphon `B_{2p}` maximises `Φ_τ`. -/
theorem songTransport_le_bipartiteGraphon (τ : ℝ) (W : Graphon ℝ unitIntervalMeasure)
    (hW : W.IsBipartite) :
    W.songTransport τ ≤ (bipartiteGraphon (2 * W.edgeDensity)).songTransport τ := by
  rw [songTransport_bipartiteGraphon, songBipartiteValue_eq,
    show 2 * W.edgeDensity / 2 = W.edgeDensity by ring]
  exact songTransport_le_of_isBipartite τ W hW

/-- A bipartite graphon with `|W| ≤ 1` has edge density at most `1/2` (Mantel). -/
theorem edgeDensity_le_half_of_isBipartite (W : Graphon ℝ unitIntervalMeasure)
    (hW : W.IsBipartite)
    (hbdd : ∀ᵐ p ∂(unitIntervalMeasure.prod unitIntervalMeasure), ‖W.kernel p.1 p.2‖ ≤ 1) :
    W.edgeDensity ≤ 1 / 2 := by
  obtain ⟨X, hX, hbip⟩ := hW
  have hxx : ⟪indicatorConstLp 2 hX (measure_ne_top unitIntervalMeasure X) (1 : ℂ),
      W.op (indicatorConstLp 2 hX (measure_ne_top unitIntervalMeasure X) (1 : ℂ))⟫_ℂ = 0 := by
    rw [W.inner_indicator_op_indicator hX hX]
    refine W.setIntegral_block_eq_zero hX hX ?_
    filter_upwards [hbip] with p hp h1 h2 using hp ⟨fun _ => h2, fun _ => h1⟩
  have hyy : ⟪indicatorConstLp 2 hX.compl (measure_ne_top unitIntervalMeasure Xᶜ) (1 : ℂ),
      W.op (indicatorConstLp 2 hX.compl (measure_ne_top unitIntervalMeasure Xᶜ) (1 : ℂ))⟫_ℂ = 0 := by
    rw [W.inner_indicator_op_indicator hX.compl hX.compl]
    refine W.setIntegral_block_eq_zero hX.compl hX.compl ?_
    filter_upwards [hbip] with p hp h1 h2
      using hp ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  rw [W.edgeDensity_eq_blocks hX, hxx, hyy, W.inner_indicator_op_indicator hX hX.compl]
  have hinner : ∀ᵐ x ∂unitIntervalMeasure, ‖∫ y in Xᶜ, W.kernel x y ∂unitIntervalMeasure‖ ≤ 1 * unitIntervalMeasure.real Xᶜ := by
    filter_upwards [Measure.ae_ae_of_ae_prod hbdd] with x hx
    have := norm_integral_le_of_norm_le_const (μ := unitIntervalMeasure.restrict Xᶜ) (ae_restrict_of_ae hx)
    simpa using this
  have houter : ‖∫ x in X, ∫ y in Xᶜ, W.kernel x y ∂unitIntervalMeasure ∂unitIntervalMeasure‖ ≤ 1 * unitIntervalMeasure.real Xᶜ * unitIntervalMeasure.real X := by
    have := norm_integral_le_of_norm_le_const (μ := unitIntervalMeasure.restrict X) (ae_restrict_of_ae hinner)
    simpa using this
  have hre := (Complex.re_le_norm (∫ x in X, ∫ y in Xᶜ, W.kernel x y ∂unitIntervalMeasure ∂unitIntervalMeasure)).trans houter
  have hsum := measureReal_add_measureReal_compl (μ := unitIntervalMeasure) hX
  rw [probReal_univ] at hsum
  simp only [Complex.zero_re, zero_add]
  nlinarith [sq_nonneg (unitIntervalMeasure.real X - unitIntervalMeasure.real Xᶜ), measureReal_nonneg (μ := unitIntervalMeasure) (s := X),
    measureReal_nonneg (μ := unitIntervalMeasure) (s := Xᶜ)]

/-- **Song, Theorem 6.3** (arXiv:2608.27235), subcritical regime, maximum value.
For `0 ≤ τ ≤ τ_c`, `Φ_τ(W) ≤ 4 (1 − cos (τ / 2)) = Φ_τ(B_1)` for every bipartite
graphon with `|W| ≤ 1`; the bound is attained by the Turán graphon `B_1`
(`songTransport_bipartiteGraphon_one`). -/
theorem songTransport_le_turan {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ songCriticalTime)
    (W : Graphon ℝ unitIntervalMeasure) (hW : W.IsBipartite)
    (hbdd : ∀ᵐ p ∂(unitIntervalMeasure.prod unitIntervalMeasure), ‖W.kernel p.1 p.2‖ ≤ 1) :
    W.songTransport τ ≤ 4 * (1 - Real.cos (τ / 2)) := by
  rw [← songTransport_bipartiteGraphon_one]
  refine (songTransport_le_bipartiteGraphon τ W hW).trans ?_
  rw [songTransport_bipartiteGraphon, songTransport_bipartiteGraphon]
  exact songBipartiteValue_le_one h0 hτ
    (by linarith [edgeDensity_le_half_of_isBipartite W hW hbdd])

/-- **Song, Theorem 6.3** (arXiv:2608.27235), supercritical regime: `B_1` is not a
maximiser.  For every `τ > τ_c` a fractional balanced bipartite graphon `B_q`,
`0 < q < 1`, strictly beats the Turán graphon `B_1`. -/
theorem exists_bipartiteGraphon_songTransport_gt_turan {τ : ℝ} (hτ : songCriticalTime < τ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      (bipartiteGraphon 1).songTransport τ < (bipartiteGraphon q).songTransport τ := by
  obtain ⟨q, hq0, hq1, hlt⟩ := exists_songBipartiteValue_gt_one hτ
  refine ⟨q, hq0, hq1, ?_⟩
  rw [songTransport_bipartiteGraphon, songTransport_bipartiteGraphon]
  exact hlt

end SongBipartite

section SongHomDensity

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The edge density of Song's functional is the homomorphism density of `K₂`. -/
theorem edgeDensity_eq_graphonHomDensity [IsFiniteMeasure μ] (W : Graphon Ω μ) :
    W.edgeDensity = graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W :=
  (edgeDensity_eq W).symm

theorem isUnitValued_bipartiteGraphonOn (X : Set Ω) (hX : MeasurableSet X) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (bipartiteGraphonOn μ X hX q).IsUnitValued := by
  intro x y
  by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;>
    simp [bipartiteGraphonOn, hx, hy, hq0, hq1]

theorem isUnitValued_bipartiteGraphon {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bipartiteGraphon q).IsUnitValued :=
  isUnitValued_bipartiteGraphonOn _ _ hq0 hq1

/-- **Song, Theorem 6.3** (maximum value) for `[0, 1]`-valued graphons: for
`0 ≤ τ ≤ τ_c`, `Φ_τ(W) ≤ Φ_τ(B_1)` for every bipartite `W`. -/
theorem songTransport_le_turan_of_isUnitValued {τ : ℝ} (h0 : 0 ≤ τ)
    (hτ : τ ≤ songCriticalTime) (W : Graphon ℝ unitIntervalMeasure) (hW : W.IsBipartite)
    (hunit : W.IsUnitValued) :
    W.songTransport τ ≤ (bipartiteGraphon 1).songTransport τ := by
  rw [songTransport_bipartiteGraphon_one]
  refine songTransport_le_turan h0 hτ W hW (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨him, hre0, hre1⟩ := hunit p.1 p.2
  rw [← Complex.re_add_im (W.kernel p.1 p.2), him]
  simpa [abs_of_nonneg hre0] using hre1

end SongHomDensity



section SongCriticalBracket

/-- `ψ(τ) = 4 sin(τ/2) − τ > 0` on `(0, π]`. -/
theorem four_sin_half_sub_pos {τ : ℝ} (h0 : 0 < τ) (hπ : τ ≤ Real.pi) :
    0 < 4 * Real.sin (τ / 2) - τ := by
  have h := Real.mul_le_sin (x := τ / 2) (by linarith) (by linarith)
  have hπ4 : Real.pi < 4 := by linarith [Real.pi_lt_d2]
  have hπ0 : 0 < Real.pi := Real.pi_pos
  have h1 : τ / Real.pi ≤ Real.sin (τ / 2) := by
    calc τ / Real.pi = 2 / Real.pi * (τ / 2) := by field_simp
      _ ≤ Real.sin (τ / 2) := h
  have h2 : τ / 4 < τ / Real.pi := div_lt_div_of_pos_left h0 hπ0 hπ4
  linarith

/-- **Global uniqueness of Song's critical time**: `τ_c` is the only positive
solution of `τ = 4 sin(τ/2)`. -/
theorem eq_songCriticalTime_of_pos {τ : ℝ} (h0 : 0 < τ) (h : τ = 4 * Real.sin (τ / 2)) :
    τ = songCriticalTime := by
  have hpi : Real.pi < τ := by
    by_contra hle
    have := four_sin_half_sub_pos h0 (not_lt.mp hle)
    linarith
  have h2 : τ < 2 * Real.pi := by
    by_contra hge
    have := Real.sin_le_one (τ / 2)
    linarith [Real.pi_gt_three, not_lt.mp hge]
  exact (Classical.choose_spec existsUnique_songCriticalTime).2 τ ⟨hpi, h2, h⟩

theorem four_sin_half_sub_pos_at_lower : 0 < 4 * Real.sin ((3.79 : ℝ) / 2) - 3.79 := by
  have hπl := Real.pi_gt_d4
  have hπu := Real.pi_lt_d4
  have hsin : Real.sin ((3.79 : ℝ) / 2) = Real.cos ((3.79 : ℝ) / 2 - Real.pi / 2) :=
    (Real.cos_sub_pi_div_two _).symm
  have hmono : Real.cos (0.32425 : ℝ) ≤ Real.cos ((3.79 : ℝ) / 2 - Real.pi / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hb := Real.sin_bound (x := (0.162125 : ℝ)) (by rw [abs_of_pos] <;> norm_num)
  have hs_le : Real.sin (0.162125 : ℝ)
      ≤ 0.162125 - 0.162125 ^ 3 / 6 + |(0.162125 : ℝ)| ^ 5 / 100 := by
    have := (abs_le.mp hb).2
    linarith
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.162125)] at hs_le
  have hs_nn : 0 ≤ Real.sin (0.162125 : ℝ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hsq : Real.sin (0.162125 : ℝ) ^ 2
      ≤ (0.162125 - 0.162125 ^ 3 / 6 + 0.162125 ^ 5 / 100 : ℝ) ^ 2 :=
    pow_le_pow_left₀ hs_nn hs_le 2
  have hcos : Real.cos (0.32425 : ℝ) = 1 - 2 * Real.sin (0.162125 : ℝ) ^ 2 := by
    have h2 := Real.cos_two_mul (0.162125 : ℝ)
    have h3 := Real.sin_sq_add_cos_sq (0.162125 : ℝ)
    rw [show (2 : ℝ) * 0.162125 = 0.32425 by norm_num] at h2
    linarith
  have hnum : (3.79 : ℝ) < 4 * (1 - 2 * (0.162125 - 0.162125 ^ 3 / 6 + 0.162125 ^ 5 / 100) ^ 2) := by
    norm_num
  rw [hsin]
  linarith

theorem four_sin_half_sub_neg_at_upper : 4 * Real.sin ((3.80 : ℝ) / 2) - 3.80 < 0 := by
  have hπl := Real.pi_gt_d4
  have hπu := Real.pi_lt_d4
  have hsin : Real.sin ((3.80 : ℝ) / 2) = Real.cos ((3.80 : ℝ) / 2 - Real.pi / 2) :=
    (Real.cos_sub_pi_div_two _).symm
  have hmono : Real.cos ((3.80 : ℝ) / 2 - Real.pi / 2) ≤ Real.cos (0.3292 : ℝ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) (by linarith)
  have hb := Real.cos_bound (x := (0.3292 : ℝ)) (by rw [abs_of_pos] <;> norm_num)
  have hc_le : Real.cos (0.3292 : ℝ) ≤ 1 - 0.3292 ^ 2 / 2 + |(0.3292 : ℝ)| ^ 4 * (5 / 96) := by
    have := (abs_le.mp hb).2
    linarith
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 0.3292)] at hc_le
  have hnum : 4 * (1 - 0.3292 ^ 2 / 2 + 0.3292 ^ 4 * (5 / 96) : ℝ) < 3.80 := by norm_num
  rw [hsin]
  linarith

/-- **Numerical bracket for Song's critical time**: `3.79 < τ_c < 3.80`
(`τ_c ≈ 3.79099`). -/
theorem songCriticalTime_bracket : 3.79 < songCriticalTime ∧ songCriticalTime < 3.80 := by
  have hπl := Real.pi_gt_d4
  have hπu := Real.pi_lt_d4
  have hc := songCriticalTime_eq
  have hmem : songCriticalTime ∈ Set.Icc Real.pi (2 * Real.pi) :=
    ⟨pi_lt_songCriticalTime.le, songCriticalTime_lt_two_pi.le⟩
  constructor
  · by_contra hle
    have h := four_sin_half_sub_strictAntiOn.antitoneOn hmem
      (⟨by linarith, by linarith⟩ : (3.79 : ℝ) ∈ Set.Icc Real.pi (2 * Real.pi)) (not_lt.mp hle)
    have hp := four_sin_half_sub_pos_at_lower
    beta_reduce at h
    linarith
  · by_contra hge
    have h := four_sin_half_sub_strictAntiOn.antitoneOn
      (⟨by linarith, by linarith⟩ : (3.80 : ℝ) ∈ Set.Icc Real.pi (2 * Real.pi)) hmem
      (not_lt.mp hge)
    have hp := four_sin_half_sub_neg_at_upper
    beta_reduce at h
    linarith

end SongCriticalBracket

section SongSpectral

/-- Quadratic majorant of `L` at `a`: `L'' = 2 − 2 cos ≤ 4`. -/
theorem songL_le_parabola (a x : ℝ) :
    songL x ≤ songL a + (2 * a - 2 * Real.sin a) * (x - a) + 2 * (x - a) ^ 2 := by
  set g : ℝ → ℝ := fun y =>
    songL a + (2 * a - 2 * Real.sin a) * (y - a) + 2 * (y - a) ^ 2 - songL y with hg
  have hg' : ∀ y, HasDerivAt g ((2 * y + 2 * Real.sin y) - (2 * a + 2 * Real.sin a)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (y - a) ^ 2) (2 * (y - a)) y := by
      have hm := ((hasDerivAt_id' y).sub_const a).mul ((hasDerivAt_id' y).sub_const a)
      have h' : (fun y : ℝ => (y - a) ^ 2) = fun y => (y - a) * (y - a) := by
        funext z; ring
      rw [h']
      exact hm.congr_deriv (by ring)
    have h : HasDerivAt
        (fun y => songL a + (2 * a - 2 * Real.sin a) * (y - a) + 2 * (y - a) ^ 2 - songL y)
        (((2 * a - 2 * Real.sin a) * 1 + 2 * (2 * (y - a))) - (2 * y - 2 * Real.sin y)) y :=
      (((((hasDerivAt_id' y).sub_const a).const_mul (2 * a - 2 * Real.sin a)).const_add
        (songL a)).add (h1.const_mul 2)).sub (hasDerivAt_songL y)
    have he : ((2 * a - 2 * Real.sin a) * 1 + 2 * (2 * (y - a))) - (2 * y - 2 * Real.sin y)
        = (2 * y + 2 * Real.sin y) - (2 * a + 2 * Real.sin a) := by ring
    rw [he] at h
    exact h
  have hmono : Monotone fun y : ℝ => 2 * y + 2 * Real.sin y := by
    refine monotone_of_deriv_nonneg (by fun_prop) ?_
    intro y
    have h : HasDerivAt (fun y : ℝ => 2 * y + 2 * Real.sin y) (2 * 1 + 2 * Real.cos y) y :=
      ((hasDerivAt_id' y).const_mul 2).add ((Real.hasDerivAt_sin y).const_mul 2)
    rw [h.deriv]
    linarith [Real.neg_one_le_cos y]
  have hgcont : Continuous g := by
    rw [hg]; exact (by fun_prop : Continuous fun y : ℝ =>
      songL a + (2 * a - 2 * Real.sin a) * (y - a) + 2 * (y - a) ^ 2).sub continuous_songL
  have hga : g a = 0 := by simp [hg]
  have hnn : 0 ≤ g x := by
    rcases le_total a x with hax | hxa
    · have hmonoOn : MonotoneOn g (Set.Ici a) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici a) hgcont.continuousOn
          (fun y _ => (hg' y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Ici] at hy
        rw [(hg' y).deriv]
        linarith [hmono (le_of_lt hy)]
      have := hmonoOn (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hax) hax
      linarith
    · have hantiOn : AntitoneOn g (Set.Iic a) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic a) hgcont.continuousOn
          (fun y _ => (hg' y).differentiableAt.differentiableWithinAt) ?_
        intro y hy
        rw [interior_Iic] at hy
        rw [(hg' y).deriv]
        linarith [hmono (le_of_lt hy)]
      have := hantiOn (Set.mem_Iic.mpr hxa) (Set.mem_Iic.mpr le_rfl) hxa
      linarith
  have := hnn
  simp only [hg] at this
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A positive operator annihilates every vector on which its quadratic form
vanishes. -/
theorem apply_eq_zero_of_isPositive_of_re_inner_nonpos {X : H →L[ℂ] H} (hX : X.IsPositive)
    {v : H} (hv : (⟪v, X v⟫_ℂ).re ≤ 0) : X v = 0 := by
  have hXs : IsSelfAdjoint X := hX.isSelfAdjoint
  by_contra hne
  set w : H := X v with hw
  have ha : 0 < ‖w‖ ^ 2 := by positivity
  have hc : 0 ≤ (⟪w, X w⟫_ℂ).re := hX.re_inner_nonneg_right w
  have hcross : (⟪v, X w⟫_ℂ).re = ‖w‖ ^ 2 := by
    have hsym : ⟪v, X w⟫_ℂ = ⟪w, w⟫_ℂ :=
      ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hXs) v w).symm
    rw [hsym, inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  set t : ℝ := ‖w‖ ^ 2 / ((⟪w, X w⟫_ℂ).re + 1) with ht
  have hq := hX.re_inner_nonneg_right ((1 : ℂ) • v + ((-t : ℝ) : ℂ) • w)
  have hq' : 0 ≤ (⟪((1 : ℝ) : ℂ) • v + ((-t : ℝ) : ℂ) • w,
      X (((1 : ℝ) : ℂ) • v + ((-t : ℝ) : ℂ) • w)⟫_ℂ).re := by
    simpa using hq
  rw [re_inner_comb_self hXs, hcross] at hq'
  have hden : 0 < (⟪w, X w⟫_ℂ).re + 1 := by linarith
  have htpos : 0 < t := div_pos ha hden
  have hta : t * ((⟪w, X w⟫_ℂ).re + 1) = ‖w‖ ^ 2 := by
    rw [ht]; field_simp
  nlinarith [mul_pos htpos ha, mul_pos htpos htpos, mul_nonneg (mul_pos htpos htpos).le hc]

/-- **Functional calculus on an eigenvector**: if `T v = s v` then
`L(τ T) v = L(τ s) v`. -/
theorem songDefectOp_apply_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {v : H} {s : ℝ} (hv : T v = (s : ℂ) • v) :
    songDefectOp τ T v = ((songL (τ * s) : ℝ) : ℂ) • v := by
  set a : ℝ := τ * s with ha
  set c₁ : ℝ := (2 * a - 2 * Real.sin a) * τ with hc₁
  set c₀ : ℝ := songL a - c₁ * s with hc₀
  have haff : cfc (fun t : ℝ => c₀ + c₁ * t) T = algebraMap ℝ (H →L[ℂ] H) c₀ + c₁ • T := by
    rw [cfc_const_add c₀ (fun t => c₁ * t) T, cfc_const_mul_id c₁ T]
  have hlow : cfc (fun t : ℝ => c₀ + c₁ * t) T ≤ songDefectOp τ T := by
    refine cfc_mono (fun t _ => ?_) (by fun_prop) (continuous_songL.comp (by fun_prop)).continuousOn
    have h := songL_tangent a (τ * t)
    have he : c₀ + c₁ * t = songL a + (2 * a - 2 * Real.sin a) * (τ * t - a) := by
      rw [hc₀, hc₁, ha]; ring
    rw [he]; exact h
  have hquad : cfc (fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2) T
      = (2 * τ ^ 2) • (T - algebraMap ℝ (H →L[ℂ] H) s) ^ 2 := by
    rw [cfc_const_mul (2 * τ ^ 2) (fun t : ℝ => (t - s) ^ 2) T,
      cfc_pow (fun t : ℝ => t - s) 2 T,
      cfc_sub (f := fun t : ℝ => t) (g := fun _ : ℝ => s) (a := T),
      cfc_id' ℝ T, cfc_const s T]
  have hupp : songDefectOp τ T
      ≤ cfc (fun t : ℝ => c₀ + c₁ * t) T + cfc (fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2) T := by
    rw [← cfc_add (a := T) (f := fun t : ℝ => c₀ + c₁ * t)
      (g := fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2)
      (hf := (by fun_prop : Continuous fun t : ℝ => c₀ + c₁ * t).continuousOn)
      (hg := (by fun_prop : Continuous fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2).continuousOn)]
    refine cfc_mono (fun t _ => ?_) (continuous_songL.comp (by fun_prop)).continuousOn
      (by fun_prop : Continuous fun t : ℝ =>
        c₀ + c₁ * t + 2 * τ ^ 2 * (t - s) ^ 2).continuousOn
    have h := songL_le_parabola a (τ * t)
    have he : c₀ + c₁ * t + 2 * τ ^ 2 * (t - s) ^ 2
        = songL a + (2 * a - 2 * Real.sin a) * (τ * t - a) + 2 * (τ * t - a) ^ 2 := by
      rw [hc₀, hc₁, ha]; ring
    rw [he]; exact h
  have hBv : (T - algebraMap ℝ (H →L[ℂ] H) s) v = 0 := by
    rw [sub_apply, hv, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp
  have hYv : cfc (fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2) T v = 0 := by
    have h2 : ((T - algebraMap ℝ (H →L[ℂ] H) s) ^ 2) v
        = (T - algebraMap ℝ (H →L[ℂ] H) s) ((T - algebraMap ℝ (H →L[ℂ] H) s) v) := rfl
    rw [hquad, smul_apply, h2, hBv, map_zero, smul_zero]
  set X : H →L[ℂ] H := songDefectOp τ T - cfc (fun t : ℝ => c₀ + c₁ * t) T with hX
  have hXpos : X.IsPositive := ContinuousLinearMap.le_def.mp hlow
  have hupp' := (ContinuousLinearMap.le_def.mp hupp).re_inner_nonneg_right v
  have hXv : X v = 0 := by
    refine apply_eq_zero_of_isPositive_of_re_inner_nonpos hXpos ?_
    have hrew : (cfc (fun t : ℝ => c₀ + c₁ * t) T
        + cfc (fun t : ℝ => 2 * τ ^ 2 * (t - s) ^ 2) T - songDefectOp τ T) v = -(X v) := by
      rw [hX, sub_apply, add_apply, sub_apply, hYv]; abel
    have hupp'' : 0 ≤ (⟪v, -(X v)⟫_ℂ).re := by rw [← hrew]; exact hupp'
    rw [inner_neg_right, Complex.neg_re] at hupp''
    linarith
  have hfin : songDefectOp τ T v = cfc (fun t : ℝ => c₀ + c₁ * t) T v := by
    have := hXv
    rw [hX, sub_apply, sub_eq_zero] at this
    exact this
  rw [hfin, haff, add_apply, Algebra.algebraMap_eq_smul_one, smul_apply, smul_apply,
    one_apply_eq_self, hv, RCLike.real_smul_eq_coe_smul (K := ℂ) c₀ v,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c₁, smul_smul, ← add_smul]
  congr 1
  rw [hc₀]
  push_cast
  exact sub_add_cancel _ _

/-- `L(τ T)` of a finite-rank diagonal operator `T = ∑ₖ sₖ |vₖ⟩⟨vₖ|`. -/
theorem songDefectOp_apply_of_diagonal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {m : ℕ} {v : Fin m → H} (hv : Orthonormal ℂ v) (s : Fin m → ℝ)
    (hTf : ∀ f, T f = ∑ k, ((s k : ℝ) : ℂ) • ⟪v k, f⟫_ℂ • v k) (f : H) :
    songDefectOp τ T f = ∑ k, ((songL (τ * s k) : ℝ) : ℂ) • ⟪v k, f⟫_ℂ • v k := by
  have hvv := orthonormal_iff_ite.mp hv
  have heig : ∀ k, T (v k) = ((s k : ℝ) : ℂ) • v k := by
    intro k
    rw [hTf, Finset.sum_eq_single k]
    · rw [hvv k k]; simp
    · intro j _ hj
      rw [hvv j k]; simp [hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  set r : H := f - ∑ k, ⟪v k, f⟫_ℂ • v k with hr
  have hrk : ∀ k, ⟪v k, r⟫_ℂ = 0 := by
    intro k
    rw [hr, inner_sub_right, inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_right, hvv k k]; simp
    · intro j _ hj
      rw [inner_smul_right, hvv k j]; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hTr : T r = ((0 : ℝ) : ℂ) • r := by
    rw [hTf]; simp [hrk]
  have hLr : songDefectOp τ T r = 0 := by
    have := songDefectOp_apply_eigenvector hT τ hTr
    simpa using this
  have hf : f = ∑ k, ⟪v k, f⟫_ℂ • v k + r := by rw [hr]; abel
  conv_lhs => rw [hf]
  rw [map_add, map_sum, hLr, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, songDefectOp_apply_eigenvector hT τ (heig k), smul_comm]

/-- **Trace of `L(τ T)` for a finite-rank diagonal operator**:
`Tr L(τ T) = ∑ₖ L(τ sₖ)`. -/
theorem orthoTrace_songDefectOp_of_diagonal {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {m : ℕ} {v : Fin m → H} (hv : Orthonormal ℂ v) (s : Fin m → ℝ)
    (hTf : ∀ f, T f = ∑ k, ((s k : ℝ) : ℂ) • ⟪v k, f⟫_ℂ • v k) :
    orthoTrace (songDefectOp τ T) = ENNReal.ofReal (∑ k, songL (τ * s k)) := by
  have hvv := orthonormal_iff_ite.mp hv
  have hquad : ∀ f : H, (⟪f, songDefectOp τ T f⟫_ℂ).re
      = ∑ k, songL (τ * s k) * ‖⟪v k, f⟫_ℂ‖ ^ 2 := by
    intro f
    rw [songDefectOp_apply_of_diagonal hT τ hv s hTf f, inner_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_smul_right, inner_smul_right, ← inner_conj_symm f (v k), Complex.mul_conj]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  refine le_antisymm (orthoTrace_le fun n e he => ENNReal.ofReal_le_ofReal ?_) ?_
  · simp_rw [hquad]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    have hb : ∑ i, ‖⟪v k, e i⟫_ℂ‖ ^ 2 ≤ 1 := by
      have := he.sum_inner_products_le (x := v k) (s := Finset.univ)
      rw [hv.1 k, one_pow] at this
      simpa only [norm_inner_symm (v k)] using this
    calc songL (τ * s k) * ∑ i, ‖⟪v k, e i⟫_ℂ‖ ^ 2
        ≤ songL (τ * s k) * 1 := mul_le_mul_of_nonneg_left hb (songL_nonneg _)
      _ = songL (τ * s k) := mul_one _
  · refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (le_orthoTrace _ v hv)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hquad, Finset.sum_eq_single i]
    · rw [hvv i i]; simp
    · intro j _ hj
      rw [hvv j i]; simp [hj]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- **Trace of `L(τ T)` for an operator acting as a Hermitian matrix** on the span
of a finite orthonormal family and vanishing on its orthogonal complement:
`Tr L(τ T) = ∑ₖ L(τ λₖ)` over the eigenvalues `λₖ` of the matrix. -/
theorem orthoTrace_songDefectOp_of_matrix {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (τ : ℝ)
    {n : ℕ} {e : Fin n → H} (he : Orthonormal ℂ e) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian)
    (hTf : ∀ f, T f = ∑ i, ∑ j, (M i j * ⟪e j, f⟫_ℂ) • e i) :
    orthoTrace (songDefectOp τ T) = ENNReal.ofReal (∑ k, songL (τ * hM.eigenvalues k)) := by
  have hee := orthonormal_iff_ite.mp he
  set U : Matrix (Fin n) (Fin n) ℂ := HermProj.U hM with hU
  set v : Fin n → H := fun k => ∑ i, U i k • e i with hvdef
  have hMentry : ∀ i j, M i j = ∑ k, U i k * (hM.eigenvalues k : ℂ) * star (U j k) := by
    intro i j
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have h' := congrFun (congrFun h i) j
    rw [Matrix.mul_apply] at h'
    rw [h']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    rfl
  have hinner : ∀ k (f : H), ⟪v k, f⟫_ℂ = ∑ j, star (U j k) * ⟪e j, f⟫_ℂ := by
    intro k f
    simp only [hvdef, sum_inner, inner_smul_left]
    rfl
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro k l
    rw [hinner k (v l)]
    have h1 : ∀ j, ⟪e j, v l⟫_ℂ = U j l := by
      intro j
      simp only [hvdef, inner_sum, inner_smul_right, hee]
      simp
    simp_rw [h1]
    exact HermProj.U_col_orthonormal hM k l
  refine orthoTrace_songDefectOp_of_diagonal hT τ hv hM.eigenvalues fun f => ?_
  rw [hTf f]
  have hR : ∑ k, ((hM.eigenvalues k : ℝ) : ℂ) • ⟪v k, f⟫_ℂ • v k
      = ∑ i, (∑ k, (hM.eigenvalues k : ℂ) * ⟪v k, f⟫_ℂ * U i k) • e i := by
    simp only [hvdef, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc]
  rw [hR]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [hinner, hMentry, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end SongSpectral

section SongFiniteGraph

variable {n : ℕ} [NeZero n]

theorem measurableSet_unitCell (i : Fin n) : MeasurableSet (unitCellIndex n ⁻¹' {i}) :=
  measurable_unitCellIndex (measurableSet_singleton i)

/-- The indicator of the `i`-th uniform cell of `(0, 1]`, as an element of `L²`. -/
noncomputable def unitCellLp (i : Fin n) : Lp ℂ 2 unitIntervalMeasure :=
  indicatorConstLp 2 (measurableSet_unitCell i) (measure_ne_top _ _) (1 : ℂ)

theorem inner_unitCellLp (i j : Fin n) :
    ⟪unitCellLp i, unitCellLp j⟫_ℂ = if i = j then ((1 / (n : ℝ) : ℝ) : ℂ) else 0 := by
  unfold unitCellLp
  rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one (measurableSet_unitCell i)
    (measurableSet_unitCell j)]
  by_cases hij : i = j
  · subst hij
    rw [Set.inter_self, unitIntervalMeasure_real_unitCell]; simp
  · have hempty : unitCellIndex n ⁻¹' {i} ∩ unitCellIndex n ⁻¹' {j} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2
      exact hij (h1.symm.trans h2)
    rw [hempty]; simp [hij]

/-- The orthonormal family of normalised cell indicators `√n · 1_{cell i}`. -/
noncomputable def unitCellVec (i : Fin n) : Lp ℂ 2 unitIntervalMeasure :=
  ((Real.sqrt n : ℝ) : ℂ) • unitCellLp i

theorem orthonormal_unitCellVec : Orthonormal ℂ (unitCellVec (n := n)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  rw [orthonormal_iff_ite]
  intro i j
  unfold unitCellVec
  rw [inner_smul_left, inner_smul_right, inner_unitCellLp, Complex.conj_ofReal]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    norm_cast
    rw [← mul_assoc, Real.mul_self_sqrt hn.le]
    field_simp
  · simp [hij]

theorem Lp_coeFn_finset_sum {ι : Type*} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (g : ι → Lp ℂ 2 μ) (s : Finset ι) :
    ⇑(∑ i ∈ s, g i) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℂ 2 μ
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x hx hs
      rw [hx, Pi.add_apply, hs, Finset.sum_insert ha]

theorem stepGraphon_opFun (G : WeightedGraph (Fin n)) (f : Lp ℂ 2 unitIntervalMeasure)
    (x : ℝ) :
    (stepGraphon G).opFun f x
      = ∑ j, G.adj (unitCellIndex n x) j
          * ∫ y in unitCellIndex n ⁻¹' {j}, f y ∂unitIntervalMeasure := by
  have hf_int : Integrable (f : ℝ → ℂ) unitIntervalMeasure :=
    (Lp.memLp f).integrable one_le_two
  unfold Graphon.opFun
  have hfun : (fun y => (stepGraphon G).kernel x y * f y)
      = fun y => ∑ j, G.adj (unitCellIndex n x) j
          * (unitCellIndex n ⁻¹' {j}).indicator (f : ℝ → ℂ) y := by
    funext y
    rw [stepGraphon_kernel, Finset.sum_eq_single (unitCellIndex n y)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro j _ hj
      rw [Set.indicator_of_notMem (by simpa using Ne.symm hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hfun, integral_finsetSum _ fun j _ =>
    (hf_int.indicator (measurableSet_unitCell j)).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_indicator (measurableSet_unitCell j)]

/-- The operator of a step graphon in the cell-indicator basis. -/
theorem stepGraphon_op (G : WeightedGraph (Fin n)) (f : Lp ℂ 2 unitIntervalMeasure) :
    (stepGraphon G).op f
      = ∑ i, (∑ j, G.adj i j * ⟪unitCellLp j, f⟫_ℂ) • unitCellLp i := by
  apply Lp.ext
  have hsmul : ∀ᵐ x ∂unitIntervalMeasure, ∀ i : Fin n,
      ((∑ j, G.adj i j * ⟪unitCellLp j, f⟫_ℂ) • unitCellLp i : Lp ℂ 2 unitIntervalMeasure) x
        = (∑ j, G.adj i j * ⟪unitCellLp j, f⟫_ℂ)
            * (unitCellIndex n ⁻¹' {i}).indicator (fun _ => (1 : ℂ)) x := by
    refine ae_all_iff.mpr fun i => ?_
    filter_upwards [Lp.coeFn_smul (∑ j, G.adj i j * ⟪unitCellLp j, f⟫_ℂ) (unitCellLp i),
      (indicatorConstLp_coeFn (p := 2) (μ := unitIntervalMeasure)
        (hs := measurableSet_unitCell i) (hμs := measure_ne_top _ _) (c := (1 : ℂ)))]
      with x h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul]
    congr 1
  filter_upwards [(stepGraphon G).op_coeFn f,
    Lp_coeFn_finset_sum (fun i => (∑ j, G.adj i j * ⟪unitCellLp j, f⟫_ℂ) • unitCellLp i)
      Finset.univ, hsmul] with x h1 h2 h3
  have hR : ∀ b : Fin n → ℂ,
      ∑ i, b i * (unitCellIndex n ⁻¹' {i}).indicator (fun _ => (1 : ℂ)) x
        = b (unitCellIndex n x) := by
    intro b
    rw [Finset.sum_eq_single (unitCellIndex n x)]
    · rw [Set.indicator_of_mem (by simp), mul_one]
    · intro i _ hi
      rw [Set.indicator_of_notMem
        (show x ∉ unitCellIndex n ⁻¹' {i} from fun h => hi (Set.mem_singleton_iff.mp h).symm),
        mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, stepGraphon_opFun]
  simp_rw [h3]
  rw [hR]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold unitCellLp
  rw [L2.inner_indicatorConstLp_one]

omit [NeZero n] in
theorem isHermitian_scaledAdj (G : WeightedGraph (Fin n)) :
    ((1 / (n : ℂ)) • G.adj).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, G.herm.eq]
  simp

/-- The step-graphon operator acts as the matrix `A / n` on the normalised cell
indicators and vanishes on their orthogonal complement. -/
theorem stepGraphon_op_unitCellVec (G : WeightedGraph (Fin n))
    (f : Lp ℂ 2 unitIntervalMeasure) :
    (stepGraphon G).op f
      = ∑ i, ∑ j, (((1 / (n : ℂ)) • G.adj) i j * ⟪unitCellVec j, f⟫_ℂ) • unitCellVec i := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hsq : ((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ) = (n : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hn.le]; simp
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [stepGraphon_op]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold unitCellVec
  rw [inner_smul_left, Complex.conj_ofReal, smul_smul, Matrix.smul_apply, smul_eq_mul]
  congr 1
  calc G.adj i j * ⟪unitCellLp j, f⟫_ℂ
      = G.adj i j * ⟪unitCellLp j, f⟫_ℂ
          * ((((Real.sqrt n : ℝ) : ℂ) * ((Real.sqrt n : ℝ) : ℂ)) / (n : ℂ)) := by
        rw [hsq, div_self hn0, mul_one]
    _ = _ := by ring

end SongFiniteGraph

section HermitianSums

variable {I : Type v} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} (hM : M.IsHermitian)

/-- `∑ₖ λₖ² = ∑ᵢⱼ |Mᵢⱼ|²` for the eigenvalues of a Hermitian matrix. -/
theorem sum_eigenvalues_sq_eq_sum_norm_sq :
    ∑ k, hM.eigenvalues k ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  set U : Matrix I I ℂ := HermProj.U hM with hU
  set D : Matrix I I ℂ := Matrix.diagonal (fun k => (hM.eigenvalues k : ℂ)) with hD
  have hspec : M = U * D * Uᴴ := by
    have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [hU, hD, HermProj.U, ← Matrix.star_eq_conjTranspose,
      show (fun k => (hM.eigenvalues k : ℂ)) = RCLike.ofReal ∘ hM.eigenvalues from rfl]
    exact h
  have hUU : Uᴴ * U = 1 := HermProj.conjTranspose_mul_U hM
  have hMM : M * M = U * (D * D) * Uᴴ := by
    conv_lhs => rw [hspec]
    calc U * D * Uᴴ * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one, Matrix.mul_assoc U D D]
  have htr : (M * M).trace = ∑ k, ((hM.eigenvalues k ^ 2 : ℝ) : ℂ) := by
    rw [hMM, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hD, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  have htr' : (M * M).trace = ∑ i, ∑ j, ((‖M i j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hM.apply j i, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h := htr.symm.trans htr'
  exact_mod_cast h

/-- `∑ₖ cos(τ λₖ) = Re Tr exp(−iτ M)` for a Hermitian matrix `M`. -/
theorem sum_cos_eigenvalues_eq_re_trace_exp (τ : ℝ) :
    ∑ k, Real.cos (τ * hM.eigenvalues k)
      = (Matrix.trace (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • M))).re := by
  have htr : Matrix.trace (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • M))
      = ∑ k, Complex.exp (-(Complex.I * (τ : ℂ)) * (hM.eigenvalues k : ℂ)) := by
    change ∑ u, HermProj.evolve hM τ u u = _
    simp_rw [HermProj.evolve_eq_U_sum hM τ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcol := HermProj.U_col_orthonormal hM k k
    simp only [↓reduceIte] at hcol
    calc ∑ u, HermProj.U hM u k
          * Complex.exp (-(Complex.I * (τ : ℂ)) * (hM.eigenvalues k : ℂ))
          * star (HermProj.U hM u k)
        = Complex.exp (-(Complex.I * (τ : ℂ)) * (hM.eigenvalues k : ℂ))
            * ∑ u, star (HermProj.U hM u k) * HermProj.U hM u k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          ring
      _ = _ := by rw [hcol, mul_one]
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.exp_re]
  simp [Real.cos_neg]

end HermitianSums

section SongFiniteTransport

variable {n : ℕ} [NeZero n]

/-- The defect trace of a step graphon is the sum of `L(τ λ)` over the eigenvalues of
`A / n`. -/
theorem orthoTrace_transportDefectOp_stepGraphon (G : WeightedGraph (Fin n)) (τ : ℝ) :
    orthoTrace ((stepGraphon G).transportDefectOp τ)
      = ENNReal.ofReal (∑ k, songL (τ * (isHermitian_scaledAdj G).eigenvalues k)) :=
  orthoTrace_songDefectOp_of_matrix (stepGraphon G).op_isSelfAdjoint τ orthonormal_unitCellVec
    (isHermitian_scaledAdj G) (stepGraphon_op_unitCellVec G)

theorem edgeDensity_stepGraphon (G : WeightedGraph (Fin n)) :
    (stepGraphon G).edgeDensity = (∑ i, ∑ j, (G.adj i j).re) / (n : ℝ) ^ 2 := by
  rw [edgeDensity_eq_graphonHomDensity, graphonHomDensity, orderedEdges_top_two]
  simp only [Finset.prod_singleton, stepGraphon_kernel]
  rw [integral_comp_unitCellIndex (n := n) (k := 2) (fun h => (G.adj (h 0) (h 1)).re)]
  congr 1
  exact (Fintype.sum_equiv (finTwoArrowEquiv (Fin n)) (fun h => (G.adj (h 0) (h 1)).re)
    (fun p => (G.adj p.1 p.2).re) (fun _ => rfl)).trans (Fintype.sum_prod_type _)

/-- **Song's Proposition 3.1 for step graphons**: for a weighted graph `G` on `n`
vertices,
`Φ_τ(W_G) = τ² (t(K₂, W_G) − ∫∫ |W_G|²) + 2 Re Tr (1 − exp(−i (τ/n) A))`. -/
theorem songTransport_stepGraphon (G : WeightedGraph (Fin n)) (τ : ℝ) :
    (stepGraphon G).songTransport τ
      = τ ^ 2 * ((stepGraphon G).edgeDensity - (∑ i, ∑ j, ‖G.adj i j‖ ^ 2) / (n : ℝ) ^ 2)
        + 2 * ((n : ℝ) - (Matrix.trace (G.evolve (τ / n))).re) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  set hM := isHermitian_scaledAdj G with hMdef
  have hsum : ∑ k, songL (τ * hM.eigenvalues k)
      = τ ^ 2 * ∑ k, hM.eigenvalues k ^ 2
        - 2 * ((n : ℝ) - ∑ k, Real.cos (τ * hM.eigenvalues k)) := by
    have h1 : ∀ k, songL (τ * hM.eigenvalues k)
        = τ ^ 2 * hM.eigenvalues k ^ 2 - 2 + 2 * Real.cos (τ * hM.eigenvalues k) := by
      intro k; unfold songL; ring
    simp_rw [h1]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul]
    ring
  have hsq : ∑ k, hM.eigenvalues k ^ 2 = (∑ i, ∑ j, ‖G.adj i j‖ ^ 2) / (n : ℝ) ^ 2 := by
    rw [sum_eigenvalues_sq_eq_sum_norm_sq hM, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow]
    have : ‖(1 / (n : ℂ))‖ = 1 / (n : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [this]
    field_simp
  have hcos : ∑ k, Real.cos (τ * hM.eigenvalues k) = (Matrix.trace (G.evolve (τ / n))).re := by
    rw [sum_cos_eigenvalues_eq_re_trace_exp hM τ]
    congr 2
    unfold WeightedGraph.evolve
    rw [smul_smul]
    congr 2
    push_cast
    field_simp
  have hnn : 0 ≤ ∑ k, songL (τ * hM.eigenvalues k) :=
    Finset.sum_nonneg fun _ _ => songL_nonneg _
  unfold songTransport
  rw [orthoTrace_transportDefectOp_stepGraphon, ENNReal.toReal_ofReal hnn, hsum, hsq, hcos]
  ring

/-- **Song, Eq. (15)**: for a simple graph the defect term vanishes and
`Φ_τ(W_G) = 2 Re Tr (1 − exp(−i (τ/n) A_G))`, twice the total non-return amplitude
of the quantum walk on `G` at time `τ / n`. -/
theorem songTransport_stepGraphonOfSimpleGraph (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] (τ : ℝ) :
    (stepGraphonOfSimpleGraph G).songTransport τ
      = 2 * ((n : ℝ)
          - (Matrix.trace ((Graphplay.SimpleGraph.toWeighted G).evolve (τ / n))).re) := by
  unfold stepGraphonOfSimpleGraph
  rw [songTransport_stepGraphon, edgeDensity_stepGraphon]
  have h : ∀ i j, ((Graphplay.SimpleGraph.toWeighted G).adj i j).re
      = ‖(Graphplay.SimpleGraph.toWeighted G).adj i j‖ ^ 2 := by
    intro i j
    by_cases hij : G.Adj i j <;>
      simp [Graphplay.SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply, hij]
  simp_rw [h]
  ring

/-- **Finite-graph bipartite spectral transport bound** (Song,
arXiv:2608.27235).  For a bipartite graph `G` on `n` vertices and scaled time
`0 ≤ τ ≤ τ_c`, the continuous-time quantum walk at time `τ / n` satisfies
`2 Re Tr (1 − exp(−i (τ/n) A_G)) ≤ 4 (1 − cos (τ / 2))`. -/
theorem simpleGraph_transport_le_turan (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Set (Fin n)) (hS : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S))
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ songCriticalTime) :
    2 * ((n : ℝ) - (Matrix.trace ((Graphplay.SimpleGraph.toWeighted G).evolve (τ / n))).re)
      ≤ 4 * (1 - Real.cos (τ / 2)) := by
  have hbip : (stepGraphonOfSimpleGraph G).IsBipartite := by
    refine ⟨unitCellIndex n ⁻¹' S, measurable_unitCellIndex (Set.toFinite S).measurableSet,
      Filter.Eventually.of_forall fun p hp => ?_⟩
    rw [stepGraphonOfSimpleGraph_kernel]
    by_cases hadj : G.Adj (unitCellIndex n p.1) (unitCellIndex n p.2)
    · exact absurd (hp.mp) (fun h => by
        have := hS _ _ hadj
        by_cases h1 : unitCellIndex n p.1 ∈ S
        · exact (this.mp h1) (h h1)
        · exact h1 (hp.mpr (by_contra fun h2 => h1 (this.mpr h2))))
    · simp [hadj]
  rw [← songTransport_stepGraphonOfSimpleGraph, ← songTransport_bipartiteGraphon_one]
  exact songTransport_le_turan_of_isUnitValued h0 hτ _ hbip
    (isUnitValued_stepGraphonOfSimpleGraph G)

/-- The same bound for the walk's return amplitudes: for bipartite `G` and
`0 ≤ τ ≤ τ_c`, `∑ᵤ (1 − Re U(τ/n)ᵤᵤ) ≤ 2 (1 − cos (τ / 2))`. -/
theorem simpleGraph_sum_one_sub_re_return_le (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Set (Fin n)) (hS : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S))
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ songCriticalTime) :
    ∑ u, (1 - ((Graphplay.SimpleGraph.toWeighted G).evolve (τ / n) u u).re)
      ≤ 2 * (1 - Real.cos (τ / 2)) := by
  have h := simpleGraph_transport_le_turan G S hS h0 hτ
  rw [Matrix.trace, Complex.re_sum] at h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul, mul_one, Matrix.diag_apply] at h ⊢
  linarith

/-- The two closed forms of `Φ_τ(B_q)`: the defect term plus the transport of the
two-cell quotient `bipartiteQuotient q`. -/
theorem songTransport_bipartiteGraphon_eq_quotient (τ q : ℝ) :
    (bipartiteGraphon q).songTransport τ
      = τ ^ 2 / 2 * (q * (1 - q))
        + 2 * ((1 : Matrix (Fin 2) (Fin 2) ℂ)
            - NormedSpace.exp (-(Complex.I * (τ : ℂ)) • bipartiteQuotient q)).trace.re := by
  rw [songTransport_bipartiteGraphon, bipartiteQuotient_transport]
  unfold songBipartiteValue
  rw [show q * τ / 2 = τ * q / 2 by ring]

end SongFiniteTransport

section SongUniqueDensity

theorem sin_sub_sin_lt {a b : ℝ} (hab : b < a) : Real.sin a - Real.sin b < a - b := by
  set h : ℝ := (a - b) / 2 with hh
  have hpos : 0 < h := by rw [hh]; linarith
  have habs : |Real.sin h| < h := by
    rw [abs_lt]
    refine ⟨?_, Real.sin_lt hpos⟩
    rcases le_or_gt h 1 with h1 | h1
    · have := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_gt_three])
      linarith
    · linarith [Real.neg_one_le_sin h]
  have hid : Real.sin a - Real.sin b = 2 * Real.sin h * Real.cos ((a + b) / 2) := by
    rw [Real.sin_sub_sin, hh]
  have hprod : Real.sin h * Real.cos ((a + b) / 2) ≤ |Real.sin h| := by
    calc Real.sin h * Real.cos ((a + b) / 2) ≤ |Real.sin h * Real.cos ((a + b) / 2)| :=
          le_abs_self _
      _ = |Real.sin h| * |Real.cos ((a + b) / 2)| := abs_mul _ _
      _ ≤ |Real.sin h| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.sin h| := mul_one _
  rw [hid]
  have : a - b = 2 * h := by rw [hh]; ring
  nlinarith

/-- For `0 < τ ≤ τ_c`, the Turán weight `q = 1` is the **unique** maximiser of
`q ↦ Φ_τ(B_q)` on `q ≤ 1`. -/
theorem songBipartiteValue_lt_one {τ : ℝ} (h0 : 0 < τ) (hτ : τ ≤ songCriticalTime)
    {q : ℝ} (hq : q < 1) : songBipartiteValue τ q < songBipartiteValue τ 1 := by
  have hψ := four_sin_half_sub_nonneg_of_le_critical h0.le hτ
  have hmono : StrictMonoOn (songBipartiteValue τ) (Set.Iic 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 1)
      (fun x _ => (hasDerivAt_songBipartiteValue τ x).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Iic] at hx
    have hx' : x < 1 := hx
    rw [(hasDerivAt_songBipartiteValue τ x).deriv]
    have hlt : τ * x / 2 < τ / 2 := by nlinarith
    have hs := sin_sub_sin_lt hlt
    have h3 : 0 ≤ τ / 2 * (4 * Real.sin (τ / 2) - τ) := mul_nonneg (by linarith) hψ
    nlinarith [mul_pos h0 (sub_pos.mpr hs)]
  exact hmono (Set.mem_Iic.mpr hq.le) (Set.mem_Iic.mpr le_rfl) hq

/-- **Density rigidity of maximisers** (Song, Theorem 6.3): for `0 < τ ≤ τ_c`, a
bipartite graphon with `|W| ≤ 1` attaining the maximum `4 (1 − cos (τ / 2))` of
`Φ_τ` has edge density exactly `1/2`. -/
theorem edgeDensity_eq_half_of_songTransport_eq_turan {τ : ℝ} (h0 : 0 < τ)
    (hτ : τ ≤ songCriticalTime) (W : Graphon ℝ unitIntervalMeasure) (hW : W.IsBipartite)
    (hbdd : ∀ᵐ p ∂(unitIntervalMeasure.prod unitIntervalMeasure), ‖W.kernel p.1 p.2‖ ≤ 1)
    (hmax : W.songTransport τ = 4 * (1 - Real.cos (τ / 2))) :
    W.edgeDensity = 1 / 2 := by
  have hle := edgeDensity_le_half_of_isBipartite W hW hbdd
  by_contra hne
  have hlt : 2 * W.edgeDensity < 1 := by
    rcases lt_or_eq_of_le hle with h | h
    · linarith
    · exact absurd h hne
  have h1 := songTransport_le_bipartiteGraphon τ W hW
  rw [songTransport_bipartiteGraphon] at h1
  have h2 := songBipartiteValue_lt_one h0 hτ hlt
  rw [← songTransport_bipartiteGraphon τ 1, songTransport_bipartiteGraphon_one] at h2
  linarith

end SongUniqueDensity



variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- If every rectangle integral of a real kernel `D` is bounded by `c` in absolute value,
so is its bilinear form against any pair of `[0, 1]`-valued test functions. -/
theorem abs_integral_mul_mul_le_of_rect [IsFiniteMeasure μ] {D : Ω → Ω → ℝ} {c : ℝ}
    (hDm : Measurable fun z : Ω × Ω => D z.1 z.2)
    (hDi : Integrable (fun z : Ω × Ω => D z.1 z.2) (μ.prod μ))
    (hrect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      |∫ s in S, ∫ t in T, D s t ∂μ ∂μ| ≤ c)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∫ s, ∫ t, D s t * f s * g t ∂μ ∂μ| ≤ c := by
  have hres : ∀ {G : Ω × Ω → ℝ}, Integrable G (μ.prod μ) → ∀ S T : Set Ω,
      Integrable G ((μ.restrict S).prod (μ.restrict T)) := fun hG S T => by
    rw [Measure.prod_restrict]; exact hG.integrableOn
  have hres' : ∀ {G : Ω × Ω → ℝ}, Integrable G (μ.prod μ) → ∀ S : Set Ω,
      Integrable G ((μ.restrict S).prod μ) := fun hG S => by
    simpa using hres hG S Set.univ
  have hA : ∀ S : Set Ω, MeasurableSet S →
      |∫ t, (∫ s in S, D s t ∂μ) * g t ∂μ| ≤ c := by
    intro S hS
    refine abs_integral_mul_le_of_setIntegral_le (hres' hDi S).integral_prod_right
      (hDm.stronglyMeasurable.integral_prod_left (μ := μ.restrict S)).measurable
      hg hg0 hg1 fun T hT => ?_
    rw [← integral_integral_swap (f := fun s t => D s t) (hres hDi S T)]
    exact hrect S T hS hT
  have hDg : Integrable (fun z : Ω × Ω => D z.1 z.2 * g z.2) (μ.prod μ) := by
    refine hDi.norm.mono' (hDm.mul (hg.comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg0 z.2)]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg1 z.2)
  have hφm : Measurable fun s => ∫ t, D s t * g t ∂μ :=
    ((hDm.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right
      (f := fun s t => D s t * g t) (ν := μ)).measurable
  have hinner : ∀ s, ∫ t, D s t * f s * g t ∂μ = (∫ t, D s t * g t ∂μ) * f s := fun s => by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  simp only [hinner]
  refine abs_integral_mul_le_of_setIntegral_le hDg.integral_prod_left hφm hf hf0 hf1 fun S hS => ?_
  have hswap : ∫ s in S, (∫ t, D s t * g t ∂μ) ∂μ = ∫ t, (∫ s in S, D s t ∂μ) * g t ∂μ := by
    rw [integral_integral_swap (f := fun s t => D s t * g t) (hres' hDg S)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => integral_mul_const _ _)
  rw [hswap]
  exact hA S hS

/-- The real part of a rotated iterated integral. -/
private theorem integral_integral_re_const_mul {ν₁ ν₂ : Measure Ω} [SFinite ν₁] [SFinite ν₂]
    (θ : ℂ) {G : Ω × Ω → ℂ} (hG : Integrable G (ν₁.prod ν₂)) :
    ∫ x, ∫ y, (θ * G (x, y)).re ∂ν₂ ∂ν₁ = (θ * ∫ x, ∫ y, G (x, y) ∂ν₂ ∂ν₁).re := by
  have hG' : Integrable (fun p => θ * G p) (ν₁.prod ν₂) := hG.const_mul θ
  rw [← integral_prod G hG, ← integral_const_mul,
    ← integral_prod (fun p : Ω × Ω => (θ * G p).re) hG'.re]
  exact Complex.reCLM.integral_comp_comm hG'

theorem norm_integral_unit_real_le' [IsFiniteMeasure μ]
    {D : Ω → Ω → ℂ} {B₀ C : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C)
    (hD_meas : Measurable (Function.uncurry D))
    (hD_bdd : ∀ x y, ‖D x y‖ ≤ B₀)
    (hD_rect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ ≤ C)
    {u v : Ω → ℝ} (hu_meas : Measurable u) (hv_meas : Measurable v)
    (hu01 : ∀ x, 0 ≤ u x ∧ u x ≤ 1) (hv01 : ∀ y, 0 ≤ v y ∧ v y ≤ 1) :
    ‖∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ‖ ≤ C := by
  set z : ℂ := ∫ x, ∫ y, D x y * (u x : ℂ) * (v y : ℂ) ∂μ ∂μ with hz
  rcases eq_or_ne z 0 with h0 | h0
  · rw [h0, norm_zero]; exact hC
  have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h0).ne'
  set θ : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ) with hθ
  have hθn : ‖θ‖ = 1 := by
    rw [hθ, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm,
      div_self (norm_pos_iff.mpr h0).ne']
  have hθz : θ * z = (‖z‖ : ℂ) := by
    rw [hθ, div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_assoc, div_self hzn, mul_one]
  have hDi : Integrable (Function.uncurry D) (μ.prod μ) :=
    Integrable.of_bound hD_meas.aestronglyMeasurable B₀
      (Filter.Eventually.of_forall fun p => hD_bdd p.1 p.2)
  have hG_meas : Measurable fun p : Ω × Ω => D p.1 p.2 * (u p.1 : ℂ) * (v p.2 : ℂ) :=
    (hD_meas.mul (Complex.measurable_ofReal.comp (hu_meas.comp measurable_fst))).mul
      (Complex.measurable_ofReal.comp (hv_meas.comp measurable_snd))
  have hGi : Integrable (fun p : Ω × Ω => D p.1 p.2 * (u p.1 : ℂ) * (v p.2 : ℂ)) (μ.prod μ) := by
    refine Integrable.of_bound hG_meas.aestronglyMeasurable B₀
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (hu01 p.1).1, abs_of_nonneg (hv01 p.2).1]
    calc ‖D p.1 p.2‖ * u p.1 * v p.2 ≤ B₀ * 1 * 1 :=
          mul_le_mul (mul_le_mul (hD_bdd _ _) (hu01 p.1).2 (hu01 p.1).1 hB₀) (hv01 p.2).2
            (hv01 p.2).1 (by positivity)
      _ = B₀ := by ring
  have hrect : ∀ S T : Set Ω, MeasurableSet S → MeasurableSet T →
      |∫ s in S, ∫ t in T, (θ * D s t).re ∂μ ∂μ| ≤ C := by
    intro S T hS hT
    have hres : Integrable (Function.uncurry D) ((μ.restrict S).prod (μ.restrict T)) := by
      rw [Measure.prod_restrict]; exact hDi.integrableOn
    have h := integral_integral_re_const_mul θ hres
    simp only [Function.uncurry_apply_pair] at h
    rw [h]
    calc |(θ * ∫ x in S, ∫ y in T, D x y ∂μ ∂μ).re|
        ≤ ‖θ * ∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ := Complex.abs_re_le_norm _
      _ = ‖∫ x in S, ∫ y in T, D x y ∂μ ∂μ‖ := by rw [norm_mul, hθn, one_mul]
      _ ≤ C := hD_rect S T hS hT
  have hreal := abs_integral_mul_mul_le_of_rect (μ := μ) (D := fun s t => (θ * D s t).re)
    (Complex.measurable_re.comp (measurable_const.mul hD_meas)) (hDi.const_mul θ).re hrect
    hu_meas hv_meas (fun x => (hu01 x).1) (fun x => (hu01 x).2) (fun y => (hv01 y).1)
    (fun y => (hv01 y).2)
  have hpt : ∀ x y, (θ * D x y).re * u x * v y
      = (θ * (D x y * (u x : ℂ) * (v y : ℂ))).re := by
    intro x y
    rw [show θ * (D x y * (u x : ℂ) * (v y : ℂ)) = θ * D x y * ((u x * v y : ℝ) : ℂ) by
      push_cast; ring, Complex.re_mul_ofReal]
    ring
  have hval : ∫ s, ∫ t, (θ * D s t).re * u s * v t ∂μ ∂μ = ‖z‖ := by
    simp_rw [hpt]
    rw [integral_integral_re_const_mul θ hGi, ← hz, hθz, Complex.ofReal_re]
  rw [hval] at hreal
  exact (le_abs_self _).trans hreal

theorem abs_integral_kernel_sub_mul_mul_le_cutNormDiff' [IsFiniteMeasure μ] (W U : Graphon Ω μ)
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) :
    |∫ s, ∫ t, ((W.kernel s t).re - (U.kernel s t).re) * f s * g t ∂μ ∂μ|
      ≤ cutNormDiff W U := by
  set D : Ω → Ω → ℝ := fun s t => (W.kernel s t).re - (U.kernel s t).re with hD
  have hDi : Integrable (fun z : Ω × Ω => D z.1 z.2) (μ.prod μ) :=
    W.integrable_kernel_re.sub U.integrable_kernel_re
  have hcx : Integrable (fun z : Ω × Ω => W.kernel z.1 z.2 - U.kernel z.1 z.2) (μ.prod μ) :=
    (Graphplay.ForMathlib.kernel_integrable W.measurable.aestronglyMeasurable W.bounded).sub
      (Graphplay.ForMathlib.kernel_integrable U.measurable.aestronglyMeasurable U.bounded)
  refine abs_integral_mul_mul_le_of_rect (W.measurable_kernel_re.sub U.measurable_kernel_re)
    hDi (fun S T hS hT => ?_) hf hg hf0 hf1 hg0 hg1
  have e1 : ∫ z in S ×ˢ T, D z.1 z.2 ∂μ.prod μ = ∫ s in S, ∫ t in T, D s t ∂μ ∂μ :=
    setIntegral_prod (fun z : Ω × Ω => D z.1 z.2) hDi.integrableOn
  have e2 : ∫ z in S ×ˢ T, (W.kernel z.1 z.2 - U.kernel z.1 z.2) ∂μ.prod μ
      = ∫ s in S, ∫ t in T, (W.kernel s t - U.kernel s t) ∂μ ∂μ :=
    setIntegral_prod (fun z : Ω × Ω => W.kernel z.1 z.2 - U.kernel z.1 z.2) hcx.integrableOn
  have e3 : ∫ z in S ×ˢ T, D z.1 z.2 ∂μ.prod μ
      = (∫ z in S ×ˢ T, (W.kernel z.1 z.2 - U.kernel z.1 z.2) ∂μ.prod μ).re := by
    have := Complex.reCLM.integral_comp_comm (μ := (μ.prod μ).restrict (S ×ˢ T))
      hcx.integrableOn
    simpa [hD, Complex.sub_re] using this
  rw [← e1, e3, e2]
  exact (Complex.abs_re_le_norm _).trans (norm_setIntegral_sub_le_cutNormDiff W U hS hT)


section EquitableProximity

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {I : Type v} [Fintype I] [DecidableEq I]

/-- **Exact intertwining**, in operator form: for an equitable partition `P` of `W` with
cell-uniform isometry `B : ℂ^I → L²(μ)` and symmetric quotient `Q`, `T_W B = B Q`. -/
theorem op_comp_cellUniformIsometry [IsFiniteMeasure μ] {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W) :
    W.op ∘L P.cellUniformIsometry.toContinuousLinearMap
      = P.cellUniformIsometry.toContinuousLinearMap
          ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) P.symmQuotient :=
  ContinuousLinearMap.ext fun v => op_restrict_eq_quotient P v

/-- The evolution of an equitable graphon intertwines with the finite quotient walk:
`exp(-i t T_W) B = B exp(-i t Q)`. -/
theorem evolve_comp_cellUniformIsometry [IsFiniteMeasure μ] {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W) (t : ℝ) :
    W.evolve t ∘L P.cellUniformIsometry.toContinuousLinearMap
      = P.cellUniformIsometry.toContinuousLinearMap
          ∘L Matrix.toEuclideanCLM (𝕜 := ℂ)
            (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)) :=
  ContinuousLinearMap.ext fun v => evolve_restrict_eq_finite_evolve P t v

/-- **Approximate intertwining from operator proximity.**  If `P` is an equitable partition
of `W`, with cell-uniform isometry `B` and symmetric quotient `Q`, then every graphon `U`
satisfies `‖T_U B - B Q‖ ≤ ‖T_U - T_W‖`: the cells of `W` are `ε`-equitable for `U` with
`ε = ‖T_U - T_W‖`. -/
theorem norm_op_comp_cellUniformIsometry_sub_le [IsFiniteMeasure μ] {W : Graphon Ω μ}
    (U : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W) :
    ‖U.op ∘L P.cellUniformIsometry.toContinuousLinearMap
        - P.cellUniformIsometry.toContinuousLinearMap
            ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) P.symmQuotient‖
      ≤ ‖U.op - W.op‖ := by
  rw [← op_comp_cellUniformIsometry P, ← ContinuousLinearMap.sub_comp]
  calc ‖(U.op - W.op) ∘L P.cellUniformIsometry.toContinuousLinearMap‖
      ≤ ‖U.op - W.op‖ * ‖P.cellUniformIsometry.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U.op - W.op‖ * 1 :=
        mul_le_mul_of_nonneg_left P.cellUniformIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _)
    _ = ‖U.op - W.op‖ := mul_one _

/-- **Cut-norm proximity to an equitable graphon gives `ε`-intertwining.**  Let `W, U` be
graphons bounded a.e. by `M` and `P` an equitable partition of `W` with cell-uniform
isometry `B` and symmetric quotient `Q`.  Then
`‖T_U B - B Q‖ ^ 4 ≤ 128 M³ μ(Ω)² ‖U - W‖_□`. -/
theorem norm_op_comp_cellUniformIsometry_sub_pow_four_le_cutNormDiff [IsFiniteMeasure μ]
    {W : Graphon Ω μ} (U : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry W.kernel p‖ ≤ M)
    (hU : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry U.kernel p‖ ≤ M) :
    ‖U.op ∘L P.cellUniformIsometry.toContinuousLinearMap
        - P.cellUniformIsometry.toContinuousLinearMap
            ∘L Matrix.toEuclideanCLM (𝕜 := ℂ) P.symmQuotient‖ ^ 4
      ≤ 128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff U W :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_op_comp_cellUniformIsometry_sub_le U P) 4).trans
    (op_sub_op_norm_pow_four_le_cutNormDiff U W hM hU hW)

/-- **Dynamical `ε`-intertwining.**  For `P` an equitable partition of `W` and any graphon
`U`, the walk of `U` started on cell-uniform states follows the finite quotient walk of
`W` up to `|t| ‖T_U - T_W‖`:
`‖exp(-i t T_U) B - B exp(-i t Q)‖ ≤ |t| ‖T_U - T_W‖`. -/
theorem norm_evolve_comp_cellUniformIsometry_sub_le [IsFiniteMeasure μ] {W : Graphon Ω μ}
    (U : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W) (t : ℝ) :
    ‖U.evolve t ∘L P.cellUniformIsometry.toContinuousLinearMap
        - P.cellUniformIsometry.toContinuousLinearMap
            ∘L Matrix.toEuclideanCLM (𝕜 := ℂ)
              (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient))‖
      ≤ |t| * ‖U.op - W.op‖ := by
  rw [← evolve_comp_cellUniformIsometry P t, ← ContinuousLinearMap.sub_comp]
  calc ‖(U.evolve t - W.evolve t) ∘L P.cellUniformIsometry.toContinuousLinearMap‖
      ≤ ‖U.evolve t - W.evolve t‖ * ‖P.cellUniformIsometry.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U.evolve t - W.evolve t‖ * 1 :=
        mul_le_mul_of_nonneg_left P.cellUniformIsometry.norm_toContinuousLinearMap_le
          (norm_nonneg _)
    _ = ‖U.evolve t - W.evolve t‖ := mul_one _
    _ ≤ |t| * ‖U.op - W.op‖ := norm_evolve_sub_evolve_le U W t

/-- **Cut-norm stability of the quotient walk.**  For graphons `W, U` bounded a.e. by `M`
and `P` an equitable partition of `W`,
`‖exp(-i t T_U) B - B exp(-i t Q)‖ ^ 4 ≤ t⁴ · 128 M³ μ(Ω)² ‖U - W‖_□`. -/
theorem norm_evolve_comp_cellUniformIsometry_sub_pow_four_le_cutNormDiff [IsFiniteMeasure μ]
    {W : Graphon Ω μ} (U : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    {M : ℝ} (hM : 0 ≤ M)
    (hW : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry W.kernel p‖ ≤ M)
    (hU : ∀ᵐ p ∂(μ.prod μ), ‖Function.uncurry U.kernel p‖ ≤ M) (t : ℝ) :
    ‖U.evolve t ∘L P.cellUniformIsometry.toContinuousLinearMap
        - P.cellUniformIsometry.toContinuousLinearMap
            ∘L Matrix.toEuclideanCLM (𝕜 := ℂ)
              (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient))‖ ^ 4
      ≤ t ^ 4 * (128 * M ^ 3 * (μ Set.univ).toReal ^ 2 * cutNormDiff U W) := by
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (norm_evolve_comp_cellUniformIsometry_sub_le U P t) 4
  have h4 : (|t| * ‖U.op - W.op‖) ^ 4 = t ^ 4 * ‖U.op - W.op‖ ^ 4 := by
    rw [mul_pow, show |t| ^ 4 = (|t| ^ 2) ^ 2 by ring, sq_abs]; ring
  rw [h4] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (op_sub_op_norm_pow_four_le_cutNormDiff U W hM hU hW) (by positivity))

end EquitableProximity

section SongSupercritical

/-- For `τ ≠ 0` the derivative of `q ↦ Φ_τ(B_q)` is strictly decreasing: the map is
strictly concave. -/
theorem songBipartiteDeriv_strictAnti {τ : ℝ} (hτ : τ ≠ 0) :
    StrictAnti fun q : ℝ => τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) := by
  intro a b hab
  beta_reduce
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · have hlt : τ * b / 2 < τ * a / 2 := by nlinarith
    have hs := sin_sub_sin_lt hlt
    nlinarith [mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hs)]
  · have hlt : τ * a / 2 < τ * b / 2 := by nlinarith
    have hs := sin_sub_sin_lt hlt
    nlinarith [mul_pos hpos (sub_pos.mpr hs)]

/-- **Song, Theorem 6.3** (arXiv:2608.27235), supercritical stationarity equation: for
`τ > τ_c` the equation `(τ²/2) (1 − 2q) + 2τ sin(τ q / 2) = 0` has exactly one solution
in `(0, 1)`. -/
theorem existsUnique_songSupercriticalWeight {τ : ℝ} (hτ : songCriticalTime < τ) :
    ∃! q : ℝ, 0 < q ∧ q < 1 ∧
      τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) = 0 := by
  have hτpos : 0 < τ := lt_trans (lt_trans Real.pi_pos pi_lt_songCriticalTime) hτ
  have hψ := four_sin_half_sub_neg_of_critical_lt hτ
  set d : ℝ → ℝ := fun q => τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) with hd
  have hanti : StrictAnti d := songBipartiteDeriv_strictAnti hτpos.ne'
  have hd0 : 0 < d 0 := by
    simp only [hd, mul_zero, zero_div, Real.sin_zero, sub_zero, mul_one, add_zero]
    positivity
  have hd1 : d 1 < 0 := by
    have h2 : d 1 = τ / 2 * (4 * Real.sin (τ / 2) - τ) := by
      simp only [hd]; rw [show τ * 1 / 2 = τ / 2 by ring]; ring
    rw [h2]
    exact mul_neg_of_pos_of_neg (by linarith) hψ
  have hcont : ContinuousOn d (Set.Icc 0 1) := by rw [hd]; fun_prop
  obtain ⟨q, hq, hroot⟩ := intermediate_value_Ioo' zero_le_one hcont ⟨hd1, hd0⟩
  refine ⟨q, ⟨hq.1, hq.2, hroot⟩, ?_⟩
  rintro q' ⟨_, _, hroot'⟩
  exact hanti.injective (hroot'.trans hroot.symm)

/-- **Song's optimal cross weight** `q_τ` (arXiv:2608.27235, Theorem 6.3): for `τ > τ_c`
the root in `(0, 1)` of `(τ²/2) (1 − 2q) + 2τ sin(τ q / 2) = 0`, and `1` for `τ ≤ τ_c`,
where the Turán weight is optimal (`songBipartiteValue_le_one`). -/
noncomputable def songSupercriticalWeight (τ : ℝ) : ℝ :=
  if h : songCriticalTime < τ then Classical.choose (existsUnique_songSupercriticalWeight h)
  else 1

theorem songSupercriticalWeight_of_le {τ : ℝ} (hτ : τ ≤ songCriticalTime) :
    songSupercriticalWeight τ = 1 := by
  simp [songSupercriticalWeight, not_lt.mpr hτ]

theorem songSupercriticalWeight_spec {τ : ℝ} (hτ : songCriticalTime < τ) :
    0 < songSupercriticalWeight τ ∧ songSupercriticalWeight τ < 1 ∧
      τ ^ 2 / 2 * (1 - 2 * songSupercriticalWeight τ)
        + 2 * τ * Real.sin (τ * songSupercriticalWeight τ / 2) = 0 := by
  unfold songSupercriticalWeight
  split_ifs
  exact (Classical.choose_spec (existsUnique_songSupercriticalWeight hτ)).1

theorem songSupercriticalWeight_pos {τ : ℝ} (hτ : songCriticalTime < τ) :
    0 < songSupercriticalWeight τ :=
  (songSupercriticalWeight_spec hτ).1

theorem songSupercriticalWeight_lt_one {τ : ℝ} (hτ : songCriticalTime < τ) :
    songSupercriticalWeight τ < 1 :=
  (songSupercriticalWeight_spec hτ).2.1

/-- The stationarity equation satisfied by `q_τ`. -/
theorem songSupercriticalWeight_eq {τ : ℝ} (hτ : songCriticalTime < τ) :
    τ ^ 2 / 2 * (1 - 2 * songSupercriticalWeight τ)
      + 2 * τ * Real.sin (τ * songSupercriticalWeight τ / 2) = 0 :=
  (songSupercriticalWeight_spec hτ).2.2

/-- `q_τ` is the only real root of the stationarity equation. -/
theorem eq_songSupercriticalWeight_of_root {τ : ℝ} (hτ : songCriticalTime < τ) {q : ℝ}
    (hq : τ ^ 2 / 2 * (1 - 2 * q) + 2 * τ * Real.sin (τ * q / 2) = 0) :
    q = songSupercriticalWeight τ := by
  have hτpos : 0 < τ := lt_trans (lt_trans Real.pi_pos pi_lt_songCriticalTime) hτ
  exact (songBipartiteDeriv_strictAnti hτpos.ne').injective
    (hq.trans (songSupercriticalWeight_eq hτ).symm)

/-- **Song, Theorem 6.3** (arXiv:2608.27235), supercritical regime, within the family
`B_q`: for `τ > τ_c`, `q_τ` is the unique maximiser of `q ↦ Φ_τ(B_q)` over all real `q`. -/
theorem songBipartiteValue_lt_supercritical {τ : ℝ} (hτ : songCriticalTime < τ) {q : ℝ}
    (hq : q ≠ songSupercriticalWeight τ) :
    songBipartiteValue τ q < songBipartiteValue τ (songSupercriticalWeight τ) := by
  have hτpos : 0 < τ := lt_trans (lt_trans Real.pi_pos pi_lt_songCriticalTime) hτ
  have hanti := songBipartiteDeriv_strictAnti hτpos.ne'
  have hroot := songSupercriticalWeight_eq hτ
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hmono : StrictMonoOn (songBipartiteValue τ) (Set.Iic (songSupercriticalWeight τ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic _)
        (fun x _ => (hasDerivAt_songBipartiteValue τ x).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Iic] at hx
      rw [(hasDerivAt_songBipartiteValue τ x).deriv]
      have hd : τ ^ 2 / 2 * (1 - 2 * songSupercriticalWeight τ)
            + 2 * τ * Real.sin (τ * songSupercriticalWeight τ / 2)
          < τ ^ 2 / 2 * (1 - 2 * x) + 2 * τ * Real.sin (τ * x / 2) := hanti hx
      rwa [hroot] at hd
    exact hmono (Set.mem_Iic.mpr hlt.le) (Set.mem_Iic.mpr le_rfl) hlt
  · have hmono : StrictAntiOn (songBipartiteValue τ) (Set.Ici (songSupercriticalWeight τ)) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici _)
        (fun x _ => (hasDerivAt_songBipartiteValue τ x).continuousAt.continuousWithinAt)
        fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hasDerivAt_songBipartiteValue τ x).deriv]
      have hd : τ ^ 2 / 2 * (1 - 2 * x) + 2 * τ * Real.sin (τ * x / 2)
          < τ ^ 2 / 2 * (1 - 2 * songSupercriticalWeight τ)
            + 2 * τ * Real.sin (τ * songSupercriticalWeight τ / 2) := hanti hx
      rwa [hroot] at hd
    exact hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

theorem songBipartiteValue_le_supercritical {τ : ℝ} (hτ : songCriticalTime < τ) (q : ℝ) :
    songBipartiteValue τ q ≤ songBipartiteValue τ (songSupercriticalWeight τ) := by
  rcases eq_or_ne q (songSupercriticalWeight τ) with h | h
  · rw [h]
  · exact (songBipartiteValue_lt_supercritical hτ h).le

theorem songBipartiteValue_eq_supercritical_iff {τ : ℝ} (hτ : songCriticalTime < τ) {q : ℝ} :
    songBipartiteValue τ q = songBipartiteValue τ (songSupercriticalWeight τ)
      ↔ q = songSupercriticalWeight τ :=
  ⟨fun h => by_contra fun hne => (songBipartiteValue_lt_supercritical hτ hne).ne h,
    fun h => by rw [h]⟩

/-- **Song, Theorem 6.3** (arXiv:2608.27235), supercritical regime, over bipartite
graphons.  For `τ > τ_c` every bipartite graphon satisfies `Φ_τ(W) ≤ Φ_τ(B_{q_τ})`, and
the maximiser `B_{q_τ}` is `[0, 1]`-valued
(`isUnitValued_bipartiteGraphon_songSupercriticalWeight`). -/
theorem songTransport_le_supercritical {τ : ℝ} (hτ : songCriticalTime < τ)
    (W : Graphon ℝ unitIntervalMeasure) (hW : W.IsBipartite) :
    W.songTransport τ ≤ (bipartiteGraphon (songSupercriticalWeight τ)).songTransport τ := by
  refine (songTransport_le_bipartiteGraphon τ W hW).trans ?_
  rw [songTransport_bipartiteGraphon, songTransport_bipartiteGraphon]
  exact songBipartiteValue_le_supercritical hτ _

theorem isUnitValued_bipartiteGraphon_songSupercriticalWeight {τ : ℝ}
    (hτ : songCriticalTime < τ) :
    (bipartiteGraphon (songSupercriticalWeight τ)).IsUnitValued :=
  isUnitValued_bipartiteGraphon (songSupercriticalWeight_pos hτ).le
    (songSupercriticalWeight_lt_one hτ).le

/-- For `τ > τ_c` the fractional graphon `B_{q_τ}` strictly beats the Turán graphon. -/
theorem songTransport_turan_lt_supercritical {τ : ℝ} (hτ : songCriticalTime < τ) :
    (bipartiteGraphon 1).songTransport τ
      < (bipartiteGraphon (songSupercriticalWeight τ)).songTransport τ := by
  rw [songTransport_bipartiteGraphon, songTransport_bipartiteGraphon]
  exact songBipartiteValue_lt_supercritical hτ (songSupercriticalWeight_lt_one hτ).ne'

/-- **Density rigidity of supercritical maximisers**: for `τ > τ_c`, a bipartite graphon
attaining `Φ_τ(B_{q_τ})` has edge density exactly `q_τ / 2`. -/
theorem edgeDensity_eq_of_songTransport_eq_supercritical {τ : ℝ}
    (hτ : songCriticalTime < τ) (W : Graphon ℝ unitIntervalMeasure) (hW : W.IsBipartite)
    (hmax : W.songTransport τ = (bipartiteGraphon (songSupercriticalWeight τ)).songTransport τ) :
    W.edgeDensity = songSupercriticalWeight τ / 2 := by
  have h1 := songTransport_le_bipartiteGraphon τ W hW
  rw [hmax, songTransport_bipartiteGraphon, songTransport_bipartiteGraphon] at h1
  have h2 := (songBipartiteValue_eq_supercritical_iff hτ).mp
    (le_antisymm (songBipartiteValue_le_supercritical hτ _) h1)
  linarith

end SongSupercritical

section SongMixing

/-- **Song, Lemma 2.1** (arXiv:2608.27235).  For the continuous-time quantum walk
`U(t) = exp(−i t A)` of a weighted graph, the total off-diagonal transition probability is
`∑ᵤ ∑_{v ≠ u} |U(t)ᵥᵤ|² = 2 Re Tr (1 − U(t)) − ∑ᵤ |U(t)ᵤᵤ − 1|²`. -/
theorem _root_.Graphplay.WeightedGraph.sum_offDiag_mixing_eq {V : Type u} [Fintype V]
    [DecidableEq V] (G : WeightedGraph V) (t : ℝ) :
    ∑ u, ∑ v ∈ Finset.univ.erase u, G.mixing t v u
      = 2 * ((Fintype.card V : ℝ) - (Matrix.trace (G.evolve t)).re)
        - ∑ u, ‖G.evolve t u u - 1‖ ^ 2 := by
  have hu : ∀ u, ∑ v ∈ Finset.univ.erase u, G.mixing t v u
      = 2 * (1 - (G.evolve t u u).re) - ‖G.evolve t u u - 1‖ ^ 2 := by
    intro u
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ u), mixing_col_sum G t u]
    change 1 - ‖G.evolve t u u‖ ^ 2 = _
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    ring
  simp_rw [hu]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Matrix.trace, Complex.re_sum]
  simp [Matrix.diag_apply]

/-- **Song, Lemma 2.1**, the bound: the total off-diagonal transition probability of the
walk is at most `2 Re Tr (1 − U(t))`. -/
theorem _root_.Graphplay.WeightedGraph.sum_offDiag_mixing_le {V : Type u} [Fintype V]
    [DecidableEq V] (G : WeightedGraph V) (t : ℝ) :
    ∑ u, ∑ v ∈ Finset.univ.erase u, G.mixing t v u
      ≤ 2 * ((Fintype.card V : ℝ) - (Matrix.trace (G.evolve t)).re) := by
  rw [G.sum_offDiag_mixing_eq t]
  have : 0 ≤ ∑ u, ‖G.evolve t u u - 1‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

variable {n : ℕ} [NeZero n]

/-- **Song's bipartite transport bound for quantum walks** (arXiv:2608.27235, Lemma 2.1 and
Theorem 6.3).  For a bipartite graph `G` on `n` vertices and `0 ≤ τ ≤ τ_c`, the total
off-diagonal transition probability of the walk at time `τ / n` satisfies
`∑ᵤ ∑_{v ≠ u} |U(τ/n)ᵥᵤ|² ≤ 4 (1 − cos (τ / 2))`. -/
theorem simpleGraph_sum_offDiag_mixing_le (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] (S : Set (Fin n)) (hS : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S))
    {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ songCriticalTime) :
    ∑ u, ∑ v ∈ Finset.univ.erase u,
        (Graphplay.SimpleGraph.toWeighted G).mixing (τ / n) v u
      ≤ 4 * (1 - Real.cos (τ / 2)) := by
  have h := (Graphplay.SimpleGraph.toWeighted G).sum_offDiag_mixing_le (τ / n)
  rw [Fintype.card_fin] at h
  exact h.trans (simpleGraph_transport_le_turan G S hS h0 hτ)

end SongMixing

end Graphon

end Graphplay
