/-
# Graphplay.OperatorSystem.NumericalRange

Numerical range geometry, unconditional constant-`1` Lumer–Phillips semigroup
contraction, sharpness of Crouzeix's universal constant `2`, and the
unconditional complete matrix-valued disk / contraction von Neumann inequality.

## Main results

1. **Constant-`1` Lumer–Phillips Semigroup Contraction**
   (`norm_exp_le_of_numericalRange_re_le`, `norm_exp_le_one_of_numericalRange_re_nonpos`):
   In the Euclidean L² operator norm (`Matrix.Norms.L2Operator`), if every
   `z ∈ numericalRange A` satisfies `z.re ≤ ω`, then for all `t ≥ 0`,
   `‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)` with sharp constant `1`.

2. **Numerical Radius & Sharpness of Constant `2`**
   (`norm_le_two_mul_numericalRadius`, `numericalRange_shiftTwo_eq_closedBall`,
   `two_le_of_universalBound`):
   * Every matrix satisfies `‖A‖ ≤ 2 * numericalRadius A`.
   * For `shiftTwo = !![0, 2; 0, 0]`, `‖shiftTwo‖ = 2` while
     `numericalRange shiftTwo = Metric.closedBall 0 1`, proving unconditionally
     that every Crouzeix universal constant satisfies `UniversalBound c → 2 ≤ c`.

3. **Complete Matrix-Valued Contraction / Disk von Neumann Inequality**
   (`norm_tensorEvaluation_le_diskMaximum_of_norm_le_one`,
   `norm_tensorEvaluation_le_closedBall_of_norm_le`,
   `norm_tensorEvaluation_le_rangeMaximum_of_isHermitian`):
   For all base dimensions `n`, all matrix coefficient dimensions `m`, all
   degrees `d`, every contraction `‖A‖ ≤ 1`, and every `M_m(ℂ)`-valued
   polynomial `P(z) = ∑_{k=0}^d z^k B_k`,
   `‖∑_{k=0}^d A^k ⊗ B_k‖ ≤ sup_{|z| ≤ 1} ‖P(z)‖`,
   proved directly via discrete `ZMod` Poisson–Parseval defect telescoping on
   the unit circle with zero Riemann mapping.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

namespace Graphplay
namespace OperatorSystem

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hsq : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b :=
  (abs_le_of_sq_le_sq' hsq hb).2

private lemma inner_toEuclideanCLM_eq_dotProduct {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (u v : EuclideanSpace ℂ V) :
    inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M v) = star u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-! ## 1. Numerical Range & Unconditional Constant-`1` Lumer–Phillips Contraction -/

/-- The **numerical range** (field of values) of `A : Matrix V V ℂ` in the
Euclidean L² inner product: `W(A) = {⟨u, A u⟩ | ‖u‖ = 1}`. -/
def numericalRange {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) : Set ℂ :=
  {z | ∃ u : EuclideanSpace ℂ V, ‖u‖ = 1 ∧
    inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u) = z}

/-- Every diagonal entry `A i i` lies in `numericalRange A`. -/
theorem diag_mem_numericalRange {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (i : V) :
    A i i ∈ numericalRange A := by
  let u : EuclideanSpace ℂ V := EuclideanSpace.single i 1
  refine ⟨u, by simp [u], ?_⟩
  rw [inner_toEuclideanCLM_eq_dotProduct]
  have hu : u.ofLp = Pi.single i (1 : ℂ) := by ext j; simp [u, Pi.single_apply]
  rw [hu, Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct, one_mul]
  rfl

/-- The numerical range of `A` on a nonempty index type is nonempty. -/
theorem numericalRange_nonempty {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℂ) :
    (numericalRange A).Nonempty :=
  let ⟨i⟩ := ‹Nonempty V›
  ⟨A i i, diag_mem_numericalRange A i⟩

/-- Every element of `numericalRange A` is bounded in modulus by the L² operator norm `‖A‖`. -/
theorem norm_le_of_mem_numericalRange {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {z : ℂ} (hz : z ∈ numericalRange A) :
    ‖z‖ ≤ ‖A‖ := by
  rcases hz with ⟨u, hu, rfl⟩
  calc ‖inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u)‖
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u‖ := norm_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A‖ * ‖u‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ u
    _ = ‖A‖ := by rw [hu, one_mul, mul_one, ← Matrix.cstar_norm_def]

/-- `numericalRange A` is contained in the closed disk of radius `‖A‖`. -/
theorem numericalRange_subset_closedBall_norm {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) :
    numericalRange A ⊆ Metric.closedBall 0 ‖A‖ := by
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact norm_le_of_mem_numericalRange hz

/-- Upper bound `Re z ≤ ω` on `numericalRange A` is equivalent to the homogeneous
quadratic-form bound `Re ⟨v, A v⟩ ≤ ω ‖v‖²` for all `v : EuclideanSpace ℂ V`. -/
theorem re_inner_le_of_numericalRange_re_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {ω : ℝ} (hω : ∀ z ∈ numericalRange A, z.re ≤ ω)
    (v : EuclideanSpace ℂ V) :
    (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re ≤ ω * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    let u : EuclideanSpace ℂ V := c • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u, c]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le,
        inv_mul_cancel₀ hnv_pos.ne']
    have hz_mem : inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u) ∈ numericalRange A :=
      ⟨u, hu_norm, rfl⟩
    have hre := hω _ hz_mem
    have hscale :
        inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u)
          = (((‖v‖⁻¹) ^ 2 : ℝ) : ℂ) * inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v) := by
      dsimp [u, c]
      rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hpos_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
    have hmul := mul_le_mul_of_nonneg_right hre hpos_sq.le
    have hcancel : (‖v‖⁻¹) ^ 2 * (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re * ‖v‖ ^ 2
        = (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re := by
      rw [inv_pow]
      field_simp [hpos_sq.ne']
    linarith

/-- Homogeneous modulus bound `‖⟨v, A v⟩‖ ≤ R ‖v‖²` from a numerical-range disk bound. -/
theorem norm_inner_le_of_numericalRange_norm_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {R : ℝ}
    (hW : ∀ z ∈ numericalRange A, ‖z‖ ≤ R) (v : EuclideanSpace ℂ V) :
    ‖inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)‖ ≤ R * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    let u : EuclideanSpace ℂ V := c • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u, c]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le,
        inv_mul_cancel₀ hnv_pos.ne']
    have hz := hW _ ⟨u, hu_norm, rfl⟩
    have hscale :
        inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u)
          = (((‖v‖⁻¹) ^ 2 : ℝ) : ℂ) * inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v) := by
      dsimp [u, c]
      rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hz
    have hpos_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
    have hmul := mul_le_mul_of_nonneg_right hz hpos_sq.le
    have hcancel : (‖v‖⁻¹) ^ 2 * ‖inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)‖ * ‖v‖ ^ 2
        = ‖inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)‖ := by
      rw [inv_pow]
      field_simp [hpos_sq.ne']
    linarith

/-- Continuous ℂ-linear evaluation `M ↦ ((B * M) *ᵥ u) i` on a fixed matrix `B`,
vector `u`, and coordinate `i : V`. -/
private noncomputable def evalLeftMulVecCoordCLM {V : Type*} [Fintype V] [DecidableEq V]
    (B : Matrix V V ℂ) (u : EuclideanSpace ℂ V) (i : V) : Matrix V V ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * M) u).ofLp i
      map_add' := fun M N => by rw [Matrix.mul_add]; simp [map_add]
      map_smul' := fun c M => by rw [Matrix.mul_smul]; simp [map_smul] }
    (‖B‖ * ‖u‖)
    (fun M => by
      calc ‖(Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * M) u).ofLp i‖
          ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * M) u‖ :=
            PiLp.norm_apply_le _ i
        _ ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * M)‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ u
        _ = ‖B * M‖ * ‖u‖ := by rw [← Matrix.cstar_norm_def]
        _ ≤ (‖B‖ * ‖M‖) * ‖u‖ := mul_le_mul_of_nonneg_right (norm_mul_le B M) (norm_nonneg u)
        _ = (‖B‖ * ‖u‖) * ‖M‖ := by ring)

private theorem hasDerivAt_eval_leftMul_exp_real_smul {V : Type*} [Fintype V] [DecidableEq V]
    (B A : Matrix V V ℂ) (u : EuclideanSpace ℂ V) (i : V) (s : ℝ) :
    HasDerivAt
      (fun r : ℝ => (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * NormedSpace.exp ((r : ℂ) • A)) u).ofLp i)
      ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (B * (A * NormedSpace.exp ((s : ℂ) • A))) u).ofLp i) s := by
  let L := evalLeftMulVecCoordCLM B u i
  have hf : HasDerivAt
      (fun z : ℂ => L (NormedSpace.exp (z • A)))
      (L (A * NormedSpace.exp ((s : ℂ) • A))) (s : ℂ) :=
    L.hasFDerivAt.comp_hasDerivAt (s : ℂ) (hasDerivAt_exp_smul_const' A (s : ℂ))
  exact hf.comp_ofReal

/-- **Unconditional Constant-1 Lumer–Phillips Semigroup Bound**:
in the L²-operator norm (`Matrix.Norms.L2Operator`), if every `z ∈ numericalRange A`
satisfies `z.re ≤ ω`, then for all `t ≥ 0`,

  `‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)`

with multiplicative constant **equal to `1`** (no Jordan-block polynomial prefactor,
no normality assumption). -/
theorem norm_exp_le_of_numericalRange_re_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (ω t : ℝ) (ht : 0 ≤ t)
    (hω : ∀ z ∈ numericalRange A, z.re ≤ ω) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos (t * ω)).le fun u => ?_
  let E : ℝ → Matrix V V ℂ := fun s => NormedSpace.exp ((s : ℂ) • A)
  let y : ℝ → EuclideanSpace ℂ V :=
    fun s => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (E s) u
  let y' : ℝ → EuclideanSpace ℂ V :=
    fun s => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A (y s)
  have hy_eq : ∀ s : ℝ, y' s = Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A * E s) u := by
    intro s
    dsimp [y', y]
    rw [map_mul]
    rfl
  have hy_coord_deriv : ∀ (i : V) (s : ℝ),
      HasDerivAt (fun r => (y r).ofLp i) ((y' s).ofLp i) s := by
    intro i s
    have h := hasDerivAt_eval_leftMul_exp_real_smul 1 A u i s
    simp only [Matrix.one_mul] at h
    change HasDerivAt (fun r => (y r).ofLp i)
      ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A * E s) u).ofLp i) s at h
    rwa [← hy_eq s] at h
  have hy'_coord_cont : ∀ i : V, Continuous (fun s => (y' s).ofLp i) := by
    intro i
    have heq : (fun s => (y' s).ofLp i) =
        fun s => (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A * E s) u).ofLp i := by
      funext s
      exact congrArg (fun v : EuclideanSpace ℂ V => v.ofLp i) (hy_eq s)
    rw [heq]
    exact continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_eval_leftMul_exp_real_smul A A u i s).continuousAt
  have hnorm_sq_eq : ∀ s : ℝ, ‖y s‖ ^ 2 = ∑ i : V, (star ((y s).ofLp i) * (y s).ofLp i).re := by
    intro s
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hinner_re_eq : ∀ s : ℝ,
      (inner ℂ (y s) (y' s)).re = ∑ i : V, (star ((y s).ofLp i) * (y' s).ofLp i).re := by
    intro s
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, mul_comm (star _) _]
  have hderiv_norm_sq : ∀ s : ℝ,
      HasDerivAt (fun r => ‖y r‖ ^ 2) (2 * (inner ℂ (y s) (y' s)).re) s := by
    intro s
    have hsum : HasDerivAt (fun r => ∑ i : V, (star ((y r).ofLp i) * (y r).ofLp i).re)
        (∑ i : V, 2 * (star ((y s).ofLp i) * (y' s).ofLp i).re) s := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hd := hy_coord_deriv i s
      have hconj : HasDerivAt (fun r => star ((y r).ofLp i)) (star ((y' s).ofLp i)) s :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
      have hprod := hconj.mul hd
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hprod
      have htwo :
          Complex.reCLM (star ((y' s).ofLp i) * (y s).ofLp i + star ((y s).ofLp i) * (y' s).ofLp i)
            = 2 * (star ((y s).ofLp i) * (y' s).ofLp i).re := by
        change (star ((y' s).ofLp i) * (y s).ofLp i + star ((y s).ofLp i) * (y' s).ofLp i).re = _
        simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
      rwa [htwo] at hre
    rw [← Finset.mul_sum, ← hinner_re_eq s] at hsum
    simpa only [← funext hnorm_sq_eq] using hsum
  let φ : ℝ → ℝ := fun s => Real.exp ((-(2 * ω)) * s) * ‖y s‖ ^ 2
  let φ' : ℝ → ℝ := fun s =>
    Real.exp ((-(2 * ω)) * s) * (2 * ((inner ℂ (y s) (y' s)).re - ω * ‖y s‖ ^ 2))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hexp_d : HasDerivAt (fun r => Real.exp ((-(2 * ω)) * r))
        ((-(2 * ω)) * Real.exp ((-(2 * ω)) * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ => (-(2 * ω)) * r) (-(2 * ω)) s := by
        simpa using (hasDerivAt_id' s).const_mul (-(2 * ω))
      simpa only [mul_comm] using hlin.exp
    have hmul := hexp_d.mul (hderiv_norm_sq s)
    convert hmul using 1
    dsimp [φ']
    ring
  have hφ'_cont : Continuous φ' := by
    have hy_coord_cont : ∀ i : V, Continuous (fun s => (y s).ofLp i) :=
      fun i => continuous_iff_continuousAt.mpr fun s => (hy_coord_deriv i s).continuousAt
    have hnorm_cont : Continuous (fun s => ‖y s‖ ^ 2) :=
      continuous_iff_continuousAt.mpr fun s => (hderiv_norm_sq s).continuousAt
    have hinner_cont : Continuous (fun s => (inner ℂ (y s) (y' s)).re) := by
      simp_rw [hinner_re_eq]
      exact continuous_finsetSum Finset.univ fun i _ =>
        Complex.continuous_re.comp ((continuous_star.comp (hy_coord_cont i)).mul (hy'_coord_cont i))
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hinner_cont.sub (continuous_const.mul hnorm_cont)))
  have hφ'_nonpos : ∀ s : ℝ, φ' s ≤ 0 := by
    intro s
    dsimp [φ']
    have hle : (inner ℂ (y s) (y' s)).re ≤ ω * ‖y s‖ ^ 2 :=
      re_inner_le_of_numericalRange_re_le hω (y s)
    have hexp_nonneg : 0 ≤ Real.exp ((-(2 * ω)) * s) := (Real.exp_pos _).le
    nlinarith
  have hftc : (∫ s in (0 : ℝ)..t, φ' s) = φ t - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
      (hφ'_cont.intervalIntegrable 0 t)
  have hint_nonpos : (∫ s in (0 : ℝ)..t, φ' s) ≤ 0 := by
    have h0_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 t :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on ht
      (hφ'_cont.intervalIntegrable 0 t) h0_int (fun s _ => hφ'_nonpos s)
    simpa using hmono
  have hφ_le : φ t ≤ φ 0 := by linarith
  have hφ0 : φ 0 = ‖u‖ ^ 2 := by
    dsimp [φ, y, E]
    simp [NormedSpace.exp_zero]
  rw [hφ0] at hφ_le
  have hyt_sq : ‖y t‖ ^ 2 ≤ (Real.exp (t * ω) * ‖u‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (2 * ω * t)).le
    have hcancel : Real.exp (2 * ω * t) * φ t = ‖y t‖ ^ 2 := by
      dsimp [φ]
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * ω * t + (-(2 * ω)) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hrhs : Real.exp (2 * ω * t) * ‖u‖ ^ 2 = (Real.exp (t * ω) * ‖u‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    linarith
  exact le_of_sq_le_sq_nonneg hyt_sq (mul_nonneg (Real.exp_pos (t * ω)).le (norm_nonneg u))

/-- **Dissipative Contraction Corollary**: when `numericalRange A` lies in the
closed left half-plane (`∀ z ∈ numericalRange A, z.re ≤ 0`), `exp ((t : ℂ) • A)`
is an L²-operator contraction (`‖exp ((t : ℂ) • A)‖ ≤ 1`) for all `t ≥ 0`. -/
theorem norm_exp_le_one_of_numericalRange_re_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h0 : ∀ z ∈ numericalRange A, z.re ≤ 0) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 := by
  simpa using norm_exp_le_of_numericalRange_re_le A 0 t ht h0

/-! ## 2. Numerical Radius & Sharp Constant-`2` Polarization Bound -/

/-- The **numerical radius** `w(A) = sup {‖z‖ | z ∈ numericalRange A}`. -/
noncomputable def numericalRadius {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) : ℝ :=
  sSup (norm '' numericalRange A)

theorem numericalRadius_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) :
    0 ≤ numericalRadius A := by
  unfold numericalRadius
  by_cases hV : Nonempty V
  · obtain ⟨z, hz⟩ := numericalRange_nonempty A
    have hbdd : BddAbove (norm '' numericalRange A) :=
      ⟨‖A‖, by rintro _ ⟨w, hw, rfl⟩; exact norm_le_of_mem_numericalRange hw⟩
    exact (norm_nonneg z).trans (le_csSup hbdd ⟨z, hz, rfl⟩)
  · have hemp : numericalRange A = ∅ := by
      have hE : IsEmpty V := not_nonempty_iff.mp hV
      ext z
      simp only [numericalRange, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨u, hu, -⟩
      have hu0 : u = 0 := by ext i; exact hE.elim i
      rw [hu0, norm_zero] at hu
      exact zero_ne_one hu
    simp [hemp]

/-- **Unconditional Constant-`2` Numerical Radius Inequality**:
for every finite-dimensional matrix `A`, `‖A‖ ≤ 2 * numericalRadius A`. -/
theorem norm_le_two_mul_numericalRadius {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) :
    ‖A‖ ≤ 2 * numericalRadius A := by
  set w := numericalRadius A
  have hw_nn : 0 ≤ w := numericalRadius_nonneg A
  have hbdd : BddAbove (norm '' numericalRange A) :=
    ⟨‖A‖, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_of_mem_numericalRange hz⟩
  have hquad : ∀ v : EuclideanSpace ℂ V,
      ‖inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)‖ ≤ w * ‖v‖ ^ 2 :=
    norm_inner_le_of_numericalRange_norm_le (fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩)
  let T := Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound T (by positivity) fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; positivity
  by_cases hx : x = 0
  · subst hx; simp
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hnTx : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  let u : EuclideanSpace ℂ V := ((‖x‖ : ℂ)⁻¹) • x
  let v : EuclideanSpace ℂ V := ((‖T x‖ : ℂ)⁻¹) • (T x)
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hnx.ne']
  have hv : ‖v‖ = 1 := by simp [v, norm_smul, inv_mul_cancel₀ hnTx.ne']
  have hpol : (4 : ℂ) * inner ℂ v (T u) =
      inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v))
      + Complex.I * inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))
      - Complex.I * inner ℂ (u - Complex.I • v) (T (u - Complex.I • v)) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    linear_combination (2 * inner ℂ v (T u) - 2 * inner ℂ u (T v)) * Complex.I_sq
  have h4 : 4 * ‖inner ℂ v (T u)‖ ≤
      w * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 + ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2) := by
    have hnorm4 : 4 * ‖inner ℂ v (T u)‖ = ‖(4 : ℂ) * inner ℂ v (T u)‖ := by
      rw [norm_mul]; norm_num
    rw [hnorm4, hpol]
    have htri :
        ‖inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v))
          + Complex.I * inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))
          - Complex.I * inner ℂ (u - Complex.I • v) (T (u - Complex.I • v))‖
        ≤ ‖inner ℂ (u + v) (T (u + v))‖ + ‖inner ℂ (u - v) (T (u - v))‖
          + ‖inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))‖
          + ‖inner ℂ (u - Complex.I • v) (T (u - Complex.I • v))‖ := by
      calc _ ≤ ‖inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v))
              + Complex.I * inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))‖
              + ‖Complex.I * inner ℂ (u - Complex.I • v) (T (u - Complex.I • v))‖ := norm_sub_le _ _
        _ ≤ ‖inner ℂ (u + v) (T (u + v)) - inner ℂ (u - v) (T (u - v))‖
              + ‖Complex.I * inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))‖
              + ‖Complex.I * inner ℂ (u - Complex.I • v) (T (u - Complex.I • v))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖inner ℂ (u + v) (T (u + v))‖ + ‖inner ℂ (u - v) (T (u - v))‖
              + ‖Complex.I * inner ℂ (u + Complex.I • v) (T (u + Complex.I • v))‖
              + ‖Complex.I * inner ℂ (u - Complex.I • v) (T (u - Complex.I • v))‖ := by
            gcongr; exact norm_sub_le _ _
        _ = _ := by simp
    linarith [htri, hquad (u + v), hquad (u - v), hquad (u + Complex.I • v), hquad (u - Complex.I • v)]
  have hpara1 : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ u v
    nlinarith [hp, hu, hv]
  have hIv : ‖Complex.I • v‖ = 1 := by simp [norm_smul, hv]
  have hpara2 : ‖u + Complex.I • v‖ ^ 2 + ‖u - Complex.I • v‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ u (Complex.I • v)
    nlinarith [hp, hu, hIv]
  have hvTu : ‖inner ℂ v (T u)‖ = ‖T x‖ / ‖x‖ := by
    have hval : inner ℂ v (T u) = (((‖T x‖ / ‖x‖ : ℝ) : ℂ)) := by
      dsimp [u, v]
      rw [map_smul, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
        map_inv₀, Complex.conj_ofReal]
      push_cast
      field_simp [hnx.ne', hnTx.ne']
      rfl
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnTx.le hnx.le)]
  have hdiv : ‖T x‖ / ‖x‖ ≤ 2 * w := by nlinarith [h4, hvTu, hpara1, hpara2, hw_nn]
  exact (div_le_iff₀ hnx).mp hdiv

/-! ## 3. Matrix-Valued Polynomial Evaluation & Sharpness of Constant `2` (`f325`) -/

/-- Matrix-valued polynomial `P(z) = ∑_{k=0}^d z^k B_k` evaluated at `z : ℂ`. -/
noncomputable def polynomialValue {m d : ℕ}
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

/-- Kronecker tensor evaluation `P[A] = ∑_{k=0}^d A^k ⊗ₖ B_k`. -/
noncomputable def tensorEvaluation {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ (B k)

/-- Supremum of `‖polynomialValue B z‖` over `z ∈ numericalRange A`. -/
noncomputable def rangeMaximum {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sSup ((fun z => ‖polynomialValue B z‖) '' numericalRange A)

/-- Supremum of `‖polynomialValue B z‖` over the closed disk `Metric.closedBall c R`. -/
noncomputable def diskMaximum {m d : ℕ}
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (R : ℝ) : ℝ :=
  sSup ((fun z => ‖polynomialValue B z‖) '' Metric.closedBall c R)

/-- Complete Crouzeix universal bound predicate with constant `c`. -/
def UniversalBound (c : ℝ) : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ),
      ‖tensorEvaluation A B‖ ≤ c * rangeMaximum A B

/-- The nilpotent `2 × 2` sharpness witness `!![0, 2; 0, 0]` (`f325` Section 4). -/
def shiftTwo : Matrix (Fin 2) (Fin 2) ℂ := !![0, 2; 0, 0]

/-- Exact numerical range of `shiftTwo = !![0, 2; 0, 0]`: the closed unit disk. -/
theorem numericalRange_shiftTwo_eq_closedBall :
    numericalRange shiftTwo = Metric.closedBall (0 : ℂ) 1 := by
  ext z
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = 1 := by
      have h := EuclideanSpace.norm_sq_eq u
      rw [hu, one_pow, Fin.sum_univ_two] at h
      exact h.symm
    have hval : inner ℂ u (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) shiftTwo u) =
        2 * star (u.ofLp 0) * u.ofLp 1 := by
      rw [inner_toEuclideanCLM_eq_dotProduct]
      simp [shiftTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hval, norm_mul, norm_mul, norm_star]
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2]
    nlinarith [sq_nonneg (‖u.ofLp 0‖ - ‖u.ofLp 1‖), hu_sq]
  · intro hz
    by_cases hz0 : z = 0
    · subst hz0
      let u : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
      refine ⟨u, by simp [u], ?_⟩
      rw [inner_toEuclideanCLM_eq_dotProduct]
      have hu0 : u.ofLp 0 = 1 ∧ u.ofLp 1 = 0 := by simp [u]
      simp [shiftTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hu0]
    · set r : ℝ := ‖z‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hz0
      have hr_sq_le : 0 ≤ 1 - r ^ 2 := by nlinarith [hz, hr_pos]
      let s := Real.sqrt (1 - r ^ 2)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hs_le : s ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith [hr_pos])
      let a := Real.sqrt ((1 + s) / 2)
      let b := Real.sqrt ((1 - s) / 2)
      have ha_sq : a ^ 2 = (1 + s) / 2 := Real.sq_sqrt (by linarith [hs_nn])
      have hb_sq : b ^ 2 = (1 - s) / 2 := Real.sq_sqrt (by linarith [hs_le])
      have hab : 2 * a * b = r := by
        have hprod_nn : 0 ≤ 2 * a * b := by positivity
        have hsq : (2 * a * b) ^ 2 = r ^ 2 := by
          calc (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
            _ = 4 * ((1 + s) / 2) * ((1 - s) / 2) := by rw [ha_sq, hb_sq]
            _ = 1 - s ^ 2 := by ring
            _ = 1 - (1 - r ^ 2) := by rw [Real.sq_sqrt hr_sq_le]
            _ = r ^ 2 := by ring
        nlinarith [hsq, hprod_nn, hr_pos]
      let phase : ℂ := z / (r : ℂ)
      have hphase_norm : ‖phase‖ = 1 := by
        dsimp [phase]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
      let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(a : ℂ), (b : ℂ) * phase]
      have hu0 : u.ofLp 0 = (a : ℂ) := rfl
      have hu1 : u.ofLp 1 = (b : ℂ) * phase := rfl
      have hu_norm : ‖u‖ = 1 := by
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hu0, hu1, norm_mul, hphase_norm, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.norm_of_nonneg (Real.sqrt_nonneg _), ha_sq, hb_sq]
          ring
        nlinarith [hsq, norm_nonneg u]
      refine ⟨u, hu_norm, ?_⟩
      rw [inner_toEuclideanCLM_eq_dotProduct]
      simp only [shiftTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        hu0, hu1, RCLike.star_def, Complex.conj_ofReal]
      calc (a : ℂ) * (0 * (a : ℂ) + 2 * ((b : ℂ) * phase)) + (starRingEnd ℂ) ((b : ℂ) * phase) * (0 * (a : ℂ) + 0 * ((b : ℂ) * phase))
          = ((2 * a * b : ℝ) : ℂ) * phase := by push_cast; ring
        _ = (r : ℂ) * (z / (r : ℂ)) := by rw [hab]
        _ = z := mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')

/-- The L² operator norm of `shiftTwo = !![0, 2; 0, 0]` is `2`. -/
theorem norm_shiftTwo_eq_two : ‖shiftTwo‖ = 2 := by
  apply le_antisymm
  · rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u => ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) shiftTwo u‖ ^ 2 ≤ (2 * ‖u‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 = ‖u‖ ^ 2 := by
        simpa [Fin.sum_univ_two] using (EuclideanSpace.norm_sq_eq u).symm
      change ‖(shiftTwo *ᵥ u.ofLp) 0‖ ^ 2 + ‖(shiftTwo *ᵥ u.ofLp) 1‖ ^ 2 ≤ _
      have h0 : (shiftTwo *ᵥ u.ofLp) 0 = 2 * u.ofLp 1 := by
        simp [shiftTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (shiftTwo *ᵥ u.ofLp) 1 = 0 := by
        simp [shiftTwo, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, norm_mul, norm_zero]
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2]
      nlinarith [sq_nonneg ‖u.ofLp 0‖, hu_sq]
    exact le_of_sq_le_sq_nonneg hsq (by positivity)
  · rw [Matrix.cstar_norm_def]
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    have he₁ : ‖e₁‖ = 1 := by simp [e₁]
    have hle := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) shiftTwo) e₁
    rw [he₁, mul_one] at hle
    have hcoord := PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) shiftTwo e₁) 0
    have heval : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) shiftTwo e₁).ofLp 0 = 2 := by
      have he1_lp : e₁.ofLp = Pi.single 1 (1 : ℂ) := by ext j; simp [e₁, Pi.single_apply]
      change (shiftTwo *ᵥ e₁.ofLp) 0 = 2
      rw [he1_lp, Matrix.mulVec_single_one]
      rfl
    rw [heval] at hcoord
    have h2 : (2 : ℝ) ≤ ‖(2 : ℂ)‖ := by norm_num
    linarith

/-- **Unconditional Sharpness of Crouzeix's Constant `2` (`f325` Theorem 1.1 sharpness)**:
every universal constant `c` satisfying `UniversalBound c` obeys `2 ≤ c`. -/
theorem two_le_of_universalBound (c : ℝ) (hc : UniversalBound c) : 2 ≤ c := by
  let B : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := ![0, 1]
  have hbound := hc 2 1 1 (by decide) (by decide) shiftTwo B
  have h1norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    rw [Matrix.cstar_norm_def]
    have hid : Matrix.toEuclideanCLM (n := Fin 1) (𝕜 := ℂ) 1 = ContinuousLinearMap.id ℂ _ := by
      ext v i; simp
    rw [hid, ContinuousLinearMap.norm_id]
  have hPnorm : ∀ z : ℂ, ‖polynomialValue B z‖ = ‖z‖ := by
    intro z
    have hP : polynomialValue B z = z • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [polynomialValue, B, Fin.sum_univ_two]
    rw [hP, norm_smul, h1norm, mul_one]
  have hrmax : rangeMaximum shiftTwo B = 1 := by
    unfold rangeMaximum
    rw [numericalRange_shiftTwo_eq_closedBall]
    have himg : ((fun z => ‖polynomialValue B z‖) '' Metric.closedBall (0 : ℂ) 1) =
        norm '' Metric.closedBall (0 : ℂ) 1 := by
      ext r; simp [hPnorm]
    rw [himg]
    apply le_antisymm
    · refine csSup_le ⟨0, ⟨0, by simp, norm_zero⟩⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    · refine le_csSup ⟨1, ?_⟩ ⟨1, by simp, norm_one⟩
      rintro _ ⟨z, hz, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hteval : 2 ≤ ‖tensorEvaluation shiftTwo B‖ := by
    rw [Matrix.cstar_norm_def]
    let u : EuclideanSpace ℂ (Fin 2 × Fin 1) := EuclideanSpace.single (1, 0) 1
    have hu : ‖u‖ = 1 := by simp [u]
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 1) (𝕜 := ℂ) (tensorEvaluation shiftTwo B)) u
    rw [hu, mul_one] at hle
    have hT : tensorEvaluation shiftTwo B = shiftTwo ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      simp [tensorEvaluation, B, Fin.sum_univ_two]
    have hcoord := PiLp.norm_apply_le
      (Matrix.toEuclideanCLM (n := Fin 2 × Fin 1) (𝕜 := ℂ) (tensorEvaluation shiftTwo B) u) (0, 0)
    have heval : (Matrix.toEuclideanCLM (n := Fin 2 × Fin 1) (𝕜 := ℂ)
        (tensorEvaluation shiftTwo B) u).ofLp (0, 0) = 2 := by
      rw [hT]
      have hu_lp : u.ofLp = Pi.single (1, 0) (1 : ℂ) := by ext p; simp [u, Pi.single_apply]
      change ((shiftTwo ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) *ᵥ u.ofLp) (0, 0) = 2
      rw [hu_lp, Matrix.mulVec_single_one]
      change (shiftTwo ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℂ)) (0, 0) (1, 0) = 2
      simp [shiftTwo]
    rw [heval] at hcoord
    have h2 : (2 : ℝ) ≤ ‖(2 : ℂ)‖ := by norm_num
    linarith
  rw [hrmax, mul_one] at hbound
  linarith

/-! ## 4. Complete Matrix-Valued Contraction / Disk von Neumann Inequality -/

section KroneckerL2Norms

/-- Left-identity Kronecker amplification `I_n ⊗ₖ P` preserves the L² operator norm bound `≤ ‖P‖`. -/
theorem norm_one_kronecker_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (P : Matrix m m ℂ) :
    ‖(1 : Matrix n n ℂ) ⊗ₖ P‖ ≤ ‖P‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun z => ?_
  let slice (i : n) : EuclideanSpace ℂ m := WithLp.toLp 2 (fun a => z.ofLp (i, a))
  have hslice_eval : ∀ (i : n) (a : m),
      (Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ) ((1 : Matrix n n ℂ) ⊗ₖ P) z).ofLp (i, a) =
        (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) P (slice i)).ofLp a := by
    intro i a
    change (((1 : Matrix n n ℂ) ⊗ₖ P) *ᵥ z.ofLp) (i, a) = (P *ᵥ (slice i).ofLp) a
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, ite_mul, one_mul, zero_mul, slice]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsq : ‖Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ) ((1 : Matrix n n ℂ) ⊗ₖ P) z‖ ^ 2 ≤
      (‖P‖ * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hrow : ∀ i : n,
        (∑ a : m, ‖(Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ)
          ((1 : Matrix n n ℂ) ⊗ₖ P) z).ofLp (i, a)‖ ^ 2)
          ≤ ‖P‖ ^ 2 * ‖slice i‖ ^ 2 := by
      intro i
      simp_rw [hslice_eval i, ← EuclideanSpace.norm_sq_eq]
      have hle : ‖Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) P (slice i)‖ ≤ ‖P‖ * ‖slice i‖ := by
        simpa [← Matrix.cstar_norm_def] using
          ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) P) (slice i)
      nlinarith [hle, norm_nonneg (Matrix.toEuclideanCLM (n := m) (𝕜 := ℂ) P (slice i)),
        norm_nonneg P, norm_nonneg (slice i)]
    calc (∑ i : n, ∑ a : m, ‖(Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ)
            ((1 : Matrix n n ℂ) ⊗ₖ P) z).ofLp (i, a)‖ ^ 2)
        ≤ ∑ i : n, ‖P‖ ^ 2 * ‖slice i‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
      _ = ‖P‖ ^ 2 * ∑ i : n, ‖slice i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ‖P‖ ^ 2 * ‖z‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun i _ => EuclideanSpace.norm_sq_eq (slice i)
      _ = (‖P‖ * ‖z‖) ^ 2 := (mul_pow _ _ _).symm
  exact le_of_sq_le_sq_nonneg hsq (by positivity)

/-- Right-identity Kronecker amplification `A ⊗ₖ I_m` preserves the L² operator norm bound `≤ ‖A‖`. -/
theorem norm_kronecker_one_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) :
    ‖A ⊗ₖ (1 : Matrix m m ℂ)‖ ≤ ‖A‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z => ?_
  let slice (a : m) : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i => z.ofLp (i, a))
  have hslice_eval : ∀ (i : n) (a : m),
      (Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix m m ℂ)) z).ofLp (i, a) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (slice a)).ofLp i := by
    intro i a
    change ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp) (i, a) = (A *ᵥ (slice a).ofLp) i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, slice]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsq : ‖Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix m m ℂ)) z‖ ^ 2 ≤
      (‖A‖ * ‖z‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
    have hcol : ∀ a : m,
        (∑ i : n, ‖(Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ)
          (A ⊗ₖ (1 : Matrix m m ℂ)) z).ofLp (i, a)‖ ^ 2)
          ≤ ‖A‖ ^ 2 * ‖slice a‖ ^ 2 := by
      intro a
      simp_rw [hslice_eval _ a, ← EuclideanSpace.norm_sq_eq]
      have hle : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (slice a)‖ ≤ ‖A‖ * ‖slice a‖ := by
        simpa [← Matrix.cstar_norm_def] using
          ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) (slice a)
      nlinarith [hle, norm_nonneg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A (slice a)),
        norm_nonneg A, norm_nonneg (slice a)]
    calc (∑ a : m, ∑ i : n, ‖(Matrix.toEuclideanCLM (n := n × m) (𝕜 := ℂ)
            (A ⊗ₖ (1 : Matrix m m ℂ)) z).ofLp (i, a)‖ ^ 2)
        ≤ ∑ a : m, ‖A‖ ^ 2 * ‖slice a‖ ^ 2 := Finset.sum_le_sum fun a _ => hcol a
      _ = ‖A‖ ^ 2 * ∑ a : m, ‖slice a‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = ‖A‖ ^ 2 * ‖z‖ ^ 2 := by
          congr 1
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => EuclideanSpace.norm_sq_eq (slice a)
      _ = (‖A‖ * ‖z‖) ^ 2 := (mul_pow _ _ _).symm
  exact le_of_sq_le_sq_nonneg hsq (by positivity)

/-- Submultiplicativity of Kronecker product in the L² operator norm: `‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_kronecker_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (B : Matrix m m ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ B) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (norm_kronecker_one_le A) (norm_one_kronecker_le B)
      (norm_nonneg _) (norm_nonneg A))

end KroneckerL2Norms

section CompleteVonNeumannInequality

private lemma defect_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : ‖A‖ ≤ 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((1 : Matrix (Fin n) (Fin n) ℂ) - ((r ^ 2 : ℝ) : ℂ) • (Aᴴ * A)).PosSemidef := by
  have hherm : ((1 : Matrix (Fin n) (Fin n) ℂ) - ((r ^ 2 : ℝ) : ℂ) • (Aᴴ * A)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun x => ?_
  let ux : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 x
  have hAx_le : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux‖ ≤ ‖ux‖ := by
    calc ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux‖
        ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖ux‖ :=
          ContinuousLinearMap.le_opNorm _ ux
      _ = ‖A‖ * ‖ux‖ := by rw [← Matrix.cstar_norm_def]
      _ ≤ 1 * ‖ux‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
      _ = ‖ux‖ := one_mul _
  have hrAx : r ^ 2 * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux‖ ^ 2 ≤ ‖ux‖ ^ 2 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux‖ ^ 2 ≤ ‖ux‖ ^ 2 := by
      nlinarith [hAx_le, norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux), norm_nonneg ux]
    nlinarith [sq_nonneg r, sq_nonneg ‖ux‖]
  have hdot1 : star x ⬝ᵥ x = ((‖ux‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, ux]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hdot2 : star x ⬝ᵥ ((Aᴴ * A) *ᵥ x) =
      ((‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ux‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
      star_star, EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rfl
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, hdot1, hdot2]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.nonneg_iff]
  exact ⟨by rw [Complex.ofReal_re]; linarith [hrAx], (Complex.ofReal_im _).symm⟩

private lemma sum_kronecker {ι l m : Type*} (s : Finset ι) (f : ι → Matrix l l ℂ)
    (Q : Matrix m m ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ Q = ∑ i ∈ s, (f i) ⊗ₖ Q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

private lemma sub_kronecker {l m : Type*} (X Y : Matrix l l ℂ) (Q : Matrix m m ℂ) :
    (X - Y) ⊗ₖ Q = X ⊗ₖ Q - Y ⊗ₖ Q := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [sub_mul]

private lemma l2_norm_pow_le {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    ‖X ^ k‖ ≤ ‖X‖ ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma natAbs_sub_lt_of_lt {a b M : ℕ} (ha : a < M) (hb : b < M) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) < M := by
  omega

private lemma addChar_sum_zmod_int {M : ℕ} [NeZero M] {z : ℤ}
    (hz : Int.natAbs z < M) :
    (∑ s : ZMod M, ZMod.stdAddChar (s * (z : ZMod M))) =
      if z = 0 then (M : ℂ) else 0 := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar M), ZMod.card]
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hzne : (z : ZMod M) ≠ 0 := by
      intro hc
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
      have hdiv : M ∣ Int.natAbs z := Int.natCast_dvd.mp hc
      have hpos : 0 < Int.natAbs z := Int.natAbs_pos.mpr hz0
      exact Nat.not_lt.mpr (Nat.le_of_dvd hpos hdiv) hz
    simp [hz0, hzne]

private lemma phase_pow_eq {M : ℕ} [NeZero M] (s : ZMod M) (k : ℕ) :
    (ZMod.stdAddChar s) ^ k = ZMod.stdAddChar (s * (k : ZMod M)) := by
  induction k with
  | zero => simp [AddChar.map_zero_eq_one]
  | succ k ih =>
    rw [pow_succ, ih, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

private lemma phase_pow_mul_star {M : ℕ} [NeZero M] (s : ZMod M) (a b : ℕ) :
    (ZMod.stdAddChar s) ^ a * star ((ZMod.stdAddChar s) ^ b) =
      ZMod.stdAddChar (s * (((a : ℤ) - (b : ℤ) : ℤ) : ZMod M)) := by
  rw [phase_pow_eq, phase_pow_eq, RCLike.star_def,
    AddChar.starComp_apply (by rw [ZMod.ringChar_zmod_n]; exact NeZero.pos M),
    AddChar.inv_apply, ← AddChar.map_add_eq_mul]
  congr 1
  push_cast
  ring

private lemma norm_stdAddChar_eq_one {M : ℕ} [NeZero M] (s : ZMod M) :
    ‖ZMod.stdAddChar s‖ = 1 := by
  have h1 : (ZMod.stdAddChar s) ^ M = 1 := by
    rw [phase_pow_eq, ZMod.natCast_self, mul_zero, AddChar.map_zero_eq_one]
  exact Complex.norm_eq_one_of_pow_eq_one h1 (NeZero.ne M)

/-- Telescoping identity for defect powers:
`∑_{j=0}^{K-1} (Bᴴ)^j (1 - Bᴴ B) B^j = 1 - (Bᴴ)^K B^K`. -/
private lemma sum_range_defect_telescope {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (K : ℕ) :
    (∑ j ∈ Finset.range K, (Bᴴ ^ j) * ((1 : Matrix (Fin n) (Fin n) ℂ) - Bᴴ * B) * (B ^ j)) =
      1 - (Bᴴ ^ K) * (B ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (Bᴴ ^ K) * ((1 : Matrix (Fin n) (Fin n) ℂ) - Bᴴ * B) * (B ^ K) =
        (Bᴴ ^ K) * (B ^ K) - (Bᴴ ^ (K + 1)) * (B ^ (K + 1)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, pow_succ, pow_succ']
      simp only [Matrix.mul_assoc]
    rw [hstep]
    abel

private lemma defect_poly_gram {n : ℕ} (Dr Ar : Matrix (Fin n) (Fin n) ℂ)
    (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) (L : ℕ) (z : ℂ) :
    (Dr * ∑ j ∈ Finset.range L, (star z) ^ j • (Ar ^ j))ᴴ *
      (Dr * ∑ l ∈ Finset.range L, (star z) ^ l • (Ar ^ l)) =
      ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
        (z ^ j * star (z ^ l)) • ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) := by
  have hL : (Dr * ∑ j ∈ Finset.range L, (star z) ^ j • (Ar ^ j))ᴴ =
      (∑ j ∈ Finset.range L, z ^ j • (Arᴴ ^ j)) * Drᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, star_pow, star_star, Matrix.conjTranspose_pow]
  rw [hL]
  calc ((∑ j ∈ Finset.range L, z ^ j • (Arᴴ ^ j)) * Drᴴ) *
        (Dr * ∑ l ∈ Finset.range L, (star z) ^ l • (Ar ^ l))
      = (∑ j ∈ Finset.range L, z ^ j • (Arᴴ ^ j)) *
          ((1 - Arᴴ * Ar) * ∑ l ∈ Finset.range L, (star z) ^ l • (Ar ^ l)) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Drᴴ Dr, hDr_sq]
    _ = ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
          (z ^ j * star (z ^ l)) • ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) := by
          rw [Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_sum, Matrix.mul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, star_pow]
          simp only [Matrix.mul_assoc]

private lemma inner_kronecker_gram {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin m) (Fin m) ℂ)
    (u v : EuclideanSpace ℂ (Fin n × Fin m)) :
    inner ℂ v (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) ((Cᴴ * C) ⊗ₖ Q) u) =
      inner ℂ (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) (C ⊗ₖ 1) v)
        (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) (1 ⊗ₖ Q)
          (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) (C ⊗ₖ 1) u)) := by
  have hkr : (Cᴴ * C) ⊗ₖ Q =
      (C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))ᴴ *
        (((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ Q) *
          (C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hkr, inner_toEuclideanCLM_eq_dotProduct, inner_toEuclideanCLM_eq_dotProduct]
  change star v.ofLp ⬝ᵥ (((C ⊗ₖ 1)ᴴ * ((1 ⊗ₖ Q) * (C ⊗ₖ 1))) *ᵥ u.ofLp) =
    star ((C ⊗ₖ 1) *ᵥ v.ofLp) ⬝ᵥ ((1 ⊗ₖ Q) *ᵥ ((C ⊗ₖ 1) *ᵥ u.ofLp))
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.dotProduct_mulVec]

private lemma inner_gram_kronecker_one {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n × Fin m)) :
    inner ℂ v (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
        ((Cᴴ * C) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v) =
      ((‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
        (C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_kronecker_gram C 1 v v, Matrix.one_kronecker_one, map_one]
  change inner ℂ
    (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) (C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v)
    (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) (C ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v)
      = _
  rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

private lemma opNorm_le_of_norm_inner_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (T : E →L[ℂ] E) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ x y : E, ‖y‖ = 1 → ‖inner ℂ y (T x)‖ ≤ S * ‖x‖) : ‖T‖ ≤ S := by
  refine ContinuousLinearMap.opNorm_le_bound T hS fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; positivity
  have hy_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
  have hy_norm : ‖((‖T x‖ : ℂ)⁻¹) • T x‖ = 1 := by
    simp [norm_smul, inv_mul_cancel₀ hy_pos.ne']
  have hval : inner ℂ (((‖T x‖ : ℂ)⁻¹) • T x) (T x) = (‖T x‖ : ℂ) := by
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, map_inv₀, Complex.conj_ofReal]
    field_simp [Complex.ofReal_ne_zero.mpr hy_pos.ne']
    rfl
  have hle := h x _ hy_norm
  rwa [hval, Complex.norm_real, Real.norm_of_nonneg hy_pos.le] at hle

/-- The phase-twisted defect factor `D · ∑_{j<L} (ζ_s^*)^j A^j` at the `M`-th root of
unity `ζ_s = ZMod.stdAddChar s`. -/
private noncomputable def phaseFactor {n : ℕ} (M : ℕ) [NeZero M]
    (Dr Ar : Matrix (Fin n) (Fin n) ℂ) (L : ℕ) (s : ZMod M) : Matrix (Fin n) (Fin n) ℂ :=
  Dr * ∑ j ∈ Finset.range L, (star (ZMod.stdAddChar s)) ^ j • (Ar ^ j)

private lemma phaseFactor_gram {n M : ℕ} [NeZero M] (Dr Ar : Matrix (Fin n) (Fin n) ℂ)
    (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) (L : ℕ) (s : ZMod M) :
    (phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s =
      ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
        ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l)) •
          ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) :=
  defect_poly_gram Dr Ar hDr_sq L (ZMod.stdAddChar s)

/-- Discrete Poisson–Parseval average: the `k`-th Fourier coefficient of the Gram
family `s ↦ C_sᴴ C_s` over `ZMod M` is `A^k - (Aᴴ)^{L-k} A^L`. -/
private lemma avg_phaseFactor_gram {n M : ℕ} [NeZero M] (Dr Ar : Matrix (Fin n) (Fin n) ℂ)
    (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) {L k : ℕ} (hkL : k ≤ L) (hLM : L + k ≤ M) :
    ((M : ℂ)⁻¹) • ∑ s : ZMod M, (ZMod.stdAddChar s) ^ k •
        ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) =
      Ar ^ k - (Arᴴ ^ (L - k)) * (Ar ^ L) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hin : ∀ s : ZMod M, (ZMod.stdAddChar s) ^ k •
      ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) =
      ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
        ((ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) •
          ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) := by
    intro s
    rw [phaseFactor_gram Dr Ar hDr_sq, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl fun s _ => hin s, Finset.sum_comm]
  have hswap : (∑ j ∈ Finset.range L, ∑ s : ZMod M, ∑ l ∈ Finset.range L,
      ((ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) •
        ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l))) =
      ∑ j ∈ Finset.range L, ∑ l ∈ Finset.range L,
        (∑ s : ZMod M,
          (ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) •
          ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => (Finset.sum_smul).symm
  rw [hswap, Finset.smul_sum]
  have hrow : ∀ j ∈ Finset.range L,
      ((M : ℂ)⁻¹) • (∑ l ∈ Finset.range L,
        (∑ s : ZMod M,
          (ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) •
          ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l))) =
        if j + k < L then ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ j)) * (Ar ^ k) else 0 := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hphase_jl : ∀ (l : ℕ), l < L →
        (∑ s : ZMod M,
          (ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) =
          if l = j + k then (M : ℂ) else 0 := by
      intro l hl
      have hph : ∀ s : ZMod M,
          (ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l)) =
            ZMod.stdAddChar (s * ((((j + k : ℕ) : ℤ) - (l : ℤ) : ℤ) : ZMod M)) := by
        intro s
        rw [← mul_assoc, ← pow_add, add_comm k j, phase_pow_mul_star]
      simp_rw [hph]
      have hjk_lt_M : j + k < M := by omega
      have hl_lt_M : l < M := by omega
      rw [addChar_sum_zmod_int (natAbs_sub_lt_of_lt hjk_lt_M hl_lt_M)]
      by_cases hlj : l = j + k
      · subst hlj; simp
      · rw [ite_eq_right (by omega : ((j + k : ℕ) : ℤ) - (l : ℤ) ≠ 0), ite_eq_right hlj]
    by_cases hjk : j + k < L
    · rw [ite_eq_left hjk, Finset.sum_eq_single (j + k)]
      · rw [hphase_jl _ hjk, ite_eq_left rfl, smul_smul, inv_mul_cancel₀ hM_ne, one_smul, pow_add]
        simp only [Matrix.mul_assoc]
      · intro l hl hljk
        rw [Finset.mem_range] at hl
        rw [hphase_jl l hl, ite_eq_right hljk, zero_smul]
      · intro hc; exact absurd (Finset.mem_range.mpr hjk) hc
    · rw [ite_eq_right hjk]
      have h0 : ∑ l ∈ Finset.range L,
          (∑ s : ZMod M,
            (ZMod.stdAddChar s) ^ k * ((ZMod.stdAddChar s) ^ j * star ((ZMod.stdAddChar s) ^ l))) •
            ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ l)) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        rw [Finset.mem_range] at hl
        rw [hphase_jl l hl, ite_eq_right (by omega), zero_smul]
      rw [h0, smul_zero]
  rw [Finset.sum_congr rfl hrow]
  have hsum_trunc :
      (∑ j ∈ Finset.range L,
        if j + k < L then ((Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ j)) * (Ar ^ k) else 0) =
      (∑ j ∈ Finset.range (L - k), (Arᴴ ^ j) * (1 - Arᴴ * Ar) * (Ar ^ j)) * (Ar ^ k) := by
    rw [Finset.sum_mul]
    conv_lhs => rw [← Finset.sum_filter]
    have hflt : (Finset.range L).filter (fun j => j + k < L) = Finset.range (L - k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hflt]
  rw [hsum_trunc, sum_range_defect_telescope Ar (L - k), Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hkL]

/-- Averaged Parseval bound: `M⁻¹ ∑_s ‖(C_s ⊗ 1) v‖² ≤ ‖v‖²`. -/
private lemma avg_norm_sq_phaseFactor_le {n m M : ℕ} [NeZero M]
    (Dr Ar : Matrix (Fin n) (Fin n) ℂ) (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) {L : ℕ} (hLM : L ≤ M)
    (v : EuclideanSpace ℂ (Fin n × Fin m)) :
    (M : ℝ)⁻¹ * (∑ s : ZMod M,
      ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
        (phaseFactor M Dr Ar L s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v‖ ^ 2) ≤ ‖v‖ ^ 2 := by
  have hW_avg : ((M : ℂ)⁻¹) • (∑ s : ZMod M,
      (phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) =
      (1 : Matrix (Fin n) (Fin n) ℂ) - (Arᴴ ^ L) * (Ar ^ L) := by
    have h := avg_phaseFactor_gram Dr Ar hDr_sq (k := 0) (Nat.zero_le L) (by omega : L + 0 ≤ M)
    simpa using h
  have hid : Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) 1 v = v := by
    rw [map_one]; rfl
  have hre_sum :
      (M : ℝ)⁻¹ * (∑ s : ZMod M,
        ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
          (phaseFactor M Dr Ar L s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) v‖ ^ 2) =
      (inner ℂ v (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
        ((((M : ℂ)⁻¹) • ∑ s : ZMod M, (phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) ⊗ₖ
          (1 : Matrix (Fin m) (Fin m) ℂ)) v)).re := by
    rw [Matrix.smul_kronecker, sum_kronecker, map_smul, smul_apply,
      inner_smul_right, map_sum, sum_apply, inner_sum]
    simp_rw [inner_gram_kronecker_one]
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hvv : (inner ℂ v v).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [hre_sum, hW_avg, ← Matrix.conjTranspose_pow, sub_kronecker, Matrix.one_kronecker_one,
    map_sub, sub_apply, inner_sub_right, hid, inner_gram_kronecker_one, Complex.sub_re, hvv,
    Complex.ofReal_re]
  exact sub_le_self _ (sq_nonneg _)

/-- The averaged operator `M⁻¹ ∑_s (C_sᴴ C_s) ⊗ P(ζ_s)` is bounded by the supremum of
`‖P‖` on the unit circle. -/
private lemma norm_avg_gram_kronecker_le {n m d M : ℕ} [NeZero M]
    (Dr Ar : Matrix (Fin n) (Fin n) ℂ) (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) {L : ℕ} (hLM : L ≤ M)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) {S : ℝ} (hS_nn : 0 ≤ S)
    (hS_ge : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖polynomialValue B z‖ ≤ S) :
    ‖((M : ℂ)⁻¹) • ∑ s : ZMod M,
      ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) ⊗ₖ
        polynomialValue B (ZMod.stdAddChar s)‖ ≤ S := by
  have hM_pos : 0 < M := NeZero.pos M
  rw [Matrix.cstar_norm_def]
  refine opNorm_le_of_norm_inner_le _ hS_nn fun x y hy_norm => ?_
  let Cx (s : ZMod M) : EuclideanSpace ℂ (Fin n × Fin m) :=
    Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
      (phaseFactor M Dr Ar L s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) x
  let Cy (s : ZMod M) : EuclideanSpace ℂ (Fin n × Fin m) :=
    Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
      (phaseFactor M Dr Ar L s ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) y
  have hexp_T : inner ℂ y (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
      (((M : ℂ)⁻¹) • ∑ s : ZMod M,
        ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) ⊗ₖ
          polynomialValue B (ZMod.stdAddChar s)) x) =
      ((M : ℂ)⁻¹) * ∑ s : ZMod M,
        inner ℂ (Cy s)
          (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s)) (Cx s)) := by
    rw [map_smul, smul_apply, inner_smul_right, map_sum,
      sum_apply, inner_sum]
    exact congrArg _ (Finset.sum_congr rfl fun s _ =>
      inner_kronecker_gram (phaseFactor M Dr Ar L s) _ x y)
  rw [hexp_T, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le :
      ‖∑ s : ZMod M, inner ℂ (Cy s)
        (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
          ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s)) (Cx s))‖
      ≤ S * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖ := by
    calc _ ≤ ∑ s : ZMod M, ‖inner ℂ (Cy s)
              (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
                ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s))
                (Cx s))‖ :=
            norm_sum_le _ _
      _ ≤ ∑ s : ZMod M, S * (‖Cy s‖ * ‖Cx s‖) := by
          refine Finset.sum_le_sum fun s _ => ?_
          have hP_le : ‖polynomialValue B (ZMod.stdAddChar s)‖ ≤ S :=
            hS_ge _ (norm_stdAddChar_eq_one s).le
          have h1P : ‖(1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ
              polynomialValue B (ZMod.stdAddChar s)‖ ≤ S :=
            (norm_one_kronecker_le _).trans hP_le
          have hop : ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
              ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s))
              (Cx s)‖ ≤ S * ‖Cx s‖ := by
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            rw [← Matrix.cstar_norm_def]
            exact mul_le_mul_of_nonneg_right h1P (norm_nonneg _)
          calc _ ≤ ‖Cy s‖ * ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
                  ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s))
                  (Cx s)‖ := norm_inner_le_norm _ _
            _ ≤ ‖Cy s‖ * (S * ‖Cx s‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg _)
            _ = S * (‖Cy s‖ * ‖Cx s‖) := by ring
      _ = S * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖ := (Finset.mul_sum _ _ _).symm
  have hcs_avg : (M : ℝ)⁻¹ * (∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) ≤ ‖x‖ := by
    have hy_q : (M : ℝ)⁻¹ * (∑ s : ZMod M, ‖Cy s‖ ^ 2) ≤ ‖y‖ ^ 2 :=
      avg_norm_sq_phaseFactor_le Dr Ar hDr_sq hLM y
    rw [hy_norm, one_pow] at hy_q
    have hx_q : (M : ℝ)⁻¹ * (∑ s : ZMod M, ‖Cx s‖ ^ 2) ≤ ‖x‖ ^ 2 :=
      avg_norm_sq_phaseFactor_le Dr Ar hDr_sq hLM x
    have hM_pos_r : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    have hprod_sq : ((M : ℝ)⁻¹ * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) ^ 2 ≤ ‖x‖ ^ 2 := by
      calc ((M : ℝ)⁻¹ * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) ^ 2
          = (M : ℝ)⁻¹ ^ 2 * (∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) ^ 2 := mul_pow _ _ _
        _ ≤ (M : ℝ)⁻¹ ^ 2 * ((∑ s : ZMod M, ‖Cy s‖ ^ 2) * (∑ s : ZMod M, ‖Cx s‖ ^ 2)) := by
            have hsq_cs : (∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) ^ 2 ≤
                (∑ s : ZMod M, ‖Cy s‖ ^ 2) * (∑ s : ZMod M, ‖Cx s‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
            exact mul_le_mul_of_nonneg_left hsq_cs (by positivity)
        _ = ((M : ℝ)⁻¹ * ∑ s : ZMod M, ‖Cy s‖ ^ 2) *
              ((M : ℝ)⁻¹ * ∑ s : ZMod M, ‖Cx s‖ ^ 2) := by ring
        _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul hy_q hx_q
              (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) zero_le_one
        _ = ‖x‖ ^ 2 := one_mul _
    exact le_of_sq_le_sq_nonneg hprod_sq (norm_nonneg x)
  calc (M : ℝ)⁻¹ * ‖∑ s : ZMod M, inner ℂ (Cy s)
          (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ)
            ((1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ polynomialValue B (ZMod.stdAddChar s)) (Cx s))‖
      ≤ (M : ℝ)⁻¹ * (S * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = S * ((M : ℝ)⁻¹ * ∑ s : ZMod M, ‖Cy s‖ * ‖Cx s‖) := by ring
    _ ≤ S * ‖x‖ := mul_le_mul_of_nonneg_left hcs_avg hS_nn

/-- The averaged operator equals `P[A]` up to the truncation remainder
`∑_k ((Aᴴ)^{L-k} A^L) ⊗ B_k`. -/
private lemma avg_gram_kronecker_eq {n m d M : ℕ} [NeZero M]
    (Dr Ar : Matrix (Fin n) (Fin n) ℂ) (hDr_sq : Drᴴ * Dr = 1 - Arᴴ * Ar) {L : ℕ}
    (hdL : d ≤ L) (hLM : L + d ≤ M) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ((M : ℂ)⁻¹) • ∑ s : ZMod M,
      ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) ⊗ₖ
        polynomialValue B (ZMod.stdAddChar s) =
      tensorEvaluation Ar B -
        ∑ k : Fin (d + 1), ((Arᴴ ^ (L - (k : ℕ))) * (Ar ^ L)) ⊗ₖ (B k) := by
  have hkr_sum : ∀ s : ZMod M,
      ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s) ⊗ₖ
          polynomialValue B (ZMod.stdAddChar s) =
        ∑ k : Fin (d + 1), ((ZMod.stdAddChar s) ^ (k : ℕ) •
          ((phaseFactor M Dr Ar L s)ᴴ * phaseFactor M Dr Ar L s)) ⊗ₖ (B k) := by
    intro s
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [polynomialValue, Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun s _ => hkr_sum s, Finset.sum_comm, Finset.smul_sum,
    tensorEvaluation, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk_le : (k : ℕ) ≤ d := Nat.lt_succ_iff.mp k.isLt
  rw [← sum_kronecker, ← Matrix.smul_kronecker,
    avg_phaseFactor_gram Dr Ar hDr_sq (by omega : (k : ℕ) ≤ L) (by omega : L + (k : ℕ) ≤ M),
    sub_kronecker]

/-- **Complete Matrix-Valued Contraction von Neumann Inequality (`‖A‖ ≤ 1`, constant `1`)**:
for ALL base dimensions `n`, ALL coefficient dimensions `m`, ALL degrees `d`,
every contraction `A : Matrix (Fin n) (Fin n) ℂ` (`‖A‖ ≤ 1`), and every
`M_m(ℂ)`-valued polynomial `B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ`,

  `‖tensorEvaluation A B‖ ≤ diskMaximum B 0 1`. -/
theorem norm_tensorEvaluation_le_diskMaximum_of_norm_le_one {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ‖A‖ ≤ 1)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ‖tensorEvaluation A B‖ ≤ diskMaximum B 0 1 := by
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hcont_P : Continuous (fun z : ℂ => ‖polynomialValue B z‖) :=
    continuous_norm.comp (continuous_finsetSum Finset.univ fun k _ =>
      (continuous_pow (k : ℕ)).smul continuous_const)
  have hbdd : BddAbove ((fun z => ‖polynomialValue B z‖) '' Metric.closedBall (0 : ℂ) 1) :=
    (hcompact.image hcont_P).bddAbove
  set S : ℝ := diskMaximum B 0 1
  have hS_ge : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖polynomialValue B z‖ ≤ S := by
    intro z hz
    exact le_csSup hbdd ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩
  have hS_nn : 0 ≤ S := (norm_nonneg (polynomialValue B 0)).trans (hS_ge 0 (by simp))
  have hstrict : ∀ r : ℝ, 0 ≤ r → r < 1 → ‖tensorEvaluation ((r : ℂ) • A) B‖ ≤ S := by
    intro r hr0 hr1
    set Ar : Matrix (Fin n) (Fin n) ℂ := (r : ℂ) • A
    have hdef_psd : ((1 : Matrix (Fin n) (Fin n) ℂ) - Arᴴ * Ar).PosSemidef := by
      have hArH : Arᴴ * Ar = ((r ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
        simp only [Ar, Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, sq]
      rw [hArH]
      exact defect_posSemidef hA hr0 hr1.le
    set Dr : Matrix (Fin n) (Fin n) ℂ := CFC.sqrt ((1 : Matrix (Fin n) (Fin n) ℂ) - Arᴴ * Ar)
    have hDr_herm : Drᴴ = Dr :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian.eq
    have hDr_sq : Drᴴ * Dr = (1 : Matrix (Fin n) (Fin n) ℂ) - Arᴴ * Ar := by
      rw [hDr_herm]
      exact CFC.sqrt_mul_sqrt_self _ hdef_psd.nonneg
    have hAr_norm : ‖Ar‖ ≤ r := by
      have h : ‖Ar‖ = r * ‖A‖ := by
        simp only [Ar, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0]
      rw [h]
      exact mul_le_of_le_one_right hr0 hA
    have hArH_norm : ‖Arᴴ‖ ≤ r := by
      rw [← Matrix.star_eq_conjTranspose, norm_star]; exact hAr_norm
    let approxNorm (N : ℕ) : ℝ :=
      ∑ k : Fin (d + 1), r ^ (N + d + 1) * ‖B k‖
    have h_up_to_err : ∀ N : ℕ, ‖tensorEvaluation Ar B‖ ≤ S + approxNorm N := by
      intro N
      have hM_nz : NeZero (N + d + 1 + d + 1) := ⟨by omega⟩
      have hT_le := norm_avg_gram_kronecker_le (M := N + d + 1 + d + 1) Dr Ar hDr_sq
        (L := N + d + 1) (by omega) B hS_nn hS_ge
      rw [avg_gram_kronecker_eq Dr Ar hDr_sq (by omega) (by omega) B] at hT_le
      have herr_le :
          ‖∑ k : Fin (d + 1), ((Arᴴ ^ (N + d + 1 - (k : ℕ))) * (Ar ^ (N + d + 1))) ⊗ₖ (B k)‖ ≤
            approxNorm N := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        refine (norm_kronecker_le _ _).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have h1 : ‖Arᴴ ^ (N + d + 1 - (k : ℕ))‖ ≤ 1 := by
          calc ‖Arᴴ ^ (N + d + 1 - (k : ℕ))‖
              ≤ ‖Arᴴ‖ ^ (N + d + 1 - (k : ℕ)) := l2_norm_pow_le _ _
            _ ≤ 1 ^ (N + d + 1 - (k : ℕ)) :=
                pow_le_pow_left₀ (norm_nonneg _) (hArH_norm.trans hr1.le) _
            _ = 1 := one_pow _
        have h2 : ‖Ar ^ (N + d + 1)‖ ≤ r ^ (N + d + 1) :=
          (l2_norm_pow_le Ar _).trans (pow_le_pow_left₀ (norm_nonneg _) hAr_norm _)
        calc ‖(Arᴴ ^ (N + d + 1 - (k : ℕ))) * (Ar ^ (N + d + 1))‖
            ≤ ‖Arᴴ ^ (N + d + 1 - (k : ℕ))‖ * ‖Ar ^ (N + d + 1)‖ := norm_mul_le _ _
          _ ≤ 1 * r ^ (N + d + 1) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
          _ = r ^ (N + d + 1) := one_mul _
      have htri := norm_sub_norm_le (tensorEvaluation Ar B)
        (∑ k : Fin (d + 1), ((Arᴴ ^ (N + d + 1 - (k : ℕ))) * (Ar ^ (N + d + 1))) ⊗ₖ (B k))
      linarith [hT_le, herr_le, htri]
    have htend : Filter.Tendsto (fun N : ℕ => S + approxNorm N) Filter.atTop (nhds (S + 0)) := by
      refine Filter.Tendsto.const_add S ?_
      have hterm : ∀ k : Fin (d + 1),
          Filter.Tendsto (fun N : ℕ => r ^ (N + d + 1) * ‖B k‖) Filter.atTop (nhds 0) := by
        intro k
        have hpow : Filter.Tendsto (fun N : ℕ => r ^ (N + (d + 1))) Filter.atTop (nhds 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (Filter.tendsto_add_atTop_nat (d + 1))
        simpa [Nat.add_assoc] using hpow.mul_const ‖B k‖
      simpa using tendsto_finsetSum Finset.univ fun k _ => hterm k
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Filter.Eventually.of_forall h_up_to_err)
  let rseq : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
  have hr_tend : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun j : ℕ => 1 / (((j + 1 : ℕ) : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun j => ?_
      push_cast
      ring_nf
    simpa [rseq] using tendsto_const_nhds.sub h0
  have hcont_r : Continuous (fun r : ℝ => ‖tensorEvaluation ((r : ℂ) • A) B‖) := by
    refine continuous_norm.comp (continuous_finsetSum Finset.univ fun k _ => ?_)
    have hsmul_pow : ∀ r : ℝ, (((r : ℂ) • A) ^ (k : ℕ)) ⊗ₖ (B k) =
        ((r : ℂ) ^ (k : ℕ)) • ((A ^ (k : ℕ)) ⊗ₖ (B k)) := by
      intro r
      rw [smul_pow]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp [mul_assoc]
    simp_rw [hsmul_pow]
    exact (Complex.continuous_ofReal.pow (k : ℕ)).smul continuous_const
  have htend_norm : Filter.Tendsto (fun j : ℕ => ‖tensorEvaluation ((rseq j : ℂ) • A) B‖)
      Filter.atTop (nhds ‖tensorEvaluation (((1 : ℝ) : ℂ) • A) B‖) :=
    (hcont_r.tendsto 1).comp hr_tend
  simp only [Complex.ofReal_one, one_smul] at htend_norm
  refine le_of_tendsto htend_norm (Filter.Eventually.of_forall fun j => ?_)
  apply hstrict (rseq j)
  · dsimp [rseq]
    have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have hdiv : 1 / ((j : ℝ) + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  · dsimp [rseq]
    have hpos : 0 < 1 / ((j : ℝ) + 2) := by positivity
    linarith

/-- **Scaled Disk Complete von Neumann Inequality (`‖A‖ ≤ R`)**:
for any `R ≥ 0` and `‖A‖ ≤ R`, `‖tensorEvaluation A B‖ ≤ diskMaximum B 0 R`. -/
theorem norm_tensorEvaluation_le_closedBall_of_norm_le {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) {R : ℝ} (hR : 0 ≤ R) (hA : ‖A‖ ≤ R)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ‖tensorEvaluation A B‖ ≤ diskMaximum B 0 R := by
  rcases hR.eq_or_lt with rfl | hR_pos
  · have hA0 : A = 0 := norm_le_zero_iff.mp hA
    subst hA0
    have hT0 : tensorEvaluation (0 : Matrix (Fin n) (Fin n) ℂ) B =
        (1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (B 0) := by
      unfold tensorEvaluation
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        have hk_ne : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [zero_pow hk_ne]
        ext ⟨i, a⟩ ⟨j, b⟩; simp
      · intro h; exact absurd (Finset.mem_univ 0) h
    have hP0 : polynomialValue B 0 = B 0 := by
      unfold polynomialValue
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        have hk_ne : (k : ℕ) ≠ 0 := fun h => hk0 (Fin.ext h)
        rw [zero_pow hk_ne, zero_smul]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hT0]
    calc ‖(1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ B 0‖
        ≤ ‖B 0‖ := norm_one_kronecker_le (B 0)
      _ = diskMaximum B 0 0 := by
          unfold diskMaximum
          rw [Metric.closedBall_zero, Set.image_singleton, csSup_singleton, hP0]
  · let A₁ : Matrix (Fin n) (Fin n) ℂ := ((R : ℂ)⁻¹) • A
    have hA₁ : ‖A₁‖ ≤ 1 := by
      dsimp [A₁]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      exact (inv_mul_le_iff₀ hR_pos).mpr (by rwa [mul_one])
    let B_R : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ := fun k => ((R : ℂ) ^ (k : ℕ)) • B k
    have hT_eq : tensorEvaluation A B = tensorEvaluation A₁ B_R := by
      unfold tensorEvaluation
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [A₁, B_R]
      rw [smul_pow]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
      have hrc : (((R : ℂ)⁻¹) ^ (k : ℕ)) * ((R : ℂ) ^ (k : ℕ)) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_pow]
      calc (A ^ (k : ℕ)) i j * B k a b
          = ((((R : ℂ)⁻¹) ^ (k : ℕ)) * ((R : ℂ) ^ (k : ℕ))) *
              ((A ^ (k : ℕ)) i j * B k a b) := by rw [hrc, one_mul]
        _ = ((((R : ℂ)⁻¹) ^ (k : ℕ)) * (A ^ (k : ℕ)) i j) *
              (((R : ℂ) ^ (k : ℕ)) * B k a b) := by ring
    have hset_eq :
        ((fun z => ‖polynomialValue B_R z‖) '' Metric.closedBall (0 : ℂ) 1) =
          ((fun z => ‖polynomialValue B z‖) '' Metric.closedBall (0 : ℂ) R) := by
      ext y
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        refine ⟨(R : ℂ) * w, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le]
          exact mul_le_of_le_one_right hR_pos.le hw
        · have hp : polynomialValue B_R w = polynomialValue B ((R : ℂ) * w) := by
            unfold polynomialValue
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [B_R]
            rw [mul_pow, smul_smul, mul_comm (w ^ (k : ℕ))]
          exact congrArg norm hp.symm
      · rintro ⟨z, hz, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hz
        refine ⟨(R : ℂ)⁻¹ * z, ?_, ?_⟩
        · rw [Metric.mem_closedBall, dist_zero_right, norm_mul, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hR_pos.le]
          exact (inv_mul_le_iff₀ hR_pos).mpr (by rwa [mul_one])
        · have hp : polynomialValue B_R ((R : ℂ)⁻¹ * z) = polynomialValue B z := by
            unfold polynomialValue
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp [B_R]
            rw [mul_pow, smul_smul]
            congr 1
            rw [mul_right_comm, ← mul_pow,
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_pow, one_mul]
          exact congrArg norm hp
    have hdisk_eq : diskMaximum B_R 0 1 = diskMaximum B 0 R := by
      unfold diskMaximum
      rw [hset_eq]
    rw [hT_eq, ← hdisk_eq]
    exact norm_tensorEvaluation_le_diskMaximum_of_norm_le_one A₁ hA₁ B_R

/-- **Constant-`1` Complete Numerical-Range Bound for Hermitian Matrices**:
for any Hermitian `A : Matrix (Fin n) (Fin n) ℂ` (`0 < n`) and any `M_m(ℂ)`-valued
polynomial `B`, `‖tensorEvaluation A B‖ ≤ rangeMaximum A B`. -/
theorem norm_tensorEvaluation_le_rangeMaximum_of_isHermitian {n m d : ℕ}
    (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ‖tensorEvaluation A B‖ ≤ rangeMaximum A B := by
  let U : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary
  let ev : Fin n → ℝ := hA.eigenvalues
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (ev i : ℂ))
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hUH_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hspec : A = U * D * Uᴴ := hA.spectral_theorem
  have hpow : ∀ k : ℕ, A ^ k = U * (D ^ k) * Uᴴ := by
    intro k
    induction k with
    | zero => simp [hU_mul]
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc (U * (D ^ k) * Uᴴ) * (U * D * Uᴴ)
          = U * (D ^ k) * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ (k + 1)) * Uᴴ := by
            rw [hUH_mul, Matrix.mul_one, Matrix.mul_assoc U (D ^ k) D, ← pow_succ]
  have hev_mem : ∀ i : Fin n, (ev i : ℂ) ∈ numericalRange A := by
    intro i
    let u : EuclideanSpace ℂ (Fin n) := hA.eigenvectorBasis i
    have hu_norm : ‖u‖ = 1 := hA.eigenvectorBasis.orthonormal.1 i
    refine ⟨u, hu_norm, ?_⟩
    have hmul : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u = (ev i : ℂ) • u := by
      ext j
      change (A *ᵥ u.ofLp) j = (ev i : ℂ) * u.ofLp j
      have hb := congrFun (hA.mulVec_eigenvectorBasis i) j
      simpa [Complex.real_smul] using hb
    rw [hmul, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hbdd : BddAbove ((fun z => ‖polynomialValue B z‖) '' numericalRange A) := by
    refine ⟨∑ k : Fin (d + 1), ‖A‖ ^ (k : ℕ) * ‖B k‖, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz_le : ‖z‖ ≤ ‖A‖ := norm_le_of_mem_numericalRange hz
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul, norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_le _) (norm_nonneg _)
  set Mmax := rangeMaximum A B
  have hM_nn : 0 ≤ Mmax :=
    (norm_nonneg _).trans (le_csSup hbdd ⟨(ev ⟨0, hn⟩ : ℂ), hev_mem ⟨0, hn⟩, rfl⟩)
  have hev_le : ∀ i : Fin n, ‖polynomialValue B (ev i : ℂ)‖ ≤ Mmax :=
    fun i => le_csSup hbdd ⟨(ev i : ℂ), hev_mem i, rfl⟩
  let W : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := U ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)
  have hW_norm : ‖W‖ ≤ 1 := by
    refine (norm_kronecker_one_le U).trans ?_
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) U v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot : star (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = star v.ofLp ⬝ᵥ v.ofLp := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hUH_mul,
          Matrix.vecMul_one]
      have hre : (∑ x : Fin n, ‖(U *ᵥ v.ofLp) x‖ ^ 2) = ∑ x : Fin n, ‖v.ofLp x‖ ^ 2 := by
        simpa only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq] using congrArg Complex.re hdot
      exact hre.le
    exact le_of_sq_le_sq_nonneg hsq (by positivity)
  have hWH_norm : ‖Wᴴ‖ ≤ 1 := by
    rw [← Matrix.star_eq_conjTranspose, norm_star]; exact hW_norm
  let diagT : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := tensorEvaluation D B
  have hT_conj : tensorEvaluation A B = W * diagT * Wᴴ := by
    dsimp only [tensorEvaluation, diagT]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, ← hpow (k : ℕ)]
  have hdiagT_le : ‖diagT‖ ≤ Mmax := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nn fun z => ?_
    let slice (i : Fin n) : EuclideanSpace ℂ (Fin m) := WithLp.toLp 2 (fun a => z.ofLp (i, a))
    have hslice_eval : ∀ (i : Fin n) (a : Fin m),
        (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) diagT z).ofLp (i, a) =
          (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (polynomialValue B (ev i : ℂ)) (slice i)).ofLp a := by
      intro i a
      change (diagT *ᵥ z.ofLp) (i, a) = (polynomialValue B (ev i : ℂ) *ᵥ (slice i).ofLp) a
      have hentry : ∀ (i' j' : Fin n) (a' b' : Fin m),
          diagT (i', a') (j', b') = if i' = j' then polynomialValue B (ev i' : ℂ) a' b' else 0 := by
        intro i' j' a' b'
        simp only [diagT, tensorEvaluation, polynomialValue, Matrix.sum_apply,
          Matrix.kronecker_apply, Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i' = j'
        · subst hij
          simp [D, Matrix.diagonal_pow]
        · rw [ite_eq_right hij]
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [D, Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ hij]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hentry, ite_mul, zero_mul, slice]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsq : ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) diagT z‖ ^ 2 ≤
        (Mmax * ‖z‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin n,
          (∑ a : Fin m, ‖(Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) diagT z).ofLp (i, a)‖ ^ 2)
            ≤ Mmax ^ 2 * ‖slice i‖ ^ 2 := by
        intro i
        simp_rw [hslice_eval i, ← EuclideanSpace.norm_sq_eq]
        have hle : ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (polynomialValue B (ev i : ℂ)) (slice i)‖
            ≤ Mmax * ‖slice i‖ := by
          calc ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (polynomialValue B (ev i : ℂ)) (slice i)‖
              ≤ ‖polynomialValue B (ev i : ℂ)‖ * ‖slice i‖ := by
                simpa [← Matrix.cstar_norm_def] using
                  ContinuousLinearMap.le_opNorm
                    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (polynomialValue B (ev i : ℂ))) (slice i)
            _ ≤ Mmax * ‖slice i‖ := mul_le_mul_of_nonneg_right (hev_le i) (norm_nonneg _)
        nlinarith [hle,
          norm_nonneg (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (polynomialValue B (ev i : ℂ)) (slice i)),
          hM_nn, norm_nonneg (slice i)]
      calc (∑ i : Fin n, ∑ a : Fin m,
              ‖(Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℂ) diagT z).ofLp (i, a)‖ ^ 2)
          ≤ ∑ i : Fin n, Mmax ^ 2 * ‖slice i‖ ^ 2 := Finset.sum_le_sum fun i _ => hrow i
        _ = Mmax ^ 2 * ∑ i : Fin n, ‖slice i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
        _ = Mmax ^ 2 * ‖z‖ ^ 2 := by
            congr 1
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun i _ => EuclideanSpace.norm_sq_eq (slice i)
        _ = (Mmax * ‖z‖) ^ 2 := (mul_pow _ _ _).symm
    exact le_of_sq_le_sq_nonneg hsq (by positivity)
  rw [hT_conj]
  calc ‖W * diagT * Wᴴ‖
      ≤ ‖W * diagT‖ * ‖Wᴴ‖ := norm_mul_le _ _
    _ ≤ (‖W‖ * ‖diagT‖) * ‖Wᴴ‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * Mmax) * 1 := mul_le_mul (mul_le_mul hW_norm hdiagT_le (norm_nonneg _) zero_le_one)
          hWH_norm (norm_nonneg _) (by positivity)
    _ = Mmax := by ring

end CompleteVonNeumannInequality

end OperatorSystem
end Graphplay
