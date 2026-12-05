/-
# Graphon linear-quadratic control and equilibria on an equitable partition

A graphon `W` on `(Ω, μ)` with an equitable partition `EP` into cells indexed by a
finite type `I` has a finite-dimensional invariant subspace of `L²(μ; ℂ)`: the
cell-uniform subspace, spanned by the normalised cell indicators.  This file
records three consequences.

* **Linear-quadratic control (Gao–Caines).**  For the controlled dynamics
  `ẋ = A x + B u` with `A = L_a + D_a W.op`, `B = L_b + D_b W.op`
  (`GraphonLQR.Aop`, `GraphonLQR.Bop`): a trajectory with cell-uniform initial
  state and cell-uniform controls is cell-uniform at all times
  (`GraphonLQR.IsTrajectory.mem_cellUniformSubspace`); trajectories are unique
  (`GraphonLQR.IsTrajectory.unique`); every trajectory of the `|I| × |I|` quotient
  system lifts through the cell-uniform isometry to a trajectory of the graphon
  system (`GraphonLQR.isTrajectory_lift`), and the quadratic cost of the lift is the
  quotient cost (`GraphonLQR.cost_cellUniformIsometry`).
* **Schrödinger dynamics.**  A solution of `i ∂_t ψ = H(t) ψ` with a uniformly
  bounded generator preserving the cell-uniform subspace stays in it
  (`Quantum.schrodinger_cellUniform_invariant_allTime`).
* **Equilibria.**  A jointly continuous payoff that is quasiconcave in the
  response has an equilibrium on every nonempty compact convex set of
  cell-uniform states (`MFGames.congestion_equilibrium_exists`), by the cubical
  Brouwer theorem of `Graphplay.ForMathlib.Brouwer`.

## References

* S. Gao and P. E. Caines, *Subspace decomposition for graphon LQR: Applications
  to VLSNs of harmonic oscillators*, arXiv:2004.00677.
* P. E. Caines and M. Huang, *Graphon Mean Field Games and the GMFG equations*,
  arXiv:1811.04532.
-/

import Graphplay.Graphon
import Graphplay.Graphon.Equitable
import Graphplay.ForMathlib.Brouwer
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

open scoped MeasureTheory ENNReal Complex BigOperators
open MeasureTheory

universe u v w

namespace Graphplay

namespace MeanFieldGames

/-! ## Linear flows and closed invariant subspaces -/

section InvariantSubspace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

/-- **A forced linear flow stays in a closed invariant subspace.**  Let `K` be a
closed subspace of a Hilbert space, `L t` a family of bounded operators with
`‖L t‖ ≤ M` that map `K` into itself, and `f t ∈ K` a forcing term.  A solution of
`ẋ = L t x + f t` that starts in `K` remains in `K` for all time.

The component of `x` orthogonal to `K` solves the homogeneous linear equation
`ẏ = Q (L t y)`, with `Q` the orthogonal projection onto `Kᗮ`, and vanishes at
time `0`; it is identically zero by uniqueness of solutions of Lipschitz ODEs. -/
theorem mem_of_hasDerivAt_of_invariant
    (K : Submodule ℂ E) (hK : IsClosed (K : Set E))
    (L : ℝ → E →L[ℂ] E) (hL : ∀ t : ℝ, ∀ w ∈ K, L t w ∈ K)
    {M : ℝ} (hM : ∀ t : ℝ, ‖L t‖ ≤ M)
    (f : ℝ → E) (hf : ∀ t : ℝ, f t ∈ K)
    (x : ℝ → E) (hx0 : x 0 ∈ K)
    (hx : ∀ t : ℝ, HasDerivAt x (L t (x t) + f t) t) :
    ∀ t : ℝ, x t ∈ K := by
  classical
  have : CompleteSpace K := hK.completeSpace_coe
  set Q : E →L[ℂ] E := Kᗮ.starProjection with hQ
  have hmemK : ∀ w : E, Q w = 0 ↔ w ∈ K := by
    intro w
    rw [hQ, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  set y : ℝ → E := fun t => Q (x t) with hy
  have hyderiv : ∀ t : ℝ, HasDerivAt y (Q (L t (x t) + f t)) t := by
    intro t
    have h := ((Q.restrictScalars ℝ).hasFDerivAt.comp t (hx t).hasFDerivAt).hasDerivAt
    rw [hy]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.coe_restrictScalars'] using h
  have hidem : ∀ w : E, Q (Q w) = Q w := by
    intro w
    have hI := Kᗮ.isIdempotentElem_starProjection
    have := congrArg (fun (T : E →L[ℂ] E) => T w) hI
    simpa [hQ, mul_apply_eq_comp] using this
  have hsplit : ∀ t : ℝ, x t - y t ∈ K := by
    intro t
    rw [← hmemK, map_sub, hy, hidem, sub_self]
  set v : ℝ → E → E := fun t w => Q (L t w) with hv
  have hvfield : ∀ t : ℝ, Q (L t (x t) + f t) = v t (y t) := by
    intro t
    rw [hv, map_add, (hmemK _).mpr (hf t), add_zero]
    have hdecomp : x t = (x t - y t) + y t := by abel
    conv_lhs => rw [hdecomp, map_add, map_add]
    rw [(hmemK _).mpr (hL t _ (hsplit t)), zero_add]
  have hy_ode : ∀ t : ℝ, HasDerivAt y (v t (y t)) t := fun t => (hvfield t) ▸ hyderiv t
  have hzero_ode : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : E)) (v t 0) t := by
    intro t
    have h0 : v t 0 = 0 := by rw [hv]; simp
    rw [h0]; exact hasDerivAt_const t 0
  have hvlip : ∀ t : ℝ, LipschitzWith M.toNNReal (v t) := by
    intro t
    have hLeq : (v t) = ((Q.comp (L t) : E →L[ℂ] E) : E → E) := by
      funext w; simp [hv]
    rw [hLeq]
    refine AddMonoidHomClass.lipschitz_of_bound (Q.comp (L t)) M (fun w => ?_)
    calc ‖(Q.comp (L t)) w‖ = ‖Q (L t w)‖ := rfl
      _ ≤ ‖Q‖ * ‖L t w‖ := Q.le_opNorm _
      _ ≤ 1 * ‖L t w‖ :=
          mul_le_mul_of_nonneg_right Kᗮ.starProjection_norm_le (norm_nonneg _)
      _ = ‖L t w‖ := one_mul _
      _ ≤ ‖L t‖ * ‖w‖ := (L t).le_opNorm _
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  have hy0 : y 0 = 0 := (hmemK (x 0)).mpr hx0
  have huniq : y = (fun _ : ℝ => (0 : E)) :=
    ODE_solution_unique_univ (K := M.toNNReal) (v := v) (s := fun _ => Set.univ)
      (t₀ := 0) (fun t => (hvlip t).lipschitzOnWith)
      (fun t => ⟨hy_ode t, trivial⟩) (fun t => ⟨hzero_ode t, trivial⟩) hy0
  intro t
  rw [← hmemK]
  show y t = 0
  rw [huniq]

end InvariantSubspace

/-! ## Graphon linear-quadratic control

The state is `x : ℝ → Lp ℂ 2 μ` with dynamics `ẋ_t = A x_t + B u_t`, where
`A = L_a + D_a · W.op` and `B = L_b + D_b · W.op` for scalars `L_a, D_a, L_b, D_b`
and the graphon operator `W.op` (Gao–Caines, arXiv:2004.00677, eqs. (6)–(9), scalar
case).  The cost on the horizon `[0, T]` is

    J(x, u) = ∫₀ᵀ (Re ⟨x_t, Q x_t⟩ + ⟨u_t, u_t⟩) dt + Re ⟨x_T, Q_T x_T⟩. -/

/-- A **graphon LQR problem**: a coupling graphon `W` on `(Ω, μ)`, the scalar drift
and coupling coefficients of the state and control operators, the running and
terminal cost operators and the horizon. -/
structure GraphonLQR (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) where
  /-- The coupling graphon. -/
  W : Graphon Ω μ
  /-- Scalar drift coefficient `L_a`. -/
  La : ℂ
  /-- Scalar coupling coefficient `D_a` on the state side. -/
  Da : ℂ
  /-- Scalar drift coefficient `L_b` on the control side. -/
  Lb : ℂ
  /-- Scalar coupling coefficient `D_b` on the control side. -/
  Db : ℂ
  /-- The running-cost operator `Q`. -/
  Q : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)
  /-- The terminal-cost operator `Q_T`. -/
  QT : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)
  /-- The time horizon `T > 0`. -/
  T : ℝ
  /-- Positivity of the horizon. -/
  T_pos : 0 < T

namespace GraphonLQR

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The state operator `A = L_a · 1 + D_a · W.op`. -/
noncomputable def Aop (P : GraphonLQR Ω μ) : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) :=
  P.La • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) + P.Da • P.W.op

/-- The control operator `B = L_b · 1 + D_b · W.op`. -/
noncomputable def Bop (P : GraphonLQR Ω μ) : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) :=
  P.Lb • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) + P.Db • P.W.op

/-- `x` is the **trajectory** of the controlled dynamics `ẋ_t = A x_t + B u_t`
started at `ξ` under the control `u`. -/
def IsTrajectory (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) (u x : ℝ → Lp ℂ 2 μ) : Prop :=
  x 0 = ξ ∧ ∀ t : ℝ, HasDerivAt x (P.Aop (x t) + P.Bop (u t)) t

/-- **Uniqueness of trajectories.**  The controlled dynamics is a Lipschitz ODE
(constant `‖A‖`), so the initial state and the control determine the trajectory. -/
theorem IsTrajectory.unique (P : GraphonLQR Ω μ) {ξ : Lp ℂ 2 μ} {u x x' : ℝ → Lp ℂ 2 μ}
    (hx : P.IsTrajectory ξ u x) (hx' : P.IsTrajectory ξ u x') : x = x' := by
  refine ODE_solution_unique_univ (K := ‖P.Aop‖₊)
    (v := fun t w => P.Aop w + P.Bop (u t)) (s := fun _ => Set.univ) (t₀ := 0)
    (fun t => ?_) (fun t => ⟨hx.2 t, trivial⟩) (fun t => ⟨hx'.2 t, trivial⟩)
    (hx.1.trans hx'.1.symm)
  refine LipschitzWith.lipschitzOnWith (LipschitzWith.of_dist_le_mul (fun a b => ?_))
  rw [dist_add_right]
  exact P.Aop.lipschitzWith.dist_le_mul a b

/-- The **free evolution** `t ↦ exp(t · A) ξ`. -/
noncomputable def freeEvolution (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) :
    ℝ → Lp ℂ 2 μ :=
  fun t => (NormedSpace.exp (t • P.Aop)) ξ

/-- The free evolution has time-derivative `A (x t)` at every `t`. -/
theorem freeEvolution_hasDerivAt (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) (t : ℝ) :
    HasDerivAt (P.freeEvolution ξ) (P.Aop (P.freeEvolution ξ t)) t := by
  -- derivative of the operator exponential `s ↦ exp(s • Aop)`
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • P.Aop))
      (NormedSpace.exp (t • P.Aop) * P.Aop) t := hasDerivAt_exp_smul_const P.Aop t
  -- compose with the (restricted-to-`ℝ`) evaluation map `T ↦ T ξ`
  set L : (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) →L[ℝ] Lp ℂ 2 μ :=
    (ContinuousLinearMap.apply ℂ (Lp ℂ 2 μ) ξ).restrictScalars ℝ with hL
  have hev := (L.hasFDerivAt.comp t h1.hasFDerivAt).hasDerivAt
  have hL_apply : ∀ T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, L T = T ξ := fun T => rfl
  simp only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hev
  rw [hL_apply] at hev
  have hfun : (fun s : ℝ => L (NormedSpace.exp (s • P.Aop))) = P.freeEvolution ξ := by
    funext s; exact hL_apply _
  rw [hfun] at hev
  -- `Aop` commutes with `exp(t • Aop)`, so `(exp(t•A)*A) ξ = A (exp(t•A) ξ)`
  have hcomm : Commute (NormedSpace.exp (t • P.Aop)) P.Aop := by
    have htc : (t : ℝ) • P.Aop = (t : ℂ) • P.Aop := (algebraMap_smul ℂ t P.Aop).symm
    rw [htc]
    exact ((Commute.refl P.Aop).smul_left (t : ℂ)).exp_left
  have hval : (NormedSpace.exp (t • P.Aop) * P.Aop) ξ
      = P.Aop (P.freeEvolution ξ t) := by
    show (NormedSpace.exp (t • P.Aop) * P.Aop) ξ = P.Aop (NormedSpace.exp (t • P.Aop) ξ)
    rw [← mul_apply_eq_comp, ← hcomm.symm, mul_apply_eq_comp]
  rw [hval] at hev
  exact hev

/-- The free evolution is the trajectory of the uncontrolled dynamics (`u = 0`). -/
theorem freeEvolution_isTrajectory (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) :
    P.IsTrajectory ξ (fun _ => 0) (P.freeEvolution ξ) := by
  refine ⟨?_, fun t => ?_⟩
  · show (NormedSpace.exp ((0 : ℝ) • P.Aop)) ξ = ξ
    have h0 : (0 : ℝ) • P.Aop = 0 := by ext g; simp
    rw [h0, NormedSpace.exp_zero, one_apply_eq_self]
  · have hB0 : P.Bop (0 : Lp ℂ 2 μ) = 0 := map_zero _
    rw [hB0, add_zero]
    exact P.freeEvolution_hasDerivAt ξ t

/-- The LQR cost `J(x, u) = ∫₀ᵀ (Re ⟨x, Q x⟩ + ⟨u, u⟩) dt + Re ⟨x_T, Q_T x_T⟩` of a
pair of state and control paths. -/
noncomputable def cost (P : GraphonLQR Ω μ) (x u : ℝ → Lp ℂ 2 μ) : ℝ :=
  (∫ t in Set.Icc (0 : ℝ) P.T,
      (RCLike.re (inner ℂ (x t) (P.Q (x t)))
        + RCLike.re (inner ℂ (u t) (u t))))
    + RCLike.re (inner ℂ (x P.T) (P.QT (x P.T)))

omit [IsFiniteMeasure μ] in
/-- The LQR cost is nonnegative when the running and terminal cost operators are
positive semidefinite. -/
theorem cost_nonneg (P : GraphonLQR Ω μ) (x u : ℝ → Lp ℂ 2 μ)
    (hQ : ∀ v : Lp ℂ 2 μ, 0 ≤ RCLike.re (inner ℂ v (P.Q v)))
    (hQT : ∀ v : Lp ℂ 2 μ, 0 ≤ RCLike.re (inner ℂ v (P.QT v))) :
    0 ≤ P.cost x u := by
  unfold GraphonLQR.cost
  refine add_nonneg (integral_nonneg fun t => ?_) (hQT (x P.T))
  have hu_nn : 0 ≤ RCLike.re (inner ℂ (u t) (u t)) := by
    rw [inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact sq_nonneg _
  exact add_nonneg (hQ (x t)) hu_nn

end GraphonLQR

/-! ## Reduction to the quotient

`A` and `B` are polynomials in `W.op`, which preserves the cell-uniform subspace of
an equitable partition `EP` and acts on it, in the orthonormal basis of cell
indicators, by the symmetrised quotient matrix `EP.symmQuotient`.  So the graphon
LQR problem restricted to cell-uniform data is the `|I| × |I|` LQR problem with
state matrix `L_a + D_a · EP.symmQuotient`, control matrix
`L_b + D_b · EP.symmQuotient`, and cost matrices the compressions of `Q`, `Q_T`. -/

namespace GraphonLQR

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- The state operator preserves the cell-uniform subspace. -/
theorem Aop_cellUniform_invariant [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    ∀ f ∈ EP.cellUniformSubspace, P.Aop f ∈ EP.cellUniformSubspace := by
  intro f hf
  rw [GraphonLQR.Aop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ ?_)
  exact Graphon.cellUniformSubspaceInvariant EP f hf

/-- The control operator preserves the cell-uniform subspace. -/
theorem Bop_cellUniform_invariant [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    ∀ f ∈ EP.cellUniformSubspace, P.Bop f ∈ EP.cellUniformSubspace := by
  intro f hf
  rw [GraphonLQR.Bop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ ?_)
  exact Graphon.cellUniformSubspaceInvariant EP f hf

/-- **Cell-uniform data give cell-uniform trajectories.**  If the initial state is
cell-uniform and the control is cell-uniform at every time, the trajectory of the
graphon LQR dynamics is cell-uniform at every time. -/
theorem IsTrajectory.mem_cellUniformSubspace [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    {ξ : Lp ℂ 2 μ} {u x : ℝ → Lp ℂ 2 μ} (hx : P.IsTrajectory ξ u x)
    (hξ : ξ ∈ EP.cellUniformSubspace) (hu : ∀ t, u t ∈ EP.cellUniformSubspace) :
    ∀ t : ℝ, x t ∈ EP.cellUniformSubspace :=
  mem_of_hasDerivAt_of_invariant EP.cellUniformSubspace
    (Graphplay.Graphon.cellUniformSubspace_isClosed EP)
    (fun _ => P.Aop) (fun _ => P.Aop_cellUniform_invariant EP) (M := ‖P.Aop‖)
    (fun _ => le_rfl) (fun t => P.Bop (u t))
    (fun t => P.Bop_cellUniform_invariant EP _ (hu t)) x (hx.1 ▸ hξ) hx.2

/-- The free evolution `exp(t · A) ξ` of a cell-uniform state is cell-uniform. -/
theorem freeEvolution_mem_cellUniformSubspace [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    {ξ : Lp ℂ 2 μ} (hξ : ξ ∈ EP.cellUniformSubspace) (t : ℝ) :
    P.freeEvolution ξ t ∈ EP.cellUniformSubspace :=
  IsTrajectory.mem_cellUniformSubspace P EP (P.freeEvolution_isTrajectory ξ) hξ
    (fun _ => Submodule.zero_mem _) t

/-- The **quotient state matrix** `L_a · 1 + D_a · EP.symmQuotient`. -/
noncomputable def AopQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  P.La • (1 : Matrix I I ℂ) + P.Da • EP.symmQuotient

/-- The **quotient control matrix** `L_b · 1 + D_b · EP.symmQuotient`. -/
noncomputable def BopQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  P.Lb • (1 : Matrix I I ℂ) + P.Db • EP.symmQuotient

/-- The **compression** of a bounded operator `S` to the cell-uniform subspace, as
a matrix in the orthonormal basis of cell indicators: `Ŝ i j = ⟨e_i, S e_j⟩`. -/
noncomputable def compression {W : Graphon Ω μ}
    (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (S : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) : Matrix I I ℂ :=
  fun i j => inner ℂ (EP.cellIndicator i) (S (EP.cellIndicator j))

/-- The **quotient running-cost matrix**, the compression of `Q`. -/
noncomputable def QQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  compression EP P.Q

/-- The **quotient terminal-cost matrix**, the compression of `Q_T`. -/
noncomputable def QTQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  compression EP P.QT

/-- The sesquilinear form of `S` on lifted vectors is the form of its compression. -/
theorem inner_cellUniformIsometry_apply {W : Graphon Ω μ}
    (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (S : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) (a b : EuclideanSpace ℂ I) :
    inner ℂ (EP.cellUniformIsometry a) (S (EP.cellUniformIsometry b))
      = inner ℂ a (Matrix.toEuclideanLin (compression EP S) b) := by
  have ha : EP.cellUniformIsometry a = ∑ i : I, a i • EP.cellIndicator i := rfl
  have hb : EP.cellUniformIsometry b = ∑ j : I, b j • EP.cellIndicator j := rfl
  rw [ha, hb, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    dotProduct, Matrix.mulVec, compression, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [RCLike.star_def]
  ring

/-- Applying `A` to a lifted vector is lifting the quotient state matrix applied
to it. -/
theorem Aop_restrict_eq_quotient [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    (v : EuclideanSpace ℂ I) :
    P.Aop (EP.cellUniformIsometry v)
      = EP.cellUniformIsometry
          (Matrix.toEuclideanLin (P.AopQuotient EP) v) := by
  rw [GraphonLQR.Aop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, Graphon.op_restrict_eq_quotient EP v,
    GraphonLQR.AopQuotient]
  -- `toEuclideanLin (La • 1 + Da • symmQuotient) v = La • v + Da • toEuclideanLin symmQuotient v`
  have hone : Matrix.toEuclideanLin (1 : Matrix I I ℂ) v = v := by
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
  have hexp : Matrix.toEuclideanLin (P.La • (1 : Matrix I I ℂ) + P.Da • EP.symmQuotient) v
      = P.La • v + P.Da • Matrix.toEuclideanLin EP.symmQuotient v := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hone]
  rw [hexp, map_add, map_smul, map_smul]

/-- Applying `B` to a lifted vector is lifting the quotient control matrix applied
to it. -/
theorem Bop_restrict_eq_quotient [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    (v : EuclideanSpace ℂ I) :
    P.Bop (EP.cellUniformIsometry v)
      = EP.cellUniformIsometry
          (Matrix.toEuclideanLin (P.BopQuotient EP) v) := by
  rw [GraphonLQR.Bop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply, Graphon.op_restrict_eq_quotient EP v,
    GraphonLQR.BopQuotient]
  have hone : Matrix.toEuclideanLin (1 : Matrix I I ℂ) v = v := by
    rw [Matrix.toLpLin_apply, Matrix.one_mulVec]
  have hexp : Matrix.toEuclideanLin (P.Lb • (1 : Matrix I I ℂ) + P.Db • EP.symmQuotient) v
      = P.Lb • v + P.Db • Matrix.toEuclideanLin EP.symmQuotient v := by
    rw [map_add, map_smul, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.smul_apply, hone]
  rw [hexp, map_add, map_smul, map_smul]

/-- **Quotient trajectories lift.**  If `a : ℝ → ℂ^I` solves the quotient system
`ȧ = Â a + B̂ c` with control `c : ℝ → ℂ^I`, then its image under the cell-uniform
isometry is the trajectory of the graphon system from the lifted initial state
under the lifted control. -/
theorem isTrajectory_lift [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    (a c : ℝ → EuclideanSpace ℂ I)
    (ha : ∀ t : ℝ, HasDerivAt a
      (Matrix.toEuclideanLin (P.AopQuotient EP) (a t)
        + Matrix.toEuclideanLin (P.BopQuotient EP) (c t)) t) :
    P.IsTrajectory (EP.cellUniformIsometry (a 0))
      (fun t => EP.cellUniformIsometry (c t)) (fun t => EP.cellUniformIsometry (a t)) := by
  refine ⟨rfl, fun t => ?_⟩
  have h := ((EP.cellUniformIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp t
    (ha t).hasFDerivAt).hasDerivAt
  rw [P.Aop_restrict_eq_quotient EP, P.Bop_restrict_eq_quotient EP, ← map_add]
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    ContinuousLinearMap.coe_restrictScalars', LinearIsometry.coe_toContinuousLinearMap] using h

/-- **The cost of a lifted pair is the quotient cost.**  For state and control
paths `a, c : ℝ → ℂ^I`, the graphon LQR cost of their lifts is the finite LQR cost
with the compressed matrices `QQuotient`, `QTQuotient`. -/
theorem cost_cellUniformIsometry
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    (a c : ℝ → EuclideanSpace ℂ I) :
    P.cost (fun t => EP.cellUniformIsometry (a t)) (fun t => EP.cellUniformIsometry (c t))
      = (∫ t in Set.Icc (0 : ℝ) P.T,
          (RCLike.re (inner ℂ (a t) (Matrix.toEuclideanLin (P.QQuotient EP) (a t)))
            + RCLike.re (inner ℂ (c t) (c t))))
        + RCLike.re (inner ℂ (a P.T) (Matrix.toEuclideanLin (P.QTQuotient EP) (a P.T))) := by
  simp only [GraphonLQR.cost, QQuotient, QTQuotient, inner_cellUniformIsometry_apply,
    LinearIsometry.inner_map_map]

end GraphonLQR

/-! ## Schrödinger dynamics -/

namespace Quantum

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **Cell-uniform invariance of Schrödinger dynamics.**  Let `H t` be bounded
operators on `L²(μ; ℂ)` with `‖H t‖ ≤ M`, each mapping the cell-uniform subspace
of `EP` into itself.  A solution of `∂_t ψ = -i H(t) ψ` that starts cell-uniform
is cell-uniform at all times. -/
theorem schrodinger_cellUniform_invariant_allTime
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ))
    (hH : ∀ t : ℝ, ∀ f ∈ EP.cellUniformSubspace, H t f ∈ EP.cellUniformSubspace)
    {M : ℝ} (hM : ∀ t : ℝ, ‖H t‖ ≤ M)
    (ψ : ℝ → Lp ℂ 2 μ)
    (hψ0 : ψ 0 ∈ EP.cellUniformSubspace)
    (hψ : ∀ t : ℝ, HasDerivAt ψ ((-Complex.I) • H t (ψ t)) t) :
    ∀ t : ℝ, ψ t ∈ EP.cellUniformSubspace := by
  refine mem_of_hasDerivAt_of_invariant EP.cellUniformSubspace
    (Graphplay.Graphon.cellUniformSubspace_isClosed EP)
    (fun t => (-Complex.I) • H t)
    (fun t w hw => Submodule.smul_mem _ _ (hH t w hw)) (M := M) (fun t => ?_)
    (fun _ => 0) (fun _ => Submodule.zero_mem _) ψ hψ0 (fun t => ?_)
  · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hM t
  · simpa using hψ t

/-- The graphon walk `∂_t ψ = -i W.op ψ` preserves the cell-uniform subspace of
every equitable partition of `W`. -/
theorem schrodinger_cellUniform_invariant_op [IsFiniteMeasure μ]
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (ψ : ℝ → Lp ℂ 2 μ)
    (hψ0 : ψ 0 ∈ EP.cellUniformSubspace)
    (hψ : ∀ t : ℝ, HasDerivAt ψ ((-Complex.I) • W.op (ψ t)) t) :
    ∀ t : ℝ, ψ t ∈ EP.cellUniformSubspace :=
  schrodinger_cellUniform_invariant_allTime EP (fun _ => W.op)
    (fun _ => Graphon.cellUniformSubspaceInvariant EP) (M := ‖W.op‖) (fun _ => le_rfl)
    ψ hψ0 hψ

end Quantum

/-! ## Equilibria on compact convex sets of cell-uniform states -/

namespace MFGames

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- `ψ` is an **equilibrium** of the payoff on the strategy set `K`: it lies in `K`
and no response `φ ∈ K` to `ψ` pays more than `ψ` itself. -/
def IsCongestionEquilibrium
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ) (K : Set (Lp ℂ 2 μ)) (ψ : Lp ℂ 2 μ) :
    Prop :=
  ψ ∈ K ∧ ∀ φ ∈ K, (payoff ψ φ).re ≤ (payoff ψ ψ).re

section CompactConvexFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Module ℝ E]
  [IsScalarTower ℝ ℂ E]

/-- **Variational inequality for a closest point of a convex set.**  If `v ∈ K` minimises the
distance from `u` to the convex set `K`, then `Re ⟪u - v, w - v⟫ ≤ 0` for every `w ∈ K`. -/
theorem inner_re_nonpos_of_forall_norm_sub_le {K : Set E} (hK : Convex ℝ K) {u v : E}
    (hv : v ∈ K) (hmin : ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖) {w : E} (hw : w ∈ K) :
    (inner ℂ (u - v) (w - v)).re ≤ 0 := by
  have hreal_smul : ∀ (r : ℝ) (x : E), r • x = (r : ℂ) • x := fun r x =>
    (algebraMap_smul ℂ r x).symm
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (inner ℂ (u - v) (w - v)).re := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ‖w - v‖ ^ 2 := ⟨_, rfl⟩
  rw [← hp]
  have hstep : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → 2 * p ≤ θ * q := by
    intro θ hθ0 hθ1
    have hyK : θ • w + (1 - θ) • v ∈ K :=
      hK hw hv hθ0.le (sub_nonneg.mpr hθ1) (add_sub_cancel _ _)
    have hsq_le : ‖u - v‖ ^ 2 ≤ ‖u - (θ • w + (1 - θ) • v)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hmin _ hyK) 2
    have huy : u - (θ • w + (1 - θ) • v) = (u - v) - (θ : ℂ) • (w - v) := by
      rw [hreal_smul θ w, hreal_smul (1 - θ) v, Complex.ofReal_sub, Complex.ofReal_one,
        sub_smul, one_smul, smul_sub]
      abel
    have hexp : ‖u - (θ • w + (1 - θ) • v)‖ ^ 2 = ‖u - v‖ ^ 2 - 2 * θ * p + θ ^ 2 * q := by
      rw [huy, @norm_sub_sq ℂ, inner_smul_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hθ0.le, mul_pow]
      have hre : RCLike.re ((θ : ℂ) * inner ℂ (u - v) (w - v)) = θ * p := by
        change ((θ : ℂ) * inner ℂ (u - v) (w - v)).re = θ * p
        rw [hp, Complex.re_ofReal_mul]
      rw [hre, hq]
      ring
    by_contra hlt
    have hneg : θ * (θ * q - 2 * p) < 0 := mul_neg_of_pos_of_neg hθ0 (by linarith)
    linarith [hsq_le, hexp, hneg]
  have hq_nonneg : 0 ≤ q := hq ▸ sq_nonneg _
  rcases hq_nonneg.eq_or_lt with hq0 | hq_pos
  · have h1 := hstep 1 zero_lt_one le_rfl
    rw [← hq0, mul_zero] at h1
    linarith
  · by_contra hp_neg
    have hp_pos : 0 < p := lt_of_not_ge hp_neg
    have hθ0 : 0 < min 1 (p / q) := lt_min zero_lt_one (div_pos hp_pos hq_pos)
    have hθq : min 1 (p / q) * q ≤ p :=
      calc min 1 (p / q) * q ≤ (p / q) * q :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hq_pos.le
        _ = p := div_mul_cancel₀ p hq_pos.ne'
    linarith [hstep _ hθ0 (min_le_left _ _), hθq]

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
/-- **Two points satisfying the projection variational inequalities are no farther apart than
their sources.**  This is the nonexpansiveness of the metric projection onto a convex set. -/
theorem norm_sub_le_of_inner_re_nonpos {u₁ u₂ p₁ p₂ : E}
    (h1 : (inner ℂ (u₁ - p₁) (p₂ - p₁)).re ≤ 0)
    (h2 : (inner ℂ (u₂ - p₂) (p₁ - p₂)).re ≤ 0) :
    ‖p₁ - p₂‖ ≤ ‖u₁ - u₂‖ := by
  have hself : ‖p₁ - p₂‖ ^ 2 = (inner ℂ (p₁ - p₂) (p₁ - p₂)).re :=
    (inner_self_eq_norm_sq (𝕜 := ℂ) (p₁ - p₂)).symm
  have hexp : inner ℂ (p₁ - p₂) (p₁ - p₂) =
      inner ℂ (u₁ - u₂) (p₁ - p₂) + inner ℂ (u₂ - p₂) (p₁ - p₂) +
        inner ℂ (u₁ - p₁) (p₂ - p₁) := by
    rw [← neg_sub p₁ p₂, inner_neg_right, ← sub_eq_add_neg, ← inner_add_left,
      ← inner_sub_left]
    congr 1
    abel
  have hre := congrArg Complex.re hexp
  rw [Complex.add_re, Complex.add_re] at hre
  have hcs : (inner ℂ (u₁ - u₂) (p₁ - p₂)).re ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsq : ‖p₁ - p₂‖ * ‖p₁ - p₂‖ ≤ ‖u₁ - u₂‖ * ‖p₁ - p₂‖ := by
    rw [← sq]
    linarith
  rcases (norm_nonneg (p₁ - p₂)).eq_or_lt with hp0 | hp_pos
  · rw [← hp0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right hsq hp_pos

/-- **Metric projection onto a compact convex set.**  A nonempty compact convex subset `K` of a
complex inner product space is a continuous (indeed nonexpansive) retract of the whole space. -/
theorem exists_continuous_retraction_of_compact_convex {K : Set E}
    (hKne : K.Nonempty) (hKcompact : IsCompact K) (hKconvex : Convex ℝ K) :
    ∃ r : E → K, Continuous r ∧ ∀ z : K, r z = z := by
  have hex_min : ∀ u : E, ∃ v ∈ K, ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖ := fun u => by
    obtain ⟨v, hvK, hvmin⟩ :=
      hKcompact.exists_isMinOn hKne (f := fun x => ‖u - x‖) (by fun_prop)
    exact ⟨v, hvK, fun w hw => hvmin hw⟩
  choose proj hprojK hproj_min using hex_min
  refine ⟨fun u => ⟨proj u, hprojK u⟩, ?_, fun z => Subtype.ext ?_⟩
  · refine (LipschitzWith.mk_one fun u₁ u₂ => ?_).continuous
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact norm_sub_le_of_inner_re_nonpos
      (inner_re_nonpos_of_forall_norm_sub_le hKconvex (hprojK u₁) (hproj_min u₁) (hprojK u₂))
      (inner_re_nonpos_of_forall_norm_sub_le hKconvex (hprojK u₂) (hproj_min u₂) (hprojK u₁))
  · have hle := hproj_min z.1 z.1 z.2
    rw [sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp hle)).symm

/-- **A retract of a finite-dimensional cube has the fixed-point property.**  If `X` embeds in
`ι → [0, 1]` by a continuous `s` with a continuous left inverse `r`, every continuous self-map
of `X` has a fixed point. -/
theorem exists_fixedPoint_of_retract_cube {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (s : X → ι → Set.Icc (0 : ℝ) 1) (r : (ι → Set.Icc (0 : ℝ) 1) → X)
    (hs : Continuous s) (hr : Continuous r) (hrs : ∀ x, r (s x) = x)
    (g : X → X) (hg : Continuous g) : ∃ x, g x = x := by
  obtain ⟨u, hu⟩ := Graphplay.ForMathlib.Brouwer.exists_fixedPoint_pi_icc
    (fun u => s (g (r u))) (hs.comp (hg.comp hr))
  have h : r u = g (r u) := by rw [← hrs (g (r u)), hu]
  exact ⟨r u, h.symm⟩

variable {ι : Type*} [Fintype ι]

/-- Real coordinates of `z` along a family `e`: the real (`false`) and imaginary (`true`) parts
of the coefficients `⟪e i, z⟫`. -/
noncomputable def realCoord (e : ι → E) (z : E) (p : ι × Bool) : ℝ :=
  cond p.2 (inner ℂ (e p.1) z).im (inner ℂ (e p.1) z).re

/-- The vector with prescribed real coordinates along a family `e`. -/
noncomputable def ofRealCoord (e : ι → E) (x : ι × Bool → ℝ) : E :=
  ∑ i, ((x (i, false) : ℂ) + (x (i, true) : ℂ) * Complex.I) • e i

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [Fintype ι] in
theorem continuous_realCoord (e : ι → E) : Continuous (realCoord e) := by
  refine continuous_pi fun p => ?_
  obtain ⟨i, b⟩ := p
  cases b
  · exact Complex.continuous_re.comp (continuous_const.inner continuous_id)
  · exact Complex.continuous_im.comp (continuous_const.inner continuous_id)

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
theorem continuous_ofRealCoord (e : ι → E) : Continuous (ofRealCoord e) := by
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  have hc0 : Continuous fun x : ι × Bool → ℝ => (x (i, false) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_apply (i, false))
  have hc1 : Continuous fun x : ι × Bool → ℝ => (x (i, true) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_apply (i, true))).mul continuous_const
  exact (hc0.add hc1).smul continuous_const

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] [Fintype ι] in
theorem abs_realCoord_le (e : ι → E) (z : E) (p : ι × Bool) :
    |realCoord e z p| ≤ ‖e p.1‖ * ‖z‖ := by
  refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) (e p.1) z)
  obtain ⟨i, b⟩ := p
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

omit [Module ℝ E] [IsScalarTower ℝ ℂ E] in
/-- A vector in the span of an orthonormal family is recovered from its real coordinates. -/
theorem ofRealCoord_realCoord {e : ι → E} (he : Orthonormal ℂ e) (v : ι → ℂ) :
    ofRealCoord e (realCoord e (∑ j, v j • e j)) = ∑ j, v j • e j := by
  classical
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [realCoord, Bool.cond_false, Bool.cond_true]
  rw [Complex.re_add_im, he.inner_right_fintype]

/-- **Brouwer Fixed-Point Theorem for compact convex sets in a finite-dimensional span.**  Let `K`
be a nonempty compact convex set contained in the span of a finite orthonormal family `e`.  Every
continuous self-map of `K` has a fixed point.

The metric projection retracts the ambient space onto `K`, and the real coordinates along `e`
embed `K` in a cube `[-R, R]^(ι × Bool)`, so `K` is a retract of a cube and the cubical Brouwer
theorem `Graphplay.ForMathlib.Brouwer.exists_fixedPoint_pi_icc` applies. -/
theorem exists_fixedPoint_of_compact_convex_orthonormal {e : ι → E} (he : Orthonormal ℂ e)
    {K : Set E} (hKspan : ∀ z ∈ K, ∃ v : ι → ℂ, ∑ j, v j • e j = z)
    (hKne : K.Nonempty) (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (g : K → K) (hg : Continuous g) :
    ∃ z : K, g z = z := by
  obtain ⟨proj, hproj_cont, hproj_id⟩ :=
    exists_continuous_retraction_of_compact_convex hKne hKcompact hKconvex
  obtain ⟨R, hR_pos, hR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ z ∈ K, ‖z‖ ≤ R := by
    obtain ⟨z_max, -, hz_max⟩ := hKcompact.exists_isMaxOn hKne continuous_norm.continuousOn
    exact ⟨‖z_max‖ + 1, by positivity,
      fun z hz => (hz_max hz).trans (le_add_of_nonneg_right zero_le_one)⟩
  have hc : ∀ (z : K) (p : ι × Bool), |realCoord e z.1 p| ≤ R := by
    intro z p
    have h := abs_realCoord_le e z.1 p
    rw [he.norm_eq_one p.1, one_mul] at h
    exact h.trans (hR z.1 z.2)
  have h2R : (2 * R) ≠ 0 := by positivity
  let s : K → ι × Bool → Set.Icc (0 : ℝ) 1 := fun z p =>
    ⟨(realCoord e z.1 p + R) / (2 * R),
      div_nonneg (by linarith [(abs_le.mp (hc z p)).1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [(abs_le.mp (hc z p)).2])⟩
  have hs : Continuous s := by
    refine continuous_pi fun p => Continuous.subtype_mk ?_ _
    have hp_cont : Continuous fun z : K => realCoord e z.1 p :=
      (continuous_apply p).comp ((continuous_realCoord e).comp continuous_subtype_val)
    exact (hp_cont.add continuous_const).div_const (2 * R)
  let r : (ι × Bool → Set.Icc (0 : ℝ) 1) → K := fun u =>
    proj (ofRealCoord e fun p => 2 * R * (u p : ℝ) - R)
  have hr : Continuous r := by
    refine hproj_cont.comp ((continuous_ofRealCoord e).comp (continuous_pi fun p => ?_))
    exact (continuous_const.mul (continuous_subtype_val.comp (continuous_apply p))).sub
      continuous_const
  have hrs : ∀ z : K, r (s z) = z := by
    intro z
    have hfun : (fun p => 2 * R * ((s z p : Set.Icc (0 : ℝ) 1) : ℝ) - R) = realCoord e z.1 := by
      funext p
      change 2 * R * ((realCoord e z.1 p + R) / (2 * R)) - R = realCoord e z.1 p
      rw [mul_div_cancel₀ _ h2R, add_sub_cancel_right]
    change proj (ofRealCoord e fun p => 2 * R * ((s z p : Set.Icc (0 : ℝ) 1) : ℝ) - R) = z
    obtain ⟨v, hv⟩ := hKspan z.1 z.2
    rw [hfun, ← hv, ofRealCoord_realCoord he, hv, hproj_id]
  exact exists_fixedPoint_of_retract_cube s r hs hr hrs g hg

end CompactConvexFixedPoint

/-- **Brouwer Fixed-Point Theorem on any nonempty compact convex subset `K` of
`EP.cellUniformSubspace`.**  The cell indicators form a finite orthonormal family spanning the
cell-uniform subspace, so this is `exists_fixedPoint_of_compact_convex_orthonormal`. -/
theorem exists_fixedPoint_of_compact_convex_cellUniform
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    {K : Set (Lp ℂ 2 μ)}
    (hKsub : K ⊆ (EP.cellUniformSubspace : Set (Lp ℂ 2 μ)))
    (hKne : K.Nonempty) (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (g : K → K) (hg : Continuous g) :
    ∃ z : K, g z = z := by
  refine exists_fixedPoint_of_compact_convex_orthonormal (Graphon.cellIndicator_orthonormal EP)
    (fun z hz => ?_) hKne hKcompact hKconvex g hg
  have hz_sub : z ∈ EP.cellUniformSubspace := hKsub hz
  rw [← Graphon.range_cellUniformIsometry EP, LinearMap.mem_range] at hz_sub
  obtain ⟨v, hv⟩ := hz_sub
  exact ⟨fun j => v j, hv⟩

/-- **Existence of an equilibrium on cell-uniform strategies.**  Let `K` be a
nonempty compact convex set of cell-uniform states and let the payoff be jointly
continuous and quasiconcave in the response.  Then the payoff has an equilibrium
on `K`.

If no `ψ ∈ K` were a best response to itself, the open sets
`U φ = {ψ | Re payoff(ψ, ψ) < Re payoff(ψ, φ)}`, `φ ∈ K`, would cover `K`; take a
finite subcover `s`.  The weights `w_φ(z) = max 0 (Re payoff(z, φ) - Re payoff(z, z))`
have positive sum on `K`, so `g(z) = ∑_{φ ∈ s} (w_φ(z) / ∑ w) • φ` is a continuous
self-map of `K` and has a fixed point `z*`
(`exists_fixedPoint_of_compact_convex_cellUniform`).  Then `z*` is a convex
combination of responses each paying strictly more than `z*`, and quasiconcavity
makes `z*` pay at least their minimum against itself: a contradiction. -/
theorem congestion_equilibrium_exists
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ)
    (K : Set (Lp ℂ 2 μ))
    (hKsub : K ⊆ (EP.cellUniformSubspace : Set (Lp ℂ 2 μ)))
    (hKne : K.Nonempty) (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (hcont : Continuous (Function.uncurry payoff))
    (hquasi : ∀ ψ ∈ K, ∀ c : ℝ, Convex ℝ {φ ∈ K | c ≤ (payoff ψ φ).re}) :
    ∃ ψ : Lp ℂ 2 μ, IsCongestionEquilibrium payoff K ψ := by
  classical
  by_contra hno
  have hex_better : ∀ ψ ∈ K, ∃ φ ∈ K, (payoff ψ ψ).re < (payoff ψ φ).re := by
    intro ψ hψ
    by_contra hmax
    push Not at hmax
    exact hno ⟨ψ, hψ, hmax⟩
  let U : K → Set (Lp ℂ 2 μ) := fun φ =>
    {ψ : Lp ℂ 2 μ | (payoff ψ ψ).re < (payoff ψ φ.1).re}
  have hdiag_cont : Continuous fun ψ : Lp ℂ 2 μ => (payoff ψ ψ).re :=
    Complex.continuous_re.comp (hcont.comp (continuous_id.prodMk continuous_id))
  have hresp_cont : ∀ φ : K, Continuous fun ψ : Lp ℂ 2 μ => (payoff ψ φ.1).re := fun φ =>
    Complex.continuous_re.comp (hcont.comp (continuous_id.prodMk continuous_const))
  have hU_open : ∀ φ : K, IsOpen (U φ) := fun φ =>
    isOpen_lt hdiag_cont (hresp_cont φ)
  have hK_cover : K ⊆ ⋃ φ : K, U φ := by
    intro ψ hψ
    obtain ⟨φ, hφK, hlt⟩ := hex_better ψ hψ
    exact Set.mem_iUnion.mpr ⟨⟨φ, hφK⟩, hlt⟩
  obtain ⟨s, hs_cover⟩ := hKcompact.elim_finite_subcover U hU_open hK_cover
  let w : K → K → ℝ := fun φ z =>
    max 0 ((payoff z.1 φ.1).re - (payoff z.1 z.1).re)
  have hw_cont : ∀ φ : K, Continuous (w φ) := fun φ =>
    continuous_const.max (((hresp_cont φ).sub hdiag_cont).comp continuous_subtype_val)
  have hw_nonneg : ∀ (φ z : K), 0 ≤ w φ z := fun _ _ => le_max_left 0 _
  let Wsum : K → ℝ := fun z => ∑ φ ∈ s, w φ z
  have hW_cont : Continuous Wsum :=
    continuous_finsetSum s fun φ _ => hw_cont φ
  have hW_pos : ∀ z : K, 0 < Wsum z := by
    intro z
    have hz_mem : z.1 ∈ ⋃ φ ∈ s, U φ := hs_cover z.2
    obtain ⟨φ, hφs, hzU⟩ := Set.mem_iUnion₂.mp hz_mem
    have hw_pos : 0 < w φ z := by
      dsimp only [w]
      have hlt : (payoff z.1 z.1).re < (payoff z.1 φ.1).re := hzU
      exact lt_max_of_lt_right (sub_pos.mpr hlt)
    exact lt_of_lt_of_le hw_pos
      (Finset.single_le_sum (fun q _ => hw_nonneg q z) hφs)
  have hg_mem : ∀ z : K, (∑ φ ∈ s, (w φ z / Wsum z) • φ.1) ∈ K := by
    intro z
    refine hKconvex.sum_mem (fun φ _ => div_nonneg (hw_nonneg φ z) (hW_pos z).le) ?_
      (fun φ _ => φ.2)
    rw [← Finset.sum_div]
    exact div_self (hW_pos z).ne'
  let g : K → K := fun z => ⟨∑ φ ∈ s, (w φ z / Wsum z) • φ.1, hg_mem z⟩
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_finsetSum s fun φ _ => ?_
    exact ((hw_cont φ).div hW_cont fun z => (hW_pos z).ne').smul continuous_const
  obtain ⟨z_star, hz_star⟩ :=
    exists_fixedPoint_of_compact_convex_cellUniform EP hKsub hKne hKcompact hKconvex g hg_cont
  let s_pos : Finset K := s.filter fun φ => 0 < w φ z_star
  have hs_pos_ne : s_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsum0 : Wsum z_star = 0 := by
      refine Finset.sum_eq_zero fun φ hφs => ?_
      have hn : ¬ 0 < w φ z_star := fun hp =>
        Finset.notMem_empty φ (hemp ▸ Finset.mem_filter.mpr ⟨hφs, hp⟩)
      exact le_antisymm (not_lt.mp hn) (hw_nonneg φ z_star)
    exact (hW_pos z_star).ne' hsum0
  let c : ℝ := s_pos.inf' hs_pos_ne fun φ => (payoff z_star.1 φ.1).re
  have hlt_c : (payoff z_star.1 z_star.1).re < c := by
    rw [Finset.lt_inf'_iff]
    intro φ hφ
    have hw_pos : 0 < w φ z_star := (Finset.mem_filter.mp hφ).2
    have hmax_pos : 0 < max 0 ((payoff z_star.1 φ.1).re - (payoff z_star.1 z_star.1).re) := hw_pos
    rcases lt_max_iff.mp hmax_pos with h0 | hdiff
    · exact False.elim (lt_irrefl 0 h0)
    · linarith
  have hW_eq_pos : ∑ φ ∈ s_pos, w φ z_star = Wsum z_star := by
    dsimp only [Wsum, s_pos]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun φ => 0 < w φ z_star)]
    have hzero : ∑ φ ∈ s.filter (fun φ => ¬ 0 < w φ z_star), w φ z_star = 0 := by
      refine Finset.sum_eq_zero fun φ hφ => ?_
      exact le_antisymm (not_lt.mp (Finset.mem_filter.mp hφ).2) (hw_nonneg φ z_star)
    rw [hzero, add_zero]
  have hsum_eq : z_star.1 = ∑ φ ∈ s_pos, (w φ z_star / Wsum z_star) • φ.1 := by
    have h1 : z_star.1 = (g z_star).1 := congrArg Subtype.val hz_star.symm
    rw [h1]
    dsimp only [g, s_pos]
    rw [← Finset.sum_filter_add_sum_filter_not s (fun φ => 0 < w φ z_star)]
    have hzero : ∑ φ ∈ s.filter (fun φ => ¬ 0 < w φ z_star), (w φ z_star / Wsum z_star) • φ.1 = 0 := by
      refine Finset.sum_eq_zero fun φ hφ => ?_
      have hw0 : w φ z_star = 0 :=
        le_antisymm (not_lt.mp (Finset.mem_filter.mp hφ).2) (hw_nonneg φ z_star)
      rw [hw0, zero_div, zero_smul]
    rw [hzero, add_zero]
  have hconv_upper : Convex ℝ {φ ∈ K | c ≤ (payoff z_star.1 φ).re} :=
    hquasi z_star.1 z_star.2 c
  have hz_in_upper : z_star.1 ∈ {φ ∈ K | c ≤ (payoff z_star.1 φ).re} := by
    have hmem : ∑ φ ∈ s_pos, (w φ z_star / Wsum z_star) • φ.1 ∈
        {φ ∈ K | c ≤ (payoff z_star.1 φ).re} := by
      refine hconv_upper.sum_mem
        (fun φ _ => div_nonneg (hw_nonneg φ z_star) (hW_pos z_star).le) ?_ ?_
      · rw [← Finset.sum_div, hW_eq_pos]
        exact div_self (hW_pos z_star).ne'
      · intro φ hφ
        exact ⟨φ.2, Finset.inf'_le (fun q : K => (payoff z_star.1 q.1).re) hφ⟩
    rwa [← hsum_eq] at hmem
  have hge_c : c ≤ (payoff z_star.1 z_star.1).re := hz_in_upper.2
  linarith [hlt_c, hge_c]

end MFGames

end MeanFieldGames

end Graphplay
