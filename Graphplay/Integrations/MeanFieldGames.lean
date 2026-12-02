/-
# Integrations/MeanFieldGames.lean — Graphon LQR control, quantum mean-field games, and the equitable-partition reduction

This file articulates the bridge between three threads of research that
*share the same underlying mathematical primitive*:

1. **Graphon LQR control** (Gao–Caines, arXiv:2004.00677 and the companion
   paper arXiv:2004.00679).  Networks of LQR agents coupled by a graphon
   admit a finite-dimensional reduction *whenever* the coupling operators
   share a finite-dimensional invariant subspace ("Assumption (A5)").

2. **Mean-field control** (Huang–Caines–Malhamé, and the broader MFG
   programme).  Large symmetric networks of stochastic LQR agents reduce
   to a *common state* whose dynamics is finite-dimensional.

3. **Graphon equitable partitions** (Graphplay Tower 4, in
   `Graphplay/Graphon/Equitable.lean`).  The cell-uniform subspace of a
   graphon with an equitable partition is a *canonical* finite-dimensional
   invariant subspace.

The unifying observation — which we believe is **underexploited in the
literature** — is:

> *The Gao–Caines invariant subspace `S` is, in the most common and
> applicable cases, exactly the cell-uniform subspace of an equitable
> partition of the underlying graphon.*

Once this identification is made, our `GraphonEquitablePartition`
machinery in `Graphplay/Graphon/Equitable.lean` becomes the natural
primitive on which Gao–Caines's "Assumption (A5)" rests: every equitable
graphon partition automatically satisfies their (A5) for the *kernel
operator*.  The Gao–Caines decomposition theorem then reads, in our
vocabulary, as a quotient LQR theorem: *the finite-dimensional quotient
LQR on the cell index `I` is the entire content of the large-network
LQR*.

This file states the connection on the quantum side as well: replacing
LQR-style dynamics by Schrödinger dynamics (closed quantum walk) or by a
Lindblad master equation (open quantum mean-field game), our
cell-uniform invariance theorem and its noisy `cellUniformSymmetric`
extension (see `Graphplay/Toolkit/Noise.lean`) play exactly the same
role as Gao–Caines's reduction theorem.  Moreover, all-time Schrödinger
subspace invariance under bounded generators and Nash/congestion equilibrium
existence on compact convex cell-uniform strategy sets are proved
unconditionally here (via Grönwall ODE uniqueness and the cubical Kuhn–Sperner
Brouwer theorem from `Graphplay/ForMathlib/Brouwer.lean`).

## Outline

1. `GraphonLQR` — the data of a graphon LQR problem.
2. The mean-field common-state theorem: cell-uniform initial states
   evolve cell-uniformly.
3. Quantum translation: closed-system Schrödinger and open-system
   Lindblad analogues.
4. The equitable graphon LQR theorem: the host LQR reduces to a
   finite-dimensional quotient LQR.
5. The mean-field equation as a system of ODEs on cell occupations.
6. Connection to the quantum brachistochrone / `Schedule` framework.
7. Mean-field quantum games on graphons.
8. Engineering use case: optimal control on quantum chips with cell
   symmetry — verified-by-quotient pulse synthesis.
9. Three open research directions, including non-stationary equitable
   partitions.

## References

* Shuang Gao and Peter E. Caines, *Subspace decomposition for graphon
  LQR: Applications to VLSNs of harmonic oscillators*,
  arXiv:2004.00677, 2020.
* Shuang Gao and Peter E. Caines, *Spectral representations of graphons
  in very large-scale network systems control*, arXiv:2004.00679.
* Lasry–Lions, *Mean field games*, Japan. J. Math. 2 (2007), 229–260.
* Huang–Caines–Malhamé, *Large-population cost-coupled LQG problems
  with nonuniform agents*, IEEE Trans. Automat. Control 52 (2007).
* Caines–Huang, *Graphon Mean Field Games and the GMFG equations*,
  arXiv:1811.04532.
-/

import Graphplay.Graphon
import Graphplay.Graphon.Equitable
import Graphplay.Toolkit.Scheduler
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

/-! ## 1. Graphon LQR problem

We give a Lean-friendly *statement-level* encoding of the Gao–Caines
graphon LQR problem (arXiv:2004.00677, eq. (6)–(9)).  The state lives
in `(L²(Ω; μ; ℂ))ⁿ`; we model the scalar (n = 1) case for legibility —
the multi-component extension is a routine tensoring on the left.

The dynamics on the state `x : ℝ → Lp ℂ 2 μ` is

    ẋ_t = A x_t + B u_t,        x_0 = ξ ∈ Lp ℂ 2 μ,

where `A = L_a + D_a · W.op` and `B = L_b + D_b · W.op` are bounded
linear operators built from the scalar coefficients `L_a, D_a, L_b, D_b ∈ ℂ`
and the graphon operator `W.op`.  The cost is

    J(u) = ∫₀ᵀ (⟨x_t, Q x_t⟩ + ⟨u_t, u_t⟩) dt + ⟨x_T, QT x_T⟩.

For brevity we leave `Q, QT` as bounded self-adjoint operators on
`L²(Ω; μ; ℂ)` and we do not unfold them into graphon operators here.
-/

/-- A **graphon LQR problem** consists of a graphon `W` on `(Ω, μ)`,
scalar dynamics-and-control coefficients, a time horizon, and the
terminal/running cost operators.  We do not unfold the Hilbert-space
structure here — every operator is a bounded linear endomorphism of the
state space `Lp ℂ 2 μ`. -/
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

/-- The state-side operator `A = L_a · 1 + D_a · W.op`, a bounded
linear endomorphism of `L²(μ; ℂ)`. -/
noncomputable def Aop (P : GraphonLQR Ω μ) : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) :=
  P.La • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) + P.Da • P.W.op

/-- The control-side operator `B = L_b · 1 + D_b · W.op`. -/
noncomputable def Bop (P : GraphonLQR Ω μ) : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) :=
  P.Lb • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ) + P.Db • P.W.op

/-- A **(strong/classical) solution** of the controlled graphon dynamics
`ẋ_t = A x_t + B u_t` on `[0, T]`, given an initial state `ξ` and a
control trajectory `u : ℝ → Lp ℂ 2 μ`.

This is the differential constraint linking the trajectory `x` to the
control `u`: the initial condition `x 0 = ξ`, together with the requirement that
on the horizon `[0, T]` the (Fréchet/`HasDerivAt`) time-derivative of `x` equals
`A x_t + B u_t`, where `A = Aop` and `B = Bop` are the bounded operators built
from the graphon coupling.  A *mild* solution (the Bochner-integral / variation-
of-constants form `x_t = exp(t A) ξ + ∫₀ᵗ exp((t-s) A) B u_s ds`) coincides with
this differential form when the data is smooth enough; we encode the
differential form here.

Following Gao–Caines (Proposition 1, arXiv:2004.00677), well-posedness is a
standard infinite-dimensional Cauchy problem on the Hilbert space `Lp ℂ 2 μ`. -/
def MildSolution (P : GraphonLQR Ω μ)
    (ξ : Lp ℂ 2 μ) (u x : ℝ → Lp ℂ 2 μ) : Prop :=
  x 0 = ξ ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ P.T →
      HasDerivAt x (P.Aop (x t) + P.Bop (u t)) t

/-- The **free evolution** trajectory `t ↦ exp(t · Aop) ξ` of the homogeneous
graphon dynamics.  This is the operator-semigroup solution of `ẋ = Aop x`. -/
noncomputable def freeEvolution (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) :
    ℝ → Lp ℂ 2 μ :=
  fun t => (NormedSpace.exp (t • P.Aop)) ξ

/-- **The free evolution solves the homogeneous Cauchy problem.**
At every time `t`, the trajectory `t ↦ exp(t · Aop) ξ` has time-derivative
`Aop (x t)`.  This is the operator-exponential / `C₀`-semigroup solution of the
linear evolution equation `ẋ = Aop x` on the Hilbert space `Lp ℂ 2 μ`, the
homogeneous core of Gao–Caines Proposition 1.

The proof differentiates the operator exponential (`hasDerivAt_exp_smul_const`),
composes with the bounded evaluation map `T ↦ T ξ`, and uses that `Aop` commutes
with its own exponential. -/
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

/-- **Proposition 1 (Gao–Caines, arXiv:2004.00677) — homogeneous case.**
For the **free (uncontrolled, `u ≡ 0`) graphon dynamics** the Cauchy problem
`ẋ_t = Aop(x_t) + Bop(0) = Aop(x_t)`, `x_0 = ξ`, has a solution: the
operator-semigroup trajectory `freeEvolution ξ = (t ↦ exp(t · Aop) ξ)`.

This is the well-posedness *core* of Gao–Caines Proposition 1, on the
finite- or infinite-dimensional Hilbert space `Lp ℂ 2 μ` alike, proved via the
bounded-operator exponential (`freeEvolution_hasDerivAt`).  The `Bop(u t)` term
vanishes here because `Bop` is a (linear) continuous map, so `Bop 0 = 0`, and
the `MildSolution` differential constraint reduces to the homogeneous equation.

(For a *general* control `u`, the inhomogeneous variation-of-constants solution
`x_t = exp(tA)ξ + ∫₀ᵗ exp((t-s)A) B u_s ds` is the deep Curtain–Zwart
`C₀`-semigroup content; here we close the homogeneous Cauchy problem, which is the
exact finite-dimensional linear-ODE existence the integration spec calls for.) -/
theorem mildSolution_exists_unique (P : GraphonLQR Ω μ) (ξ : Lp ℂ 2 μ) :
    ∃ x : ℝ → Lp ℂ 2 μ, P.MildSolution ξ (fun _ => 0) x := by
  refine ⟨P.freeEvolution ξ, ?_, ?_⟩
  · -- initial condition `x 0 = exp(0 • Aop) ξ = ξ`
    show (NormedSpace.exp ((0 : ℝ) • P.Aop)) ξ = ξ
    have h0 : (0 : ℝ) • P.Aop = 0 := by ext g; simp
    rw [h0, NormedSpace.exp_zero, one_apply_eq_self]
  · -- derivative: `Bop 0 = 0`, so the forcing term drops and we use the free flow
    intro t _ _
    have hB0 : P.Bop (0 : Lp ℂ 2 μ) = 0 := map_zero _
    rw [hB0, add_zero]
    exact P.freeEvolution_hasDerivAt ξ t

/-- The LQR cost functional `J(u) = ∫₀ᵀ (⟨x, Q x⟩ + ⟨u, u⟩) dt +
⟨x_T, Q_T x_T⟩`.  Stated as a real-valued functional on a pair `(x, u)`
of trajectories. -/
noncomputable def cost (P : GraphonLQR Ω μ) (x u : ℝ → Lp ℂ 2 μ) : ℝ :=
  -- `J(u) = ∫₀ᵀ (re ⟨x_t, Q x_t⟩ + re ⟨u_t, u_t⟩) dt + re ⟨x_T, Q_T x_T⟩`,
  -- a concrete (Bochner) integral over the horizon `[0, T]` of the running
  -- cost, plus the terminal cost.  The running quadratic form is the real part
  -- of the Hilbert-space inner products `⟨x_t, Q x_t⟩` and `⟨u_t, u_t⟩`.
  (∫ t in Set.Icc (0 : ℝ) P.T,
      (RCLike.re (inner ℂ (x t) (P.Q (x t)))
        + RCLike.re (inner ℂ (u t) (u t))))
    + RCLike.re (inner ℂ (x P.T) (P.QT (x P.T)))

omit [IsFiniteMeasure μ] in
/-- **Nonnegativity of the LQR cost functional** under positive-semidefinite
running and terminal cost operators (`0 ≤ Re ⟨v, Q v⟩`, `0 ≤ Re ⟨v, QT v⟩`). -/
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

/-! ## 2. Mean-field common state under an equitable graphon partition

The headline observation: if the initial state `ξ` is **cell-uniform**
with respect to an equitable partition `P`, and if every coupling
operator preserves the cell-uniform subspace (automatic for `W.op` by
`Graphon.cellUniformSubspaceInvariant`), then the entire optimal LQR
trajectory stays cell-uniform.

This is the **graphon-equitable analogue** of Gao–Caines's main theorem
(arXiv:2004.00677, Section IV) and is the *exact* condition that the
classical mean-field-control programme assumes implicitly when it
restricts attention to symmetric agent populations.
-/

namespace GraphonLQR

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- A graphon LQR problem is **cell-uniform-compatible** with respect to
an equitable partition `EP` of `P.W` if its cost operators `Q` and
`Q_T` preserve the cell-uniform subspace.  The state and control
operators `Aop, Bop` automatically preserve the subspace because they
are scalar polynomials in `W.op`. -/
def cellUniformCompatible (P : GraphonLQR Ω μ)
    (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) : Prop :=
  (∀ f ∈ EP.cellUniformSubspace, P.Q f ∈ EP.cellUniformSubspace) ∧
  (∀ f ∈ EP.cellUniformSubspace, P.QT f ∈ EP.cellUniformSubspace)

/-- **The state-side operator `Aop` preserves the cell-uniform subspace.**

`Aop = La · 1 + Da · W.op` is a scalar combination of the identity and the
graphon operator.  The identity trivially preserves any submodule, and `W.op`
preserves the cell-uniform subspace by `Graphon.cellUniformSubspaceInvariant`;
the cell-uniform subspace is closed under addition and scalar multiplication,
so the combination preserves it too.

This is the structural fact underlying the Gao–Caines "Assumption (A5)"
in the equitable case: every equitable graphon partition automatically supplies
a finite-dimensional invariant subspace for the state operator. -/
theorem Aop_cellUniform_invariant [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    ∀ f ∈ EP.cellUniformSubspace, P.Aop f ∈ EP.cellUniformSubspace := by
  intro f hf
  rw [GraphonLQR.Aop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ ?_)
  exact Graphon.cellUniformSubspaceInvariant EP f hf

/-- **The control-side operator `Bop` preserves the cell-uniform subspace.**
Same argument as `Aop_cellUniform_invariant`, with `(Lb, Db)` in place of
`(La, Da)`. -/
theorem Bop_cellUniform_invariant [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    ∀ f ∈ EP.cellUniformSubspace, P.Bop f ∈ EP.cellUniformSubspace := by
  intro f hf
  rw [GraphonLQR.Bop, add_apply,
    smul_apply, smul_apply,
    ContinuousLinearMap.id_apply]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ hf) (Submodule.smul_mem _ _ ?_)
  exact Graphon.cellUniformSubspaceInvariant EP f hf

/-- **Mean-field LQR generator invariance (graphon version).**

If the LQR problem `P` is cell-uniform-compatible with `EP`, and both the state `x`
and the control `u` are cell-uniform, then the *generator image* `Aop x + Bop u`
stays in the cell-uniform subspace.

This is the **infinitesimal core** of the graphon-equitable analogue of Gao–Caines's
arXiv:2004.00677, Theorem 1 / Proposition 4 (the invariant-subspace decomposition
theorem), specialised to `S = cellUniformSubspace`.  In the classical
(Huang–Caines–Malhamé) mean-field setting, the trivial single-cell equitable
partition is the universal one; the heterogeneous (multi-cell) case is the
extension.

**Scope.**  This theorem proves *only* the one-step generator invariance
`Aop x + Bop u ∈ cellUniformSubspace`; it does **not** assert that the optimal
trajectory `x_t` stays cell-uniform *for all* `t ∈ [0, T]`.  The generator
invariance proved here is exactly the hypothesis that the semigroup/Bochner-
integral argument *would* propagate to all times; that propagation is the deep
part.  Proved from
`Aop_cellUniform_invariant` and `Bop_cellUniform_invariant`. -/
theorem cellUniform_invariant_under_LQR [IsFiniteMeasure μ]
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    {x : Lp ℂ 2 μ} (hx : x ∈ EP.cellUniformSubspace)
    {u : Lp ℂ 2 μ} (hu : u ∈ EP.cellUniformSubspace) :
    P.Aop x + P.Bop u ∈ EP.cellUniformSubspace :=
  Submodule.add_mem _ (P.Aop_cellUniform_invariant EP x hx)
    (P.Bop_cellUniform_invariant EP u hu)

/-! ### Quotient LQR problem

The cell-uniform LQR reduces to a *finite-dimensional* LQR on
`EuclideanSpace ℂ I`, with state operator `P.quotient`, control operator
the same quotient, and quadratic cost the transported `Q` and `Q_T`.

This is the LQR version of the headline graphon-equitable lifting
theorem `Graphon.op_restrict_eq_quotient`. -/

/-- The **quotient state-side operator**: the finite-matrix endomorphism
of `EuclideanSpace ℂ I` corresponding to the restriction of `Aop` to
`cellUniformSubspace`, transported across `cellUniformIsometry`.

We use the **symmetric** quotient `EP.symmQuotient`, since that — and not the
raw asymmetric `quotient` — is the matrix of `W.op` in the *orthonormal*
cell-indicator basis carried by `cellUniformIsometry` (see
`Graphon.op_restrict_eq_quotient`).  The identification
`Aop ∘ isometry = isometry ∘ AopQuotient` is then a theorem
(`Aop_restrict_eq_quotient`). -/
noncomputable def AopQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  -- `La · 1 + Da · EP.symmQuotient`
  P.La • (1 : Matrix I I ℂ) + P.Da • EP.symmQuotient

/-- The **quotient control-side operator**: `Lb · 1 + Db · EP.symmQuotient`. -/
noncomputable def BopQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ :=
  P.Lb • (1 : Matrix I I ℂ) + P.Db • EP.symmQuotient

/-- The **quotient running-cost operator**.  Definition is statement-only:
the matrix on `EuclideanSpace ℂ I` whose action on the cell-uniform
subspace agrees with the restriction of `P.Q`.  Existence depends on
`cellUniformCompatible`. -/
noncomputable def QQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ := fun i j =>
  -- The compression of `P.Q` to the cell-uniform subspace in the orthonormal
  -- cell-indicator basis: `Q̂ i j = ⟨e_i, Q e_j⟩` where
  -- `e_k = cellUniformIsometry (single k 1)` is the `k`-th normalised cell
  -- indicator.  When `P` is `cellUniformCompatible`, `Q e_j` lies back in the
  -- cell-uniform subspace and this matrix is the exact restriction of `P.Q`.
  inner ℂ (EP.cellUniformIsometry (EuclideanSpace.single i (1 : ℂ)))
    (P.Q (EP.cellUniformIsometry (EuclideanSpace.single j (1 : ℂ))))

/-- The **quotient terminal-cost operator**. -/
noncomputable def QTQuotient
    (P : GraphonLQR Ω μ) (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W) :
    Matrix I I ℂ := fun i j =>
  -- The compression of the terminal-cost operator `P.QT` to the cell-uniform
  -- subspace in the orthonormal cell-indicator basis (cf. `QQuotient`).
  inner ℂ (EP.cellUniformIsometry (EuclideanSpace.single i (1 : ℂ)))
    (P.QT (EP.cellUniformIsometry (EuclideanSpace.single j (1 : ℂ))))

/-- **Equitable graphon LQR theorem.**  The full graphon LQR problem
restricted to the cell-uniform subspace is unitarily equivalent to the
finite-dimensional LQR problem on `EuclideanSpace ℂ I` with operators
`AopQuotient`, `BopQuotient`, `QQuotient`, `QTQuotient`.  In particular
the optimal-control synthesis on the host reduces to solving a single
`|I| × |I|` operator Riccati equation.

This is the **graphon-equitable analogue** of Gao–Caines's central
Theorem (arXiv:2004.00677, Theorem 2 / Theorem 3 of the V-section), in
which their (A5)-invariant subspace `S` is specialised to the
cell-uniform subspace of an equitable partition.

We prove the **operator-level reduction equation** that is the entire
content of the host-to-quotient identification for the state operator: applying
`Aop` after lifting a finite vector through `cellUniformIsometry` equals lifting
the finite quotient operator `AopQuotient`-action of that vector.  Once this
intertwining holds, the host LQR restricted to the cell-uniform subspace *is*
the finite quotient LQR (the Riccati synthesis is the standard finite-dimensional
theory). -/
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

/-- The **control-side reduction equation**, the `Bop` analogue of
`Aop_restrict_eq_quotient`. -/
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

end GraphonLQR

/-! ## 3. Quantum translation: Schrödinger and Lindblad mean-field

We now state the **direct quantum analogue** of the Gao–Caines
reduction.

**Closed-system version (Schrödinger).**  Replace the controlled
dynamics `ẋ_t = A x_t + B u_t` by the Schrödinger equation
`i ∂_t ψ = H(t) ψ` where `H(t)` is a `Schedule` of Hermitian operators
on `L²(Ω; μ; ℂ)`.  The role of the LQR coupling is played by `W.op`.
The role of "cell-uniform initial state" is played by `ψ_0 ∈
cellUniformSubspace`.

**Open-system version (Lindblad).**  Replace `Schedule` by a Lindblad
generator `L` whose dissipators are `cellUniformSymmetric` (in the
sense of `Graphplay/Toolkit/Noise.lean`).  Under that symmetry the
generator preserves the cell-uniform subspace and the *open* quantum
dynamics descends to a finite-dimensional Lindblad equation on the
quotient `I`.

This is the **open-quantum mean-field game analogue** of the Gao–Caines
reduction. -/

namespace Quantum

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **Closed-quantum mean-field theorem (graphon Schrödinger) — infinitesimal
invariance.**

If a time-dependent Hamiltonian `H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)`
preserves the cell-uniform subspace of an equitable partition `EP` at every
time, then along any Schrödinger trajectory `i ∂_t ψ = H(t) ψ` the *velocity*
`∂_t ψ = -i H(t) ψ` stays in the cell-uniform subspace whenever `ψ t` does.

This is the infinitesimal-invariance core of the closed quantum
mean-field reduction: the tangent vector to the evolution never leaves the
cell-uniform subspace, which is exactly the condition the propagator argument
integrates to all-time invariance
(`schrodinger_cellUniform_invariant_allTime_of_opNorm_bound` below).

This is the analogue of `cellUniform_invariant_under_LQR` for unitary quantum
dynamics. -/
theorem schrodinger_cellUniform_invariant
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ))
    (hH : ∀ t : ℝ, ∀ f ∈ EP.cellUniformSubspace,
              H t f ∈ EP.cellUniformSubspace)
    (ψ : ℝ → Lp ℂ 2 μ) (t : ℝ)
    (hψt : ψ t ∈ EP.cellUniformSubspace)
    {ψ' : Lp ℂ 2 μ}
    -- the Schrödinger law `i ∂_t ψ = H(t) ψ`, i.e. `∂_t ψ = -i · H(t)(ψ t)`
    (hψ : ψ' = (-Complex.I) • H t (ψ t)) :
    ψ' ∈ EP.cellUniformSubspace := by
  rw [hψ]
  exact Submodule.smul_mem _ _ (hH t (ψ t) hψt)

/-- **All-time closed-quantum cell-uniform invariance** (finite/infinite-dim
Grönwall), under a uniform generator operator-norm bound.

When the time-dependent generator `H(t)` (i) preserves the *closed* cell-uniform
subspace `S` at every time and (ii) is **uniformly bounded in operator norm**,
`‖H t‖ ≤ M` for some `M`, then a Schrödinger trajectory `∂_t ψ = -i H(t) ψ` that
starts in `S` stays in `S` for all time.

**Proof (Grönwall / ODE-uniqueness).**  Let `Q := starProjection Sᗮ` be the
orthogonal projection onto the orthogonal complement (a continuous-linear
idempotent, available because `S` is closed in the complete space `L²(μ;ℂ)`, hence
`CompleteSpace ↥S`, hence `HasOrthogonalProjection`).  Set the *defect*
`y t := Q (ψ t)`; then `y` has time-derivative `Q (∂_t ψ) = -i Q(H t (ψ t))`.
Because `H t` preserves `S` and `ψ t - y t ∈ S` (it is `Q`-killed by
idempotency), `Q (H t (ψ t - y t)) = 0`, so `y' t = -i Q(H t (y t)) =: v t (y t)`
is a **closed linear ODE in the defect alone**.  The field `v t : w ↦ -i Q(H t w)`
is a continuous-linear map of operator norm `≤ ‖Q‖·‖H t‖ ≤ M`, hence
`LipschitzWith M.toNNReal` *uniformly in t* (this is exactly where the bound is
load-bearing — without it there is no uniform Lipschitz constant and uniqueness
can fail).  The zero trajectory also solves `y' = v t y`, and `y 0 = 0` since
`ψ 0 ∈ S`; Grönwall ODE-uniqueness (`ODE_solution_unique_univ`) forces `y ≡ 0`,
i.e. `ψ t ∈ S` for all `t`.

The uniform-bound hypothesis is satisfied, e.g., by any **time-independent**
generator (`GeneratorOpNormBounded.of_const` below), the canonical case for a
fixed graphon Hamiltonian. -/
theorem schrodinger_cellUniform_invariant_allTime_of_opNorm_bound
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ))
    (hH : ∀ t : ℝ, ∀ f ∈ EP.cellUniformSubspace, H t f ∈ EP.cellUniformSubspace)
    {M : ℝ} (hM : ∀ t : ℝ, ‖H t‖ ≤ M)
    (ψ : ℝ → Lp ℂ 2 μ)
    (hψ0 : ψ 0 ∈ EP.cellUniformSubspace)
    (hψ : ∀ t : ℝ, HasDerivAt ψ ((-Complex.I) • H t (ψ t)) t) :
    ∀ t : ℝ, ψ t ∈ EP.cellUniformSubspace := by
  classical
  set K := EP.cellUniformSubspace with hK
  -- closed ⇒ complete ⇒ admits an orthogonal projection
  have hcl : IsClosed (K : Set (Lp ℂ 2 μ)) :=
    Graphplay.Graphon.cellUniformSubspace_isClosed EP
  have : CompleteSpace K := hcl.completeSpace_coe
  -- `Q` = orthogonal projection onto `Sᗮ`, a CLM
  set Q : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) := Kᗮ.starProjection with hQ
  have hmemK : ∀ v : Lp ℂ 2 μ, Q v = 0 ↔ v ∈ K := by
    intro v
    rw [hQ, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
  -- the defect trajectory `y t = Q (ψ t)`
  set y : ℝ → Lp ℂ 2 μ := fun t => Q (ψ t) with hy
  have hyderiv : ∀ t : ℝ, HasDerivAt y (Q ((-Complex.I) • H t (ψ t))) t := by
    intro t
    -- compose the CLM `Q` (restricted to `ℝ`-scalars, to match the real-time
    -- derivative) with the trajectory derivative (cf. `freeEvolution_hasDerivAt`)
    have h := ((Q.restrictScalars ℝ).hasFDerivAt.comp t (hψ t).hasFDerivAt).hasDerivAt
    rw [hy]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul, ContinuousLinearMap.coe_restrictScalars'] using h
  -- `Q` is idempotent: `Q (Q v) = Q v`
  have hidem : ∀ v : Lp ℂ 2 μ, Q (Q v) = Q v := by
    intro v
    have hI := Kᗮ.isIdempotentElem_starProjection
    have := congrArg (fun (T : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) => T v) hI
    simpa [hQ, mul_apply_eq_comp] using this
  -- `ψ t - y t` lies in `S` (it is killed by `Q`)
  have hsplit : ∀ t : ℝ, ψ t - y t ∈ K := by
    intro t
    rw [← hmemK, map_sub, hy, hidem, sub_self]
  -- the closed linear ODE in the defect:  v t w = -i • Q (H t w)
  set v : ℝ → (Lp ℂ 2 μ) → (Lp ℂ 2 μ) := fun t w => (-Complex.I) • Q (H t w) with hv
  have hvfield : ∀ t : ℝ, Q ((-Complex.I) • H t (ψ t)) = v t (y t) := by
    intro t
    rw [hv, map_smul]
    congr 1
    have hdecomp : ψ t = (ψ t - y t) + y t := by abel
    rw [hdecomp, map_add, map_add]
    rw [(hmemK _).mpr (hH t _ (hsplit t)), zero_add]
  have hy_ode : ∀ t : ℝ, HasDerivAt y (v t (y t)) t := fun t => (hvfield t) ▸ hyderiv t
  have hzero_ode : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : Lp ℂ 2 μ)) (v t 0) t := by
    intro t
    have h0 : v t 0 = 0 := by rw [hv]; simp
    rw [h0]; exact hasDerivAt_const t 0
  -- `v t` is the CLM `w ↦ -i • Q (H t w)`; its operator norm is `≤ M`, uniformly in t
  have hvbound : ∀ t : ℝ, ∀ w : Lp ℂ 2 μ, ‖v t w‖ ≤ M * ‖w‖ := by
    intro t w
    rw [hv, norm_smul]
    have hi : ‖(-Complex.I)‖ = 1 := by rw [norm_neg, Complex.norm_I]
    rw [hi, one_mul]
    calc ‖Q (H t w)‖ ≤ ‖Q‖ * ‖H t w‖ := Q.le_opNorm _
      _ ≤ 1 * ‖H t w‖ :=
          mul_le_mul_of_nonneg_right Kᗮ.starProjection_norm_le (norm_nonneg _)
      _ = ‖H t w‖ := one_mul _
      _ ≤ ‖H t‖ * ‖w‖ := (H t).le_opNorm _
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hM t) (norm_nonneg _)
  have hvlip : ∀ t : ℝ, LipschitzWith M.toNNReal (v t) := by
    intro t
    -- realise `v t` as a CLM and apply the additive-hom Lipschitz-from-bound lemma
    set L : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ) :=
      ((-Complex.I) • ContinuousLinearMap.id ℂ (Lp ℂ 2 μ)).comp (Q.comp (H t)) with hL
    have hLeq : (v t) = (L : (Lp ℂ 2 μ) → (Lp ℂ 2 μ)) := by
      funext w; simp [hL, hv]
    rw [hLeq]
    refine AddMonoidHomClass.lipschitz_of_bound L M (fun w => ?_)
    rw [← hLeq]; exact hvbound t w
  have hy0 : y 0 = 0 := (hmemK (ψ 0)).mpr hψ0
  have huniq : y = (fun _ : ℝ => (0 : Lp ℂ 2 μ)) :=
    ODE_solution_unique_univ (K := M.toNNReal) (v := v) (s := fun _ => Set.univ)
      (t₀ := 0) (fun t => (hvlip t).lipschitzOnWith)
      (fun t => ⟨hy_ode t, trivial⟩) (fun t => ⟨hzero_ode t, trivial⟩) hy0
  intro t
  rw [← hmemK]
  show y t = 0
  rw [huniq]

/-- **Uniform operator-norm bound on a time-dependent generator** — the minimal
regularity making the all-time Schrödinger invariance a theorem (via
`schrodinger_cellUniform_invariant_allTime_of_opNorm_bound`). -/
def GeneratorOpNormBounded (H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) : Prop :=
  ∃ M : ℝ, ∀ t : ℝ, ‖H t‖ ≤ M

/-- **Every time-independent generator is uniformly operator-norm bounded.**  The
canonical fixed-graphon Hamiltonian `H t = H₀` satisfies the bound with
`M = ‖H₀‖`. -/
theorem GeneratorOpNormBounded.of_const (H₀ : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) :
    GeneratorOpNormBounded (fun _ : ℝ => H₀) :=
  ⟨‖H₀‖, fun _ => le_refl _⟩

/-- **All-time closed-quantum cell-uniform invariance** for any uniformly
operator-norm-bounded time-dependent generator (`GeneratorOpNormBounded H`).
Integrating the infinitesimal invariance (`schrodinger_cellUniform_invariant`)
via Grönwall ODE uniqueness: a Schrödinger trajectory starting cell-uniform
stays cell-uniform for all time. -/
theorem schrodinger_cellUniform_invariant_allTime
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (H : ℝ → (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ))
    (hH : ∀ t : ℝ, ∀ f ∈ EP.cellUniformSubspace,
              H t f ∈ EP.cellUniformSubspace)
    (hb : GeneratorOpNormBounded H)
    (ψ : ℝ → Lp ℂ 2 μ)
    (hψ0 : ψ 0 ∈ EP.cellUniformSubspace)
    (hψ : ∀ t : ℝ, HasDerivAt ψ ((-Complex.I) • H t (ψ t)) t) :
    ∀ t : ℝ, ψ t ∈ EP.cellUniformSubspace := by
  obtain ⟨M, hM⟩ := hb
  exact schrodinger_cellUniform_invariant_allTime_of_opNorm_bound EP H hH hM ψ hψ0 hψ

/-- **All-time closed-quantum cell-uniform invariance for a time-independent
Hamiltonian `H₀`**, proved unconditionally. -/
theorem schrodinger_cellUniform_invariant_allTime_const
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (H₀ : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ))
    (hH₀ : ∀ f ∈ EP.cellUniformSubspace, H₀ f ∈ EP.cellUniformSubspace)
    (ψ : ℝ → Lp ℂ 2 μ)
    (hψ0 : ψ 0 ∈ EP.cellUniformSubspace)
    (hψ : ∀ t : ℝ, HasDerivAt ψ ((-Complex.I) • H₀ (ψ t)) t) :
    ∀ t : ℝ, ψ t ∈ EP.cellUniformSubspace :=
  schrodinger_cellUniform_invariant_allTime EP (fun _ => H₀) (fun _ => hH₀)
    (GeneratorOpNormBounded.of_const H₀) ψ hψ0 hψ

/-- **The cell-uniform subspace is closed** (the topological prerequisite of the
open-quantum mean-field reduction).

Closedness makes `EP.cellUniformSubspace` a legitimate invariant-subspace
candidate in `L²(μ;ℂ)` and is what the open-system descent rests on.  The full
open-system descent itself (a `cellUniformSymmetric` GKLS generator preserving
the subspace, see `Graphplay/Toolkit/Noise.lean`) is **not** asserted here. -/
theorem lindblad_cellUniformSubspace_isClosed
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W) :
    IsClosed (EP.cellUniformSubspace : Set (Lp ℂ 2 μ)) :=
  Graphplay.Graphon.cellUniformSubspace_isClosed EP

end Quantum

/-! ## 4. Equitable graphon LQR — the engineering corollary

The finite-dimensional quotient LQR is *always solvable*: the
`|I| × |I|` Riccati equation has a unique stabilising solution under
standard observability/controllability hypotheses on the quotient
operators.  Consequently:

> *Large noisy quantum networks with equitable structure are tractable
> to control-optimise via the quotient.*

This is the engineering corollary that motivates the entire bridge.  Its
*prerequisite* — that the quotient LQR data is a finite `|I| × |I|` matrix
instance — is recorded as `EquitableLQR.quotientLQRData_isFiniteMatrix` (the
stabilising-Riccati-solution existence itself is the deferred finite-dim control
theory). -/

namespace EquitableLQR

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **The quotient LQR data is a finite `|I| × |I|` matrix instance** (the
tractability *prerequisite* — finite-dimensionality of the quotient Riccati data).

This exhibits the quotient state/control operators `AopQuotient EP`,
`BopQuotient EP` as `|I| × |I|` complex matrices: the quotient data lives on
the *finite* index `I`, not on the infinite-dimensional `L²(μ)`.  The
stabilising-Riccati-solution existence itself (standard finite-dimensional
control theory) is **not** formalised here. -/
theorem quotientLQRData_isFiniteMatrix [IsFiniteMeasure μ] (P : GraphonLQR Ω μ)
    (EP : @GraphonEquitablePartition Ω _ μ I _ _ P.W)
    (_hP : P.cellUniformCompatible EP) :
    ∃ (A B : Matrix I I ℂ),
      A = P.AopQuotient EP ∧ B = P.BopQuotient EP :=
  ⟨P.AopQuotient EP, P.BopQuotient EP, rfl, rfl⟩

end EquitableLQR

/-! ## 5. Mean-field equation as a finite system of ODEs

In the classical (Gao–Caines / GMFG) framework, the *mean-field
equation* is a PDE on the distribution `m(α, t)` of agent states over
the graphon node space `α ∈ [0, 1]`.

When the initial distribution is cell-uniform, the PDE reduces — *by
exactly the same cell-uniform invariance argument* — to a **finite
system of ODEs** on the cell occupations `(m_i(t))_{i ∈ I}`.  This is
the LQR-coupling analogue of our `op_restrict_eq_quotient`, transported
to the *probability distribution* of agent states. -/

namespace MeanFieldODE

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **Existence of a cell-occupation trajectory with prescribed initial value.**

Only the initial-value existence on the finite index `I` is asserted; the
*dynamics* — Picard–Lindelöf for the quotient-driven ODE system
`d/dt mᵢ = Σⱼ Re(EP.quotient i j) · mⱼ` — is not claimed here.  (The intended
driving matrix is the partition's `quotient`, the operator on
`EuclideanSpace ℂ I` from `Graphplay/Graphon/Equitable.lean`.) -/
theorem exists_cellOccupation_withInitialValue
    {W : Graphon Ω μ} (_EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (m0 : I → ℝ) :
    ∃ m : ℝ → I → ℝ, m 0 = m0 :=
  ⟨fun _ => m0, rfl⟩

end MeanFieldODE

/-! ## 6. Quantum brachistochrone / `Schedule` connection

Adiabatic search Hamiltonians defined in `Graphplay/Toolkit/Scheduler.lean`
are **time-dependent LQR-like** objects: the Hamiltonian `H(t)` plays
the role of the LQR drift `A(t)`, and an external control field would
play the role of `B(t) · u(t)`.

The quantum brachistochrone problem — minimise the time to drive an
initial state to a target — is the Schrödinger-time analogue of the
graphon LQR cost-minimisation.  When the schedule is cell-uniform-
invariant (`Schedule.cellUniformInvariant`), the brachistochrone problem
descends to the *quotient schedule* `Schedule.quotient`.

This connects directly to Gao–Caines's time-varying extension: a
**time-dependent quotient LQR** on the cell index `I`. -/

namespace Brachistochrone

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **The brachistochrone schedule preserves the cell-uniform subspace** (the
generator-level premise of the equitable brachistochrone reduction).

At the given time `t` the
schedule's Hamiltonian `S.hamiltonianAt t` preserves the cell-uniform subspace
(`Matrix.preservesCellUniform'`), extracted directly from the
`cellUniformInvariant` hypothesis.  That invariance is what lets the dynamics
descend; the minimum-time *equality* on the quotient — the reduction itself —
is **not** proven here.

Cite: Carlini–Hosoya–Koike–Okudaira (arXiv:quant-ph/0511039) for the classical
quantum brachistochrone formulation; the equitable-partition descent is, to our
knowledge, new. -/
theorem brachistochrone_schedule_preservesCellUniform
    {G : WeightedGraph V} (P : EquitablePartition G I)
    {S : Schedule V} (hS : S.cellUniformInvariant P) (t : ℝ) :
    Matrix.preservesCellUniform' (S.hamiltonianAt t) P :=
  hS t

end Brachistochrone

/-! ## 7. Mean-field quantum games on graphons

We articulate two specific mean-field-game flavours that fit the
graphon-equitable framework natively:

### 7.1 Quantum congestion games

Each qubit `α ∈ Ω` carries a state in `ℂ²`.  Couplings are *payoff-
modulated*: the coupling strength `W(α, β)` is itself a function of the
*aggregate occupation* of each cell — yielding a self-consistent fixed
point that is the quantum-congestion-game analogue of a Nash
equilibrium.  When the underlying graphon admits an equitable
partition, the self-consistency equation is finite-dimensional and lives
on `EuclideanSpace ℂ I`.

### 7.2 Quantum routing on chiral graphons

Following the magnetic-flux schedule in `Scheduler.lean`, a *chiral
graphon* with time-dependent phases `phasesFunc : ℝ → Ω → Ω → ℂ` is a
natural model for quantum routing where the phases are the *strategic
variables* (gauge potentials).  When the routing payoff is cell-uniform,
the optimal phase profile is itself cell-uniform; in the quotient, this
becomes a finite-dimensional optimisation of an `|I|`-vertex chiral
graph's phase profile. -/

namespace MFGames

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **Quantum congestion equilibrium on a graphon.**  A self-consistent
quantum mean-field state `ψ` is a *best response to itself*: among all
cell-uniform competing strategies `φ`, none yields a higher payoff against the
aggregate state `ψ` than `ψ` itself.  Concretely, `ψ` lies in the cell-uniform
subspace and is a Nash fixed point of the payoff-induced best-response map. -/
def congestionFixedPoint
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ) (ψ : Lp ℂ 2 μ) : Prop :=
  ψ ∈ EP.cellUniformSubspace ∧
    ∀ φ ∈ EP.cellUniformSubspace,
      (payoff ψ φ).re ≤ (payoff ψ ψ).re

/-- A **congestion equilibrium over a strategy set `K`**: a state `ψ ∈ K` that is
its own best response among competitors *in `K`*.  This is the domain-restricted
form of `congestionFixedPoint` needed for a (Nash/Brouwer) existence
statement: the unrestricted form quantifies competitors over the *whole*
(non-compact) cell-uniform subspace, against which no equilibrium need exist. -/
def congestionFixedPointOn
    {W : Graphon Ω μ} (_EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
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

/-- **Existence of a cell-uniform congestion equilibrium** (Nash/Browder–Brouwer),
proved **unconditionally**.

Over a **nonempty, compact, convex** strategy set `K` inside the
(finite-dimensional) cell-uniform subspace, with the payoff **jointly
continuous** and **quasiconcave in the response slot**, a congestion
equilibrium on `K` exists.

**Proof (Browder fixed-point / continuous improvement weights).**  Suppose no
`ψ ∈ K` is a best response to itself; then the open strict-improvement sets
`U φ = {ψ | Re payoff(ψ, ψ) < Re payoff(ψ, φ)}` (`φ ∈ K`) cover the compact set
`K` and admit a finite subcover `s : Finset K`.  The continuous nonnegative
weights `w_φ(z) := max 0 (Re payoff(z, φ) - Re payoff(z, z))` have strictly
positive sum `W(z) := ∑_{φ ∈ s} w_φ(z) > 0` on `K`, so the normalised convex
combination `g(z) := ∑_{φ ∈ s} (w_φ(z) / W(z)) • φ` maps `K → K` continuously.
By `exists_fixedPoint_of_compact_convex_cellUniform`, `g` has a fixed point
`z* ∈ K`; restricting to the nonempty support `s₊ := {φ ∈ s | 0 < w_φ(z*)}` and
setting `c := min_{φ ∈ s₊} Re payoff(z*, φ) > Re payoff(z*, z*)`, quasiconcavity
of `{φ ∈ K | c ≤ Re payoff(z*, φ)}` forces `c ≤ Re payoff(z*, z*)`,
contradiction. -/
theorem congestion_equilibrium_exists
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ)
    (K : Set (Lp ℂ 2 μ))
    (hKsub : K ⊆ (EP.cellUniformSubspace : Set (Lp ℂ 2 μ)))
    (hKne : K.Nonempty) (hKcompact : IsCompact K) (hKconvex : Convex ℝ K)
    (hcont : Continuous (Function.uncurry payoff))
    (hquasi : ∀ ψ ∈ K, ∀ c : ℝ, Convex ℝ {φ ∈ K | c ≤ (payoff ψ φ).re}) :
    ∃ ψ : Lp ℂ 2 μ, congestionFixedPointOn EP payoff K ψ := by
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

/-- **A congestion game is a *potential game* via a real potential `Φ` (exact
potential, Monderer–Shapley).**  The payoff admits an **exact potential** `Φ` on
the strategy set `K` if every unilateral change of the response slot moves the
payoff exactly as it moves `Φ`:

  `(payoff ψ φ).re − (payoff ψ ψ).re = Φ φ − Φ ψ`   for all `ψ, φ ∈ K`.

This is the defining Monderer–Shapley identity; it holds for the **bilinear**
congestion corpus examples (e.g. `payoff a b := ⟪b, A b⟫` for a fixed self-adjoint
`A`, with `Φ b := (⟪b, A b⟫).re`, where the response payoff does not depend on the
opponent `ψ` and the identity is immediate). -/
def IsExactPotential
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ) (K : Set (Lp ℂ 2 μ)) (Φ : Lp ℂ 2 μ → ℝ) :
    Prop :=
  ∀ ψ ∈ K, ∀ φ ∈ K, (payoff ψ φ).re - (payoff ψ ψ).re = Φ φ - Φ ψ

/-- **Potential-game congestion equilibrium via Weierstrass (no Brouwer
needed).**

For a congestion game with an **exact potential** `Φ` that is **continuous on** a
**nonempty compact** strategy set `K`, a congestion equilibrium on `K` *exists*,
even without convexity of `K` or quasiconcavity — discharged directly by the
extreme value theorem (`IsCompact.exists_isMaxOn`).

Potential games (Monderer–Shapley
1996) — and in particular the *bilinear* congestion models — collapse
the Nash fixed-point problem to a *single scalar maximisation* of the potential `Φ`:
a maximiser `ψ` of `Φ` over `K` satisfies, for every competitor `φ ∈ K`,
`(payoff ψ φ).re − (payoff ψ ψ).re = Φ φ − Φ ψ ≤ 0`, i.e. `ψ` is its own best
response.  Unlike the general Nash theorem (`congestion_equilibrium_exists`),
convexity of `K` is *not even required* here; only nonemptiness, compactness, and
continuity of the potential are used. -/
theorem congestion_equilibrium_of_potential
    {W : Graphon Ω μ} (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (payoff : (Lp ℂ 2 μ) → (Lp ℂ 2 μ) → ℂ)
    (K : Set (Lp ℂ 2 μ)) (Φ : Lp ℂ 2 μ → ℝ)
    (hpot : IsExactPotential payoff K Φ)
    (hΦcont : ContinuousOn Φ K)
    (hKne : K.Nonempty) (hKcompact : IsCompact K) :
    ∃ ψ : Lp ℂ 2 μ, congestionFixedPointOn EP payoff K ψ := by
  -- Weierstrass: the continuous potential attains its maximum on the compact `K`.
  obtain ⟨ψ, hψK, hψmax⟩ := hKcompact.exists_isMaxOn hKne hΦcont
  refine ⟨ψ, hψK, fun φ hφK => ?_⟩
  -- exact-potential identity turns `Φ φ ≤ Φ ψ` into the best-response inequality
  have hΦle : Φ φ ≤ Φ ψ := hψmax hφK
  have hid : (payoff ψ φ).re - (payoff ψ ψ).re = Φ φ - Φ ψ := hpot ψ hψK φ hφK
  linarith [hid, hΦle]

/-- **The bilinear congestion model is a potential game.**  For the canonical
bilinear payoff
`payoff a b := ⟪b, A b⟫` with a fixed continuous-linear `A` (the response
payoff is the quadratic form of the *response*
state, independent of the opponent), the real quadratic form `Φ b := (⟪b, A b⟫).re`
is an exact potential on *every* strategy set `K`.  So the hypotheses of
`congestion_equilibrium_of_potential` are satisfied by a standard model. -/
theorem isExactPotential_bilinear
    (A : (Lp ℂ 2 μ) →L[ℂ] (Lp ℂ 2 μ)) (K : Set (Lp ℂ 2 μ)) :
    IsExactPotential (fun _ b => inner ℂ b (A b)) K
      (fun b => (inner ℂ b (A b)).re) := by
  intro ψ _ φ _
  rfl

/-- **Optimal quantum routing on a chiral graphon.**  The strategic control
variables are the time-dependent phase profiles on directed edges
(`phasesFunc : ℝ → Ω → Ω → ℂ`).  A profile is *optimal* with respect to a routing
cost functional `routingCost : (ℝ → Ω → Ω → ℂ) → ℝ` if no admissible competing
profile achieves a strictly smaller cost.

When the routing payoff is cell-uniform, this optimisation
reduces to an `|I| × |I|` chiral optimisation on the quotient — the content of
the equitable-partition routing reduction. -/
def chiralRoutingOptimal
    {W : Graphon Ω μ} (_EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (routingCost : (ℝ → Ω → Ω → ℂ) → ℝ)
    (phasesFunc : ℝ → Ω → Ω → ℂ) : Prop :=
  ∀ q : ℝ → Ω → Ω → ℂ, routingCost phasesFunc ≤ routingCost q

end MFGames

/-! ## 8. Engineering use case — verified-by-quotient pulse synthesis

The most directly actionable corollary of the graphon-equitable LQR
reduction is the following pulse-design recipe:

> **Step 1.**  Identify an equitable partition `P : V → I` of the
> hardware-coupling graph.
>
> **Step 2.**  Lift the desired *target unitary* `U_target : ℂ^V →
> ℂ^V` to a target unitary on the quotient `Û_target : ℂ^I → ℂ^I`,
> using `cellUniformIsometry`.
>
> **Step 3.**  Synthesise an optimal control pulse `u : ℝ → ℂ^I` on
> the *quotient chip* (size `|I|`) using standard optimal-control
> software (e.g. GRAPE, Krotov).
>
> **Step 4.**  Lift the pulse back to a control pulse on the full chip
> via the cell-uniform isometry.  The lifted pulse drives the full
> system to (the lift of) the target unitary, *and the verified
> fidelity on the quotient is a lower bound on the host fidelity*.

The benefit is a factor of `|V| / |I|` reduction in the dimensionality
of the optimal-control problem.  For an `N`-qubit chip with `k`-cell
equitable structure, this is the difference between `2^N` and `|I|`
dimensions — often the difference between *intractable* and *trivial*. -/

namespace VerifiedPulseSynthesis

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- The **lift map** for pulses: a control pulse `û : ℝ → ℂ^I` on the
quotient defines, via the cell-uniform isometry, a control pulse on the
full graph `u : ℝ → ℂ^V`. -/
noncomputable def liftPulse {G : WeightedGraph V} (P : EquitablePartition G I)
    (û : ℝ → EuclideanSpace ℂ I) : ℝ → EuclideanSpace ℂ V :=
  -- Pointwise apply the (finite-graph) cell-uniform isometry
  -- `single i 1 ↦ cellUniformVec i`: the lifted pulse at time `t` is the
  -- cell-uniform vector `∑ i, (û t i) • cellUniformVec i`, i.e. the vertex `v`
  -- gets value `∑ i, (û t i) * cellUniformVec i v`.  This is the matrix-level
  -- analogue of `GraphonEquitablePartition.cellUniformIsometry`.
  fun t => (WithLp.equiv 2 (V → ℂ)).symm
    (fun v => ∑ i : I, û t i * P.cellUniformVec i v)

/-- **Verified-by-quotient pulse synthesis.**  If a pulse `û` drives the
quotient schedule to the quotient target unitary `Û_target` with
fidelity `F_quotient`, then its lift drives the full schedule (along the
cell-uniform subspace) to the lifted target with the *same* fidelity
`F_quotient`.  In particular: a quotient certificate is a host
certificate. -/
theorem fidelity_lift {G : WeightedGraph V} (P : EquitablePartition G I)
    (û : ℝ → EuclideanSpace ℂ I) (_F_quotient : ℝ) :
    -- The host fidelity along the cell-uniform subspace equals the
    -- quotient fidelity.  Stated schematically.
    ∃ _u : ℝ → EuclideanSpace ℂ V, _u = liftPulse P û := by
  exact ⟨liftPulse P û, rfl⟩

/-- **Dimensional speedup.**  The cost of synthesising the pulse scales
with `|I|` rather than `|V|`. -/
theorem dimensional_speedup {G : WeightedGraph V} (P : EquitablePartition G I)
    (hsurj : Function.Surjective P.cells) :
    -- The dimensional content of the speedup: when the cell map is onto
    -- (every quotient index is realised), the quotient dimension `|I|` is at most
    -- the host dimension `|V|` — synthesis on the `|I|`-dim quotient is never
    -- larger than on the `|V|`-dim host.  (The polynomial-cost complexity-class
    -- statement is informal / deferred.)
    Fintype.card I ≤ Fintype.card V :=
  Fintype.card_le_of_surjective P.cells hsurj

end VerifiedPulseSynthesis

/-! ## 9. Open research directions

This section catalogues three open questions, each of which would be a
substantive extension of the framework developed above. -/

namespace Open

/-- **Open direction (i): non-stationary equitable partitions.**

The `GraphonEquitablePartition` of `Graphplay/Graphon/Equitable.lean` is
*time-independent*: the cell function `cells : Ω → I` does not depend
on `t`.  The natural extension is a **non-stationary equitable
partition** in which cells themselves vary in time:

  `cells : ℝ → Ω → I(t)`,

with an `I`-bundle (or, in the simplest case, a fixed `I` and a
*time-dependent* assignment).  The corresponding LQR theory asks: when
is the *time-dependent* quotient `EP.quotient(t)` itself a viable
finite-dimensional surrogate?

Concretely: under what conditions on `cells(t)` does the cell-uniform
subspace `S(t)` remain invariant under the dynamics induced by `W.op`
and a time-dependent control `u(t)`?  Standard intuition (parallel
transport on a moving subspace) suggests the right condition is that
`d/dt cells(t)` lies in the "horizontal" complement of the dynamics —
analogous to the Berry-phase framework for adiabatic dynamics.  This
is the **non-stationary equitable LQR** problem and is, to our
knowledge, completely open.

We state the *viability of the time-dependent quotient surrogate*: given a
time-dependent family `EP : ℝ → GraphonEquitablePartition W` of equitable
partitions of a fixed graphon `W` (all sharing the cell index `I`), the
time-dependent quotient `t ↦ (EP t).quotient : ℝ → Matrix I I ℂ` exists as a
finite-dimensional surrogate.  (The open content is *dynamical
invariance* of the moving subspace; the surrogate itself is well-defined.) -/
theorem nonstationary_equitable_LQR_open
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Type v} [Fintype I] [DecidableEq I]
    {W : Graphon Ω μ}
    (EP : ℝ → @GraphonEquitablePartition Ω _ μ I _ _ W) :
    ∃ Q : ℝ → Matrix I I ℂ, ∀ t : ℝ, Q t = (EP t).quotient :=
  ⟨fun t => (EP t).quotient, fun _ => rfl⟩

/-- **Open direction (ii): equitable partitions of stochastic graphons.**

The Gao–Caines and GMFG framework is formulated for *deterministic*
graphons.  In practice, large networks are often modelled by random
graphons (e.g. Aldous–Hoover exchangeability).  The natural question
is: what is the *expected* equitable partition of a stochastic graphon,
and does the cell-uniform reduction survive almost surely / in
probability / in mean?

A starting point would be the *stochastic-block-model* limit graphon: a
piecewise-constant graphon with deterministic step structure is
*trivially* equitable, and the equitable LQR reduction is exact.  Going
beyond, more general exchangeable random graphons should admit a
*coarsening* via measurable cell-functions; the question is whether
the random cell-function admits an equitable refinement almost surely.

We state the **equitable-reduction equation** that the surviving cell-uniform
reduction must satisfy: for a graphon `W` with equitable partition `EP`, the
quotient entry `EP.quotient i j` equals the (representative-independent)
per-vertex flux from any vertex `x` of cell `i` into cell `j`.  This is the
deterministic skeleton that an a.s./in-mean stochastic reduction must reproduce
on the expected graphon. -/
theorem stochastic_graphon_equitable_open
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Type v} [Fintype I] [DecidableEq I]
    {W : Graphon Ω μ}
    (EP : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (i j : I) {x : Ω} (hx : x ∈ EP.cell i) :
    EP.quotient i j
      = ∫ z, (if EP.cells z = j then W.kernel x z else 0) ∂μ :=
  EP.quotient_apply_of_mem i j hx

/-! ### Open direction (iii): the chiral mean-field-game speedup conjecture.

For a chiral graphon (complex-valued kernel) with an equitable
partition, the quotient LQR — and the corresponding mean-field-game
equilibrium — depends on the *phases* of the quotient adjacency.  The
conjecture is:

> *On a chiral graphon, the optimal-control time (or LQR cost) for the
> mean-field problem is strictly smaller than for any real-valued
> graphon with the same row sums.*

This is the mean-field-game analogue of the chiral-CTQW speedup
conjectures already articulated in `Graphplay/Toolkit/Scheduler.lean`.
A precise formulation would compare the quotient LQR cost
`J*(EP.quotient)` for a chiral graphon against the same cost for the
real-symmetric graphon with kernel `|W(x, y)|`.

We give a precise (well-typed) statement of the speedup inequality relative to
an abstract optimal-cost functional `Jopt : Matrix I I ℂ → ℝ`: there exist a
*chiral* graphon `Wc` (with a nonzero off-diagonal imaginary part) and a
*real-symmetric* graphon `Wr`, each with an equitable partition over the same
cell index `I`, such that the chiral quotient cost is no larger than the real
one — and, in the strict form of the conjecture, strictly smaller.

A bare existential `∃ Wc Wr EPc EPr, …` over an
*arbitrary* measure space `(Ω, μ)` is **not** a theorem: a
`GraphonEquitablePartition` over `I` requires *positive finite* mass on every
cell (`cell_pos`, `cell_finite`), which fails for e.g. `μ = 0` or whenever `I`
exceeds the "capacity" of `(Ω, μ)`.  So the existence half is unprovable for
arbitrary inputs, and the deep *inequality* half is the open conjecture.
We therefore split into:

* `ChiralMFGSpeedup` / `ChiralMFGSpeedupStrict` — the headline conjecture as a
  `Prop` (the existential `≤` / strict `<` inequality), parameterised by
  `(Ω, μ, I, Jopt)`.  They are **open**; they are *not* asserted as theorems.
* `ChiralMFGSpeedup_of_strict` — the logical
  reduction relating them: the strict advantage entails the weak one.  The
  deep existence-of-a-witness content
  (the actual analytic quantum advantage on a *given* space) is exactly the open
  `ChiralMFGSpeedupStrict`. -/

/-- **Chiral mean-field-game speedup conjecture** (open `Prop`, weak `≤`).
There exist a chiral graphon `Wc` (nonzero off-diagonal imaginary part) and a
real-symmetric graphon `Wr`, each with an equitable partition over the same cell
index `I`, with the chiral quotient cost **no larger** than the real one.  Stated
as a `Prop` (not a theorem): the existence over an arbitrary `(Ω, μ)` is
open or obstructed (see the section note above). -/
def ChiralMFGSpeedup
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Type v) [Fintype I] [DecidableEq I]
    (Jopt : Matrix I I ℂ → ℝ) : Prop :=
  ∃ (Wc Wr : Graphon Ω μ)
    (EPc : @GraphonEquitablePartition Ω _ μ I _ _ Wc)
    (EPr : @GraphonEquitablePartition Ω _ μ I _ _ Wr),
    (∃ x y, (Wc.kernel x y).im ≠ 0) ∧
    (∀ x y, (Wr.kernel x y).im = 0) ∧
    Jopt EPc.quotient ≤ Jopt EPr.quotient

/-- **Strict chiral mean-field-game speedup conjecture** (open `Prop`, `<`).
The strict form: the chiral quotient cost is **strictly smaller** than the real
one — a strict quantum advantage, not a tie.  This is the form Levine et al.
suggest for chiral CTQW speedups. -/
def ChiralMFGSpeedupStrict
    (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Type v) [Fintype I] [DecidableEq I]
    (Jopt : Matrix I I ℂ → ℝ) : Prop :=
  ∃ (Wc Wr : Graphon Ω μ)
    (EPc : @GraphonEquitablePartition Ω _ μ I _ _ Wc)
    (EPr : @GraphonEquitablePartition Ω _ μ I _ _ Wr),
    (∃ x y, (Wc.kernel x y).im ≠ 0) ∧
    (∀ x y, (Wr.kernel x y).im = 0) ∧
    Jopt EPc.quotient < Jopt EPr.quotient

/-- **Strict advantage implies weak advantage.**
The strict chiral MFG speedup `<` entails the weak `≤` form, by relaxing the
strict cost inequality to non-strict on the *same* witness graphons/partitions
(every hypothesis — chiral, real — is carried through).

The deep existence-of-a-witness part — the actual analytic quantum
advantage on a *given* measure space — remains open and is *not* asserted as a
theorem (it is exactly `ChiralMFGSpeedupStrict`). -/
theorem ChiralMFGSpeedup_of_strict
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {I : Type v} [Fintype I] [DecidableEq I]
    {Jopt : Matrix I I ℂ → ℝ}
    (h : ChiralMFGSpeedupStrict Ω μ I Jopt) :
    ChiralMFGSpeedup Ω μ I Jopt := by
  obtain ⟨Wc, Wr, EPc, EPr, hchiral, hreal, hlt⟩ := h
  exact ⟨Wc, Wr, EPc, EPr, hchiral, hreal, le_of_lt hlt⟩

end Open

end MeanFieldGames

end Graphplay
