/-
# Chiral graphons

Signings of a graphon by a measurable unimodular Hermitian phase kernel, the
continuum analogue of the finite chiral signings of `Graphplay.Chiral`
(Levine–Mesapam–Mustico–Tamon–Tucker–Zhan, arXiv:2605.04414).

1. Real and imaginary parts of a graphon kernel.
2. `GraphonSigning` and the action `Graphon.signedBy`.
3. A signing that is constant on cell rectangles lifts an equitable partition
   (`signedBy_liftPartition`), and the quotient is multiplied entrywise by the
   phase (`signedBy_liftPartition_quotient`, `signedBy_liftPartition_symmQuotient`).
4. Cell-uniform mixing of the signed graphon is uniform mixing of the phased
   finite quotient (`chiralGraphonMixing_iff_quotientChiralMixing`), and if some
   phasing mixes then a time-minimal one exists (`exists_optimal_chiral_phasing`).
5. The quotient phase as a `U(1)` connection on the cells: it is flat iff it is
   a coboundary (`flat_iff_trivial_modulo_cell_phases`), and
   `curvedSigning_not_flat` exhibits a signing with triangle holonomy `i`.

References:

* Levine, Mesapam, Mustico, Tamon, Tucker, Zhan, *Uniform Mixing in
  Chiral Quantum Walks*, arXiv:2605.04414.
* Bick, Sclosa, *Dynamical Systems on Graph Limits and their Symmetries*,
  arXiv:2110.13686.
* Lovász, *Large Networks and Graph Limits*.
-/

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.L2Space
import Graphplay.Chiral
import Graphplay.Graphon
import Graphplay.Graphon.Equitable
import Graphplay.Graphon.PST
import Graphplay.Graphon.Limit

open scoped MeasureTheory ENNReal Complex BigOperators
open MeasureTheory

universe u v w

namespace Graphplay

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## 1. Chirality of a graphon: real / imaginary decomposition

A graphon `W : Graphon Ω μ` is **chiral** iff its kernel takes
non-real values on a `μ ⊗ μ`-positive-measure set.  The opposite class
("non-chiral", or "real symmetric") corresponds to the classical BCLSV
graphon framework (Borgs–Chayes–Lovász–Sós–Vesztergombi,
arXiv:1003.5588); the chiral class is what is needed to capture
continuous-time *chiral* quantum walks à la Levine et al. -/

/-- The **real part** of a graphon kernel.  This is itself a symmetric
real-valued measurable kernel.  Hermitianness of `W` implies
`Re (W y x) = Re (W x y)`, hence the real part is **symmetric**
(not merely Hermitian).  We package this as a fact rather than redefining
a separate type. -/
noncomputable def realPart (W : Graphon Ω μ) : Ω → Ω → ℝ :=
  fun x y => (W.kernel x y).re

/-- The **imaginary part** of a graphon kernel.  Hermitianness implies
`Im (W y x) = -Im (W x y)`, so the imaginary part is **antisymmetric**:
it is the chiral component of the kernel. -/
noncomputable def imagPart (W : Graphon Ω μ) : Ω → Ω → ℝ :=
  fun x y => (W.kernel x y).im

/-- `realPart W` is symmetric. -/
theorem realPart_symm (W : Graphon Ω μ) (x y : Ω) :
    W.realPart x y = W.realPart y x := by
  -- Re(z) = Re(star z) for any complex z
  have h := W.herm x y
  -- h : W y x = star (W x y)
  unfold realPart
  rw [h]
  simp [Complex.conj_re]

/-- `imagPart W` is antisymmetric. -/
theorem imagPart_antisymm (W : Graphon Ω μ) (x y : Ω) :
    W.imagPart x y = - W.imagPart y x := by
  have h := W.herm y x
  -- h : W x y = star (W y x)
  unfold imagPart
  rw [h]
  simp [Complex.conj_im]

/-- A graphon is **real** if its kernel is μ ⊗ μ-a.e. real-valued. -/
def IsReal (W : Graphon Ω μ) : Prop :=
  ∀ᵐ p ∂(μ.prod μ), W.imagPart p.1 p.2 = 0

/-- A graphon is **chiral** if it is not real: its kernel has non-zero
imaginary part on a set of positive `μ ⊗ μ`-measure. -/
def IsChiral (W : Graphon Ω μ) : Prop :=
  ¬ W.IsReal

end Graphon

/-! ## 2. Measurable chiral signings of a graphon

A finite chiral signing was `ChiralSigning V` of `Chiral.lean`: a function
`σ : V → V → ℂ` with `|σ| = 1`, `σ y x = star (σ x y)`, `σ x x = 1`.
The measurable graphon analogue replaces the function by a *jointly
measurable* one and the pointwise constraints by `μ ⊗ μ`-a.e. ones. -/

/-- A **measurable chiral signing** on the measure space `(Ω, μ)`: a
jointly measurable `σ : Ω → Ω → ℂ` with unimodular values, Hermitian
in the sense `σ y x = star (σ x y)`, and `σ x x = 1` on the diagonal.

This is the continuum analogue of `Graphplay.ChiralSigning`. -/
structure GraphonSigning (Ω : Type u) [MeasurableSpace Ω]
    (μ : Measure Ω) where
  /-- The phase kernel `σ : Ω → Ω → ℂ`. -/
  σ : Ω → Ω → ℂ
  /-- Joint measurability of the phase kernel. -/
  measurable : Measurable (Function.uncurry σ)
  /-- Unimodularity, μ ⊗ μ-a.e. -/
  unimod : ∀ᵐ p ∂(μ.prod μ), ‖σ p.1 p.2‖ = 1
  /-- Hermitian compatibility, **everywhere** (mirroring the finite
  `ChiralSigning.herm`).  The everywhere form is needed so that the signed
  graphon `Graphon.signedBy` is Hermitian everywhere, matching the
  `Graphon.herm` field which is itself an everywhere condition. -/
  herm : ∀ x y : Ω, σ y x = star (σ x y)
  /-- Diagonal value `σ x x = 1`, on all of `Ω`. -/
  diag : ∀ x : Ω, σ x x = 1

namespace GraphonSigning

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The trivial (all-one) graphon signing. -/
def trivial (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) :
    GraphonSigning Ω μ where
  σ _ _ := 1
  measurable := by
    -- the constant function `(p : Ω × Ω) ↦ (1 : ℂ)` is measurable
    exact measurable_const
  unimod := by
    refine Filter.Eventually.of_forall ?_
    intro _; simp
  herm := by
    intro _ _; simp
  diag _ := rfl

/-- Pointwise complex conjugate of a graphon signing.  Conjugation flips
chirality: `σ.conj.σ = star ∘ σ.σ`. -/
noncomputable def conj (s : GraphonSigning Ω μ) : GraphonSigning Ω μ where
  σ x y := star (s.σ x y)
  measurable := by
    -- `star : ℂ → ℂ` is continuous, hence measurable, and composes with
    -- the measurable `Function.uncurry s.σ`.
    have h : Function.uncurry (fun x y => star (s.σ x y))
        = star ∘ Function.uncurry s.σ := by
      funext p; rfl
    rw [h]
    exact (continuous_star.measurable).comp s.measurable
  unimod := by
    -- `‖star z‖ = ‖z‖` for any complex `z`
    filter_upwards [s.unimod] with p hp
    simpa using hp
  herm := by
    -- `star (s.σ y x) = star (star (s.σ x y))`, using `s.herm`.
    intro x y
    simp [s.herm x y]
  diag x := by
    have h := s.diag x; simp [h]

/-- A graphon signing extracted from a finite chiral signing under the
counting-measure / discrete-MeasurableSpace identification.  This gives
the "step graphon signing" of `Chiral.lean` for free. -/
noncomputable def ofFinite {V : Type u} [Fintype V] [DecidableEq V]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (s : ChiralSigning V) : GraphonSigning V (Measure.count) where
  σ := s.σ
  measurable :=
    -- `V × V` is finite with measurable singletons, so every function out of it
    -- (in particular `Function.uncurry s.σ`) is measurable.
    measurable_of_finite _
  unimod := by
    refine Filter.Eventually.of_forall ?_
    intro p
    -- `s.unimod` gives `‖s.σ p.1 p.2‖ = 1` pointwise
    simpa using s.unimod p.1 p.2
  herm := s.herm
  diag := s.diag

end GraphonSigning

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **Entrywise action of a graphon signing on a graphon.**  The signed
kernel is `(σ * W)(x, y) = σ(x, y) · W.kernel(x, y)`.  Hermitianness is
preserved because `σ` and `W` are both Hermitian and the property is
multiplicative on entries.  Essential boundedness is preserved because
`|σ| = 1` a.e.  Looplessness is preserved because `W.kernel x x = 0`. -/
noncomputable def signedBy (W : Graphon Ω μ) (s : GraphonSigning Ω μ) :
    Graphon Ω μ where
  kernel x y := s.σ x y * W.kernel x y
  measurable := by
    -- product of two measurable scalar functions is measurable
    have h : (Function.uncurry fun x y => s.σ x y * W.kernel x y)
        = (Function.uncurry s.σ) * (Function.uncurry W.kernel) := by
      funext p; rfl
    rw [h]
    exact s.measurable.mul W.measurable
  herm x y := by
    -- (σ y x) · (W y x) = star (σ x y) · star (W x y) = star (σ x y · W x y),
    -- using the everywhere Hermitian conditions `s.herm` and `W.herm`.
    rw [s.herm x y, W.herm x y, star_mul']
  essBound := W.essBound
  bounded := by
    -- ‖σ x y · W x y‖ = ‖σ x y‖ · ‖W x y‖ ≤ 1 · essBound = essBound a.e.,
    -- combining the a.e. unimodularity of `σ` with the a.e. bound on `W`.
    filter_upwards [s.unimod, W.bounded] with p hσ hW
    simp only [Function.uncurry] at hW ⊢
    rw [norm_mul, hσ, one_mul]
    exact hW
  loopless x := by
    have hw := W.loopless x
    have hs : s.σ x x = 1 := s.diag x
    simp [hs, hw]

@[simp] theorem signedBy_kernel (W : Graphon Ω μ) (s : GraphonSigning Ω μ)
    (x y : Ω) : (W.signedBy s).kernel x y = s.σ x y * W.kernel x y := rfl

@[simp] theorem signedBy_trivial (W : Graphon Ω μ) :
    W.signedBy (GraphonSigning.trivial Ω μ) = W := by
  -- σ = 1, so (1 · W.kernel) = W.kernel.  The `essBound` data field matches
  -- (`signedBy` keeps `W.essBound`); the remaining fields (`measurable`,
  -- `herm`, `bounded`, `loopless`) are propositions, so `congr 1` discharges
  -- them by proof irrelevance once the `kernel` is shown equal.
  cases W with
  | mk kernel measurable herm essBound bounded loopless =>
    unfold Graphon.signedBy
    congr 1
    funext x y
    show (GraphonSigning.trivial Ω μ).σ x y * kernel x y = kernel x y
    simp [GraphonSigning.trivial]

end Graphon

/-! ## 3. Cell-cross-constant signings lift a graphon equitable partition

The graphon analogue of `WeightedGraph.signedBy_preserves_equitable`: a signing
that is constant on each (cell × cell) rectangle carries an equitable partition
of `W` to one of `W.signedBy σ` with the same cells. -/

namespace GraphonSigning

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- A graphon signing is **cell-cross-constant** w.r.t. a measurable
cell map `cells : Ω → I` if there is a phase function `τ : I → I → ℂ`
such that `σ(x, y) = τ (cells x) (cells y)` μ ⊗ μ-a.e.

This is the direct continuum analogue of
`ChiralSigning.CrossConstant` in `Graphplay.Chiral`. -/
def CellCrossConstant (s : GraphonSigning Ω μ)
    (cells : Ω → I) : Prop :=
  ∃ τ : I → I → ℂ,
    ∀ᵐ p ∂(μ.prod μ), s.σ p.1 p.2 = τ (cells p.1) (cells p.2)

/-- A graphon signing is **everywhere cell-cross-constant** w.r.t. `cells`
if `σ(x, y) = τ (cells x) (cells y)` for **all** `x, y` (not merely a.e.).

The everywhere form is what lifting an *equitable partition* needs:
`GraphonEquitablePartition.uniform` is an **everywhere**-quantified field
(`∀ x y …`), so the signed `uniform` property at a *fixed* pair `(x, y)`
cannot be deduced from the a.e. `CellCrossConstant` (a null set of "bad" `x`
where `σ(x, ·) ≠ τ(i, ·)` would break it).  The everywhere predicate holds
for `GraphonSigning.trivial` and for every `GraphonSigning.ofFinite` of a
`ChiralSigning.CrossConstant` finite signing (counting measure, where
"a.e." = "everywhere").  It implies `CellCrossConstant`. -/
def EverywhereCellCrossConstant (s : GraphonSigning Ω μ)
    (cells : Ω → I) : Prop :=
  ∃ τ : I → I → ℂ, ∀ x y : Ω, s.σ x y = τ (cells x) (cells y)

omit [Fintype I] [DecidableEq I] in
theorem EverywhereCellCrossConstant.toCellCrossConstant
    {s : GraphonSigning Ω μ} {cells : Ω → I}
    (h : s.EverywhereCellCrossConstant cells) : s.CellCrossConstant cells := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ, Filter.Eventually.of_forall fun p => hτ p.1 p.2⟩

/-- The phase function `τ : I → I → ℂ` extracted from a cell-cross-
constant signing.  Inherits Hermitian compatibility and unimodularity
from the corresponding properties of `σ`. -/
noncomputable def quotientPhase (s : GraphonSigning Ω μ)
    {cells : Ω → I} (h : s.CellCrossConstant cells) : I → I → ℂ :=
  Classical.choose h

omit [Fintype I] [DecidableEq I] in
theorem quotientPhase_spec (s : GraphonSigning Ω μ)
    {cells : Ω → I} (h : s.CellCrossConstant cells) :
    ∀ᵐ p ∂(μ.prod μ),
      s.σ p.1 p.2 = s.quotientPhase h (cells p.1) (cells p.2) :=
  Classical.choose_spec h

omit [Fintype I] [DecidableEq I] in
/-- **Cell-pair representative extraction.**  The positive-measure
hypotheses are necessary: for a bare `cells : Ω → I` with no measure
hypothesis the cell-level conclusions below are false (e.g. `μ = 0` leaves
`τ` unconstrained on a `Classical.choose`).

Given that `μ(C_i) > 0` and `μ(C_j) > 0` and `μ` is s-finite, every property
`Q` that holds `μ ⊗ μ`-a.e. and that — combined with the cross-constant
identity — forces a cell-level fact, can be evaluated at a representative
point `(x, z) ∈ C_i × C_j`.  This is the positive-measure ⇒ frequently ⇒
exists extraction. -/
theorem CellCrossConstant.exists_rep [SFinite μ] (s : GraphonSigning Ω μ)
    {cells : Ω → I} (h : s.CellCrossConstant cells) {i j : I}
    (hi : 0 < μ (cells ⁻¹' {i})) (hj : 0 < μ (cells ⁻¹' {j}))
    {Q : Ω × Ω → Prop} (hQ : ∀ᵐ p ∂(μ.prod μ), Q p) :
    ∃ p : Ω × Ω, cells p.1 = i ∧ cells p.2 = j ∧
      s.σ p.1 p.2 = s.quotientPhase h (cells p.1) (cells p.2) ∧ Q p := by
  -- the rectangle `C_i × C_j` has positive product measure, so the predicate
  -- "lands in the rectangle" happens frequently; AND-ing with the two a.e.
  -- facts (cross-constant spec, and `Q`) yields a witness.
  have hrect : (μ.prod μ) ((cells ⁻¹' {i}) ×ˢ (cells ⁻¹' {j})) ≠ 0 := by
    rw [Measure.prod_prod]
    exact (ENNReal.mul_pos hi.ne' hj.ne').ne'
  have hfreq : ∃ᵐ p ∂(μ.prod μ), p ∈ (cells ⁻¹' {i}) ×ˢ (cells ⁻¹' {j}) :=
    frequently_ae_iff.2 hrect
  obtain ⟨p, ⟨hmem, hspec⟩, hQp⟩ :=
    ((hfreq.and_eventually (s.quotientPhase_spec h)).and_eventually hQ).exists
  exact ⟨p, hmem.1, hmem.2, hspec, hQp⟩

omit [Fintype I] [DecidableEq I] in
/-- The quotient phase is Hermitian: `τ j i = star (τ i j)` — the cell-level
shadow of `s.herm`.  The positive-measure-cell hypotheses are necessary (the
bare form is false; see `CellCrossConstant.exists_rep`). -/
theorem quotientPhase_herm [SFinite μ] (s : GraphonSigning Ω μ)
    {cells : Ω → I} (h : s.CellCrossConstant cells) (i j : I)
    (hi : 0 < μ (cells ⁻¹' {i})) (hj : 0 < μ (cells ⁻¹' {j})) :
    s.quotientPhase h j i = star (s.quotientPhase h i j) := by
  -- Pick a representative `(x, z) ∈ C_i × C_j` where both the cross-constant
  -- spec at `(x,z)` and (via the `Q`-slot) the cross-constant spec at the
  -- swapped point `(z,x) ∈ C_j × C_i` hold.  Then `s.herm z x` (everywhere)
  -- bridges `τ j i` and `star (τ i j)`.
  obtain ⟨p, hp1, hp2, hspec, hQ⟩ :=
    h.exists_rep s hi hj
      (Q := fun p => s.σ p.2 p.1 = s.quotientPhase h (cells p.2) (cells p.1))
      (by
        -- the swapped cross-constant spec is itself a.e. (pull back along the
        -- measure-preserving `Prod.swap`)
        have hpb := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
          (s.quotientPhase_spec h)
        filter_upwards [hpb] with q hq
        simpa [Prod.swap] using hq)
  -- `hspec : σ x z = τ (cells x) (cells z) = τ i j`
  -- `hQ    : σ z x = τ (cells z) (cells x) = τ j i`
  -- `s.herm x z : σ z x = star (σ x z)`
  rw [hp1, hp2] at hspec
  rw [hp1, hp2] at hQ
  rw [← hQ, s.herm p.1 p.2, hspec]

omit [Fintype I] [DecidableEq I] in
/-- The quotient phase is unimodular: `|τ i j| = 1` — the cell-level shadow
of `s.unimod`.  The positive-measure-cell hypotheses are necessary (the bare
form is false; see `CellCrossConstant.exists_rep`). -/
theorem quotientPhase_unimod [SFinite μ] (s : GraphonSigning Ω μ)
    {cells : Ω → I} (h : s.CellCrossConstant cells) (i j : I)
    (hi : 0 < μ (cells ⁻¹' {i})) (hj : 0 < μ (cells ⁻¹' {j})) :
    ‖s.quotientPhase h i j‖ = 1 := by
  -- A representative `(x, z) ∈ C_i × C_j` where the cross-constant spec and the
  -- a.e. unimodularity `s.unimod` both hold gives `‖τ i j‖ = ‖σ x z‖ = 1`.
  obtain ⟨p, hp1, hp2, hspec, hQ⟩ := h.exists_rep s hi hj (Q := fun p => ‖s.σ p.1 p.2‖ = 1) s.unimod
  rw [hp1, hp2] at hspec
  rw [← hspec, hQ]

end GraphonSigning

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

omit [Fintype I] in
/-- **Cell-`j` flux of a signed kernel factors the cross-constant phase.**
For `x ∈ C_i` and an *everywhere* cross-constant signing `σ = τ ∘ cells`,
$$ \int_z [\mathrm{cells}\,z = j]\, \sigma(x,z)\,W(x,z)\,d\mu
   = \tau(i,j)\, \int_z [\mathrm{cells}\,z = j]\, W(x,z)\,d\mu. $$
On the cell `C_j` the phase `σ(x,z) = τ(cells x)(cells z) = τ(i,j)` is
constant, so it pulls out of the integral *exactly* (no a.e.). -/
theorem signed_flux_factor {W : Graphon Ω μ} {cells : Ω → I}
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (cells x) (cells y))
    (i j : I) (x : Ω) (hx : cells x = i) :
    (∫ z, (if cells z = j then (W.signedBy s).kernel x z else 0) ∂μ)
      = τ i j * ∫ z, (if cells z = j then W.kernel x z else 0) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : cells z = j
  · simp only [hz, ite_true, Graphon.signedBy_kernel, hτ x z, hx]
  · simp only [hz, ite_false, mul_zero]

/-- The equitable partition of `W.signedBy s` with the cells of `P`, for a
signing that is everywhere constant on cell rectangles: the phase `τ(i,j)`
factors out of both cell-`j` fluxes (`signed_flux_factor`). -/
noncomputable def signedBy_liftPartition {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (P.cells x) (P.cells y)) :
    @GraphonEquitablePartition Ω _ μ I _ _ (W.signedBy s) where
  cells := P.cells
  measurable_cells := P.measurable_cells
  cell_pos := P.cell_pos
  cell_finite := P.cell_finite
  uniform := by
    intro i j x y hxi hyi
    rw [signed_flux_factor s hτ i j x hxi, signed_flux_factor s hτ i j y hyi]
    exact congrArg _ (P.uniform i j x y hxi hyi)

@[simp] theorem signedBy_liftPartition_cells {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (P.cells x) (P.cells y)) :
    (signedBy_liftPartition P s hτ).cells = P.cells := rfl

/-- **The lifted quotient picks up the cross-constant phase.**
`(signedBy_liftPartition).quotient i j = τ(i,j) · P.quotient i j`, since the
signed kernel's cell-`j` flux out of any representative of cell `i` factors the
phase `τ(i,j)` (`signed_flux_factor`). -/
theorem signedBy_liftPartition_quotient {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (P.cells x) (P.cells y)) (i j : I) :
    (signedBy_liftPartition P s hτ).quotient i j = τ i j * P.quotient i j := by
  set P' := signedBy_liftPartition P s hτ with hP'
  -- A cell of positive measure is nonempty: pick a representative `x ∈ cell i`.
  have hne : (P.cell i).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hempty
    have : μ (P.cell i) = 0 := by rw [hempty]; exact measure_empty
    exact (P.cell_pos i).ne' this
  obtain ⟨x, hx⟩ := hne
  have hxi : P.cells x = i := hx
  -- `P'.cell i = P.cell i` (same `cells`), so `x ∈ P'.cell i` as well.
  have hxi' : x ∈ P'.cell i := hx
  -- Evaluate both quotients on the representative `x`.
  rw [P'.quotient_apply_of_mem i j hxi', P.quotient_apply_of_mem i j hx]
  -- The signed flux out of `x` factors the phase `τ(i,j)` (`signed_flux_factor`).
  show (∫ z, (if P.cells z = j then (W.signedBy s).kernel x z else 0) ∂μ)
      = τ i j * ∫ z, (if P.cells z = j then W.kernel x z else 0) ∂μ
  exact Graphon.signed_flux_factor s hτ i j x hxi

/-- **The lifted symmetric quotient picks up the cross-constant phase.**
`(signedBy_liftPartition).symmQuotient i j = τ(i,j) · P.symmQuotient i j`.  The
cell masses are unchanged (same `cells`), so the `D^{1/2}·_·D^{-1/2}` rescaling
is identical and the phase passes straight through from `..._quotient`. -/
theorem signedBy_liftPartition_symmQuotient [SFinite μ] {W : Graphon Ω μ}
    (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (P.cells x) (P.cells y)) (i j : I) :
    (signedBy_liftPartition P s hτ).symmQuotient i j
      = τ i j * P.symmQuotient i j := by
  -- `cellMass` depends only on `cells`, which is shared; so the masses agree.
  have hmass : ∀ k : I, (signedBy_liftPartition P s hτ).cellMass k = P.cellMass k :=
    fun _ => rfl
  unfold GraphonEquitablePartition.symmQuotient
  rw [signedBy_liftPartition_quotient P s hτ i j, hmass i, hmass j]
  ring

end Graphon

/-! ## 4. Chiral mixing is determined by the quotient

This is Levine et al. (2605.04414) in the continuum: for any
chirally-signed graphon `(W, σ)` with a cell-cross-constant `σ`, the
optimal chiral phase pattern for cell-uniform mixing reduces to a
finite optimization problem on the quotient matrix `Q^σ = τ · Q`.

We state it as an *iff*: `(W.signedBy s)` exhibits cell-uniform mixing
at time `τ_time` iff the *finite-quotient* chirally-signed matrix
`τ · Q` exhibits ordinary uniform mixing at time `τ_time`. -/

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- **Headline: chiral cell-uniform mixing on a graphon ↔ finite chiral
uniform mixing on the chirally-signed quotient.**

Let `W : Graphon Ω μ`, `P : GraphonEquitablePartition W`,
`s : GraphonSigning Ω μ` *everywhere* cross-constant on `P.cells` with phase
witness `τ` (`hτ : ∀ x y, s.σ x y = τ (cells x) (cells y)`), and `t : ℝ`.  On
the **explicit** lifted partition `P' := signedBy_liftPartition P s hτ`, for
every `i : I`:

`IsCellUniformGraphonMixing (W.signedBy s) P' i t`
   ↔
`IsUniformMixing_finite (τ ⊙ Q̃) i t`,

where `Q̃ = P.symmQuotient`.

This is the graphon-limit version of Theorem 1 of Levine–Mesapam–Mustico–
Tamon–Tucker–Zhan (2605.04414): a chiral signing yields graphon uniform mixing
iff the corresponding *finite* chiral signing of the quotient does.

Proof: the graphon side reduces (via
`cellUniformGraphonMixing_iff_quotientMixing`) to uniform mixing of
`P'.symmQuotient`, and `signedBy_liftPartition_symmQuotient` identifies
`P'.symmQuotient = τ ⊙ P.symmQuotient` entrywise — so the two finite mixing
conditions are the same. -/
theorem chiralGraphonMixing_iff_quotientChiralMixing [IsFiniteMeasure μ]
    {W : Graphon Ω μ} (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (s : GraphonSigning Ω μ) {τ : I → I → ℂ}
    (hτ : ∀ x y : Ω, s.σ x y = τ (P.cells x) (P.cells y))
    (i : I) (t : ℝ) :
    IsCellUniformGraphonMixing (W.signedBy s)
        (signedBy_liftPartition P s hτ) i t
      ↔ IsUniformMixing_finite
          (fun a b => τ a b * P.symmQuotient a b) i t := by
  -- Graphon mixing ↔ finite mixing of `P'.symmQuotient`, and the latter matrix
  -- equals `τ ⊙ P.symmQuotient` entrywise, so the two conditions coincide.
  rw [cellUniformGraphonMixing_iff_quotientMixing]
  have heq : (signedBy_liftPartition P s hτ).symmQuotient
      = (fun a b => τ a b * P.symmQuotient a b) := by
    funext a b; exact signedBy_liftPartition_symmQuotient P s hτ a b
  rw [heq]

/-- `NormedSpace.exp` is continuous on `Matrix I I ℂ` with its (entrywise)
topology: the scoped `linfty` operator-norm instances make `Matrix I I ℂ` a
Banach algebra whose norm topology is definitionally the entrywise one, so
`NormedSpace.exp_continuous` transfers. -/
theorem matrixExp_continuous : Continuous (NormedSpace.exp : Matrix I I ℂ → Matrix I I ℂ) :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp_continuous

/-- **Existence of a *time-optimal* chiral phasing on the quotient.**

The feasibility hypothesis `hfeas` is necessary: unconditional existence of a
Hermitian unimodular phasing `τ` and time `t` at which `τ ⊙ Q̃` exhibits
uniform mixing from cell `i` is false.  Take the **zero graphon** `W ≡ 0`
with any partition into `|I| ≥ 2` cells: then `P.symmQuotient = 0`, so for
*every* phasing `τ` the matrix `τ ⊙ Q̃ = 0`, hence `exp(-(it)·0) = 1` and
`‖1_{j,i}‖² ∈ {0, 1}`, never `1/|I| = 1/2 < 1` — no phasing achieves uniform
mixing.

The content (and the actual Levine–…–Tamon *optimisation* claim) is the
**attainment of the optimum conditional on feasibility**: *if* some Hermitian
unimodular phasing achieves uniform mixing at some time (`hfeas`), *then* the
infimum first-mixing time is **attained** by an optimal phasing.

Proof: compactness.  Fix a feasible witness time `t₀`.  The slab
`F = {(τ, t) | τ Hermitian, τ unimodular, 0 ≤ t ≤ t₀, mixing at t}` is closed —
every clause is an equation or non-strict inequality between functions of
`(τ, t)` that are continuous, since `NormedSpace.exp` is continuous on the
Banach algebra `Matrix I I ℂ` and matrix entries / norms are continuous — and
`F` is contained in (unit polydisc)`× [0, t₀]`, hence compact.  The time
coordinate attains its minimum on `F`, and minimality over *all* feasible
pairs follows because any feasible time `≤ t₀` lies in the slab while any
feasible time `> t₀` already exceeds the attained minimum.
`hfeas` is satisfiable (e.g. `|I| = 1`, or `Q̃` a `K₂`-block with a Hadamard
time). -/
theorem exists_optimal_chiral_phasing
    (W : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W) (i : I)
    (hfeas : ∃ τ : I → I → ℂ,
      (∀ a b, τ b a = star (τ a b)) ∧ (∀ a b, ‖τ a b‖ = 1) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        IsUniformMixing_finite (fun a b => τ a b * P.symmQuotient a b) i t) :
    -- the time-minimal optimum is attained on the compact phase torus (the
    -- minimal *nonnegative* mixing time — the "first uniform-mixing time"):
    ∃ τ : I → I → ℂ,
      (∀ a b, τ b a = star (τ a b)) ∧ (∀ a b, ‖τ a b‖ = 1) ∧
      ∃ t : ℝ, 0 ≤ t ∧
        IsUniformMixing_finite (fun a b => τ a b * P.symmQuotient a b) i t ∧
        -- `t` is the minimal nonnegative mixing time over all feasible
        -- Hermitian-unimodular phasings (the attained optimum):
        (∀ (τ' : I → I → ℂ), (∀ a b, τ' b a = star (τ' a b)) → (∀ a b, ‖τ' a b‖ = 1) →
          ∀ t' : ℝ, 0 ≤ t' →
            IsUniformMixing_finite (fun a b => τ' a b * P.symmQuotient a b) i t' →
            t ≤ t') := by
  classical
  obtain ⟨τ₀, hherm₀, hunim₀, t₀, ht₀, hmix₀⟩ := hfeas
  -- The feasible slab `F`: Hermitian unimodular phasings with a mixing time in
  -- `[0, t₀]`.
  set F : Set ((I → I → ℂ) × ℝ) :=
    {p | (∀ a b, p.1 b a = star (p.1 a b)) ∧ (∀ a b, ‖p.1 a b‖ = 1) ∧
      0 ≤ p.2 ∧ p.2 ≤ t₀ ∧
      IsUniformMixing_finite (fun a b => p.1 a b * P.symmQuotient a b) i p.2}
    with hF
  have hmem₀ : (τ₀, t₀) ∈ F := ⟨hherm₀, hunim₀, ht₀, le_refl t₀, hmix₀⟩
  -- entry evaluations are continuous in `(τ, t)`
  have hev : ∀ a b : I, Continuous fun p : (I → I → ℂ) × ℝ => p.1 a b :=
    fun a b => (continuous_apply b).comp ((continuous_apply a).comp continuous_fst)
  -- the mixing-amplitude functionals are jointly continuous in `(τ, t)`:
  -- `exp` is continuous on the Banach algebra `Matrix I I ℂ`, and the exponent
  -- `-(i·t) • (τ ⊙ Q̃)` depends continuously (entrywise) on `(τ, t)`.
  have hamp : ∀ j : I, Continuous fun p : (I → I → ℂ) × ℝ =>
      ‖(NormedSpace.exp (-(Complex.I * (p.2 : ℂ)) •
          (fun a b => p.1 a b * P.symmQuotient a b : Matrix I I ℂ))
        : Matrix I I ℂ) j i‖ ^ 2 := by
    intro j
    have hscal : Continuous fun p : (I → I → ℂ) × ℝ => -(Complex.I * (p.2 : ℂ)) :=
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).neg
    have hmat : Continuous fun p : (I → I → ℂ) × ℝ =>
        (fun a b => p.1 a b * P.symmQuotient a b : Matrix I I ℂ) :=
      continuous_pi fun a => continuous_pi fun b => (hev a b).mul continuous_const
    have hentry : Continuous fun M : Matrix I I ℂ => M j i :=
      (continuous_apply i).comp (continuous_apply j)
    have hfull := hentry.comp (matrixExp_continuous.comp (hscal.smul hmat))
    exact (congrArg Continuous (funext fun _ => rfl)).mpr (hfull.norm.pow 2)
  -- `F` is closed: every clause is an equation or non-strict inequality
  -- between continuous functions of `(τ, t)`.
  have hFclosed : IsClosed F := by
    rw [hF]
    have h1 : IsClosed {p : (I → I → ℂ) × ℝ | ∀ a b : I, p.1 b a = star (p.1 a b)} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun a => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun b =>
        isClosed_eq (hev b a) (continuous_star.comp (hev a b))
    have h2 : IsClosed {p : (I → I → ℂ) × ℝ | ∀ a b : I, ‖p.1 a b‖ = 1} := by
      rw [Set.ofPred_forall]
      refine isClosed_iInter fun a => ?_
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_eq (hev a b).norm continuous_const
    have h3 : IsClosed {p : (I → I → ℂ) × ℝ | 0 ≤ p.2} :=
      isClosed_le continuous_const continuous_snd
    have h4 : IsClosed {p : (I → I → ℂ) × ℝ | p.2 ≤ t₀} :=
      isClosed_le continuous_snd continuous_const
    have h5 : IsClosed {p : (I → I → ℂ) × ℝ |
        IsUniformMixing_finite (fun a b => p.1 a b * P.symmQuotient a b) i p.2} := by
      have hrw : {p : (I → I → ℂ) × ℝ |
          IsUniformMixing_finite (fun a b => p.1 a b * P.symmQuotient a b) i p.2}
          = ⋂ j : I, {p : (I → I → ℂ) × ℝ |
              ‖(NormedSpace.exp (-(Complex.I * (p.2 : ℂ)) •
                  (fun a b => p.1 a b * P.symmQuotient a b : Matrix I I ℂ))
                : Matrix I I ℂ) j i‖ ^ 2
                = (1 : ℝ) / Fintype.card I} := by
        ext p
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]
        unfold IsUniformMixing_finite
        rfl
      rw [hrw]
      exact isClosed_iInter fun j => isClosed_eq (hamp j) continuous_const
    simp only [Set.ofPred_and]
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  -- `F` sits inside the compact set (unit polydisc) × `[0, t₀]`
  have hFsub : F ⊆ (Set.pi Set.univ fun _ : I => Set.pi Set.univ fun _ : I =>
      Metric.closedBall (0 : ℂ) 1) ×ˢ Set.Icc 0 t₀ := by
    rintro ⟨τ, t⟩ ⟨-, hunim, ht0, ht1, -⟩
    exact ⟨Set.mem_univ_pi.2 fun a => Set.mem_univ_pi.2 fun b =>
      mem_closedBall_zero_iff.2 (le_of_eq (hunim a b)), ht0, ht1⟩
  have hFcomp : IsCompact F :=
    ((isCompact_univ_pi fun _ : I => isCompact_univ_pi fun _ : I =>
        isCompact_closedBall (0 : ℂ) 1).prod isCompact_Icc).of_isClosed_subset
      hFclosed hFsub
  -- minimise the time coordinate over the compact nonempty slab
  obtain ⟨p, hpF, hpmin⟩ :=
    hFcomp.exists_isMinOn ⟨(τ₀, t₀), hmem₀⟩ continuous_snd.continuousOn
  obtain ⟨hherm, hunim, ht0, hle, hmix⟩ := hpF
  refine ⟨p.1, hherm, hunim, p.2, ht0, hmix, ?_⟩
  -- global minimality: a feasible time `≤ t₀` lies in the slab, so the attained
  -- minimum is below it; a feasible time `> t₀` exceeds `p.2 ≤ t₀` outright.
  intro τ' hherm' hunim' t' ht' hmix'
  by_cases hcase : t' ≤ t₀
  · exact isMinOn_iff.mp hpmin (τ', t') ⟨hherm', hunim', ht', hcase, hmix'⟩
  · exact (isMinOn_iff.mp hpmin (τ₀, t₀) hmem₀).trans (not_le.mp hcase).le

end Graphon

/-! ## 5. The quotient phase as a `U(1)` connection

The quotient phase `τ : I → I → ℂ` of a cell-cross-constant signing assigns a
unit complex number to each ordered pair of cells with `τ(j,i) = conj τ(i,j)`:
a `U(1)` connection on the complete graph on the cells.  It is **flat** when the
holonomy around every closed path is `1`, which holds iff `τ` is a coboundary
`τ(i,j) = conj(φ i)·φ j`, i.e. iff the signing is switching-equivalent to the
trivial one. -/

namespace U1Gauge

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
variable {I : Type v} [Fintype I] [DecidableEq I]

/-- The U(1) **holonomy** around a finite cell-path
`p : List I = [i_0, i_1, …, i_n]`: the product of phases along the path.
-/
noncomputable def holonomy (s : GraphonSigning Ω μ) {cells : Ω → I}
    (h : s.CellCrossConstant cells) : List I → ℂ
  | [] => 1
  | _ :: [] => 1
  | i :: j :: rest =>
      (s.quotientPhase h i j) * holonomy s h (j :: rest)

/-- A cell-cross-constant signing is **flat** iff the holonomy around
every closed cell-path is `1`.  Equivalently, the signing is gauge-
equivalent to the trivial (all-1) signing under a phase rotation on
cells (i.e. it is *switching equivalent* to the unsigned graphon). -/
noncomputable def IsFlat (s : GraphonSigning Ω μ) {cells : Ω → I}
    (h : s.CellCrossConstant cells) : Prop :=
  ∀ (p : List I), p.head? = p.getLast? → holonomy s h p = 1

omit [Fintype I] [DecidableEq I] in
/-- **Coboundary telescoping of holonomy.**  If the quotient phase is a
*coboundary* `τ i j = star (φ i) · φ j` with `φ` unimodular, then the
holonomy of any non-empty path `a :: l` collapses to the boundary term
`star (φ a) · φ (last)`.  This is the algebraic engine of the easy
direction of `flat_iff_trivial_modulo_cell_phases`. -/
theorem holonomy_coboundary
    (s : GraphonSigning Ω μ) {cells : Ω → I}
    (h : s.CellCrossConstant cells) {φ : I → ℂ}
    (hu : ∀ i, ‖φ i‖ = 1)
    (hφ : ∀ i j : I, s.quotientPhase h i j = star (φ i) * φ j) :
    ∀ (a : I) (l : List I),
      holonomy s h (a :: l) = star (φ a) * φ (l.getLastD a) := by
  intro a l
  induction l generalizing a with
  | nil =>
    -- `holonomy [a] = 1` and `star (φ a) · φ a = ‖φ a‖² = 1`.
    simp only [holonomy, List.getLastD_nil]
    rw [← starRingEnd_apply, RCLike.conj_mul (K := ℂ), hu a]; norm_num
  | cons b t ih =>
    -- `holonomy (a :: b :: t) = τ a b · holonomy (b :: t)`.
    rw [show holonomy s h (a :: b :: t)
          = s.quotientPhase h a b * holonomy s h (b :: t) from rfl,
        ih b, hφ a b, List.getLastD_cons]
    -- regroup `star (φ a) · φ b · (star (φ b) · φ …) = star (φ a) · φ …`
    have hb : φ b * star (φ b) = 1 := by
      rw [← starRingEnd_apply, RCLike.mul_conj (K := ℂ), hu b]; norm_num
    linear_combination (star (φ a) * φ (t.getLastD b)) * hb

omit [Fintype I] [DecidableEq I] in
/-- **Flat U(1) signings are gauge-equivalent to the trivial signing.**

If a cell-cross-constant signing `s` is flat, then there exists a phase
function `φ : I → ℂ` with `|φ i| = 1` such that
`s.quotientPhase h i j = star (φ i) · φ j` for all `i, j : I`.

The measure hypotheses are necessary in the `→` direction: without
`SFinite μ` and positive-measure cells, the quotient phase is an
*unconstrained* `Classical.choose` (cf. `quotientPhase_herm` /
`quotientPhase_unimod`), so flatness does not force unimodularity of `τ` and
the coboundary witness `φ` cannot have `‖φ i‖ = 1`.  The hypothesis `hpos`
unlocks `quotientPhase_herm` and `quotientPhase_unimod`; the argument is then
the finite-dimensional Hodge/holonomy transport: fix a base cell `b`, set
`φ j := τ b j`, and read off the coboundary identity from flatness of the
triangle `[i, b, j, i]`.  On `GraphonSigning.trivial` (any positive-measure
partition) the quotient phase is `≡ 1 = star 1 · 1`. -/
theorem flat_iff_trivial_modulo_cell_phases [SFinite μ]
    (s : GraphonSigning Ω μ) {cells : Ω → I}
    (h : s.CellCrossConstant cells)
    (hpos : ∀ i, 0 < μ (cells ⁻¹' {i})) :
    IsFlat s h ↔ ∃ φ : I → ℂ,
      (∀ i, ‖φ i‖ = 1) ∧
      (∀ i j : I, s.quotientPhase h i j = star (φ i) * φ j) := by
  constructor
  · -- (→) flatness builds the cell-phase coboundary by base-point transport.
    intro hflat
    rcases isEmpty_or_nonempty I with hI | hI
    · -- empty cell-index: any `φ` works.
      exact ⟨fun i => (hI.false i).elim, fun i => (hI.false i).elim,
        fun i => (hI.false i).elim⟩
    · -- pick a base cell `b`; set `φ j := τ b j`.
      obtain ⟨b⟩ := hI
      refine ⟨fun j => s.quotientPhase h b j, ?_, ?_⟩
      · intro j; exact s.quotientPhase_unimod h b j (hpos b) (hpos j)
      · intro i j
        -- flatness of the closed triangle `[i, b, j, i]`:
        --   `τ i b · τ b j · τ j i = 1`.
        have hclosed : (([i, b, j, i] : List I)).head? = ([i, b, j, i] : List I).getLast? := by
          simp
        have htri : holonomy s h [i, b, j, i] = 1 := hflat _ hclosed
        -- evaluate the holonomy product explicitly.
        have hval : holonomy s h [i, b, j, i]
            = s.quotientPhase h i b * s.quotientPhase h b j
                * s.quotientPhase h j i := by
          simp only [holonomy]; ring
        rw [hval] at htri
        -- `τ j i = star (τ i j)` and `τ i j · τ j i = 1` (unimodularity).
        have hherm : s.quotientPhase h j i = star (s.quotientPhase h i j) :=
          s.quotientPhase_herm h i j (hpos i) (hpos j)
        have hunit : s.quotientPhase h i j * s.quotientPhase h j i = 1 := by
          rw [hherm, ← starRingEnd_apply, RCLike.mul_conj (K := ℂ),
            s.quotientPhase_unimod h i j (hpos i) (hpos j)]; norm_num
        -- from `τ i b · τ b j · τ j i = 1` and `τ i j · τ j i = 1`:
        --   `τ i j = τ i b · τ b j = star (τ b i) · τ b j`.
        have hbi : star (s.quotientPhase h b i) = s.quotientPhase h i b :=
          (s.quotientPhase_herm h b i (hpos b) (hpos i)).symm
        rw [hbi]
        -- cancel `τ j i` from both `… · τ j i = 1`.
        have hcancel : s.quotientPhase h i b * s.quotientPhase h b j
            = s.quotientPhase h i j := by
          have h1 : (s.quotientPhase h i b * s.quotientPhase h b j)
              * s.quotientPhase h j i = 1 := htri
          have h2 : s.quotientPhase h i j * s.quotientPhase h j i = 1 := hunit
          -- multiply both `… · τ j i = 1` facts: equal products with the
          -- same nonzero right factor ⇒ equal left factors.
          have hjne : s.quotientPhase h j i ≠ 0 := by
            intro hz
            rw [hz, mul_zero] at h2; exact one_ne_zero h2.symm
          have := h1.trans h2.symm
          exact mul_right_cancel₀ hjne this
        rw [hcancel]
  · -- (←) the coboundary form is flat by telescoping.
    rintro ⟨φ, hu, hφ⟩ p hp
    -- a closed path `p` has `head? = getLast?`; telescope its holonomy.
    cases p with
    | nil => simp [holonomy]
    | cons a l =>
      rw [holonomy_coboundary s h hu hφ a l]
      -- `head? (a::l) = some a`, `getLast? (a::l) = some (l.getLastD a)`.
      have hhead : (a :: l).head? = some a := rfl
      have hlast : (a :: l).getLast? = some (l.getLastD a) := by
        simp [List.getLast?_cons]
      rw [hhead, hlast] at hp
      have heq : a = l.getLastD a := Option.some.inj hp
      rw [← heq]
      -- `star (φ a) · φ a = ‖φ a‖² = 1`.
      rw [← starRingEnd_apply, RCLike.conj_mul (K := ℂ), hu a]; norm_num
end U1Gauge

/-! ### A signing that is not flat

On three cells, the phase `τ(0,1) = i`, `τ(1,0) = -i`, all other entries `1`
has holonomy `τ(0,1)·τ(1,2)·τ(2,0) = i` around the triangle, so it is not a
coboundary. -/

namespace HolonomyObstruction

/-- The phase matrix `τ(0,1) = i`, `τ(1,0) = -i`, all other entries `1`. -/
def holonomyPhase : Fin 3 → Fin 3 → ℂ :=
  ![![1, Complex.I, 1], ![-Complex.I, 1, 1], ![1, 1, 1]]

/-- The signing of `(Fin 3, count)` with `σ = holonomyPhase`. -/
def curvedSigning : GraphonSigning (Fin 3) Measure.count where
  σ := holonomyPhase
  measurable := measurable_of_finite _
  unimod := by
    refine Filter.Eventually.of_forall fun p => ?_
    obtain ⟨x, y⟩ := p
    show ‖holonomyPhase x y‖ = 1
    fin_cases x <;> fin_cases y <;> simp [holonomyPhase]
  herm := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [holonomyPhase]
  diag := by
    intro x
    fin_cases x <;> simp [holonomyPhase]

/-- Each singleton of `(Fin 3, count)` has positive measure. -/
theorem id_cells_pos (i : Fin 3) :
    0 < Measure.count ((id : Fin 3 → Fin 3) ⁻¹' {i}) := by
  simp

/-- For the identity cell map on `(Fin 3, count)` the quotient phase of a
signing is its own `σ`. -/
theorem quotientPhase_eq_sigma (s : GraphonSigning (Fin 3) Measure.count)
    (h : s.CellCrossConstant (id : Fin 3 → Fin 3)) (i j : Fin 3) :
    s.quotientPhase h i j = s.σ i j := by
  obtain ⟨p, hp1, hp2, hspec, -⟩ :=
    h.exists_rep s (id_cells_pos i) (id_cells_pos j)
      (Q := fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  have hp1' : p.1 = i := hp1
  have hp2' : p.2 = j := hp2
  subst hp1'; subst hp2'
  exact hspec.symm

/-- `curvedSigning` is constant on cell rectangles of the identity cell map. -/
theorem curvedSigning_cellCrossConstant :
    curvedSigning.CellCrossConstant (id : Fin 3 → Fin 3) :=
  ⟨holonomyPhase, Filter.Eventually.of_forall fun _ => rfl⟩

/-- **`curvedSigning` is not flat.**  A coboundary `τ(i,j) = conj(φ i)·φ j`
with unimodular `φ` has trivial holonomy around `0 → 1 → 2 → 0`, whereas
`holonomyPhase` has holonomy `i`. -/
theorem curvedSigning_not_flat :
    ¬ U1Gauge.IsFlat curvedSigning curvedSigning_cellCrossConstant := by
  intro hflat
  obtain ⟨φ, hu, hg⟩ :=
    (U1Gauge.flat_iff_trivial_modulo_cell_phases curvedSigning
      curvedSigning_cellCrossConstant id_cells_pos).mp hflat
  have pin : ∀ i j : Fin 3, holonomyPhase i j = star (φ i) * φ j := by
    intro i j
    have hij := hg i j
    rw [quotientPhase_eq_sigma curvedSigning curvedSigning_cellCrossConstant i j] at hij
    exact hij
  have e01 : Complex.I = star (φ 0) * φ 1 := by
    have := pin 0 1; simpa [holonomyPhase] using this
  have e12 : (1 : ℂ) = star (φ 1) * φ 2 := by
    have := pin 1 2; simpa [holonomyPhase] using this
  have e20 : (1 : ℂ) = star (φ 2) * φ 0 := by
    have := pin 2 0; simpa [holonomyPhase] using this
  -- Unimodularity: `φ k · star (φ k) = 1` for each cell `k`.
  have hphi : ∀ k : Fin 3, φ k * star (φ k) = 1 := by
    intro k
    rw [← starRingEnd_apply, RCLike.mul_conj (K := ℂ), hu k]
    norm_num
  -- Multiply the three relations around the closed triangle: the gauge
  -- factors cancel in pairs, forcing `i = 1`.
  have hI : Complex.I = 1 := by
    calc Complex.I
        = (star (φ 0) * φ 1) * ((star (φ 1) * φ 2) * (star (φ 2) * φ 0)) := by
          rw [← e01, ← e12, ← e20]; ring
      _ = (φ 0 * star (φ 0)) * ((φ 1 * star (φ 1)) * (φ 2 * star (φ 2))) := by
          ring
      _ = 1 := by rw [hphi 0, hphi 1, hphi 2]; ring
  -- `i ≠ 1` in `ℂ`: compare imaginary parts.
  have him := congrArg Complex.im hI
  simp at him

end HolonomyObstruction
end Graphplay
