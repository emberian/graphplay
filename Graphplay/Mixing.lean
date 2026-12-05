import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Defs.Filter
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
open scoped Matrix
universe u v w
namespace Graphplay

/-! ## Uniform mixing of continuous-time quantum walks

The mixing matrix at time `t` is `M(t)(u,v) := |U(t)(u,v)|²` where
`U(t) := exp(-i t A)` is the CTQW propagator.  Uniform mixing asks that, at
time `t`, every entry of `M(t)` equals `1/n` where `n = |V|`.  Average uniform
mixing asks the same for the time-averaged mixing matrix `M̄ := lim T⁻¹ ∫₀ᵀ M(t)`.
-/

/-- The CTQW propagator used by the mixing module.  We simply reuse the proven
`WeightedGraph.evolve` (`= exp(-i t A)`) from `Graphplay/Weighted.lean`; this
makes `evolve'` concrete so the elementary mixing lemmas below go through and
the unitarity facts (`evolve_unitary`, `evolve_unitary'`) apply directly. -/
noncomputable def WeightedGraph.evolve' {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (τ : ℝ) : Matrix V V ℂ := G.evolve τ

/-- `evolve'` is definitionally `evolve`. -/
theorem WeightedGraph.evolve'_eq {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (τ : ℝ) : G.evolve' τ = G.evolve τ := rfl

/-- Mixing matrix at time `t`: entrywise squared modulus of `U(t)`. -/
noncomputable def WeightedGraph.mixing {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) : Matrix V V ℝ :=
  fun u v => ‖G.evolve' t u v‖ ^ 2

/-- Helper: `z · z̄ = ‖z‖²` as a complex number (with `star`/`conj`). -/
private theorem mul_star_eq_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Helper: `z̄ · z = ‖z‖²` as a complex number (with `star`/`conj`). -/
private theorem star_mul_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm]; exact mul_star_eq_norm_sq z

/-- Each entry of the mixing matrix is nonnegative. -/
theorem mixing_nonneg {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (u v : V) : 0 ≤ G.mixing t u v := by
  unfold WeightedGraph.mixing
  positivity

/-- Each row of the mixing matrix sums to `1`, by unitarity of `U(t)`.
This is `∑_v ‖U u v‖² = (U Uᴴ) u u = 1`. -/
theorem mixing_row_sum {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (u : V) :
    ∑ v, G.mixing t u v = 1 := by
  have hU : G.evolve t * (G.evolve t)ᴴ = (1 : Matrix V V ℂ) := G.evolve_unitary' t
  have hdiag : (G.evolve t * (G.evolve t)ᴴ) u u = 1 := by
    rw [hU]; simp
  -- `(U Uᴴ) u u = ∑ v, U u v * conj (U u v) = ∑ v, ‖U u v‖²`.
  have hentry : (G.evolve t * (G.evolve t)ᴴ) u u
      = ∑ v, ((‖G.evolve t u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Matrix.conjTranspose_apply]
    exact mul_star_eq_norm_sq _
  unfold WeightedGraph.mixing
  rw [WeightedGraph.evolve'_eq]
  have : ((∑ v, G.mixing t u v : ℝ) : ℂ) = (1 : ℂ) := by
    push_cast
    unfold WeightedGraph.mixing
    simp only [WeightedGraph.evolve'_eq]
    rw [← hentry, hdiag]
  exact_mod_cast this

/-- Each row of the mixing matrix sums to `1` (stated via the column index too,
by unitarity in the other order). -/
theorem mixing_col_sum {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (v : V) :
    ∑ u, G.mixing t u v = 1 := by
  have hU : (G.evolve t)ᴴ * G.evolve t = (1 : Matrix V V ℂ) := G.evolve_unitary t
  have hdiag : ((G.evolve t)ᴴ * G.evolve t) v v = 1 := by
    rw [hU]; simp
  have hentry : ((G.evolve t)ᴴ * G.evolve t) v v
      = ∑ u, ((‖G.evolve t u v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Matrix.conjTranspose_apply]
    exact star_mul_eq_norm_sq _
  have : ((∑ u, G.mixing t u v : ℝ) : ℂ) = (1 : ℂ) := by
    push_cast
    unfold WeightedGraph.mixing
    simp only [WeightedGraph.evolve'_eq]
    rw [← hentry, hdiag]
  exact_mod_cast this

/-- Uniform mixing at time `t`: every entry of the mixing matrix is `1/n`. -/
def IsUniformMixing {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) : Prop :=
  ∀ u v : V, G.mixing t u v = 1 / (Fintype.card V : ℝ)

/-- Average mixing matrix (Cesàro limit of `mixing`).  Each entry is the limit
of the time-average `T⁻¹ ∫₀ᵀ mixing t u v dt` as `T → ∞`, expressed via
`Filter.limUnder`.  For a CTQW this limit exists (by the spectral decomposition
of `A`), and `limUnder` yields exactly that
limit when it exists. -/
noncomputable def WeightedGraph.averageMixing {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Matrix V V ℝ :=
  fun u v => Filter.limUnder Filter.atTop
    (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, G.mixing t u v)

/-- Average uniform mixing: every entry of the average mixing matrix is `1/n`. -/
def IsAverageUniformMixing {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Prop :=
  ∀ u v : V, G.averageMixing u v = 1 / (Fintype.card V : ℝ)

/-! ### Chiral signings

A chiral signing of a Hermitian weighted graph is a Hermitian matrix with
support inside that of the adjacency: the edges are kept and their phases
change.  A signing that is constant on pairs of cells of an equitable partition
keeps the partition equitable, so its cell-uniform mixing is decided on the
quotient (`ChiralMixingSigning.isCellUniformMixingOf_iff_quotient`).
-/

/-- A chiral signing of a weighted graph: a Hermitian matrix obtained from the
adjacency by multiplying off-diagonal entries by phases consistent with the
Hermitian constraint. -/
structure ChiralMixingSigning {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) where
  signed : Matrix V V ℂ
  herm : signed.IsHermitian
  -- Same support as `G.adj`: edges are preserved, only phases change.
  compatible : ∀ u v, G.adj u v = 0 → signed u v = 0

/-- The CTQW propagator of a chiral signing: `exp(-i t S)` for the Hermitian
signed adjacency `S = σ.signed`.  This is unitary (Hermitian generator), so it
plays the role of `U(t)` for the signed walk. -/
noncomputable def ChiralMixingSigning.evolve {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (σ : ChiralMixingSigning G) (t : ℝ) : Matrix V V ℂ :=
  NormedSpace.exp (-(Complex.I * (t : ℂ)) • σ.signed)

/-- The **signed graph** of a chiral signing: a `WeightedGraph` whose adjacency
is `σ.signed`.  Hermiticity is the signing's `herm`; looplessness follows from
`compatible` together with `G`'s own looplessness (`G.adj v v = 0 ⇒
σ.signed v v = 0`).  This packages the signed walk as a genuine quantum-walk
Hamiltonian so the proven cell-uniform/quotient machinery applies verbatim. -/
def ChiralMixingSigning.signedGraph {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (σ : ChiralMixingSigning G) : WeightedGraph V where
  adj := σ.signed
  herm := σ.herm
  loopless := fun v => σ.compatible v v (G.loopless v)

/-- `σ.evolve t` is the CTQW evolution of the `signedGraph`: by definition both
are `exp(-(I·t) • σ.signed)`. -/
theorem ChiralMixingSigning.evolve_eq_signedGraph_evolve
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} (σ : ChiralMixingSigning G) (t : ℝ) :
    σ.evolve t = σ.signedGraph.evolve t := rfl

/-- The Gram matrix `Bᴴ * B` of `cellEmbed` collapses on a **nonempty** row `i`:
`(Bᴴ * B) i k = δ_{ik}` for that `i` (off-diagonal cells are orthogonal always;
the diagonal is `1` precisely when cell `i` is nonempty).  Unlike the global
`cellEmbed_conjTranspose_mul_cellEmbed`, this needs only `C_i ≠ ∅`, so it
applies entrywise even when *other* cells are empty. -/
theorem EquitablePartition.cellEmbed_gram_row {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I) {i : I}
    (hi : P.cellCard i ≠ 0) (k : I) :
    (P.cellEmbedᴴ * P.cellEmbed) i k = if i = k then 1 else 0 := by
  classical
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, EquitablePartition.cellEmbed,
    EquitablePartition.cellUniformVec]
  by_cases hik : i = k
  · subst hik
    rw [ite_eq_left rfl]
    have hsum : (∑ v, star (if P.cells v = i then (1:ℂ)/(Real.sqrt (P.cellCard i):ℂ) else 0)
                  * (if P.cells v = i then (1:ℂ)/(Real.sqrt (P.cellCard i):ℂ) else 0))
        = ∑ v, (if P.cells v = i then ((1:ℂ)/(Real.sqrt (P.cellCard i):ℂ))^2 else 0) := by
      apply Finset.sum_congr rfl; intro v _
      by_cases hv : P.cells v = i
      · rw [ite_eq_left hv, ite_eq_left hv, star_div₀, star_one, Complex.star_def,
          Complex.conj_ofReal]; ring
      · rw [ite_eq_right hv, ite_eq_right hv, star_zero, mul_zero]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const]
    have hci : (0 : ℝ) < P.cellCard i :=
      lt_of_le_of_ne (P.cellCard_nonneg i) (Ne.symm hi)
    have hcardeq : ((Finset.univ.filter (fun v : V => P.cells v = i)).card : ℂ)
        = (P.cellCard i : ℂ) := by unfold EquitablePartition.cellCard; push_cast; rfl
    rw [nsmul_eq_mul, hcardeq]
    have hsq : (Real.sqrt (P.cellCard i) : ℂ) ^ 2 = (P.cellCard i : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (P.cellCard_nonneg i)]
    have hsqrt : (Real.sqrt (P.cellCard i) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; exact ne_of_gt (Real.sqrt_pos.mpr hci)
    field_simp; exact hsq.symm
  · rw [ite_eq_right hik]
    apply Finset.sum_eq_zero; intro v _
    by_cases hvi : P.cells v = i
    · have hvk : P.cells v ≠ k := fun h => hik (hvi ▸ h)
      rw [ite_eq_right hvk, mul_zero]
    · rw [ite_eq_right hvi, star_zero, zero_mul]

/-- Cell-block transition amplitude for an arbitrary propagator `U`: the summed
amplitude from cell `Cⱼ` to cell `Cᵢ`. -/
noncomputable def cellBlockAmp {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (U : Matrix V V ℂ) (i j : I) : ℂ :=
  ∑ x, ∑ y, if P.cells x = i ∧ P.cells y = j then U x y else 0

/-- Cell-uniform mixing of a propagator `U`: started in the uniform state `e_j`
of cell `C_j`, the walker is found in the uniform state `e_i` of cell `C_i` with
probability `|C_i|/n`, the mass of `C_i` under the uniform distribution.  Since
`cellBlockAmp P U i j = √(|C_i|·|C_j|)·⟨e_i|U|e_j⟩`, this reads
`‖cellBlockAmp P U i j‖² = |C_i|²·|C_j|/n`. -/
def IsCellUniformMixingOf {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I] {G : WeightedGraph V}
    (P : EquitablePartition G I) (U : Matrix V V ℂ) : Prop :=
  ∀ i j : I,
    ‖cellBlockAmp P U i j‖ ^ 2 =
      P.cellCard i ^ 2 * P.cellCard j / (Fintype.card V : ℝ)

/-- Cell-uniform mixing of the walk on `G` at time `t`. -/
def IsCellUniformMixing {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I) (t : ℝ) : Prop :=
  IsCellUniformMixingOf P (G.evolve' t)

/-- **Cell-block amplitudes are quotient amplitudes.**  For an equitable
partition with nonempty cells,
`∑_{x ∈ C_i, y ∈ C_j} U(t)_{xy} = √|C_i| · exp(-it·Q̃)_{ij} · √|C_j|`. -/
theorem cellBlockAmp_evolve_eq_symmQuotient
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) (t : ℝ) (i j : I) :
    cellBlockAmp P (G.evolve' t) i j
      = (Real.sqrt (P.cellCard i) : ℂ)
          * (NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)) i j
          * (Real.sqrt (P.cellCard j) : ℂ) := by
  classical
  rw [G.evolve'_eq]
  set s : ℂ := -(Complex.I * (t : ℂ)) with hs
  have hev : G.evolve t = NormedSpace.exp (s • G.adj) := rfl
  have hswap : cellBlockAmp P (G.evolve t) i j
      = ∑ x, ∑ y, if P.cells x = j ∧ P.cells y = i then G.evolve t y x else 0 := by
    unfold cellBlockAmp
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    by_cases h : P.cells x = i ∧ P.cells y = j
    · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩]
    · rw [ite_eq_right h, ite_eq_right (fun hc => h ⟨hc.2, hc.1⟩)]
  have hEB : G.evolve t * P.cellEmbed
      = P.cellEmbed * NormedSpace.exp (s • P.symmQuotient) := by
    rw [hev]; exact P.exp_smul_adj_mul_cellEmbed s
  have hBEB : P.cellEmbedᴴ * G.evolve t * P.cellEmbed
      = NormedSpace.exp (s • P.symmQuotient) := by
    rw [Matrix.mul_assoc, hEB, ← Matrix.mul_assoc,
      P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mul]
  have hme := P.cellUniform_matrixElement (G.evolve t) j i
  rw [hBEB] at hme
  have hpos : ∀ k, (Real.sqrt (P.cellCard k) : ℂ) ≠ 0 := by
    intro k
    rw [Ne, Complex.ofReal_eq_zero]
    exact ne_of_gt (Real.sqrt_pos.mpr
      (lt_of_le_of_ne (P.cellCard_nonneg k) (Ne.symm (hne k))))
  rw [hswap, ← hme]
  field_simp [hpos i, hpos j]

/-- **Cell-uniform mixing is uniform mixing of the quotient.**  For an equitable
partition with nonempty cells, the walk on `G` mixes cell-uniformly at time `t`
iff every entry of the quotient propagator `exp(-it·Q̃)` has squared modulus
`|C_i|/n`. -/
theorem isCellUniformMixing_iff_quotient
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) (t : ℝ) :
    IsCellUniformMixing G P t ↔
      ∀ i j : I,
        ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)) i j‖ ^ 2
          = P.cellCard i / (Fintype.card V : ℝ) := by
  have hpos : ∀ k, 0 < P.cellCard k := fun k =>
    lt_of_le_of_ne (P.cellCard_nonneg k) (Ne.symm (hne k))
  have key : ∀ i j : I,
      ‖cellBlockAmp P (G.evolve' t) i j‖ ^ 2
        = P.cellCard i * P.cellCard j
          * ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)) i j‖ ^ 2 := by
    intro i j
    rw [cellBlockAmp_evolve_eq_symmQuotient P hne t i j, norm_mul, norm_mul,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, mul_pow, Real.sq_sqrt (P.cellCard_nonneg i),
      Real.sq_sqrt (P.cellCard_nonneg j)]
    ring
  unfold IsCellUniformMixing IsCellUniformMixingOf
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [key i j]
  have hi := hpos i
  have hj := hpos j
  constructor
  · intro h
    have h' : P.cellCard i * P.cellCard j
        * ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) • P.symmQuotient)) i j‖ ^ 2
        = P.cellCard i * P.cellCard j * (P.cellCard i / (Fintype.card V : ℝ)) := by
      rw [h]; ring
    exact mul_left_cancel₀ (mul_pos hi hj).ne' h'
  · intro h
    rw [h]; ring

/-- **One cell.**  For an equitable partition with a single cell (so `G` is
regular) the uniform state is an eigenvector, and the walk mixes cell-uniformly
at every time: the `1 × 1` quotient propagator is a phase. -/
theorem isCellUniformMixing_of_unique
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {I : Type v} [Fintype I] [DecidableEq I] [Unique I]
    {G : WeightedGraph V} (P : EquitablePartition G I) (t : ℝ) :
    IsCellUniformMixing G P t := by
  have hcard : ∀ k : I, P.cellCard k = (Fintype.card V : ℝ) := by
    intro k
    unfold EquitablePartition.cellCard
    rw [Finset.filter_true_of_mem (fun w _ => Subsingleton.elim _ _), Finset.card_univ]
  have hV : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hne : ∀ k, P.cellCard k ≠ 0 := fun k => by rw [hcard k]; exact hV
  rw [isCellUniformMixing_iff_quotient P hne t]
  intro i j
  rw [hcard i, div_self hV, Subsingleton.elim i default, Subsingleton.elim j default]
  set A : Matrix I I ℂ := -(Complex.I * (t : ℂ)) • P.symmQuotient with hA
  have hAH : Aᴴ = -A := by
    rw [hA, Matrix.conjTranspose_smul, P.symmQuotient_isHermitian.eq]
    simp
  have hmul : NormedSpace.exp A * (NormedSpace.exp A)ᴴ = 1 := by
    rw [← Matrix.exp_conjTranspose, hAH,
      ← Matrix.exp_add_of_commute A (-A) (Commute.neg_right (Commute.refl A)),
      add_neg_cancel, NormedSpace.exp_zero]
  have hentry := congrFun (congrFun hmul default) default
  rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply,
    Matrix.one_apply_eq, mul_star_eq_norm_sq] at hentry
  exact_mod_cast hentry

/-- The single edge `K₂` with its one-cell partition: a two-vertex cell and a
nonzero coupling, mixing cell-uniformly at every time. -/
example (t : ℝ) :
    ∃ (G : WeightedGraph (Fin 2)) (P : EquitablePartition G Unit),
      G.adj 0 1 = 1 ∧ P.cellCard () = 2 ∧ IsCellUniformMixing G P t := by
  let G : WeightedGraph (Fin 2) :=
    { adj := Matrix.of fun x y => if x = y then 0 else 1
      herm := by
        ext x y
        rw [Matrix.conjTranspose_apply]
        fin_cases x <;> fin_cases y <;> simp
      loopless := by intro v; simp }
  let P : EquitablePartition G Unit :=
    { cells := fun _ => ()
      uniform := by
        intro i j x y _ _
        fin_cases x <;> fin_cases y <;> simp [G, Fin.sum_univ_two] }
  refine ⟨G, P, by simp [G], ?_, isCellUniformMixing_of_unique P t⟩
  unfold EquitablePartition.cellCard
  simp

/-- A chiral signing of the total bundle reduces to a chiral signing of the
quotient if its `(x,y)` entries depend only on the cells of `x` and `y`. -/
def ChiralMixingSigning.ReducesToQuotient {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (σ : ChiralMixingSigning G) : Prop :=
  ∀ (x x' y y' : V), P.cells x = P.cells x' → P.cells y = P.cells y' →
    σ.signed x y = σ.signed x' y'

/-- Under `ReducesToQuotient`, the equitable partition `P` of `G` is also
equitable for the signed graph: `σ.signed x z` depends only on the cells of `x`
and `z`. -/
def ChiralMixingSigning.signedPartition {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (σ : ChiralMixingSigning G) (hred : σ.ReducesToQuotient P) :
    EquitablePartition σ.signedGraph I where
  cells := P.cells
  uniform := by
    intro i j x y hx hy
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : P.cells z = j
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact hred x y z z (hx.trans hy.symm) rfl
    · rw [ite_eq_right hz, ite_eq_right hz]

/-- **Chiral mixing via the quotient.**  If a chiral signing is constant on
pairs of cells, the signed walk mixes cell-uniformly at time `t` iff every entry
of the signed quotient propagator has squared modulus `|C_i|/n`. -/
theorem ChiralMixingSigning.isCellUniformMixingOf_iff_quotient
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (σ : ChiralMixingSigning G) (hred : σ.ReducesToQuotient P)
    (hne : ∀ k, P.cellCard k ≠ 0) (t : ℝ) :
    IsCellUniformMixingOf P (σ.evolve t) ↔
      ∀ i j : I,
        ‖(NormedSpace.exp (-(Complex.I * (t : ℂ))
            • (σ.signedPartition P hred).symmQuotient)) i j‖ ^ 2
          = P.cellCard i / (Fintype.card V : ℝ) :=
  isCellUniformMixing_iff_quotient (σ.signedPartition P hred) hne t

/-- Uniform mixing is cell-uniform mixing for the discrete partition. -/
theorem IsUniformMixing.isCellUniformMixing_discrete
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {t : ℝ} (h : IsUniformMixing G t) :
    IsCellUniformMixing G (EquitablePartition.discrete G) t := by
  classical
  intro i j
  have hcard : ∀ k : V, (EquitablePartition.discrete G).cellCard k = 1 := by
    intro k
    unfold EquitablePartition.cellCard EquitablePartition.discrete
    simp [Finset.filter_eq']
  have hamp : cellBlockAmp (EquitablePartition.discrete G) (G.evolve' t) i j
      = G.evolve' t i j := by
    unfold cellBlockAmp EquitablePartition.discrete
    simp only [id]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hc; exact absurd (Finset.mem_univ j) hc
    · intro b _ hb
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hb]
    · intro hc; exact absurd (Finset.mem_univ i) hc
  rw [hamp, hcard i, hcard j]
  have := h i j
  unfold WeightedGraph.mixing at this
  rw [this]; ring

/-! ### Time-averaged mixing and spectral gap rates

The identification `WeightedGraph.averageMixing = StdLib.AverageMixing.avgMixing`
(`Graphplay.MetastableSinkAttention.averageMixing_eq_avgMixing`) with a uniform
spectral-gap Cesàro convergence rate lives in
`Graphplay.Integrations.MetastableSinkAttention` §3, because it requires the
spectral-decomposition infrastructure of `Graphplay.StdLib.AverageMixing` and
the interval-integral bounds. Uniform vertex-independent rates and the
two-timescale metastable Cesàro plateau theorem live in
`Graphplay.Mixing.CesaroPlateau`. -/

end Graphplay
