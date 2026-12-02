/-
Graphplay/TopologicalProtection.lean

# Topological protection via flat connection on cells

This file connects phantom symmetry and lattice gauge fields across
`Graphplay/Integrations/LatticeGauge.lean` and `Graphplay/Chiral.lean`.

The story:

* `Graphplay.Chiral`, `signedBy_preserves_equitable` shows that a
  cross-constant chiral signing of a weighted graph preserves the
  underlying equitable partition.
* `Integrations.LatticeGauge`, `chiral_iff_u1Gauge`, identifies a
  `ChiralSigning V` with a U(1) lattice gauge field on the complete
  digraph on `V`, and `crossConstant_flat_on_cells` /
  `crossConstant_quotient_curvature` show that cross-constant signings are
  cell-flat connections whose Wilson loops vanish on intra-cell cycles and
  depend only on the quotient cycle on cross-cell loops.

This file proves the **converse** at the level of equitable partitions and
phantom symmetries:

* At the equitable level the characterization is unconditional under the
  unique-edge condition (`preservesEquitable_iff_flatOnCells`): a chiral
  signing preserves the equitable structure of `(G, P)` **iff** it is
  cross-constant on the support of `G.adj` (`CrossConstantOnSupport`), and
  the cell-preserving automorphism group transports across a flat signing in
  both directions (`WeightedAut.transportSigned` / `transportUnsigned`).
* The phantom-symmetry clause itself is **not** implied by flatness alone —
  a flat signing can create non-cell-preserving automorphisms and collapse the
  phantom gap, as the machine-checked weighted `4`-cycle counterexample
  `FlatNotSufficient.flatOnCells_not_sufficient` demonstrates — so the headline
  characterization `phantomSymmetry_iff_flatOnCells` carries the signed-graph
  phantom-symmetry witness explicitly.

References:

* Levine, Mesapam, Mustico, Tamon, Tucker, Zhan, *Uniform mixing in
  chiral quantum walks*, arXiv:2605.04414 (2026).
* Bachman, Tamon, *Perfect state transfer on quotient graphs*,
  arXiv:1108.0339.
-/

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.GCD
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.Chiral
import Graphplay.Integrations.LatticeGauge

universe u v w

open scoped Matrix

namespace Graphplay
namespace TopologicalProtection

/-! ## §1.  Phantom symmetry of an equitable partition

We package the WL-style phantom-symmetry notion directly on
`EquitablePartition` rather than going through
`Graphplay/Algorithm/WLOrbit.lean`.  The reason is that we want the
predicate to be stated **on the weighted-graph side** (so that we can
say "the same partition is still phantom-symmetric on the signed
graph"), and the WL machinery is intrinsically combinatorial on the
unweighted host.

Concretely: a phantom-symmetric equitable partition is one that
distinguishes cells *beyond* what graph automorphisms can: there are
two cells `i ≠ j` such that no automorphism of `G` (as a weighted
graph: a matrix conjugation by a permutation preserving the adjacency)
sends cell `i` to cell `j`.
-/

/-- A `WeightedGraph` automorphism is a permutation `π : V ≃ V` of the
vertices such that the adjacency matrix is invariant under conjugation
by the permutation matrix of `π`.

Equivalently, for every pair `(x, y)`, `G.adj (π x) (π y) = G.adj x y`. -/
structure WeightedAut {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) where
  /-- The underlying permutation. -/
  π : V ≃ V
  /-- Adjacency-preserving (with our left-action sign convention). -/
  preserves : ∀ x y : V, G.adj (π x) (π y) = G.adj x y

namespace WeightedAut

variable {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}

/-- The identity automorphism. -/
def id (G : WeightedGraph V) : WeightedAut G where
  π := Equiv.refl V
  preserves := by intro _ _; rfl

/-- Composition of automorphisms. -/
def comp (φ ψ : WeightedAut G) : WeightedAut G where
  π := ψ.π.trans φ.π
  preserves := by
    intro x y
    show G.adj (φ.π (ψ.π x)) (φ.π (ψ.π y)) = G.adj x y
    rw [φ.preserves (ψ.π x) (ψ.π y), ψ.preserves x y]

/-- Inverse of an automorphism. -/
def inv (φ : WeightedAut G) : WeightedAut G where
  π := φ.π.symm
  preserves := by
    intro x y
    have h := φ.preserves (φ.π.symm x) (φ.π.symm y)
    rw [φ.π.apply_symm_apply, φ.π.apply_symm_apply] at h
    exact h.symm

/-- Two automorphisms are equal when their underlying permutations agree
(`preserves` is a proof-irrelevant `Prop`). -/
@[ext]
theorem ext {φ ψ : WeightedAut G} (h : φ.π = ψ.π) : φ = ψ := by
  cases φ; cases ψ; cases h; rfl

/-! The weighted-graph automorphisms form a group under `comp`/`id`/`inv`;
the laws follow from the corresponding `Equiv` laws on the underlying
permutations. -/

/-- `comp` is associative. -/
theorem comp_assoc (φ ψ χ : WeightedAut G) :
    comp (comp φ ψ) χ = comp φ (comp ψ χ) := by
  ext x; rfl

/-- `id` is a left identity for `comp`. -/
theorem id_comp (φ : WeightedAut G) : comp (id G) φ = φ := by
  ext x; rfl

/-- `id` is a right identity for `comp`. -/
theorem comp_id (φ : WeightedAut G) : comp φ (id G) = φ := by
  ext x; rfl

/-- `inv` is a left inverse for `comp`. -/
theorem inv_comp (φ : WeightedAut G) : comp (inv φ) φ = id G := by
  ext x
  show φ.π.symm (φ.π x) = x
  exact φ.π.symm_apply_apply x

/-- `inv` is a right inverse for `comp`. -/
theorem comp_inv (φ : WeightedAut G) : comp φ (inv φ) = id G := by
  ext x
  show φ.π (φ.π.symm x) = x
  exact φ.π.apply_symm_apply x

end WeightedAut

/-- An equitable partition is **phantom-symmetric** if it distinguishes
cells beyond what graph automorphisms can: there exist two cells
`i ≠ j` such that no automorphism of `G` maps a representative of
cell `i` to a representative of cell `j`.

This is the weighted analog of the WL-orbit gap statement
`HasPhantomSymmetry` in `Graphplay/Algorithm/WLOrbit.lean`. -/
def IsPhantomSymmetric {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I) : Prop :=
  ∃ i j : I, i ≠ j ∧
    ∀ φ : WeightedAut G, ∀ x : V, P.cells x = i → P.cells (φ.π x) ≠ j

/-- The trivial (discrete) partition is never phantom-symmetric on a
vertex-transitive weighted graph. -/
theorem discrete_not_phantom {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (P : EquitablePartition G V) (hdisc : ∀ x, P.cells x = x)
    (htrans : ∀ u v : V, ∃ φ : WeightedAut G, φ.π u = v) :
    ¬ IsPhantomSymmetric G P := by
  rintro ⟨i, j, _hij, hno⟩
  obtain ⟨φ, hφ⟩ := htrans i j
  exact hno φ i (hdisc i) (by rw [hdisc, hφ])

/-! ## §2.  Phantom-symmetry preservation under chiral signing

For a chiral signing `σ` of `G`, the signed graph `G.signedBy σ` has
its *own* set of weighted automorphisms (matrices commuting with the
new adjacency).  We say `σ` **preserves the phantom symmetry of
`(G, P)`** if `P` is still equitable for `G.signedBy σ` and the
resulting partition is still phantom-symmetric on the signed graph.
-/

/-- A chiral signing `σ` preserves the equitable structure of `(G, P)`
if `P.cells` is again an equitable partition for `G.signedBy σ` (with
the same cells). -/
def PreservesEquitable {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (σ : ChiralSigning V) : Prop :=
  ∀ (i j : I) (x y : V), P.cells x = i → P.cells y = i →
    (∑ z, (if P.cells z = j then (G.signedBy σ).adj x z else 0))
    = (∑ z, (if P.cells z = j then (G.signedBy σ).adj y z else 0))

/-- A chiral signing `σ` **preserves the phantom symmetry** of an
equitable partition `(G, P)` if `P.cells` remains equitable for
`G.signedBy σ` and the resulting partition remains phantom-symmetric
on `G.signedBy σ`. -/
def PreservesPhantomSymmetry {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (σ : ChiralSigning V) : Prop :=
  ∃ heq : PreservesEquitable P σ,
    IsPhantomSymmetric (G.signedBy σ)
      { cells := P.cells
        uniform := by
          intro i j x y hx hy
          exact heq i j x y hx hy }

/-- The trivial signing always preserves phantom symmetry: signing by
`1` does not change the graph. -/
theorem trivial_preserves_phantom
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (hP : IsPhantomSymmetric G P) :
    PreservesPhantomSymmetry P (ChiralSigning.trivial V) := by
  have heq : PreservesEquitable P (ChiralSigning.trivial V) := by
    intro i j x y hx hy
    rw [G.signedBy_trivial]
    exact P.uniform i j x y hx hy
  refine ⟨heq, ?_⟩
  obtain ⟨i, j, hij, hφ⟩ := hP
  refine ⟨i, j, hij, ?_⟩
  intro φ x hx
  let φ' : WeightedAut G :=
    { π := φ.π
      preserves := by
        intro a b
        have h := φ.preserves a b
        simp only [WeightedGraph.signedBy_trivial] at h
        exact h }
  exact hφ φ' x hx

/-! ## §3.  Headline theorem: equitability / phantom symmetry ⇔ flat on cells

The forward direction ("flat ⇒ equitable structure preserved") holds
without side conditions (`preservesEquitable_of_crossConstantOnSupport`),
and under the unique-edge condition `hsingleEdge` the converse holds as well
(`preservesEquitable_iff_flatOnCells`).  "Flat ⇒ phantom symmetry preserved"
without residual hypotheses is **false** because a flat signing can create
automorphisms that move cells (`FlatNotSufficient` below); what transports
unconditionally in both directions is the cell-preserving automorphism group.
-/

/-- A chiral signing is **cross-constant on the support of `G.adj`** if its
value on every *edge* `(x, y)` (`G.adj x y ≠ 0`) depends only on the cells of
`x` and `y`. -/
def _root_.Graphplay.ChiralSigning.CrossConstantOnSupport
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} (s : ChiralSigning V) (G : WeightedGraph V) (cells : V → I) : Prop :=
  ∃ τ : I → I → ℂ, ∀ x y : V, G.adj x y ≠ 0 → s.σ x y = τ (cells x) (cells y)

/-- A `CrossConstant` signing is in particular cross-constant on the
support of any `G`. -/
theorem _root_.Graphplay.ChiralSigning.CrossConstantOnSupport.of_crossConstant
    {V : Type u} [Fintype V] [DecidableEq V] {I : Type v} {s : ChiralSigning V}
    {G : WeightedGraph V} {cells : V → I} (h : s.CrossConstant cells) :
    s.CrossConstantOnSupport G cells := by
  obtain ⟨τ, hτ⟩ := h
  exact ⟨τ, fun x y _ => hτ x y⟩

/-- **Forward direction**: a cross-constant signing preserves the equitable
structure, by `signedBy_preserves_equitable`. -/
theorem preservesEquitable_of_crossConstant
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (σ : ChiralSigning V) (h : σ.CrossConstant P.cells) :
    PreservesEquitable P σ := by
  intro i j x y hx hy
  exact (G.signedBy_preserves_equitable P σ h).uniform i j x y hx hy

/-- **Reverse direction**: if `σ` preserves the equitable structure of
`(G, P)`, and from every vertex there is **at most one edge into each cell**
(`hsingleEdge`), then `σ` is cross-constant **on the support of `G.adj`**
(`CrossConstantOnSupport`). -/
theorem crossConstant_of_preservesEquitable
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (σ : ChiralSigning V) (hpres : PreservesEquitable P σ)
    (hsingleEdge :
      ∀ (x z z' : V), P.cells z = P.cells z' →
        G.adj x z ≠ 0 → G.adj x z' ≠ 0 → z = z') :
    σ.CrossConstantOnSupport G P.cells := by
  classical
  have hcollapse : ∀ (x y : V), G.adj x y ≠ 0 →
      (∑ z, if P.cells z = P.cells y then σ.σ x z * G.adj x z else 0)
        = σ.σ x y * G.adj x y := by
    intro x y hxy
    rw [Finset.sum_eq_single y]
    · rw [ite_eq_left rfl]
    · intro z _ hz
      by_cases hcell : P.cells z = P.cells y
      · have h0 : G.adj x z = 0 := by
          by_contra h0
          exact hz (hsingleEdge x z y hcell h0 hxy)
        rw [ite_eq_left hcell, h0, mul_zero]
      · rw [ite_eq_right hcell]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hcollapseU : ∀ (x y : V), G.adj x y ≠ 0 →
      (∑ z, if P.cells z = P.cells y then G.adj x z else 0) = G.adj x y := by
    intro x y hxy
    rw [Finset.sum_eq_single y]
    · rw [ite_eq_left rfl]
    · intro z _ hz
      by_cases hcell : P.cells z = P.cells y
      · by_cases h0 : G.adj x z = 0
        · rw [ite_eq_left hcell, h0]
        · exact absurd (hsingleEdge x z y hcell h0 hxy) hz
      · rw [ite_eq_right hcell]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hpoint : ∀ (x y x' y' : V), G.adj x y ≠ 0 → G.adj x' y' ≠ 0 →
      P.cells x = P.cells x' → P.cells y = P.cells y' →
      σ.σ x y = σ.σ x' y' := by
    intro x y x' y' hxy hx'y' hxx' hyy'
    have hP := hpres (P.cells x) (P.cells y) x x' rfl hxx'.symm
    simp only [WeightedGraph.signedBy_adj] at hP
    rw [hcollapse x y hxy] at hP
    rw [show (∑ z, if P.cells z = P.cells y then σ.σ x' z * G.adj x' z else 0)
          = σ.σ x' y' * G.adj x' y' by rw [hyy']; exact hcollapse x' y' hx'y'] at hP
    have hU := P.uniform (P.cells x) (P.cells y) x x' rfl hxx'.symm
    rw [hcollapseU x y hxy] at hU
    rw [show (∑ z, if P.cells z = P.cells y then G.adj x' z else 0)
          = G.adj x' y' by rw [hyy']; exact hcollapseU x' y' hx'y'] at hU
    rw [← hU] at hP
    exact mul_right_cancel₀ hxy hP
  refine ⟨fun i j => if h : ∃ p : V × V,
      P.cells p.1 = i ∧ P.cells p.2 = j ∧ G.adj p.1 p.2 ≠ 0
    then σ.σ (Classical.choose h).1 (Classical.choose h).2 else 1, ?_⟩
  intro x y hxy
  have hex : ∃ p : V × V,
      P.cells p.1 = P.cells x ∧ P.cells p.2 = P.cells y ∧ G.adj p.1 p.2 ≠ 0 :=
    ⟨(x, y), rfl, rfl, hxy⟩
  simp only [dite_eq_left hex]
  obtain ⟨hc1, hc2, hc3⟩ := Classical.choose_spec hex
  exact hpoint x y _ _ hxy hc3 hc1.symm hc2.symm

/-- **Equitable preservation from support cross-constancy** (no `hsingleEdge`
needed): a signing that is cross-constant on the support of `G.adj` preserves
the equitable structure of `(G, P)`. -/
theorem preservesEquitable_of_crossConstantOnSupport
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (σ : ChiralSigning V) (h : σ.CrossConstantOnSupport G P.cells) :
    PreservesEquitable P σ := by
  obtain ⟨τ, hτ⟩ := h
  have key : ∀ (x : V) (j : I),
      (∑ z, if P.cells z = j then (G.signedBy σ).adj x z else 0)
        = τ (P.cells x) j * (∑ z, if P.cells z = j then G.adj x z else 0) := by
    intro x j
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hc : P.cells z = j
    · rw [ite_eq_left hc, ite_eq_left hc, WeightedGraph.signedBy_adj]
      by_cases h0 : G.adj x z = 0
      · rw [h0, mul_zero, mul_zero]
      · rw [hτ x z h0, hc]
    · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]
  intro i j x y hx hy
  rw [key x j, key y j, hx, hy, P.uniform i j x y hx hy]

/-- **Topological protection at the equitable level.**  Under the unique-edge
condition `hsingleEdge` (from each vertex, at most one edge into each cell), a
chiral signing preserves the equitable structure of `(G, P)` **iff** it is
cross-constant on the support of `G.adj`. -/
theorem preservesEquitable_iff_flatOnCells
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (σ : ChiralSigning V)
    (hsingleEdge :
      ∀ (x z z' : V), P.cells z = P.cells z' →
        G.adj x z ≠ 0 → G.adj x z' ≠ 0 → z = z') :
    PreservesEquitable P σ ↔ σ.CrossConstantOnSupport G P.cells :=
  ⟨fun hpres => crossConstant_of_preservesEquitable G P σ hpres hsingleEdge,
   fun h => preservesEquitable_of_crossConstantOnSupport G P σ h⟩

/-- **Phantom-automorphism transport (forward).**  Every cell-preserving
automorphism of `G` transports to an automorphism of `G.signedBy σ` when `σ`
is cross-constant on the support. -/
def WeightedAut.transportSigned
    {V : Type u} [Fintype V] [DecidableEq V] {I : Type v}
    {G : WeightedGraph V} {cells : V → I} {σ : ChiralSigning V}
    (h : σ.CrossConstantOnSupport G cells)
    (φ : WeightedAut G) (hcell : ∀ x, cells (φ.π x) = cells x) :
    WeightedAut (G.signedBy σ) where
  π := φ.π
  preserves := by
    intro x y
    simp only [WeightedGraph.signedBy_adj]
    rw [φ.preserves x y]
    by_cases h0 : G.adj x y = 0
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨τ, hτ⟩ := h
      have hsupp : G.adj (φ.π x) (φ.π y) ≠ 0 := by
        rw [φ.preserves x y]; exact h0
      rw [hτ _ _ hsupp, hτ _ _ h0, hcell x, hcell y]

/-- **Phantom-automorphism transport (backward).**  Every cell-preserving
automorphism of `G.signedBy σ` transports back to an automorphism of `G`. -/
def WeightedAut.transportUnsigned
    {V : Type u} [Fintype V] [DecidableEq V] {I : Type v}
    {G : WeightedGraph V} {cells : V → I} {σ : ChiralSigning V}
    (h : σ.CrossConstantOnSupport G cells)
    (φ : WeightedAut (G.signedBy σ)) (hcell : ∀ x, cells (φ.π x) = cells x) :
    WeightedAut G where
  π := φ.π
  preserves := by
    intro x y
    have hp := φ.preserves x y
    simp only [WeightedGraph.signedBy_adj] at hp
    have hσxy : σ.σ x y ≠ 0 := fun hz => by
      have := σ.unimod x y; rw [hz] at this; simp at this
    have hσπ : σ.σ (φ.π x) (φ.π y) ≠ 0 := fun hz => by
      have := σ.unimod (φ.π x) (φ.π y); rw [hz] at this; simp at this
    by_cases h0 : G.adj x y = 0
    · rw [h0, mul_zero] at hp
      rw [h0]
      exact (mul_eq_zero.mp hp).resolve_left hσπ
    · obtain ⟨τ, hτ⟩ := h
      have hπ0 : G.adj (φ.π x) (φ.π y) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hp
        exact h0 ((mul_eq_zero.mp hp.symm).resolve_left hσxy)
      rw [hτ _ _ hπ0, hτ _ _ h0, hcell x, hcell y] at hp
      have hτ0 : τ (cells x) (cells y) ≠ 0 := by
        rw [← hτ x y h0]; exact hσxy
      exact mul_left_cancel₀ hτ0 hp

/-! ### Flatness alone does not preserve phantom symmetry

A flat signing can **create** automorphisms: the weighted `4`-cycle
`0 — 1 — 2 — 3 — 0` with edge weights `1, 1, -1, 1` and the discrete partition
is phantom-symmetric, whereas flipping the `{2, 3}` edge by `-1` yields the
vertex-transitive uniform `4`-cycle and destroys phantom symmetry. -/

namespace FlatNotSufficient

/-- The weighted `4`-cycle `0 — 1 — 2 — 3 — 0` with weights `1, 1, -1, 1`. -/
def cexAdj : Matrix (Fin 4) (Fin 4) ℂ := fun x y =>
  if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then -1
  else if y = x + 1 ∨ x = y + 1 then 1
  else 0

/-- The counterexample host graph: real symmetric, loopless. -/
def cexGraph : WeightedGraph (Fin 4) where
  adj := cexAdj
  herm := by
    refine Matrix.IsHermitian.ext ?_
    intro i j
    show star (cexAdj j i) = cexAdj i j
    unfold cexAdj
    have h1 : ((j = 2 ∧ i = 3) ∨ (j = 3 ∧ i = 2))
        ↔ ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) := by tauto
    have h2 : (i = j + 1 ∨ j = i + 1) ↔ (j = i + 1 ∨ i = j + 1) := or_comm
    rw [if_congr h1 rfl (if_congr h2 rfl rfl)]
    split_ifs <;> simp
  loopless := by
    intro v
    show cexAdj v v = 0
    unfold cexAdj
    have h1 : ¬((v = 2 ∧ v = 3) ∨ (v = 3 ∧ v = 2)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
    have h2 : ¬(v = v + 1 ∨ v = v + 1) := by
      rw [or_self]
      intro h
      have h0 : v + 0 = v + 1 := by rw [add_zero]; exact h
      exact absurd (add_left_cancel h0) (by decide)
    rw [ite_eq_right h1, ite_eq_right h2]

@[simp] theorem cexGraph_adj : cexGraph.adj = cexAdj := rfl

/-- The discrete partition: every vertex is its own cell. -/
def cexPartition : EquitablePartition cexGraph (Fin 4) where
  cells := id
  uniform := by
    intro i j x y hx hy
    obtain rfl : x = y := by
      rw [show x = i from hx, show y = i from hy]
    rfl

/-- The signing flipping the `{2, 3}` edge: `σ 2 3 = σ 3 2 = -1`, all other
phases `1`. -/
def cexSigning : ChiralSigning (Fin 4) where
  σ x y := if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then -1 else 1
  unimod x y := by split_ifs <;> simp
  herm x y := by
    have h1 : ((y = 2 ∧ x = 3) ∨ (y = 3 ∧ x = 2))
        ↔ ((x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := by tauto
    rw [if_congr h1 rfl rfl]
    split_ifs <;> simp
  diag x := by
    have h1 : ¬((x = 2 ∧ x = 3) ∨ (x = 3 ∧ x = 2)) := by
      rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact absurd h (by decide)
    rw [ite_eq_right h1]

@[simp] theorem cexSigning_σ (x y : Fin 4) :
    cexSigning.σ x y
      = if (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) then -1 else 1 := rfl

/-- The uniform `4`-cycle: what `cexGraph` becomes after the signing. -/
def c4Adj : Matrix (Fin 4) (Fin 4) ℂ := fun x y =>
  if y = x + 1 ∨ x = y + 1 then 1 else 0

theorem cex_signed_adj : (cexGraph.signedBy cexSigning).adj = c4Adj := by
  funext x y
  rw [WeightedGraph.signedBy_adj, cexGraph_adj, cexSigning_σ]
  show _ = c4Adj x y
  unfold cexAdj c4Adj
  by_cases h1 : (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
  · rw [ite_eq_left h1, ite_eq_left h1]
    have hcyc : y = x + 1 ∨ x = y + 1 := by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; decide
      · right; decide
    rw [ite_eq_left hcyc]
    norm_num
  · rw [ite_eq_right h1, ite_eq_right h1, one_mul]

/-- Rotation by `k` is an automorphism of the signed graph. -/
def rot (k : Fin 4) : WeightedAut (cexGraph.signedBy cexSigning) where
  π := Equiv.addRight k
  preserves := by
    intro x y
    rw [cex_signed_adj]
    simp only [Equiv.coe_addRight]
    show c4Adj (x + k) (y + k) = c4Adj x y
    unfold c4Adj
    have h1 : (y + k = x + k + 1) ↔ (y = x + 1) := by
      rw [add_right_comm x k 1]
      exact add_left_inj k
    have h2 : (x + k = y + k + 1) ↔ (x = y + 1) := by
      rw [add_right_comm y k 1]
      exact add_left_inj k
    rw [if_congr (or_congr h1 h2) rfl rfl]

/-- `(cexGraph, cexPartition)` is phantom-symmetric: no automorphism sends
`0` to `2`. -/
theorem cex_phantomSymmetric : IsPhantomSymmetric cexGraph cexPartition := by
  refine ⟨0, 2, by decide, ?_⟩
  intro φ x hx h2
  obtain rfl : x = 0 := hx
  have hπ0 : φ.π 0 = 2 := h2
  have honly : ∀ w : Fin 4, cexAdj 2 w = 1 → w = 1 := by
    intro w hw
    unfold cexAdj at hw
    by_cases h1 : ((2 : Fin 4) = 2 ∧ w = 3) ∨ ((2 : Fin 4) = 3 ∧ w = 2)
    · rw [ite_eq_left h1] at hw
      exact absurd hw (by norm_num)
    · rw [ite_eq_right h1] at hw
      by_cases h2 : w = 2 + 1 ∨ (2 : Fin 4) = w + 1
      · rcases h2 with h3 | h21
        · exact absurd (Or.inl ⟨rfl, by rw [h3]; decide⟩) h1
        · have hw1 : w + 1 = 1 + 1 := by rw [← h21]; decide
          exact (add_left_inj 1).mp hw1
      · rw [ite_eq_right h2] at hw
        exact absurd hw (by norm_num)
  have hadj01 : cexAdj 0 1 = 1 := by
    unfold cexAdj
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  have hadj03 : cexAdj 0 3 = 1 := by
    unfold cexAdj
    rw [ite_eq_right (by decide), ite_eq_left (by decide)]
  have h1 : φ.π 1 = 1 := by
    have h := φ.preserves 0 1
    rw [cexGraph_adj, hπ0, hadj01] at h
    exact honly _ h
  have h3 : φ.π 3 = 1 := by
    have h := φ.preserves 0 3
    rw [cexGraph_adj, hπ0, hadj03] at h
    exact honly _ h
  have : (1 : Fin 4) = 3 := φ.π.injective (h1.trans h3.symm)
  exact absurd this (by decide)

/-- `cexSigning` is cross-constant on the support. -/
theorem cex_crossConstantOnSupport :
    cexSigning.CrossConstantOnSupport cexGraph cexPartition.cells :=
  ⟨cexSigning.σ, fun _ _ _ => rfl⟩

/-- The signing **destroys** the phantom symmetry. -/
theorem cex_not_preserves :
    ¬ PreservesPhantomSymmetry cexPartition cexSigning := by
  rintro ⟨_, i, j, _, hall⟩
  have hπ : (rot (j - i)).π i = j := by
    have hcoe : (rot (j - i)).π i = i + (j - i) := rfl
    rw [hcoe, add_comm]
    exact sub_add_cancel j i
  exact hall (rot (j - i)) i rfl hπ

/-- **Flatness does not imply phantom-symmetry preservation.** -/
theorem flatOnCells_not_sufficient :
    ∃ (G : WeightedGraph (Fin 4)) (P : EquitablePartition G (Fin 4))
      (σ : ChiralSigning (Fin 4)),
      IsPhantomSymmetric G P ∧
      (∀ x z z' : Fin 4, P.cells z = P.cells z' →
        G.adj x z ≠ 0 → G.adj x z' ≠ 0 → z = z') ∧
      σ.CrossConstantOnSupport G P.cells ∧
      ¬ PreservesPhantomSymmetry P σ :=
  ⟨cexGraph, cexPartition, cexSigning, cex_phantomSymmetric,
    fun _ _ _ h _ _ => h, cex_crossConstantOnSupport, cex_not_preserves⟩

end FlatNotSufficient

/-- **Headline theorem.**  Under the unique-edge condition `hsingleEdge`, a
chiral signing preserves the phantom symmetry of `(G, P)` **iff** it is a flat
U(1) connection on cells (`CrossConstantOnSupport`) *and* the signed graph is
still phantom-symmetric on the same cells. -/
theorem phantomSymmetry_iff_flatOnCells
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (σ : ChiralSigning V)
    (hsingleEdge :
      ∀ (x z z' : V), P.cells z = P.cells z' →
        G.adj x z ≠ 0 → G.adj x z' ≠ 0 → z = z') :
    PreservesPhantomSymmetry P σ ↔
      ∃ h : σ.CrossConstantOnSupport G P.cells,
        IsPhantomSymmetric (G.signedBy σ)
          { cells := P.cells
            uniform := fun i j x y hx hy =>
              preservesEquitable_of_crossConstantOnSupport G P σ h i j x y hx hy } := by
  constructor
  · rintro ⟨heq, hsym⟩
    exact ⟨crossConstant_of_preservesEquitable G P σ heq hsingleEdge, hsym⟩
  · rintro ⟨h, hsym⟩
    exact ⟨preservesEquitable_of_crossConstantOnSupport G P σ h, hsym⟩

end TopologicalProtection
end Graphplay
