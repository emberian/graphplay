/-
Graphplay/Relational.lean

Tower 1.5: the relational / CSP / higher-arity layer.

This file generalizes the binary `SimpleGraph` and `PullbackGraph` /
`MultiPullbackGraph` constructions from `Graphplay.Basic` to arbitrary
relational signatures.  The two main reasons this tower exists:

* Tower 1 (combinatorial graphs) and Tower 2 (`WeightedGraph` plus the
  spectral / equitable-partition theory) both want a notion of
  "engineered higher-arity coincidences" — equitable partitions of
  k-uniform hypergraphs, CSP templates over relational vocabularies,
  and so on.  These do not fit comfortably in the binary `SimpleGraph`
  shape used in `Basic.lean`.

* Tower 3 (quantum / operator-system graphs, in
  `Graphplay/QuantumGraph.lean`) introduces "non-classical" variants
  (Lovász θ, quantum chromatic number) which are naturally indexed by
  the same relational templates.  Re-using the signature mechanism
  here is what lets the spectral lifting of Tower 2 actually carry to
  the quantum side.

The layer is used by the hypergraph walks of `Frontier/HypergraphPST.lean`
and the CSP / nonlocal-game development of `QuantumCSP.lean`.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Graphplay.Weighted
import Graphplay.Equitable

universe u v w

namespace Graphplay

/-! ### Signatures and relational structures -/

/-- A relational signature: a type of symbols together with an arity
for each.  Examples:

* `Signature.graph` below — one symbol of arity 2.
* `Signature.kUniform k` — one symbol of arity `k`, used for
  k-uniform hypergraphs.
* `Signature.csp T` — one symbol of arity 2 valued in a template type,
  used for CSP encodings.
-/
structure Signature where
  symbols : Type u
  arity   : symbols → ℕ

/-- A relational structure over signature `σ` on the carrier `V`.  For
each relation symbol `s`, we get a predicate on `σ.arity s`-tuples of
vertices. -/
structure RelStructure (σ : Signature.{u}) (V : Type v) where
  rel : ∀ s : σ.symbols, (Fin (σ.arity s) → V) → Prop

namespace Signature

/-- The signature of plain undirected graphs: one binary relation
symbol.  Specialising `RelStructure` at this signature recovers
`SimpleGraph V` up to (un)imposing the symmetry / irreflexivity laws
externally. -/
def graph : Signature where
  symbols := Unit
  arity   := fun _ => 2

/-- The signature of k-uniform directed hyperedges: one relation
symbol of arity `k`.  Symmetry / "unordered" semantics is, again,
imposed externally as an extra predicate on the relation. -/
def kUniform (k : ℕ) : Signature where
  symbols := Unit
  arity   := fun _ => k

/-- The signature of "labeled binary relations valued in a template
type" — used by CSPs over a fixed template, in the standard textbook
sense: one binary relation symbol per template-edge type. -/
def csp (T : Type u) : Signature where
  symbols := T
  arity   := fun _ => 2

end Signature

namespace RelStructure

/-- A homomorphism of relational structures over the same signature is
a vertex map that preserves every relation. -/
structure Hom {σ : Signature.{u}} {V : Type v} {W : Type w}
    (A : RelStructure σ V) (B : RelStructure σ W) where
  toFun : V → W
  map_rel : ∀ s : σ.symbols, ∀ f : Fin (σ.arity s) → V,
            A.rel s f → B.rel s (toFun ∘ f)

instance {σ : Signature} {V : Type v} {W : Type w}
    {A : RelStructure σ V} {B : RelStructure σ W} :
    CoeFun (Hom A B) (fun _ => V → W) where
  coe f := f.toFun

@[ext]
theorem Hom.ext {σ : Signature} {V : Type v} {W : Type w}
    {A : RelStructure σ V} {B : RelStructure σ W}
    {f g : Hom A B} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      have : f = g := funext h
      cases this
      rfl

/-- The identity homomorphism. -/
def Hom.id {σ : Signature} {V : Type v} (A : RelStructure σ V) : Hom A A where
  toFun := fun x => x
  map_rel := fun _ _ h => by
    -- `toFun ∘ f = f` for `toFun = id`
    exact h

/-- Composition of relational homomorphisms. -/
def Hom.comp {σ : Signature} {V : Type v} {W : Type w} {X : Type _}
    {A : RelStructure σ V} {B : RelStructure σ W} {C : RelStructure σ X}
    (f : Hom A B) (g : Hom B C) : Hom A C where
  toFun := fun x => g (f x)
  map_rel := fun s tup h => by
    have h1 := f.map_rel s tup h
    have h2 := g.map_rel s (f.toFun ∘ tup) h1
    -- `g.toFun ∘ (f.toFun ∘ tup) = (fun x => g (f x)) ∘ tup`
    exact h2

/-- The empty / zero relational structure: every relation is empty. -/
def empty (σ : Signature) (V : Type v) : RelStructure σ V where
  rel _ _ := False

/-- The maximal relational structure: every relation holds on every
tuple. -/
def complete (σ : Signature) (V : Type v) : RelStructure σ V where
  rel _ _ := True

end RelStructure

/-! ### k-ary pullback

Generalizes `PullbackGraph` from `Graphplay.Basic`.  Given a labeling
`label : V → T` and a "template" relational structure on `T`, the
pullback is the relational structure on `V` whose tuples are exactly
those tuples whose images under `label` were already in the template
relation.  This is the *greatest* relational structure on `V` for
which `label` is a homomorphism into the template. -/

namespace RelPullback

variable {σ : Signature} {V : Type v} {T : Type w}

/-- Pull back a relational template along a vertex labeling. -/
def _root_.Graphplay.RelPullback (Q : RelStructure σ T) (label : V → T) :
    RelStructure σ V where
  rel s f := Q.rel s (label ∘ f)

/-- The labeling map, regarded as a homomorphism from the pullback
into the template. -/
def labeling (Q : RelStructure σ T) (label : V → T) :
    RelStructure.Hom (RelPullback Q label) Q where
  toFun := label
  map_rel := fun _ _ h => by
    -- `label ∘ tup` is exactly the witness in the pullback definition.
    exact h

theorem rel_iff (Q : RelStructure σ T) (label : V → T)
    (s : σ.symbols) (f : Fin (σ.arity s) → V) :
    (RelPullback Q label).rel s f ↔ Q.rel s (label ∘ f) :=
  Iff.rfl

/-- A relational analogue of `SpanningSubgraph`: a "containment" of
two relational structures on the same vertex set, holding pointwise
for every relation symbol and every tuple. -/
def Subrel {σ : Signature} {V : Type v}
    (A B : RelStructure σ V) : Prop :=
  ∀ s : σ.symbols, ∀ f : Fin (σ.arity s) → V, A.rel s f → B.rel s f

/-- **Universal property of the k-ary pullback.**  Any relational
structure on `V` whose chosen labeling map is a homomorphism into the
template `Q` is a sub-structure of the pullback.  This is the precise
sense in which `RelPullback Q label` is the *greatest* such structure. -/
theorem greatest (Q : RelStructure σ T) (label : V → T)
    {A : RelStructure σ V} (hlabel : RelStructure.Hom A Q)
    (hsame : ∀ x, hlabel x = label x) :
    Subrel A (RelPullback Q label) := by
  intro s tup hAtup
  -- `A.rel s tup ⇒ Q.rel s (hlabel.toFun ∘ tup) = Q.rel s (label ∘ tup)`.
  have h := hlabel.map_rel s tup hAtup
  -- Rewrite `hlabel.toFun ∘ tup` as `label ∘ tup` pointwise.
  have : (fun i => hlabel.toFun (tup i)) = (fun i => label (tup i)) := by
    funext i
    exact hsame (tup i)
  -- conclude
  -- `(RelPullback Q label).rel s tup` unfolds to `Q.rel s (label ∘ tup)`.
  change Q.rel s (label ∘ tup)
  -- Massage `h` through the pointwise equality.
  -- `h : Q.rel s (hlabel.toFun ∘ tup)` and we want `Q.rel s (label ∘ tup)`.
  have hcomp : (hlabel.toFun ∘ tup) = (label ∘ tup) := this
  rwa [hcomp] at h

/-! #### `Subrel` is a preorder, with `empty`/`complete` as bottom/top.

These are the order-theoretic bookkeeping facts for the containment relation
`Subrel`: `Subrel` is reflexive and transitive, `empty` is below every
structure, and `complete` is above every structure. -/

/-- `Subrel` is reflexive. -/
theorem Subrel.refl {σ : Signature} {V : Type v} (A : RelStructure σ V) :
    Subrel A A := fun _ _ h => h

/-- `Subrel` is transitive. -/
theorem Subrel.trans {σ : Signature} {V : Type v}
    {A B C : RelStructure σ V} (hAB : Subrel A B) (hBC : Subrel B C) :
    Subrel A C := fun s f h => hBC s f (hAB s f h)

/-- The empty structure is below every structure (it is the `Subrel`-bottom):
its relations never hold, so the implication is vacuous. -/
theorem empty_Subrel {σ : Signature} {V : Type v} (A : RelStructure σ V) :
    Subrel (RelStructure.empty σ V) A := fun _ _ h => (h : False).elim

/-- Every structure is below the complete structure (it is the `Subrel`-top):
the complete structure's relations always hold. -/
theorem Subrel_complete {σ : Signature} {V : Type v} (A : RelStructure σ V) :
    Subrel A (RelStructure.complete σ V) := fun _ _ _ => trivial

/-- `Subrel` is antisymmetric: mutual containment forces equality of the
relation predicates, hence (by structure η) equality of the structures.
This makes `Subrel` a genuine partial order on relational structures. -/
theorem Subrel.antisymm {σ : Signature} {V : Type v}
    {A B : RelStructure σ V} (hAB : Subrel A B) (hBA : Subrel B A) :
    A = B := by
  cases A with
  | mk relA =>
    cases B with
    | mk relB =>
      congr 1
      funext s f
      exact propext ⟨hAB s f, hBA s f⟩

end RelPullback

/-! ### Multi-pullback

The relational analogue of `MultiPullbackGraph` from `Basic.lean`: a
heterogeneous family of templates `Q a` over (possibly distinct)
target carriers `T a`, each with its own labeling map.  A tuple
satisfies the multi-pullback relation iff every template-and-labeling
witness it. -/

namespace RelMultiPullback

variable {A : Type u} {σ : Signature} {V : Type v}
  {T : A → Type w}

/-- The multi-pullback of a family of relational templates against a
common base `V` and a heterogeneous family of labelings. -/
def _root_.Graphplay.RelMultiPullback
    [Inhabited A]
    (Q : ∀ a, RelStructure σ (T a))
    (label : ∀ a, V → T a) : RelStructure σ V where
  rel s f := ∀ a, (Q a).rel s (label a ∘ f)

theorem rel_iff [Inhabited A]
    (Q : ∀ a, RelStructure σ (T a))
    (label : ∀ a, V → T a)
    (s : σ.symbols) (f : Fin (σ.arity s) → V) :
    (RelMultiPullback Q label).rel s f
      ↔ ∀ a, (Q a).rel s (label a ∘ f) :=
  Iff.rfl

/-- Each component labeling, viewed as a homomorphism from the
multi-pullback into the corresponding template. -/
def labelingAt [Inhabited A]
    (Q : ∀ a, RelStructure σ (T a))
    (label : ∀ a, V → T a) (a : A) :
    RelStructure.Hom (RelMultiPullback Q label) (Q a) where
  toFun := label a
  map_rel := fun s tup h => by
    -- direct unfolding
    have := h a
    simpa using this

/-- Universal property: the multi-pullback is the greatest relational
structure on `V` for which *every* labeling component is a
homomorphism into the matching template. -/
theorem greatest [Inhabited A]
    (Q : ∀ a, RelStructure σ (T a))
    (label : ∀ a, V → T a)
    {B : RelStructure σ V}
    (hlabel : ∀ a, RelStructure.Hom B (Q a))
    (hsame : ∀ a x, hlabel a x = label a x) :
    RelPullback.Subrel B (RelMultiPullback Q label) := by
  intro s tup hBtup a
  have h := (hlabel a).map_rel s tup hBtup
  -- rewrite `hlabel a` as `label a` pointwise; bookkeeping only
  have hcomp : ((hlabel a).toFun ∘ tup) = (label a ∘ tup) := by
    funext i
    exact hsame a (tup i)
  rwa [hcomp] at h

end RelMultiPullback

/-! ### Equitable partitions for relational structures

Generalizes Tower-2's binary `EquitablePartition` (anchor: a partition
of vertices into cells such that for any vertex `v` in cell `i`, the
*count* of neighbours of `v` lying in cell `j` is a function of `(i,j)`
only).

For a relational structure of arity `k`, the right generalization is
this: fix a relation symbol `s`, a "tuple of cell labels"
`idx : Fin k → I`, and choose one position `pos : Fin k` to be the
"anchor".  Then for every vertex `v` in cell `idx pos`, the number of
extensions of `v` to a related `k`-tuple whose other positions land in
the prescribed cells `idx` is independent of the choice of `v` within
its cell.

When `k = 2` and we pick `pos = 0`, this exactly recovers the binary
equitable-partition condition.

We package this as a `Prop`-valued condition first, then bundle it. -/

namespace RelEquitablePartition

open Classical in
/-- The extensions of `v`: the tuples `f` satisfying the relation `s`, with
prescribed cell labels (`cells (f i) = idx i` for every position `i`), and with
the `pos`-th vertex pinned to `v`. -/
noncomputable def extSet {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {I : Type w} [DecidableEq I]
    (A : RelStructure σ V) (cells : V → I)
    (s : σ.symbols)
    (idx : Fin (σ.arity s) → I)
    (pos : Fin (σ.arity s))
    (v : V) : Finset (Fin (σ.arity s) → V) :=
  Finset.univ.filter (fun f : Fin (σ.arity s) → V =>
    f pos = v ∧ (∀ i, cells (f i) = idx i) ∧ A.rel s f)

open Classical in
theorem mem_extSet {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {I : Type w} [DecidableEq I]
    {A : RelStructure σ V} {cells : V → I} {s : σ.symbols}
    {idx : Fin (σ.arity s) → I} {pos : Fin (σ.arity s)} {v : V}
    {f : Fin (σ.arity s) → V} :
    f ∈ extSet A cells s idx pos v
      ↔ f pos = v ∧ (∀ i, cells (f i) = idx i) ∧ A.rel s f := by
  unfold extSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- For a relational structure `A` on a finite type `V` with a cell map
`cells : V → I`, the number of tuples `f` satisfying the relation `s`, with
prescribed cell labels (`cells (f i) = idx i` for every position `i`), and with
the `pos`-th vertex pinned to `v`:

    #{ f | f pos = v ∧ (∀ i, cells (f i) = idx i) ∧ A.rel s f }.

This is the count that has to be cell-uniform for an equitable partition. -/
noncomputable def countExt {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {I : Type w} [DecidableEq I]
    (A : RelStructure σ V) (cells : V → I)
    (s : σ.symbols)
    (idx : Fin (σ.arity s) → I)
    (pos : Fin (σ.arity s))
    (v : V) : ℕ :=
  (extSet A cells s idx pos v).card

/-- The count vanishes unless the pinned vertex lies in the cell prescribed for
its position. -/
theorem countExt_eq_zero_of_ne {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {I : Type w} [DecidableEq I]
    (A : RelStructure σ V) (cells : V → I) (s : σ.symbols)
    (idx : Fin (σ.arity s) → I) (pos : Fin (σ.arity s)) (v : V)
    (h : cells v ≠ idx pos) :
    countExt A cells s idx pos v = 0 := by
  unfold countExt
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
  obtain ⟨hf0, hc, -⟩ := mem_extSet.mp hf
  apply h
  rw [← hf0]
  exact hc pos

open Classical in
/-- The `s`-tuples through `v` at position `pos`. -/
noncomputable def posSet {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (s : σ.symbols) (pos : Fin (σ.arity s)) (v : V) :
    Finset (Fin (σ.arity s) → V) :=
  Finset.univ.filter (fun f : Fin (σ.arity s) → V => f pos = v ∧ A.rel s f)

open Classical in
theorem mem_posSet {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {A : RelStructure σ V} {s : σ.symbols} {pos : Fin (σ.arity s)} {v : V}
    {f : Fin (σ.arity s) → V} :
    f ∈ posSet A s pos v ↔ f pos = v ∧ A.rel s f := by
  unfold posSet
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

/-- The number of `s`-tuples through `v` at position `pos`. -/
noncomputable def posDegree {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (s : σ.symbols) (pos : Fin (σ.arity s)) (v : V) : ℕ :=
  (posSet A s pos v).card

/-- With a single cell the cell constraints are void and `countExt` is the
positional degree. -/
theorem countExt_unit {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (cells : V → Unit) (s : σ.symbols)
    (idx : Fin (σ.arity s) → Unit) (pos : Fin (σ.arity s)) (v : V) :
    countExt A cells s idx pos v = posDegree A s pos v := by
  unfold countExt posDegree
  congr 1
  ext f
  rw [mem_extSet, mem_posSet]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun _ => rfl, h.2⟩⟩

end RelEquitablePartition

/-- A higher-arity equitable partition of a relational structure.

Concretely: for each relation symbol `s`, for each cell-index tuple
`idx : Fin (arity s) → I`, and for each "anchor position"
`pos : Fin (arity s)`, the number of tuples satisfying the relation
and matching the prescribed cells, with the `pos`-th vertex fixed to a
given `v`, depends only on `v`'s cell — not on `v` itself.

This is the "tuple-type-counts are constant" form: each tuple has a
"type" given by `(s, idx)`, and within a fixed type the local counts
indexed by any anchor are cell-uniform. -/
structure RelEquitablePartition
    {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (I : Type w) [DecidableEq I] where
  /-- The partition: which cell each vertex lives in. -/
  cells : V → I
  /-- Uniformity of relation counts within each cell type. -/
  uniform :
    ∀ s : σ.symbols, ∀ idx : Fin (σ.arity s) → I,
    ∀ pos : Fin (σ.arity s),
    ∀ v w : V, cells v = cells w → cells v = idx pos →
      RelEquitablePartition.countExt A cells s idx pos v
        = RelEquitablePartition.countExt A cells s idx pos w

namespace RelEquitablePartition

/-- Two vertices in the same cell have equal extension counts for every tuple
type and anchor position. -/
theorem countExt_eq
    {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {A : RelStructure σ V} {I : Type w} [DecidableEq I]
    (π : RelEquitablePartition A I) (s : σ.symbols)
    (idx : Fin (σ.arity s) → I) (pos : Fin (σ.arity s)) {v w : V}
    (h : π.cells v = π.cells w) :
    countExt A π.cells s idx pos v = countExt A π.cells s idx pos w := by
  by_cases hv : π.cells v = idx pos
  · exact π.uniform s idx pos v w h hv
  · rw [countExt_eq_zero_of_ne A π.cells s idx pos v hv,
      countExt_eq_zero_of_ne A π.cells s idx pos w (fun hw => hv (h.trans hw))]

/-- The finest partition: every vertex is its own cell.  Equitable for any
relational structure, since two vertices in the same cell coincide. -/
def discrete
    {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) :
    RelEquitablePartition A V where
  cells := fun v => v
  uniform := by
    intro s idx pos v w hvw _
    cases hvw
    rfl

/-- The coarsest partition: a single cell.  It is equitable exactly when the
structure is regular at every position, i.e. `posDegree A s pos` is constant;
`arrow_isEmpty_relEquitablePartition_unit` shows the hypothesis cannot be
dropped. -/
def indiscrete
    {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V)
    (hreg : ∀ (s : σ.symbols) (pos : Fin (σ.arity s)) (v w : V),
      posDegree A s pos v = posDegree A s pos w) :
    RelEquitablePartition A Unit where
  cells := fun _ => ()
  uniform := by
    intro s idx pos v w _ _
    rw [countExt_unit, countExt_unit]
    exact hreg s pos v w

/-- A one-cell equitable partition forces positional regularity. -/
theorem posDegree_eq_of_unit
    {σ : Signature} {V : Type v} [Fintype V] [DecidableEq V]
    {A : RelStructure σ V} (π : RelEquitablePartition A Unit)
    (s : σ.symbols) (pos : Fin (σ.arity s)) (v w : V) :
    posDegree A s pos v = posDegree A s pos w := by
  rw [← countExt_unit A π.cells s (fun _ => ()) pos v,
    ← countExt_unit A π.cells s (fun _ => ()) pos w]
  exact π.countExt_eq s _ pos rfl

/-- The one-arrow digraph `0 → 1` on `Fin 2`. -/
def arrow : RelStructure Signature.graph (Fin 2) where
  rel := fun (_ : Unit) (f : Fin 2 → Fin 2) => f 0 = 0 ∧ f 1 = 1

/-- The one-cell partition of the arrow `0 → 1` is not equitable: the source has
one out-neighbour and the target has none. -/
theorem arrow_isEmpty_relEquitablePartition_unit :
    IsEmpty (RelEquitablePartition arrow Unit) := by
  refine ⟨fun π => ?_⟩
  have h := posDegree_eq_of_unit π () (0 : Fin 2) 0 1
  have h1 : posDegree arrow () (0 : Fin 2) 1 = 0 := by
    unfold posDegree
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun f hf => ?_)
    obtain ⟨hf0, hr, -⟩ := mem_posSet.mp hf
    exact absurd (hf0.symm.trans hr) (by decide)
  have h0 : 0 < posDegree arrow () (0 : Fin 2) 0 := by
    unfold posDegree
    exact Finset.card_pos.mpr
      ⟨![0, 1], mem_posSet.mpr ⟨rfl, rfl, rfl⟩⟩
  omega

end RelEquitablePartition

/-! ### Tower-2 bridge: hypergraph Laplacians

Given a `k`-uniform hypergraph with hyperedges enumerated by `edge : E → Fin k → V`,
the complex incidence matrix `B : Matrix V E ℂ` has entries built from the roots
of unity `exp (2π i · (position in edge) / k)`, and the *hypergraph Laplacian* is

    L := D - B Bᴴ

where `D` is the diagonal of `B Bᴴ`.  It is Hermitian with zero diagonal, hence a
`WeightedGraph`.  When `edge` enumerates the hyperedges of a simple hypergraph
`H` without repetition, every `RelEquitablePartition` of `H` is an
`EquitablePartition` of `L` (`equitable_partition_lifts`), so the quotient
theory of Tower 2 applies to hypergraph spectra. -/

namespace Hypergraph

variable (k : ℕ) (V : Type u) [Fintype V] [DecidableEq V]

/-- The type of `k`-uniform directed hyperedges on `V`, as a relational
structure: one relation symbol of arity `k`. -/
abbrev KUniform : Type _ := RelStructure (Signature.kUniform k) V

/-- The position phase `exp (2π i · p / k)`, a `k`-th root of unity. -/
noncomputable def phase (p : Fin k) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p : ℕ) : ℂ) / (k : ℂ))

theorem phase_mul_star (p : Fin k) : phase k p * star (phase k p) = 1 := by
  have h : (2 * Real.pi * Complex.I * ((p : ℕ) : ℂ) / (k : ℂ))
      = ((2 * Real.pi * (p : ℕ) / k : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  unfold phase
  rw [h, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]
  simp

/-- The vertex–edge incidence matrix of the hyperedge family
`edge : E → Fin k → V`: the entry `B v e` is the sum of the phases
`exp (2π i · p / k)` over the positions `p` at which `v` sits in edge `e`.

For hyperedges without repeated vertices the sum has at most one term. -/
noncomputable def incidence
    (E : Type _) [Fintype E] [DecidableEq E]
    (edge : E → (Fin k → V)) :
    Matrix V E ℂ :=
  fun v e => ∑ p : Fin k, if edge e p = v then phase k p else 0

/-- The diagonal degree matrix of a hypergraph: the diagonal of `B Bᴴ`,
`D v v = ∑ e, |B v e|²`. -/
noncomputable def degreeMatrix
    (E : Type _) [Fintype E] [DecidableEq E]
    (edge : E → (Fin k → V)) :
    Matrix V V ℂ :=
  Matrix.diagonal (fun v =>
    ((incidence k V E edge) * (incidence k V E edge).conjTranspose) v v)

/-- The hypergraph Laplacian `L = D - B Bᴴ` as a `WeightedGraph`.  It is
Hermitian because `B Bᴴ` is and its diagonal is real, and it has zero diagonal
because `D` is the diagonal of `B Bᴴ`. -/
noncomputable def laplacian
    (E : Type _) [Fintype E] [DecidableEq E]
    (edge : E → (Fin k → V)) :
    WeightedGraph V where
  adj := degreeMatrix k V E edge -
         (incidence k V E edge) * (incidence k V E edge).conjTranspose
  herm := by
    have hB : ((incidence k V E edge) * (incidence k V E edge).conjTranspose).IsHermitian :=
      Matrix.isHermitian_mul_conjTranspose_self _
    refine Matrix.IsHermitian.sub ?_ hB
    unfold degreeMatrix
    rw [Matrix.isHermitian_diagonal_iff]
    intro v
    exact hB.apply v v
  loopless := by
    intro v
    rw [Matrix.sub_apply]
    unfold degreeMatrix
    rw [Matrix.diagonal_apply_eq, sub_self]

/-- `edge` enumerates the hyperedges of `H` without repetition. -/
structure IsEdgeEnumeration (H : KUniform k V) {E : Type v} (edge : E → (Fin k → V)) :
    Prop where
  /-- Distinct indices give distinct hyperedges. -/
  injective : Function.Injective edge
  /-- The enumerated tuples are exactly the related ones. -/
  rel_iff : ∀ f : Fin k → V, H.rel () f ↔ ∃ e, edge e = f

section Lift

variable {k} {V}
variable {E : Type v} [Fintype E] [DecidableEq E] (edge : E → (Fin k → V))
variable {I : Type w} [Fintype I] [DecidableEq I]

omit [DecidableEq E] [Fintype I] in
/-- For an edge enumeration, the number of hyperedges through `x` at position
`p` with cell pattern `c` is the relational extension count. -/
theorem card_edge_filter_eq_countExt {H : KUniform k V}
    (henum : IsEdgeEnumeration k V H edge) (cells : V → I)
    (c : Fin k → I) (p : Fin k) (x : V) :
    (Finset.univ.filter
        (fun e : E => edge e p = x ∧ (fun q => cells (edge e q)) = c)).card
      = RelEquitablePartition.countExt H cells () c p x := by
  unfold RelEquitablePartition.countExt
  apply Finset.card_bij (fun e _ => edge e)
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    exact RelEquitablePartition.mem_extSet.mpr ⟨he'.1, fun i => congrFun he'.2 i,
      (henum.rel_iff _).mpr ⟨e, rfl⟩⟩
  · intro a _ b _ h
    exact henum.injective h
  · intro (f : Fin k → V) hf
    have hf' := RelEquitablePartition.mem_extSet.mp hf
    obtain ⟨e, rfl⟩ := (henum.rel_iff f).mp hf'.2.2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'.1, funext hf'.2.1⟩, rfl⟩

omit [DecidableEq E] in
/-- **Positional sums are cell-uniform.**  For a relational equitable partition
`π` of an enumerated hypergraph and any weight `F` of the cell pattern of an
edge, the `F`-weighted number of hyperedges through `x` at position `p` depends
only on the cell of `x`. -/
theorem sum_edge_pos_eq {H : KUniform k V}
    (henum : IsEdgeEnumeration k V H edge) (π : RelEquitablePartition H I)
    {M : Type*} [AddCommMonoid M] (F : (Fin k → I) → M) (p : Fin k) {x y : V}
    (hxy : π.cells x = π.cells y) :
    (∑ e, if edge e p = x then F (fun q => π.cells (edge e q)) else 0)
      = ∑ e, if edge e p = y then F (fun q => π.cells (edge e q)) else 0 := by
  have key : ∀ z : V,
      (∑ e, if edge e p = z then F (fun q => π.cells (edge e q)) else 0)
        = ∑ c : Fin k → I, (RelEquitablePartition.countExt H π.cells () c p z) • F c := by
    intro z
    refine (Finset.sum_fiberwise Finset.univ (fun e => (fun q => π.cells (edge e q)))
      (fun e => if edge e p = z then F (fun q => π.cells (edge e q)) else 0)).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← card_edge_filter_eq_countExt edge henum π.cells c p z, ← Finset.sum_const,
      Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : (fun q => π.cells (edge e q)) = c
    · subst h1
      by_cases h2 : edge e p = z <;> simp [h2]
    · simp [h1]
  rw [key x, key y]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [π.countExt_eq () c p hxy]

omit [Fintype I] in
/-- Summing a column of the incidence matrix over a cell collects the phases of
the positions landing in that cell. -/
theorem sum_cell_incidence (cells : V → I) (j : I) (e : E) :
    (∑ z, if cells z = j then incidence k V E edge z e else 0)
      = ∑ p : Fin k, if cells (edge e p) = j then phase k p else 0 := by
  unfold incidence
  calc (∑ z, if cells z = j then (∑ p : Fin k, if edge e p = z then phase k p else 0) else 0)
      = ∑ z, ∑ p : Fin k, if cells z = j then (if edge e p = z then phase k p else 0) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp
    _ = ∑ p : Fin k, ∑ z, if cells z = j then (if edge e p = z then phase k p else 0) else 0 :=
        Finset.sum_comm
    _ = ∑ p : Fin k, if cells (edge e p) = j then phase k p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single (edge e p)]
        · simp
        · intro z _ hz
          simp [Ne.symm hz]
        · intro h
          exact absurd (Finset.mem_univ _) h

omit [Fintype I] in
/-- The row sum of the Laplacian from `x` into the cell `j`. -/
theorem laplacian_row_sum (cells : V → I) (j : I) (x : V) :
    (∑ z, if cells z = j then (laplacian k V E edge).adj x z else 0)
      = (if cells x = j then
            ((incidence k V E edge) * (incidence k V E edge).conjTranspose) x x else 0)
        - ∑ e, incidence k V E edge x e *
            star (∑ p : Fin k, if cells (edge e p) = j then phase k p else 0) := by
  show (∑ z, if cells z = j then
      (degreeMatrix k V E edge
        - (incidence k V E edge) * (incidence k V E edge).conjTranspose) x z else 0) = _
  have h1 : ∀ z, (if cells z = j then
      (degreeMatrix k V E edge
        - (incidence k V E edge) * (incidence k V E edge).conjTranspose) x z else 0)
      = (if cells z = j then degreeMatrix k V E edge x z else 0)
        - (if cells z = j then
            ((incidence k V E edge) * (incidence k V E edge).conjTranspose) x z else 0) := by
    intro z
    rw [Matrix.sub_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_sub_distrib]
  congr 1
  · unfold degreeMatrix
    rw [Finset.sum_eq_single x]
    · rw [Matrix.diagonal_apply_eq]
    · intro z _ hz
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hz)]
      simp
    · intro h
      exact absurd (Finset.mem_univ _) h
  · calc (∑ z, if cells z = j then
            ((incidence k V E edge) * (incidence k V E edge).conjTranspose) x z else 0)
        = ∑ z, ∑ e, incidence k V E edge x e *
            star (if cells z = j then incidence k V E edge z e else 0) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Matrix.mul_apply]
          split_ifs
          · rfl
          · simp
      _ = ∑ e, ∑ z, incidence k V E edge x e *
            star (if cells z = j then incidence k V E edge z e else 0) := Finset.sum_comm
      _ = ∑ e, incidence k V E edge x e *
            star (∑ p : Fin k, if cells (edge e p) = j then phase k p else 0) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← sum_cell_incidence edge cells j e, star_sum, Finset.mul_sum]

omit [Fintype V] in
/-- Expanding the incidence entry: an `incidence`-weighted edge sum is a sum over
positions of sums over the hyperedges through `x` at that position. -/
theorem sum_incidence_mul (G : E → ℂ) (x : V) :
    (∑ e, incidence k V E edge x e * G e)
      = ∑ p : Fin k, ∑ e, if edge e p = x then phase k p * G e else 0 := by
  unfold incidence
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype V] in
/-- For hyperedges without repeated vertices, `|B x e|²` is the indicator of
`x ∈ e`, so the diagonal of `B Bᴴ` counts incidences. -/
theorem incidence_mul_conjTranspose_diag (hsimple : ∀ e, Function.Injective (edge e)) (x : V) :
    ((incidence k V E edge) * (incidence k V E edge).conjTranspose) x x
      = ∑ p : Fin k, ∑ e, if edge e p = x then (1 : ℂ) else 0 := by
  rw [Matrix.mul_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Matrix.conjTranspose_apply]
  show (∑ p : Fin k, if edge e p = x then phase k p else 0)
      * star (∑ p : Fin k, if edge e p = x then phase k p else 0) = _
  by_cases h : ∃ p₀, edge e p₀ = x
  · obtain ⟨p₀, hp₀⟩ := h
    have huniq : ∀ p, p ≠ p₀ → ¬ edge e p = x :=
      fun p hp hpx => hp (hsimple e (hpx.trans hp₀.symm))
    have h1 : (∑ p : Fin k, if edge e p = x then phase k p else 0) = phase k p₀ := by
      rw [Finset.sum_eq_single p₀ (fun p _ hp => ite_eq_right (huniq p hp))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hp₀]
    have h2 : (∑ p : Fin k, if edge e p = x then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single p₀ (fun p _ hp => ite_eq_right (huniq p hp))
        (fun h => absurd (Finset.mem_univ _) h), ite_eq_left hp₀]
    rw [h1, h2, phase_mul_star]
  · have h0 : ∀ p, ¬ edge e p = x := fun p hp => h ⟨p, hp⟩
    simp [h0]

/-- **Tower-2 bridge.**  Let `edge` enumerate, without repetition, the hyperedges
of a `k`-uniform hypergraph `H` whose hyperedges have no repeated vertices.  Then
the cells of every relational equitable partition of `H` are equitable for the
hypergraph Laplacian: the Laplacian row sum from a vertex into a cell depends
only on the cell of the vertex. -/
theorem equitable_partition_lifts
    {H : KUniform k V}
    (henum : IsEdgeEnumeration k V H edge)
    (hsimple : ∀ e, Function.Injective (edge e))
    (π : RelEquitablePartition H I) :
    ∀ (i j : I) (x y : V), π.cells x = i → π.cells y = i →
      (∑ z : V, if π.cells z = j then (laplacian k V E edge).adj x z else 0) =
      (∑ z : V, if π.cells z = j then (laplacian k V E edge).adj y z else 0) := by
  intro i j x y hx hy
  have hxy : π.cells x = π.cells y := hx.trans hy.symm
  have hdeg : ((incidence k V E edge) * (incidence k V E edge).conjTranspose) x x
      = ((incidence k V E edge) * (incidence k V E edge).conjTranspose) y y := by
    rw [incidence_mul_conjTranspose_diag edge hsimple x,
      incidence_mul_conjTranspose_diag edge hsimple y]
    exact Finset.sum_congr rfl fun p _ =>
      sum_edge_pos_eq edge henum π (fun _ => (1 : ℂ)) p hxy
  rw [laplacian_row_sum, laplacian_row_sum, hdeg, hx, hy]
  congr 1
  rw [sum_incidence_mul, sum_incidence_mul]
  exact Finset.sum_congr rfl fun p _ =>
    sum_edge_pos_eq edge henum π
      (fun c => phase k p * star (∑ q : Fin k, if c q = j then phase k q else 0)) p hxy

/-- The equitable partition of the hypergraph Laplacian induced by a relational
equitable partition of an enumerated simple hypergraph. -/
def laplacianPartition
    {H : KUniform k V}
    (henum : IsEdgeEnumeration k V H edge)
    (hsimple : ∀ e, Function.Injective (edge e))
    (π : RelEquitablePartition H I) :
    EquitablePartition (laplacian k V E edge) I where
  cells := π.cells
  uniform := equitable_partition_lifts edge henum hsimple π

end Lift

/-! ### The binary case `k = 2`

At `k = 2` the position phases are `1` and `-1`, so the column of `B` for an edge
`(a, b)` is `e_a - e_b`, `B Bᴴ` is the signed graph Laplacian, and its negated
off-diagonal part is the adjacency matrix. -/

section Binary

variable {V}

theorem phase_two_zero : phase 2 0 = 1 := by
  simp [phase]

theorem phase_two_one : phase 2 1 = -1 := by
  have h : (2 * Real.pi * Complex.I * (((1 : Fin 2) : ℕ) : ℂ) / ((2 : ℕ) : ℂ))
      = Real.pi * Complex.I := by
    simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat]; field_simp
  rw [phase, h, Complex.exp_pi_mul_I]

omit [Fintype V] in
theorem incidence_two_apply {E : Type*} [Fintype E] [DecidableEq E]
    (edge : E → (Fin 2 → V)) (x : V) (e : E) :
    incidence 2 V E edge x e
      = (if edge e 0 = x then 1 else 0) + (if edge e 1 = x then -1 else 0) := by
  simp [incidence, Fin.sum_univ_two, phase_two_zero, phase_two_one]

omit [Fintype V] in
/-- For an edge `(a, b)` with `a ≠ b` and distinct `u ≠ v`, the `(u, v)` entry of the
rank-one matrix `B_e B_eᴴ` is `-1` if `{a, b} = {u, v}` and `0` otherwise. -/
theorem incidence_two_mul_star {E : Type*} [Fintype E] [DecidableEq E]
    (edge : E → (Fin 2 → V)) (e : E) (hab : edge e 0 ≠ edge e 1) {u v : V} (huv : u ≠ v) :
    incidence 2 V E edge u e * star (incidence 2 V E edge v e)
      = -(if s(edge e 0, edge e 1) = s(u, v) then 1 else 0) := by
  rw [incidence_two_apply, incidence_two_apply]
  simp only [Sym2.eq_iff]
  by_cases h0u : edge e 0 = u <;> by_cases h1u : edge e 1 = u <;>
    by_cases h0v : edge e 0 = v <;> by_cases h1v : edge e 1 = v <;>
    simp_all

/-- **The binary hypergraph Laplacian is the adjacency matrix.**  If `edge` lists
each edge of a simple graph `G` exactly once (as an ordered pair, via an equivalence
`E ≃ G.edgeSet`), then the `k = 2` hypergraph Laplacian `D - B Bᴴ` is the weighted
graph of `G`. -/
theorem laplacian_two_eq_toWeighted
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {E : Type*} [Fintype E] [DecidableEq E] (edge : E → (Fin 2 → V))
    (ι : E ≃ G.edgeSet) (hι : ∀ e, (ι e : Sym2 V) = s(edge e 0, edge e 1)) :
    (laplacian 2 V E edge).adj = (SimpleGraph.toWeighted G).adj := by
  have hab : ∀ e, edge e 0 ≠ edge e 1 := fun e h => by
    have hmem := (ι e).2
    rw [hι e, SimpleGraph.mem_edgeSet, h] at hmem
    exact G.loopless.irrefl _ hmem
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [(laplacian 2 V E edge).loopless u]
    simp [SimpleGraph.toWeighted]
  · have hoff : (laplacian 2 V E edge).adj u v
        = -((incidence 2 V E edge) * (incidence 2 V E edge).conjTranspose) u v := by
      show (degreeMatrix 2 V E edge - _) u v = _
      rw [Matrix.sub_apply, degreeMatrix, Matrix.diagonal_apply_ne _ huv, zero_sub]
    rw [hoff, Matrix.mul_apply]
    simp_rw [Matrix.conjTranspose_apply, incidence_two_mul_star edge _ (hab _) huv]
    rw [Finset.sum_neg_distrib, neg_neg]
    show _ = G.adjMatrix ℂ u v
    rw [SimpleGraph.adjMatrix_apply]
    by_cases hadj : G.Adj u v
    · rw [ite_eq_left hadj]
      set e₀ := ι.symm ⟨s(u, v), hadj⟩
      rw [Finset.sum_eq_single e₀]
      · exact ite_eq_left (by rw [← hι, Equiv.apply_symm_apply])
      · intro e _ he
        refine ite_eq_right fun hs => he ?_
        apply ι.injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext ((hι e).trans hs)
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hadj]
      refine Finset.sum_eq_zero fun e _ => ite_eq_right fun hs => hadj ?_
      have hmem := (ι e).2
      rwa [hι e, hs, SimpleGraph.mem_edgeSet] at hmem

end Binary

end Hypergraph

/-! ### CSP and non-classical chromatic-number hierarchy

Constraint-Satisfaction Problems are the canonical "Tower 1.5" use of
relational structures: a *template* is a relational structure on a
finite alphabet, and a CSP instance asks whether an input structure
admits a homomorphism into the template.

This section provides the two CSP primitives:

* the (classical) homomorphism-CSP (`Solvable`),
* the relational `Coloring` (homomorphism into the distinct-tuples template).

The chromatic invariants live in `Graphplay.LovaszTheta` and the
nonlocal-game development of `Graphplay.QuantumCSP`. -/

namespace CSP

variable {σ : Signature.{u}}

/-- The (classical) CSP over a relational template: given a target
relational structure on alphabet `T`, an input relational structure
on `V` is a *yes* instance if it admits a homomorphism into the
template. -/
def Solvable {V : Type v} {T : Type w}
    (template : RelStructure σ T) (input : RelStructure σ V) : Prop :=
  Nonempty (RelStructure.Hom input template)

/-- The **distinct-tuples** relational structure on `C`: the relation holds on a
tuple iff all entries are distinct (`Function.Injective`).  For the graph
signature (arity 2) this is `f 0 ≠ f 1`, i.e. the complete graph `K_C`. -/
def distinctTemplate (σ : Signature) (C : Type w) : RelStructure σ C where
  rel _ f := Function.Injective f

/-- A *coloring* of a relational structure by a finite alphabet `C`
of "colors" is a homomorphism into the `distinctTemplate` relational structure
on `C`.  For graphs this sends adjacent pairs to distinct colors;
for `k`-uniform hypergraphs it sends each hyperedge to `k` distinct colors. -/
def Coloring {V : Type v} (A : RelStructure σ V) (C : Type w) : Type _ :=
  RelStructure.Hom A (distinctTemplate σ C)

end CSP

/-! ### Hypergraph constructors

Direct relational analogues of the graph constructors in
`Graphplay.Basic`: the complete `k`-uniform hypergraph, the
`k`-partite hypergraph (one vertex per block), and the tensor product
of relational structures. -/

namespace Hypergraph

/-- The complete `k`-uniform hypergraph on a vertex type `V`: every
ordered `k`-tuple of *distinct* vertices is a hyperedge.

Encoded as a relational structure over `Signature.kUniform k`.  In the
binary case `k = 2`, this is `Complete V` from `Basic.lean` modulo the
symmetry constraint (which here is just left as an extra `Prop`-level
predicate the consumer can impose). -/
def completeKHypergraph (k : ℕ) (V : Type v) :
    KUniform k V where
  rel _ f := Function.Injective f

theorem completeKHypergraph_rel_iff
    (k : ℕ) (V : Type v) (f : Fin k → V) :
    (completeKHypergraph k V).rel () f ↔ Function.Injective f :=
  Iff.rfl

/-- The complete `k`-partite hypergraph: one vertex from each of `k`
disjoint parts forms a hyperedge.

Vertices live in `Sigma parts` (i.e. tagged by which block they're in);
a `k`-tuple is a hyperedge exactly when the `i`-th vertex lies in the
`i`-th block. -/
def kPartite (k : ℕ) (parts : Fin k → Type v) :
    KUniform k (Sigma parts) where
  rel _ f := ∀ i : Fin k, (f i).1 = i

theorem kPartite_rel_iff
    (k : ℕ) (parts : Fin k → Type v) (f : Fin k → Sigma parts) :
    (kPartite k parts).rel () f ↔ ∀ i, (f i).1 = i :=
  Iff.rfl

end Hypergraph

/-! ### Tensor product of relational structures -/

namespace RelStructure

/-- The (categorical) tensor product of two relational structures over
the same signature: vertices are pairs, and a tuple `f : Fin k → V×W`
is in a relation iff its projections to `V` and `W` are *both* in the
corresponding relation.

This generalises the categorical (a.k.a. *tensor*) product of graphs:

    (A ⊗ B).rel s f  ↔  A.rel s (Prod.fst ∘ f) ∧ B.rel s (Prod.snd ∘ f).

It is the right adjoint to `Hom(·, B)` in the homomorphism-order
sense, and is the underlying combinatorial operation behind quantum
products on the Tower-3 side. -/
def tensorProduct {σ : Signature} {V : Type v} {W : Type w}
    (A : RelStructure σ V) (B : RelStructure σ W) :
    RelStructure σ (V × W) where
  rel s f := A.rel s (fun i => (f i).1) ∧ B.rel s (fun i => (f i).2)

infixr:70 " ⊗r " => RelStructure.tensorProduct

theorem tensorProduct_rel_iff {σ : Signature} {V : Type v} {W : Type w}
    (A : RelStructure σ V) (B : RelStructure σ W)
    (s : σ.symbols) (f : Fin (σ.arity s) → V × W) :
    (A ⊗r B).rel s f ↔
      A.rel s (fun i => (f i).1) ∧ B.rel s (fun i => (f i).2) :=
  Iff.rfl

/-- Projection to the first factor of a tensor product. -/
def tensorProduct.fst {σ : Signature} {V : Type v} {W : Type w}
    (A : RelStructure σ V) (B : RelStructure σ W) :
    Hom (A ⊗r B) A where
  toFun := fun x => x.1
  map_rel := fun _ _ h => h.1

/-- Projection to the second factor of a tensor product. -/
def tensorProduct.snd {σ : Signature} {V : Type v} {W : Type w}
    (A : RelStructure σ V) (B : RelStructure σ W) :
    Hom (A ⊗r B) B where
  toFun := fun x => x.2
  map_rel := fun _ _ h => h.2

/-- The universal map into a tensor product induced by a compatible
pair of maps out of a common source. -/
def tensorProduct.pair {σ : Signature}
    {U : Type _} {V : Type v} {W : Type w}
    {C : RelStructure σ U} {A : RelStructure σ V} {B : RelStructure σ W}
    (f : Hom C A) (g : Hom C B) : Hom C (A ⊗r B) where
  toFun := fun x => (f x, g x)
  map_rel := fun s tup h => by
    refine ⟨?_, ?_⟩
    · -- show `A.rel s (Prod.fst ∘ (fun i => (f (tup i), g (tup i))))`
      exact f.map_rel s tup h
    · exact g.map_rel s tup h

/-- **Tensor-product universal property (β-rule, first leg).**  Projecting the
mediating map `pair f g` onto the first factor recovers `f`. -/
theorem tensorProduct.fst_pair {σ : Signature}
    {U : Type _} {V : Type v} {W : Type w}
    {C : RelStructure σ U} {A : RelStructure σ V} {B : RelStructure σ W}
    (f : Hom C A) (g : Hom C B) :
    Hom.comp (tensorProduct.pair f g) (tensorProduct.fst A B) = f := by
  apply Hom.ext; intro x; rfl

/-- **Tensor-product universal property (β-rule, second leg).**  Projecting the
mediating map `pair f g` onto the second factor recovers `g`. -/
theorem tensorProduct.snd_pair {σ : Signature}
    {U : Type _} {V : Type v} {W : Type w}
    {C : RelStructure σ U} {A : RelStructure σ V} {B : RelStructure σ W}
    (f : Hom C A) (g : Hom C B) :
    Hom.comp (tensorProduct.pair f g) (tensorProduct.snd A B) = g := by
  apply Hom.ext; intro x; rfl

/-- **Tensor-product universal property (η-rule).**  Any map into a tensor
product equals the `pair` of its two projections; hence `pair` is the *unique*
mediating map.  Together with `fst_pair`/`snd_pair` this is the full universal
property of `⊗r` as a categorical product in the homomorphism category. -/
theorem tensorProduct.pair_eta {σ : Signature}
    {U : Type _} {V : Type v} {W : Type w}
    {C : RelStructure σ U} {A : RelStructure σ V} {B : RelStructure σ W}
    (h : Hom C (A ⊗r B)) :
    tensorProduct.pair (Hom.comp h (tensorProduct.fst A B))
        (Hom.comp h (tensorProduct.snd A B)) = h := by
  apply Hom.ext; intro x; rfl

end RelStructure

/-! ### Bridge back to Tower 1 (`SimpleGraph`)

We close the loop: a `SimpleGraph V` corresponds to a `RelStructure
Signature.graph V` whose single binary relation is symmetric and
irreflexive.  Conversely, any binary `RelStructure` admits a
symmetrization that lands back in `SimpleGraph`. -/

namespace RelStructure

/-- A `SimpleGraph` becomes a relational structure over the binary
signature.  This is the embedding that makes Tower 1 a special case
of Tower 1.5. -/
def ofSimpleGraph {V : Type v} (G : SimpleGraph V) :
    RelStructure Signature.graph V where
  rel := fun (_ : Unit) (f : Fin 2 → V) => G.Adj (f 0) (f 1)

theorem ofSimpleGraph_rel_iff {V : Type v} (G : SimpleGraph V)
    (f : Fin 2 → V) :
    (ofSimpleGraph G).rel () f ↔ G.Adj (f 0) (f 1) :=
  Iff.rfl

/-- A binary relational structure satisfying symmetry and irreflexivity projects
back to a `SimpleGraph`. -/
def toSimpleGraph {V : Type v}
    (A : RelStructure Signature.graph V)
    (symm : ∀ x y : V, A.rel () ![x, y] → A.rel () ![y, x])
    (irrefl : ∀ x : V, ¬ A.rel () ![x, x]) :
    SimpleGraph V where
  Adj x y := A.rel () ![x, y]
  symm := ⟨symm⟩
  loopless := ⟨irrefl⟩

/-- The roundtrip `SimpleGraph → RelStructure → SimpleGraph` is the identity. -/
theorem ofSimpleGraph_toSimpleGraph {V : Type v} (G : SimpleGraph V) :
    toSimpleGraph (ofSimpleGraph G)
      (fun a b h => G.symm.symm a b h) (fun _ h => G.loopless.irrefl _ h) = G := by
  ext x y
  rfl

end RelStructure

namespace CSP

/-- A CSP coloring by `Fin k` of the relational structure of a simple graph exists
iff the graph is `k`-colorable in the Mathlib sense. -/
theorem nonempty_coloring_iff_colorable
    {V : Type v} (G : SimpleGraph V) (k : ℕ) :
    Nonempty (Coloring (RelStructure.ofSimpleGraph G) (Fin k)) ↔ G.Colorable k := by
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk c.toFun fun {v w} hadj heq => ?_⟩
    have h : Function.Injective (fun i : Fin 2 => c.toFun ((![v, w] : Fin 2 → V) i)) :=
      c.map_rel () ![v, w] hadj
    exact absurd (h (a₁ := 0) (a₂ := 1) heq) (by decide)
  · rintro ⟨c⟩
    refine ⟨⟨c, fun (_ : Unit) (f : Fin 2 → V) (hrel : G.Adj (f 0) (f 1)) => ?_⟩⟩
    have h01 : c (f 0) ≠ c (f 1) := c.valid hrel
    change Function.Injective (fun i : Fin 2 => c (f i))
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij h01
    · exact absurd hij.symm h01
    · rfl

end CSP

/-! ### Binary reduction of relational equitable partitions

For a simple graph, viewed as a relational structure over `Signature.graph`,
the extension count at either position is a neighbour count in a cell, and a
relational equitable partition is the same thing as an `EquitablePartition` of
the associated `WeightedGraph`. -/

namespace RelEquitablePartition

variable {V : Type v} [Fintype V] [DecidableEq V] {I : Type w} [DecidableEq I]

/-- Anchored at position `0`, the extension count of a simple graph is the number
of neighbours of `v` in the cell `idx 1`. -/
theorem countExt_ofSimpleGraph_zero (G : SimpleGraph V) [DecidableRel G.Adj]
    (cells : V → I) (idx : Fin 2 → I) (v : V) (hv : cells v = idx 0) :
    countExt (RelStructure.ofSimpleGraph G) cells () idx (0 : Fin 2) v
      = (Finset.univ.filter (fun z => cells z = idx 1 ∧ G.Adj v z)).card := by
  unfold countExt
  apply Finset.card_bij (fun (f : Fin 2 → V) _ => f 1)
  · intro (f : Fin 2 → V) hf
    obtain ⟨hf0, hc, hr⟩ := mem_extSet.mp hf
    have hadj : G.Adj (f 0) (f 1) := hr
    rw [hf0] at hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc (1 : Fin 2), hadj⟩
  · intro (f : Fin 2 → V) hf (g : Fin 2 → V) hg h
    have hf0 : f 0 = v := (mem_extSet.mp hf).1
    have hg0 : g 0 = v := (mem_extSet.mp hg).1
    funext (i : Fin 2)
    fin_cases i
    · exact hf0.trans hg0.symm
    · exact h
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hc : ∀ i : Fin 2, cells ((![v, z] : Fin 2 → V) i) = idx i := by
      intro i
      fin_cases i
      · exact hv
      · exact hz'.1
    exact ⟨![v, z], mem_extSet.mpr ⟨rfl, hc, hz'.2⟩, rfl⟩

/-- Anchored at position `1`, the extension count of a simple graph is the number
of neighbours of `v` in the cell `idx 0`. -/
theorem countExt_ofSimpleGraph_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (cells : V → I) (idx : Fin 2 → I) (v : V) (hv : cells v = idx 1) :
    countExt (RelStructure.ofSimpleGraph G) cells () idx (1 : Fin 2) v
      = (Finset.univ.filter (fun z => cells z = idx 0 ∧ G.Adj v z)).card := by
  unfold countExt
  apply Finset.card_bij (fun (f : Fin 2 → V) _ => f 0)
  · intro (f : Fin 2 → V) hf
    obtain ⟨hf1, hc, hr⟩ := mem_extSet.mp hf
    have hadj : G.Adj (f 0) (f 1) := hr
    rw [hf1] at hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc (0 : Fin 2), hadj.symm⟩
  · intro (f : Fin 2 → V) hf (g : Fin 2 → V) hg h
    have hf1 : f 1 = v := (mem_extSet.mp hf).1
    have hg1 : g 1 = v := (mem_extSet.mp hg).1
    funext (i : Fin 2)
    fin_cases i
    · exact h
    · exact hf1.trans hg1.symm
  · intro z hz
    have hz' := (Finset.mem_filter.mp hz).2
    have hc : ∀ i : Fin 2, cells ((![z, v] : Fin 2 → V) i) = idx i := by
      intro i
      fin_cases i
      · exact hz'.1
      · exact hv
    exact ⟨![z, v], mem_extSet.mpr ⟨rfl, hc, hz'.2.symm⟩, rfl⟩

/-- The weighted row sum of a simple graph from `x` into the cell `j` is the
number of neighbours of `x` in that cell. -/
theorem sum_cell_adj_toWeighted (G : SimpleGraph V) [DecidableRel G.Adj]
    (cells : V → I) (j : I) (x : V) :
    (∑ z, if cells z = j then (SimpleGraph.toWeighted G).adj x z else 0)
      = ((Finset.univ.filter (fun z => cells z = j ∧ G.Adj x z)).card : ℂ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  show (if cells z = j then G.adjMatrix ℂ x z else 0) = _
  rw [SimpleGraph.adjMatrix_apply]
  by_cases h1 : cells z = j <;> by_cases h2 : G.Adj x z <;> simp [h1, h2]

variable [Fintype I]

/-- **Binary reduction, forward.**  A relational equitable partition of a simple
graph is an equitable partition of its weighted graph. -/
def toEquitablePartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (π : RelEquitablePartition (RelStructure.ofSimpleGraph G) I) :
    EquitablePartition (SimpleGraph.toWeighted G) I where
  cells := π.cells
  uniform := by
    intro i j x y hx hy
    rw [sum_cell_adj_toWeighted, sum_cell_adj_toWeighted]
    have hx0 : π.cells x = (![i, j] : Fin 2 → I) 0 := hx
    have hy0 : π.cells y = (![i, j] : Fin 2 → I) 0 := hy
    have h := π.uniform () ![i, j] (0 : Fin 2) x y (hx.trans hy.symm) hx0
    rw [countExt_ofSimpleGraph_zero G π.cells ![i, j] x hx0,
      countExt_ofSimpleGraph_zero G π.cells ![i, j] y hy0] at h
    exact congrArg (Nat.cast : ℕ → ℂ) h

/-- **Binary reduction, backward.**  An equitable partition of the weighted graph
of a simple graph is a relational equitable partition. -/
def ofEquitablePartition (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : EquitablePartition (SimpleGraph.toWeighted G) I) :
    RelEquitablePartition (RelStructure.ofSimpleGraph G) I where
  cells := P.cells
  uniform := by
    intro s (idx : Fin 2 → I) (pos : Fin 2) v w hvw hv
    have hw : P.cells w = idx pos := hvw.symm.trans hv
    have hpos : pos = 0 ∨ pos = 1 := by fin_cases pos <;> simp
    rcases hpos with rfl | rfl
    · have h := P.uniform (idx 0) (idx 1) v w hv hw
      rw [sum_cell_adj_toWeighted, sum_cell_adj_toWeighted] at h
      exact (countExt_ofSimpleGraph_zero G P.cells idx v hv).trans
        ((Nat.cast_injective h).trans (countExt_ofSimpleGraph_zero G P.cells idx w hw).symm)
    · have h := P.uniform (idx 1) (idx 0) v w hv hw
      rw [sum_cell_adj_toWeighted, sum_cell_adj_toWeighted] at h
      exact (countExt_ofSimpleGraph_one G P.cells idx v hv).trans
        ((Nat.cast_injective h).trans (countExt_ofSimpleGraph_one G P.cells idx w hw).symm)

/-- **Binary reduction.**  For a simple graph, a cell map carries a relational
equitable partition iff it carries an equitable partition of the weighted
graph. -/
theorem exists_ofSimpleGraph_iff (G : SimpleGraph V) [DecidableRel G.Adj] (cells : V → I) :
    (∃ π : RelEquitablePartition (RelStructure.ofSimpleGraph G) I, π.cells = cells)
      ↔ ∃ P : EquitablePartition (SimpleGraph.toWeighted G) I, P.cells = cells :=
  ⟨fun ⟨π, h⟩ => ⟨π.toEquitablePartition G, h⟩,
   fun ⟨P, h⟩ => ⟨ofEquitablePartition G P, h⟩⟩

end RelEquitablePartition
/-! ### Sanity examples

Two small examples that exercise the layer without claiming any deep
theorems. -/

/-- Specialising `RelPullback` to the graph signature recovers the pullback
adjacency condition `Q.Adj (label (f 0)) (label (f 1))`. -/
example {V : Type v} {T : Type w} (Q : SimpleGraph T) (label : V → T) (f : Fin 2 → V) :
    (RelPullback (RelStructure.ofSimpleGraph Q) label).rel () f
      ↔ Q.Adj (label (f 0)) (label (f 1)) :=
  Iff.rfl

/-- Pulling back a `k`-uniform hyperedge structure along a labeling
preserves the arity, and the universal property of `RelPullback`
recovers the "labeled hypergraph colouring" condition. -/
example (k : ℕ) {V : Type v} {T : Type w}
    (H : RelStructure (Signature.kUniform k) T) (label : V → T) :
    (RelPullback H label).rel () = fun f => H.rel () (label ∘ f) := by
  rfl

end Graphplay
