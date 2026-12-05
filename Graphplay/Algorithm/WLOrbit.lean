/-
# Graphplay.Algorithm.WLOrbit

When does the **Weisfeiler–Leman (WL) stable partition** coincide with the
**orbit partition** of `Aut(G)`?  This file collects the canonical
statements; it depends on `Graphplay.Algorithm.WLRefinement` (the
`Graphplay.Algorithm.WLRefinement`) for the actual WL refinement procedure
`wlRefine`.

## Cast of characters

* `Aut(G)`, the group of automorphisms of a `Graphplay.SimpleGraph`
  (we use `Mathlib.Combinatorics.SimpleGraph.Automorphism` for the
  type-theoretic glue when convenient).
* The **orbit partition**, which sends each vertex `v` to a canonical
  representative of its `Aut(G)`-orbit.  This partition is always
  equitable.
* The **WL-stable partition**, namely the partition produced by
  iterating `wlRefine` to a fixed point.  It is the coarsest equitable
  partition refining the discrete partition by *initial* colour
  (typically degree, or "all equal" for plain graphs).

## What this file proves / states

1. `orbitPartition`            – the orbit partition as an `EquitablePartition`.
2. `orbitPartition_isEquitable`– direct, by `Aut`-invariance.
3. `orbit_refines_wlStable`    – orbit refines WL-stable (every
                                 automorphism preserves every WL colour, so the
                                 equitable orbit partition refines the coarsest
                                 equitable partition).
4. `HasPhantomSymmetry`        – WL-stable is *strictly* coarser than orbit:
                                 there are vertices with the same WL colour
                                 that no graph automorphism relates, witnessed
                                 concretely on `C₆ ⊔ 2·K₃`
                                 (`exists_phantomSymmetry_c6_2k3`).
5. A **Cai–Fürer–Immerman-type lower bound** for the adjacency-aware k-WL step
   (`cfi_kwl_lower_bound`, `cfiPair_kwl_indistinguishable`): for every `k ≥ 2` the
   parity lifts of `K_{k+2}` with even and odd total parity (Cai–Fürer–Immerman,
   "An optimal lower bound on the number of variables for graph identification",
   Combinatorica '92, in the parity-graph form used by Roberson) are non-isomorphic
   and have the same canonical weighted `k`-WL histogram `kWlWIter` at every round.
   `IsCFIGraph k G` records that `G` has such a partner, and `cfiPairZero_isCFIGraph`
   shows the construction inhabits it.  The pair has `(k + 2) * 2 ^ k` vertices, so
   the dimension bound obtained is logarithmic in the order; the linear bound
   needs a bounded-degree base of large treewidth and is not derived here.
6. **Non-trivial rank-3 graphs have no phantom symmetry** (`rank3_not_hasPhantomSymmetry`):
   Higman's 3-orbit argument forces vertex-transitivity whenever `G₀` is rank-3
   with both an edge and a distinct non-edge, ruling out phantom symmetry.
7. The concrete `k = 1` instance `C₆` vs `2·K₃` (`cfi_1wl_indistinguishable`).

The k-WL stability notion `IsKWLStable` is **adjacency-aware**: it is the
fixed-point condition of `kWlWeightedStep`, whose refinement data records, for
each coordinate and replacement vertex, the substituted colour *together with
the replacement vertex's weight profile against the tuple* — so stability
depends on the graph, not just the colouring.

All orbit/automorphism content quantifies over graph automorphisms
(`IsGraphAut`, §0), so the `HasAutInvariantWeights` hypothesis constrains only
along `G₀`-preserving permutations; quantifying over *all* permutations would
force the weighting to be constant off the diagonal and collapse every orbit.
The class also carries a **faithfulness** field
(`support_faithful : G.adj x y ≠ 0 ↔ G₀.Adj x y`) tying the weighting's support
exactly to `G₀`'s edge set.  Without it the constant-zero weighting
`G.adj ≡ 0` would inhabit the class for *every* `G₀`; with it, `G.adj ≡ 0`
forces `G₀` edgeless, so the class reflects `G₀`'s adjacency.
-/

import Graphplay.Equitable
import Graphplay.Weighted
import Graphplay.Basic
import Graphplay.Algorithm.ParityWL
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Defs

universe u v w

open scoped Classical

namespace Graphplay
namespace WLOrbit

/-! ## §0. Glue with `Mathlib.Combinatorics.SimpleGraph`

We work with both the Graphplay `SimpleGraph` (combinatorial) and the
`WeightedGraph` carrier.  Automorphisms are the **adjacency-preserving
permutations** `IsGraphAut` (defined just below): a permutation `σ : Equiv.Perm V`
with `G.Adj (σ x) (σ y) ↔ G.Adj x y`.  The orbit relation `sameOrbit`, the
orbit partition, and every `Aut(G)`-quantified statement range over exactly
these.  We use `Mathlib`'s `SimpleGraph.Iso` only for the `toMathlib`-bridged
non-isomorphism statements. -/

/-- Bridge: a Graphplay `SimpleGraph V` gives the Mathlib `SimpleGraph V`
on the same vertex set. -/
def toMathlib {V : Type u} (G : Graphplay.SimpleGraph V) :
    _root_.SimpleGraph V where
  Adj := G.Adj
  symm := ⟨by
    intro a b h
    exact G.symm h⟩
  loopless := ⟨fun a h => G.irrefl a h⟩

/-- A permutation `σ : Equiv.Perm V` is a **graph automorphism** of `G` if it
preserves adjacency in both directions.  This is the genuine automorphism
predicate that everything below quantifies over.  Quantifying over all of
`Equiv.Perm V` instead would force every `HasAutInvariantWeights` weight to be
constant off the diagonal and collapse the WL-vs-orbit comparison. -/
def IsGraphAut {V : Type u} (G : Graphplay.SimpleGraph V) (σ : Equiv.Perm V) :
    Prop :=
  ∀ x y : V, G.Adj (σ x) (σ y) ↔ G.Adj x y

/-- The identity permutation is a graph automorphism. -/
lemma isGraphAut_one {V : Type u} (G : Graphplay.SimpleGraph V) :
    IsGraphAut G (1 : Equiv.Perm V) := fun _ _ => Iff.rfl

/-- The inverse of a graph automorphism is a graph automorphism. -/
lemma isGraphAut_inv {V : Type u} (G : Graphplay.SimpleGraph V) {σ : Equiv.Perm V}
    (h : IsGraphAut G σ) : IsGraphAut G σ⁻¹ := by
  intro x y
  -- `G.Adj (σ⁻¹ x) (σ⁻¹ y) ↔ G.Adj x y`: instantiate `h` at `σ⁻¹ x, σ⁻¹ y` and
  -- cancel `σ (σ⁻¹ ·) = ·`.
  have hxy := h (σ⁻¹ x) (σ⁻¹ y)
  -- `σ (σ⁻¹ ·) = ·` via `Equiv.Perm.coe_inv` + `Equiv.apply_symm_apply`.
  simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at hxy
  exact hxy.symm

/-- The composite of two graph automorphisms is a graph automorphism. -/
lemma isGraphAut_mul {V : Type u} (G : Graphplay.SimpleGraph V) {σ τ : Equiv.Perm V}
    (hσ : IsGraphAut G σ) (hτ : IsGraphAut G τ) : IsGraphAut G (σ * τ) := by
  intro x y
  -- `(σ * τ) x = σ (τ x)`.
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  exact (hσ (τ x) (τ y)).trans (hτ x y)

/-! ## §1. The orbit partition -/

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The orbit relation: two vertices are in the same `Aut(G)`-orbit, i.e. some
**genuine graph automorphism** of `G` maps one to the other. -/
def sameOrbit (G : Graphplay.SimpleGraph V) (u v : V) : Prop :=
  ∃ σ : Equiv.Perm V, IsGraphAut G σ ∧ σ u = v

omit [Fintype V] [DecidableEq V] in
lemma sameOrbit_refl (G : Graphplay.SimpleGraph V) (v : V) :
    sameOrbit G v v := ⟨1, isGraphAut_one G, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma sameOrbit_symm (G : Graphplay.SimpleGraph V) {u v : V}
    (h : sameOrbit G u v) : sameOrbit G v u := by
  obtain ⟨σ, hσaut, hσ⟩ := h
  refine ⟨σ⁻¹, isGraphAut_inv G hσaut, ?_⟩
  -- σ⁻¹ v = σ⁻¹ (σ u) = u.
  rw [← hσ]; simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]

omit [Fintype V] [DecidableEq V] in
lemma sameOrbit_trans (G : Graphplay.SimpleGraph V) {u v w : V}
    (huv : sameOrbit G u v) (hvw : sameOrbit G v w) : sameOrbit G u w := by
  obtain ⟨σ, hσaut, hσ⟩ := huv
  obtain ⟨τ, hτaut, hτ⟩ := hvw
  refine ⟨τ * σ, isGraphAut_mul G hτaut hσaut, ?_⟩
  -- `(τ * σ) u = τ (σ u) = τ v = w`.
  rw [Equiv.Perm.coe_mul, Function.comp_apply, hσ, hτ]

/-- The orbit equivalence relation. -/
def orbitSetoid (G : Graphplay.SimpleGraph V) : Setoid V where
  r := sameOrbit G
  iseqv :=
    ⟨sameOrbit_refl G, sameOrbit_symm G, sameOrbit_trans G⟩

/-- The orbit-class type.  Each element is an `Aut(G)`-orbit.  We
treat it `Classical`ally as the canonical index set of the orbit
partition. -/
def OrbitClass (G : Graphplay.SimpleGraph V) : Type u :=
  Quotient (orbitSetoid G)

noncomputable instance (G : Graphplay.SimpleGraph V) :
    Fintype (OrbitClass G) := by
  classical
  exact Quotient.fintype _

noncomputable instance (G : Graphplay.SimpleGraph V) :
    DecidableEq (OrbitClass G) := Classical.decEq _

/-- `orbitPartition G : V → OrbitClass G` sends each vertex to its
orbit class (a canonical representative chosen by the quotient
construction). -/
def orbitPartition (G : Graphplay.SimpleGraph V) : V → OrbitClass G :=
  fun v => Quotient.mk (orbitSetoid G) v

omit [Fintype V] [DecidableEq V] in
/-- Two vertices are in the same orbit cell iff some automorphism
relates them. -/
lemma orbitPartition_eq_iff (G : Graphplay.SimpleGraph V) (u v : V) :
    orbitPartition G u = orbitPartition G v ↔ sameOrbit G u v := by
  exact Quotient.eq

/-! ## §2. The orbit partition of a *weighted* graph -/

/-- For the equitable-partition statement we need the orbit data on a
`WeightedGraph`.  We require two things of the weight `G.adj` relative to the
companion combinatorial graph `G₀`.

* `invariant`: `G.adj` is invariant under graph automorphisms of `G₀` — *not*
  under all permutations of `V`.  In the intended use the weighted graph is the
  complex adjacency matrix of `G₀` (or any matrix function of it), and
  `IsGraphAut`-maps permute its entries, so the invariance holds.  Quantifying
  over *all* `σ : Equiv.Perm V` instead would be satisfiable only by
  constant-off-diagonal weightings and would collapse every orbit to all of `V`.

* `support_faithful`: the weighting is **supported exactly on `G₀`'s edges**:
  `G.adj x y ≠ 0 ↔ G₀.Adj x y`.  This field is necessary: without it the
  constant-zero weighting `G.adj ≡ 0` (which is `invariant` for free) inhabits
  the class for an *arbitrary* `G₀`, so an "orbit-equitable" statement about
  `G₀` would carry no information about `G₀`.  With it, `G.adj ≡ 0` forces `G₀`
  edgeless.  The standard 0/1-or-Hamiltonian weightings (`cfiWeighted`, any
  `if G₀.Adj then c else 0` with `c ≠ 0`) satisfy it. -/
class HasAutInvariantWeights {V : Type u} [Fintype V] [DecidableEq V]
    (G₀ : Graphplay.SimpleGraph V) (G : Graphplay.WeightedGraph V) :
    Prop where
  invariant : ∀ (σ : Equiv.Perm V), IsGraphAut G₀ σ → ∀ x y : V,
    G.adj (σ x) (σ y) = G.adj x y
  /-- The weighted graph is supported **exactly** on `G₀`'s edges: a nonzero
  weight occurs precisely on adjacent pairs.  This rules out the constant-zero
  weighting for any `G₀` with an edge. -/
  support_faithful : ∀ x y : V, G.adj x y ≠ 0 ↔ G₀.Adj x y

/-- **Theorem (orbit partition is equitable).**
If a weighted graph `G` has `Aut(G₀)`-invariant weights for a
companion combinatorial graph `G₀`, then `orbitPartition G₀` is an
equitable partition of `G`.

*Sketch.*  Take two vertices `x, y` in the same orbit and an
automorphism `σ` with `σ • x = y`.  For any orbit cell `C_j`,
relabelling the summation index `z ↦ σ⁻¹ z` is a bijection that
preserves `cells z = j` (since `σ` permutes orbits) and maps
`G.adj x z` to `G.adj (σ x) (σ z) = G.adj y (σ z)`.  Hence the two
branching sums coincide. -/
noncomputable def orbitPartition_isEquitable
    (G₀ : Graphplay.SimpleGraph V)
    (G : Graphplay.WeightedGraph V)
    [HasAutInvariantWeights G₀ G] :
    EquitablePartition G (OrbitClass G₀) := by
  classical
  refine
    { cells := orbitPartition G₀
      uniform := ?_ }
  -- The index-swap argument: `x, y` lie in the same orbit cell, so there is a
  -- genuine graph automorphism `σ` with `σ x = y`.  Reindexing the cell-`j` sum
  -- at `y` by `z ↦ σ z` (a bijection of `V`) restores the cell-`j` sum at `x`,
  -- because (a) `σ` permutes orbits, so `cells (σ z) = cells z`, and (b) the
  -- weights are automorphism-invariant: `G.adj y (σ z) = G.adj (σ x) (σ z) =
  -- G.adj x z`.
  intro i j x y hx hy
  -- `x, y` are in the same orbit.
  have hxy : sameOrbit G₀ x y := by
    rw [← orbitPartition_eq_iff]; rw [hx, hy]
  obtain ⟨σ, hσaut, hσ⟩ := hxy
  -- Reindex the RHS sum along the bijection `σ`.
  rw [← Equiv.sum_comp σ (fun z => if orbitPartition G₀ z = j then G.adj y z else 0)]
  -- Now both sums range over `z`; show the summands agree termwise.
  refine Finset.sum_congr rfl (fun z _ => ?_)
  -- `σ z` is in the same orbit as `z`, so the cell label matches.
  have hcell : orbitPartition G₀ (σ z) = orbitPartition G₀ z := by
    rw [orbitPartition_eq_iff]
    exact ⟨σ⁻¹, isGraphAut_inv G₀ hσaut,
      by simp only [Equiv.Perm.coe_inv, Equiv.symm_apply_apply]⟩
  simp only [hcell]
  by_cases hzj : orbitPartition G₀ z = j
  · rw [ite_eq_left hzj, ite_eq_left hzj]
    -- `G.adj y (σ z) = G.adj (σ x) (σ z) = G.adj x z`.
    have hinv : G.adj (σ x) (σ z) = G.adj x z :=
      HasAutInvariantWeights.invariant σ hσaut x z
    have : G.adj y (σ z) = G.adj x z := by
      rw [← hσ]; exact hinv
    rw [this]
  · rw [ite_eq_right hzj, ite_eq_right hzj]

/-! ## §3. Orbit refines WL-stable -/

/-- `P` is a **WL-stable** partition of `G`: it is the **coarsest equitable
partition** of `G`, equivalently the fixed point of 1-WL colour refinement
starting from the constant colouring.

Concretely: **every** equitable partition `Q` of `G` refines `P`
(`Q.cells x = Q.cells y → P.cells x = P.cells y`). -/
def IsWLStable {I : Type w} [Fintype I] [DecidableEq I]
    (G : Graphplay.WeightedGraph V) (P : EquitablePartition G I) : Prop :=
  ∀ {J : Type w} [Fintype J] [DecidableEq J] (Q : EquitablePartition G J),
    ∀ x y : V, Q.cells x = Q.cells y → P.cells x = P.cells y

/-- Reindex an equitable partition along a bijection of the cell-index type.
The relabelled partition has cells `e ∘ Q.cells` and is still equitable. -/
noncomputable def reindexEquitable
    {J K : Type*} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
    (G : Graphplay.WeightedGraph V) (Q : EquitablePartition G J) (e : J ≃ K) :
    EquitablePartition G K where
  cells := fun v => e (Q.cells v)
  uniform := by
    intro i j x y hx hy
    have hrw : ∀ z : V, (e (Q.cells z) = j) ↔ (Q.cells z = e.symm j) := by
      intro z; rw [Equiv.eq_symm_apply]
    simp only [hrw]
    have hx' : Q.cells x = e.symm i := by rw [← Equiv.eq_symm_apply] at hx; exact hx
    have hy' : Q.cells y = e.symm i := by rw [← Equiv.eq_symm_apply] at hy; exact hy
    exact Q.uniform (e.symm i) (e.symm j) x y hx' hy'

/-- **Theorem (Orbit refines WL-stable).**
The `Aut(G₀)`-orbit partition refines every WL-stable (coarsest equitable)
partition `P`: every automorphism orbit is contained in a single WL cell, so
`P.cells` factors through `orbitPartition G₀`. -/
theorem orbit_refines_wlStable
    {I : Type w} [Fintype I] [DecidableEq I]
    (G₀ : Graphplay.SimpleGraph V)
    (G : Graphplay.WeightedGraph V)
    [HasAutInvariantWeights G₀ G] [Nonempty V]
    (P : EquitablePartition G I)
    (hStable : IsWLStable G P) :
    ∃ φ : OrbitClass G₀ → I,
      ∀ v : V, φ (orbitPartition G₀ v) = P.cells v := by
  classical
  let Qorb : EquitablePartition G (OrbitClass G₀) :=
    orbitPartition_isEquitable G₀ G
  let n : ℕ := Fintype.card (OrbitClass G₀)
  let eFin : OrbitClass G₀ ≃ Fin n := Fintype.equivFin (OrbitClass G₀)
  let eUp : OrbitClass G₀ ≃ ULift.{w} (Fin n) := eFin.trans Equiv.ulift.symm
  let Qw : EquitablePartition G (ULift.{w} (Fin n)) :=
    reindexEquitable G Qorb eUp
  have href : ∀ x y : V, orbitPartition G₀ x = orbitPartition G₀ y →
      P.cells x = P.cells y := by
    intro x y h
    exact hStable Qw x y (congrArg eUp h)
  refine ⟨fun c =>
      if hc : ∃ v, orbitPartition G₀ v = c then P.cells (Classical.choose hc)
      else P.cells (Classical.arbitrary V), ?_⟩
  intro v
  have hc : ∃ w, orbitPartition G₀ w = orbitPartition G₀ v := ⟨v, rfl⟩
  simp only []
  rw [dite_eq_left hc]
  exact href (Classical.choose hc) v (Classical.choose_spec hc)

/-! ## §4. Phantom symmetry -/

/-- `HasPhantomSymmetry G₀ G P`: `P` is the WL-stable (coarsest equitable)
partition of `G` and is **strictly coarser** than the `Aut(G₀)`-orbit partition:
some vertices `u, v` share a cell of `P` but no automorphism of `G₀` maps `u` to
`v`. -/
def HasPhantomSymmetry
    {I : Type w} [Fintype I] [DecidableEq I]
    (G₀ : Graphplay.SimpleGraph V)
    (G : Graphplay.WeightedGraph V)
    (P : EquitablePartition G I) : Prop :=
  IsWLStable G P ∧ ∃ u v : V, P.cells u = P.cells v ∧ ¬ sameOrbit G₀ u v

/-- Phantom symmetry, with the orbit relation unfolded: a pair of vertices in
one WL cell that no automorphism relates. -/
theorem hasPhantomSymmetry_iff
    {I : Type w} [Fintype I] [DecidableEq I]
    (G₀ : Graphplay.SimpleGraph V)
    (G : Graphplay.WeightedGraph V)
    (P : EquitablePartition G I) :
    HasPhantomSymmetry G₀ G P ↔
      IsWLStable G P ∧ ∃ u v : V, P.cells u = P.cells v ∧
        ∀ σ : Equiv.Perm V, IsGraphAut G₀ σ → σ u ≠ v := by
  unfold HasPhantomSymmetry sameOrbit
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u, v, hcol, hno⟩
    refine ⟨u, v, hcol, ?_⟩
    intro σ hσaut hσ; exact hno ⟨σ, hσaut, hσ⟩
  · rintro ⟨u, v, hcol, hno⟩
    refine ⟨u, v, hcol, ?_⟩
    rintro ⟨σ, hσaut, hσ⟩; exact hno σ hσaut hσ

/-! ## §5. Concrete phantom-symmetry witness (`C₆ ⊔ 2·K₃`) & CFI pairs

On any regular graph `G₀`, the 1-cell trivial partition (`cells := fun _ => ()`)
is equitable and automatically coarsest among all equitable partitions
(`IsWLStable`). Whenever `G₀` is regular without being vertex-transitive — for
instance, the 12-vertex disjoint union `C₆ ⊔ 2·K₃` below — its coarsest
equitable partition exhibits genuine `HasPhantomSymmetry`. -/

/-! ### §5a. A concrete CFI-flavoured pair: `C₆` vs `2·K₃` (1-WL collapse)

The full CFI lower bound (defeating k-WL for every constant `k ≥ 2`)
is proved in `cfi_kwl_lower_bound` below via the twisted parity lifts over
`K_{k+2}` (`Graphplay.Algorithm.ParityWL`).
Here we build the *smallest concrete witness of the phenomenon at dimension one*:
a pair of **non-isomorphic** graphs on six vertices that **1-WL (colour
refinement) cannot tell apart**.

* `cfiC6`  — the 6-cycle `C₆`  (`i ~ j ⇔ i ± 1 ≡ j  (mod 6)`).
* `cfi2K3` — two disjoint triangles `2·K₃` (`i ~ j ⇔ i ≠ j ∧ ⌊i/3⌋ = ⌊j/3⌋`).

Both are 2-regular, so the colour-refinement procedure that 1-WL runs — which
starts from the degree colour and can only split a colour class by *neighbour
colour multiset* — never refines past the single all-vertices-equal class on
either graph: the 1-WL stable colour is **constant** on both, hence identical.
Yet the graphs are non-isomorphic: `2·K₃` contains a triangle (`0,1,2`) while
`C₆` is triangle-free.  This is precisely the CFI phenomenon (WL-equitable
partition strictly coarser than the iso type) made fully concrete and machine
checked; it is the historical first example (folklore; see Cai–Fürer–Immerman
1992, §1, and Arvind–Köbler–Rattan–Verbitsky for the 1-WL/2-WL hierarchy). -/

/-- `C₆` adjacency on `Fin 6`: cyclic successor / predecessor. -/
def cfiAdjC6 (i j : Fin 6) : Prop := (i.val + 1) % 6 = j.val ∨ (j.val + 1) % 6 = i.val

/-- `2·K₃` adjacency on `Fin 6`: distinct vertices sharing a triple `{0,1,2}` or
`{3,4,5}`. -/
def cfiAdj2K3 (i j : Fin 6) : Prop := i ≠ j ∧ i.val / 3 = j.val / 3

instance (i j : Fin 6) : Decidable (cfiAdjC6 i j) := by unfold cfiAdjC6; infer_instance
instance (i j : Fin 6) : Decidable (cfiAdj2K3 i j) := by unfold cfiAdj2K3; infer_instance

/-- The 6-cycle `C₆` as a Graphplay `SimpleGraph (Fin 6)`. -/
def cfiC6 : Graphplay.SimpleGraph (Fin 6) where
  Adj := cfiAdjC6
  symm := by intro a b h; unfold cfiAdjC6 at *; tauto
  irrefl := by intro a; show ¬ cfiAdjC6 a a; revert a; decide

/-- The two-triangles graph `2·K₃` as a Graphplay `SimpleGraph (Fin 6)`. -/
def cfi2K3 : Graphplay.SimpleGraph (Fin 6) where
  Adj := cfiAdj2K3
  symm := by intro a b h; unfold cfiAdj2K3 at *; exact ⟨h.1.symm, h.2.symm⟩
  irrefl := by intro a; show ¬ cfiAdj2K3 a a; unfold cfiAdj2K3; simp

/-- Both witnesses are **2-regular** (every vertex has exactly two neighbours).
The `open scoped Classical` at the top of the file makes the ambient
`DecidablePred` on the filter the (non-computable) `Classical.propDecidable`; we
swap it for the computable per-pair instance via `Finset.filter_congr_decidable`
before discharging the finite check with `decide`. -/
theorem cfiC6_regular :
    ∀ i : Fin 6, (Finset.univ.filter (fun j => cfiC6.Adj i j)).card = 2 := by
  -- Closed, computable finite check on the *bare* predicate (the `Decidable`
  -- instance is the per-pair computable one, so `decide` reduces).
  have h : ∀ i : Fin 6,
      (Finset.univ.filter (fun j => cfiAdjC6 i j)).card = 2 := by decide
  intro i
  -- Bridge to the `cfiC6.Adj` form (defeq predicate, classical instance).
  rw [← Finset.filter_congr_decidable Finset.univ (fun j => cfiC6.Adj i j)
        (fun j => (inferInstance : Decidable (cfiAdjC6 i j)))]
  exact h i

theorem cfi2K3_regular :
    ∀ i : Fin 6, (Finset.univ.filter (fun j => cfi2K3.Adj i j)).card = 2 := by
  have h : ∀ i : Fin 6,
      (Finset.univ.filter (fun j => cfiAdj2K3 i j)).card = 2 := by decide
  intro i
  rw [← Finset.filter_congr_decidable Finset.univ (fun j => cfi2K3.Adj i j)
        (fun j => (inferInstance : Decidable (cfiAdj2K3 i j)))]
  exact h i

/-- **The witnesses are non-isomorphic.**  `2·K₃` has the triangle `{0,1,2}`;
`C₆` is triangle-free, so no graph isomorphism can exist between them.  Proved
through the `toMathlib` bridge so the statement uses Mathlib's `≃g`. -/
theorem cfi2K3_not_iso_cfiC6 :
    ¬ Nonempty (toMathlib cfi2K3 ≃g toMathlib cfiC6) := by
  rintro ⟨φ⟩
  -- `0,1,2` form a triangle in `2·K₃`.
  have h01 : (toMathlib cfi2K3).Adj 0 1 := by show cfiAdj2K3 0 1; decide
  have h12 : (toMathlib cfi2K3).Adj 1 2 := by show cfiAdj2K3 1 2; decide
  have h02 : (toMathlib cfi2K3).Adj 0 2 := by show cfiAdj2K3 0 2; decide
  -- Their images form a triangle in `C₆`.
  have i01 : (toMathlib cfiC6).Adj (φ 0) (φ 1) := φ.map_adj_iff.mpr h01
  have i12 : (toMathlib cfiC6).Adj (φ 1) (φ 2) := φ.map_adj_iff.mpr h12
  have i02 : (toMathlib cfiC6).Adj (φ 0) (φ 2) := φ.map_adj_iff.mpr h02
  -- `φ` is injective, so the three images are pairwise distinct.
  have n01 : φ 0 ≠ φ 1 := fun h => by have := φ.injective h; simp at this
  have n12 : φ 1 ≠ φ 2 := fun h => by have := φ.injective h; simp at this
  have n02 : φ 0 ≠ φ 2 := fun h => by have := φ.injective h; simp at this
  -- But `C₆` is triangle-free.
  have notri : ∀ a b c : Fin 6,
      cfiAdjC6 a b → cfiAdjC6 b c → cfiAdjC6 a c → a = b ∨ b = c ∨ a = c := by decide
  rcases notri (φ 0) (φ 1) (φ 2) i01 i12 i02 with h | h | h
  · exact n01 h
  · exact n12 h
  · exact n02 h

/-- **`C₆` and `2·K₃` are 1-WL indistinguishable** on the canonical `wlRawIter`:
both are 2-regular on 6 vertices, so the 1-WL iterate is constant at every round and
their histograms match. -/
theorem toMathlib_cfiC6_regular :
    ∀ v : Fin 6, (Finset.univ.filter (fun w => (toMathlib cfiC6).Adj v w)).card = 2 := by
  intro v
  have h := cfiC6_regular v
  rwa [Finset.filter_congr (fun w _ => show cfiC6.Adj v w ↔ (toMathlib cfiC6).Adj v w
    from Iff.rfl)] at h

theorem toMathlib_cfi2K3_regular :
    ∀ v : Fin 6, (Finset.univ.filter (fun w => (toMathlib cfi2K3).Adj v w)).card = 2 := by
  intro v
  have h := cfi2K3_regular v
  rwa [Finset.filter_congr (fun w _ => show cfi2K3.Adj v w ↔ (toMathlib cfi2K3).Adj v w
    from Iff.rfl)] at h

theorem wlIndistinguishable_cfiC6_cfi2K3 :
    WL.WlIndistinguishable (toMathlib cfiC6) (toMathlib cfi2K3) :=
  WL.wlIndistinguishable_of_regular _ _ toMathlib_cfiC6_regular toMathlib_cfi2K3_regular rfl

/-- The 0/1 complex adjacency `WeightedGraph` of a decidable Graphplay graph on
`Fin 6` (its Hamiltonian for the continuous-time quantum walk). -/
noncomputable def cfiWeighted (G : Graphplay.SimpleGraph (Fin 6))
    [DecidableRel G.Adj] : Graphplay.WeightedGraph (Fin 6) where
  adj := fun i j => if G.Adj i j then 1 else 0
  herm := by
    ext i j
    dsimp [Matrix.conjTranspose, Matrix.transpose, Matrix.map]
    by_cases h : G.Adj j i
    · rw [ite_eq_left h, ite_eq_left (G.symm h)]; simp
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (G.symm hc))]; simp
  loopless := by intro v; simp [G.irrefl v]

/-- Disjoint union `C₆ ⊔ 2·K₃` on `Fin 6 ⊕ Fin 6`: 2-regular on all 12 vertices,
with `C₆` triangle-free on the left summand and `2·K₃` made of triangles on the
right summand. -/
def cfiDisjointAdj : Fin 6 ⊕ Fin 6 → Fin 6 ⊕ Fin 6 → Prop
  | .inl i, .inl j => cfiAdjC6 i j
  | .inr i, .inr j => cfiAdj2K3 i j
  | _, _ => False

instance (x y : Fin 6 ⊕ Fin 6) : Decidable (cfiDisjointAdj x y) := by
  cases x <;> cases y <;> unfold cfiDisjointAdj <;> infer_instance

def cfiDisjoint : Graphplay.SimpleGraph (Fin 6 ⊕ Fin 6) where
  Adj := cfiDisjointAdj
  symm := by
    rintro (i | i) (j | j) h
    · exact cfiC6.symm h
    · exact h
    · exact h
    · exact cfi2K3.symm h
  irrefl := by
    rintro (i | i)
    · exact cfiC6.irrefl i
    · exact cfi2K3.irrefl i

/-- **Concrete phantom symmetry witness (`C₆ ⊔ 2·K₃`).**
On the 2-regular 12-vertex graph `cfiDisjoint`, the 1-cell trivial partition is
equitable and coarsest (`IsWLStable`), yet merges `.inr 0` (in a triangle) with
`.inl 0` (in triangle-free `C₆`), which lie in distinct `Aut`-orbits. -/
theorem exists_phantomSymmetry_c6_2k3 :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G₀ : Graphplay.SimpleGraph V) (G : Graphplay.WeightedGraph V)
      (_ : HasAutInvariantWeights G₀ G)
      (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (P : EquitablePartition G I),
      HasPhantomSymmetry G₀ G P := by
  let G₀ := cfiDisjoint
  let G : Graphplay.WeightedGraph (Fin 6 ⊕ Fin 6) :=
    { adj := fun x y => if cfiDisjointAdj x y then 1 else 0
      herm := by
        ext x y
        dsimp [Matrix.conjTranspose, Matrix.transpose, Matrix.map]
        by_cases h : cfiDisjointAdj y x
        · have h' : cfiDisjointAdj x y := G₀.symm h
          rw [ite_eq_left h, ite_eq_left h']; simp
        · have h' : ¬ cfiDisjointAdj x y := fun hc => h (G₀.symm hc)
          rw [ite_eq_right h, ite_eq_right h']; simp
      loopless := fun x => by simp [show ¬ cfiDisjointAdj x x from G₀.irrefl x] }
  have hAut : HasAutInvariantWeights G₀ G :=
    { invariant := fun σ hσ x y => by
        change (if cfiDisjointAdj (σ x) (σ y) then (1 : ℂ) else 0) =
          if cfiDisjointAdj x y then 1 else 0
        by_cases h : cfiDisjointAdj x y
        · have h' : cfiDisjointAdj (σ x) (σ y) := (hσ x y).mpr h
          rw [ite_eq_left h', ite_eq_left h]
        · have h' : ¬ cfiDisjointAdj (σ x) (σ y) := fun hc => h ((hσ x y).mp hc)
          rw [ite_eq_right h', ite_eq_right h]
      support_faithful := fun x y => by
        change (if cfiDisjointAdj x y then (1 : ℂ) else 0) ≠ 0 ↔ cfiDisjointAdj x y
        by_cases h : cfiDisjointAdj x y <;> simp [h] }
  have hrow : ∀ x : Fin 6 ⊕ Fin 6, ∑ z : Fin 6 ⊕ Fin 6, G.adj x z = 2 := by
    rintro (i | i)
    · rw [Fintype.sum_sum_type]
      have hL : (∑ j : Fin 6, G.adj (.inl i) (.inl j)) = 2 := by
        have heq : (∑ j : Fin 6, G.adj (.inl i) (.inl j)) =
            ∑ j : Fin 6, if cfiC6.Adj i j then (1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : cfiAdjC6 i j <;> simp [G, cfiDisjointAdj, cfiC6, h]
        rw [heq, Finset.sum_boole, cfiC6_regular i]
        norm_num
      have hR : (∑ j : Fin 6, G.adj (.inl i) (.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [G, cfiDisjointAdj]
      rw [hL, hR, add_zero]
    · rw [Fintype.sum_sum_type]
      have hL : (∑ j : Fin 6, G.adj (.inr i) (.inl j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        simp [G, cfiDisjointAdj]
      have hR : (∑ j : Fin 6, G.adj (.inr i) (.inr j)) = 2 := by
        have heq : (∑ j : Fin 6, G.adj (.inr i) (.inr j)) =
            ∑ j : Fin 6, if cfi2K3.Adj i j then (1 : ℂ) else 0 :=
          Finset.sum_congr rfl fun j _ => by
            by_cases h : cfiAdj2K3 i j <;> simp [G, cfiDisjointAdj, cfi2K3, h]
        rw [heq, Finset.sum_boole, cfi2K3_regular i]
        norm_num
      rw [hL, hR, zero_add]
  let P : EquitablePartition G Unit :=
    { cells := fun _ => ()
      uniform := fun i j x y _ _ => by
        cases i; cases j
        simp only [↓reduceIte, hrow x, hrow y] }
  have hStable : IsWLStable G P := fun _ _ _ _ => rfl
  refine ⟨Fin 6 ⊕ Fin 6, inferInstance, inferInstance, G₀, G, hAut,
    Unit, inferInstance, inferInstance, P, hStable, .inr 0, .inl 0, rfl, ?_⟩
  rintro ⟨σ, hσ, h0⟩
  have a01 : G₀.Adj (.inr 0) (.inr 1) := by show cfiAdj2K3 0 1; decide
  have a02 : G₀.Adj (.inr 0) (.inr 2) := by show cfiAdj2K3 0 2; decide
  have a12 : G₀.Adj (.inr 1) (.inr 2) := by show cfiAdj2K3 1 2; decide
  have s01 : G₀.Adj (.inl 0) (σ (.inr 1)) := by rw [← h0]; exact (hσ _ _).mpr a01
  have s02 : G₀.Adj (.inl 0) (σ (.inr 2)) := by rw [← h0]; exact (hσ _ _).mpr a02
  have s12 : G₀.Adj (σ (.inr 1)) (σ (.inr 2)) := (hσ _ _).mpr a12
  rcases h1 : σ (.inr 1) with b | b
  · rw [h1] at s01 s12
    rcases h2 : σ (.inr 2) with c | c
    · rw [h2] at s02 s12
      change cfiAdjC6 0 b at s01
      change cfiAdjC6 0 c at s02
      change cfiAdjC6 b c at s12
      have notri : ∀ b c : Fin 6, cfiAdjC6 0 b → cfiAdjC6 0 c → ¬ cfiAdjC6 b c := by decide
      exact notri b c s01 s02 s12
    · rw [h2] at s02; exact s02
  · rw [h1] at s01; exact s01

/-! ## §6. Reverse direction: when WL = orbit

The reverse "no phantom symmetry" condition is, generically, very
strong.  The cleanest classical statement uses **rank** of the
permutation group `Aut(G)` acting on `V`:

* A graph is **rank-3** iff `Aut(G)` has exactly three orbits on
  `V × V` (the diagonal, the edges, and the non-edges).
* These are exactly the **strongly regular graphs** whose
  automorphism group is also strongly transitive on edges and
  non-edges.

The Babai–Mathon characterization (Babai, *Acta Math. Hungar.* 1980;
Mathon, *Aequationes Math.* 1979; see also Cameron–Goethals–Seidel):
2-WL is *complete* on rank-3 graphs in the sense that it identifies
each `Aut`-orbit on pairs.  Equivalently:

* If `G` is rank-3 strongly regular and connected, the 2-WL stable
  partition coincides with the orbit partition.

For 1-WL the analogous statement is weaker: 1-WL = orbit holds for
*distance-regular* graphs of small diameter and for vertex-transitive
graphs whose only equitable partition is `{V}` (e.g. *normal Cayley
graphs* of nice groups).  -/

/-- A **strongly regular graph** with parameters `(n, k, λ, μ)`,
stated combinatorially: regular of degree `k`, every pair of
adjacent vertices has `λ` common neighbours, every pair of
non-adjacent distinct vertices has `μ`. -/
structure IsStronglyRegular
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graphplay.SimpleGraph V) (n k lam mu : ℕ) : Prop where
  card_eq : Fintype.card V = n
  regular : ∀ v : V, (Finset.univ.filter (G.Adj v)).card = k
  common_adj :
    ∀ u v : V, u ≠ v → G.Adj u v →
      (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card = lam
  common_nonadj :
    ∀ u v : V, u ≠ v → ¬ G.Adj u v →
      (Finset.univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card = mu

/-- Two ordered pairs are in the same **automorphism orbit on `V × V`** if some
graph automorphism maps one to the other componentwise (the diagonal action of
`Aut(G₀)` on pairs). -/
def samePairOrbit {V : Type u} (G₀ : Graphplay.SimpleGraph V) (p q : V × V) :
    Prop :=
  ∃ σ : Equiv.Perm V, IsGraphAut G₀ σ ∧ σ p.1 = q.1 ∧ σ p.2 = q.2

/-- A **rank-3** graph: the automorphism group `Aut(G₀)` has exactly **three
orbits** on `V × V` under the diagonal action.

Concretely: there is a set `R` of
three pairwise-distinct representative pairs such that every pair of `V × V`
lies in the `samePairOrbit`-class of exactly one representative, and the three
representatives lie in pairwise-distinct orbits.  For a non-trivial graph these
three orbits are necessarily the **diagonal** `{(x,x)}`, the **edges**
`{(x,y) : x ~ y}`, and the **non-edges** `{(x,y) : x ≠ y, x ≁ y}`; rank-3 graphs
are precisely the connected strongly-regular graphs whose automorphism group is
transitive on each of these three relations (Higman). -/
def IsRank3 {V : Type u} [Fintype V] [DecidableEq V]
    (G₀ : Graphplay.SimpleGraph V) : Prop :=
  ∃ r₁ r₂ r₃ : V × V,
    (¬ samePairOrbit G₀ r₁ r₂) ∧ (¬ samePairOrbit G₀ r₁ r₃) ∧
      (¬ samePairOrbit G₀ r₂ r₃) ∧
    (∀ p : V × V, samePairOrbit G₀ p r₁ ∨ samePairOrbit G₀ p r₂ ∨
      samePairOrbit G₀ p r₃)

/-- **Non-trivial rank-3 graphs are vertex-transitive (Higman).**  If
`Aut(G₀)` has three orbits on `V × V` and `G₀` has both an edge and a distinct
non-edge, then the three invariant pair classes (diagonal, edges, distinct
non-edges) are non-empty, so each is a single orbit.  In particular `Aut(G₀)` is
transitive on the diagonal, that is, on vertices. -/
theorem rank3_vertexTransitive
    {V : Type u} [Fintype V] [DecidableEq V]
    (G₀ : Graphplay.SimpleGraph V)
    (hRank3 : IsRank3 G₀)
    (hEdge : ∃ x y : V, G₀.Adj x y)
    (hNonEdge : ∃ x y : V, x ≠ y ∧ ¬ G₀.Adj x y) (u v : V) :
    sameOrbit G₀ u v := by
  classical
  obtain ⟨r₀, r₁, r₂, _, _, _, hcov⟩ := hRank3
  let r : Fin 3 → V × V := ![r₀, r₁, r₂]
  let kind : V × V → Fin 3 := fun p =>
    if p.1 = p.2 then 0 else if G₀.Adj p.1 p.2 then 1 else 2
  have hkind : ∀ {p q : V × V}, samePairOrbit G₀ p q → kind p = kind q := by
    rintro p q ⟨σ, hσ, h1, h2⟩
    have heq : p.1 = p.2 ↔ q.1 = q.2 := by rw [← h1, ← h2, σ.injective.eq_iff]
    have hadj : G₀.Adj p.1 p.2 ↔ G₀.Adj q.1 q.2 := by rw [← h1, ← h2]; exact (hσ p.1 p.2).symm
    dsimp only [kind]
    by_cases hd : p.1 = p.2
    · rw [ite_eq_left hd, ite_eq_left (heq.mp hd)]
    · have hd' : ¬ q.1 = q.2 := fun hc => hd (heq.mpr hc)
      rw [ite_eq_right hd, ite_eq_right hd']
      by_cases ha : G₀.Adj p.1 p.2
      · rw [ite_eq_left ha, ite_eq_left (hadj.mp ha)]
      · rw [ite_eq_right ha, ite_eq_right (fun hc => ha (hadj.mpr hc))]
  have hcov' : ∀ p : V × V, ∃ i : Fin 3, samePairOrbit G₀ p (r i) := fun p => by
    rcases hcov p with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  let f : Fin 3 → Fin 3 := fun i => kind (r i)
  have hsurj : Function.Surjective f := by
    intro k
    fin_cases k
    · obtain ⟨i, hi⟩ := hcov' (u, u)
      exact ⟨i, (hkind hi).symm.trans (by simp [kind])⟩
    · obtain ⟨x, y, hxy⟩ := hEdge
      have hne : x ≠ y := fun h => G₀.irrefl x (h ▸ hxy)
      obtain ⟨i, hi⟩ := hcov' (x, y)
      exact ⟨i, (hkind hi).symm.trans (by simp [kind, hne, hxy])⟩
    · obtain ⟨x, y, hne, hnxy⟩ := hNonEdge
      obtain ⟨i, hi⟩ := hcov' (x, y)
      exact ⟨i, (hkind hi).symm.trans (by simp [kind, hne, hnxy])⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  obtain ⟨i, hi⟩ := hcov' (u, u)
  obtain ⟨j, hj⟩ := hcov' (v, v)
  have hij : i = j := hinj (by
    change kind (r i) = kind (r j)
    rw [← hkind hi, ← hkind hj]
    simp [kind])
  subst hij
  rcases hi with ⟨σ, hσ, hu1, _⟩
  rcases hj with ⟨τ, hτ, hv1, _⟩
  refine ⟨τ⁻¹ * σ, isGraphAut_mul G₀ (isGraphAut_inv G₀ hτ) hσ, ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.Perm.coe_inv]
  rw [hu1, ← hv1, Equiv.symm_apply_apply]

/-- **Non-trivial rank-3 graphs have no phantom symmetry.**  By
`rank3_vertexTransitive` all vertices lie in one `Aut(G₀)`-orbit, so no
partition can merge vertices of different orbits. -/
theorem rank3_not_hasPhantomSymmetry
    {V : Type u} [Fintype V] [DecidableEq V]
    (G₀ : Graphplay.SimpleGraph V)
    (G : Graphplay.WeightedGraph V)
    (hRank3 : IsRank3 G₀)
    (hEdge : ∃ x y : V, G₀.Adj x y)
    (hNonEdge : ∃ x y : V, x ≠ y ∧ ¬ G₀.Adj x y)
    {I : Type w} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) :
    ¬ HasPhantomSymmetry G₀ G P := fun ⟨_, u, v, _, hno⟩ =>
  hno (rank3_vertexTransitive G₀ hRank3 hEdge hNonEdge u v)

/-! ### The 5-cycle is rank 3

`Aut(C₅)` is the dihedral group of order `10`; its orbits on ordered pairs are
the diagonal, the ten edges and the ten distinct non-edges. -/

/-- Adjacency of the 5-cycle on `Fin 5`. -/
def c5Adj (i j : Fin 5) : Prop := i + 1 = j ∨ j + 1 = i

instance (i j : Fin 5) : Decidable (c5Adj i j) := by unfold c5Adj; infer_instance

/-- The 5-cycle `C₅`. -/
def c5 : Graphplay.SimpleGraph (Fin 5) where
  Adj := c5Adj
  symm := by intro a b h; unfold c5Adj at *; tauto
  irrefl := by intro a; show ¬ c5Adj a a; revert a; decide

/-- The rotation `z ↦ z + a` of `C₅`. -/
def c5Shift (a : Fin 5) : Equiv.Perm (Fin 5) where
  toFun z := z + a
  invFun z := z - a
  left_inv z := (by decide : ∀ a z : Fin 5, z + a - a = z) a z
  right_inv z := (by decide : ∀ a z : Fin 5, z - a + a = z) a z

/-- The reflection `z ↦ a - z` of `C₅`. -/
def c5Flip (a : Fin 5) : Equiv.Perm (Fin 5) where
  toFun z := a - z
  invFun z := a - z
  left_inv z := (by decide : ∀ a z : Fin 5, a - (a - z) = z) a z
  right_inv z := (by decide : ∀ a z : Fin 5, a - (a - z) = z) a z

theorem c5Shift_isGraphAut (a : Fin 5) : IsGraphAut c5 (c5Shift a) := fun x y =>
  (by decide : ∀ a x y : Fin 5, c5Adj (x + a) (y + a) ↔ c5Adj x y) a x y

theorem c5Flip_isGraphAut (a : Fin 5) : IsGraphAut c5 (c5Flip a) := fun x y =>
  (by decide : ∀ a x y : Fin 5, c5Adj (a - x) (a - y) ↔ c5Adj x y) a x y

/-- **`C₅` is a rank-3 graph**: every ordered pair lies in the orbit of exactly
one of `(0,0)`, `(0,1)`, `(0,2)`. -/
theorem c5_isRank3 : IsRank3 c5 := by
  have hdiag : ∀ {p q : Fin 5 × Fin 5}, samePairOrbit c5 p q →
      (p.1 = p.2 ↔ q.1 = q.2) := by
    rintro p q ⟨σ, _, h1, h2⟩
    rw [← h1, ← h2, σ.injective.eq_iff]
  have hadj : ∀ {p q : Fin 5 × Fin 5}, samePairOrbit c5 p q →
      (c5Adj p.1 p.2 ↔ c5Adj q.1 q.2) := by
    rintro p q ⟨σ, hσ, h1, h2⟩
    rw [← h1, ← h2]
    exact (hσ p.1 p.2).symm
  have hcase : ∀ x y : Fin 5,
      y = x ∨ y = x + 1 ∨ x = y + 1 ∨ y = x + 2 ∨ x = y + 2 := by decide
  have s0 : ∀ x : Fin 5, x + -x = 0 := by decide
  have s1 : ∀ x : Fin 5, x + 1 + -x = 1 := by decide
  have s2 : ∀ x : Fin 5, x + 2 + -x = 2 := by decide
  have f0 : ∀ x : Fin 5, x - x = 0 := by decide
  have f1 : ∀ y : Fin 5, y + 1 - y = 1 := by decide
  have f2 : ∀ y : Fin 5, y + 2 - y = 2 := by decide
  refine ⟨(0, 0), (0, 1), (0, 2), ?_, ?_, ?_, ?_⟩
  · intro h
    exact absurd ((hdiag h).mp rfl) (by decide)
  · intro h
    exact absurd ((hdiag h).mp rfl) (by decide)
  · intro h
    exact absurd ((hadj h).mp (by decide)) (by decide)
  · rintro ⟨x, y⟩
    rcases hcase x y with h | h | h | h | h
    · exact Or.inl ⟨c5Shift (-x), c5Shift_isGraphAut (-x), s0 x, by rw [h]; exact s0 x⟩
    · exact Or.inr (Or.inl
        ⟨c5Shift (-x), c5Shift_isGraphAut (-x), s0 x, by rw [h]; exact s1 x⟩)
    · exact Or.inr (Or.inl
        ⟨c5Flip x, c5Flip_isGraphAut x, f0 x, by rw [h]; exact f1 y⟩)
    · exact Or.inr (Or.inr
        ⟨c5Shift (-x), c5Shift_isGraphAut (-x), s0 x, by rw [h]; exact s2 x⟩)
    · exact Or.inr (Or.inr
        ⟨c5Flip x, c5Flip_isGraphAut x, f0 x, by rw [h]; exact f2 y⟩)

/-- `C₅` satisfies the hypotheses of `rank3_vertexTransitive`. -/
example (u v : Fin 5) : sameOrbit c5 u v :=
  rank3_vertexTransitive c5 c5_isRank3 ⟨0, 1, show c5Adj 0 1 by decide⟩
    ⟨0, 2, by decide, show ¬ c5Adj 0 2 by decide⟩ u v

/-! ## §7. k-WL refinement and the k-arity orbit partition

The **k-WL** algorithm colours k-tuples of vertices rather than single vertices.
Its colours are invariant under automorphisms, so the `Aut(G)`-orbit partition of
`V^k` refines the k-WL stable partition.

The Cai–Fürer–Immerman theorem says the refinement can be strict in the strongest
sense: for every constant `k` there are non-isomorphic graphs that k-WL does not
distinguish.  `cfi_kwl_lower_bound` below proves this for the adjacency-aware step
with the parity lifts of `K_{k+2}`. -/

/-- The k-arity orbit partition: two k-tuples are equivalent iff
some **genuine graph automorphism** maps one to the other componentwise. -/
def kAritySameOrbit {V : Type u} (G : Graphplay.SimpleGraph V) (k : ℕ)
    (u v : Fin k → V) : Prop :=
  ∃ σ : Equiv.Perm V, IsGraphAut G σ ∧ ∀ i, σ (u i) = v i

/-- One round of the **weighted k-WL refinement step**.  The refined colour of
a `k`-tuple `t` records

* its current colour `colour t`, and
* for each coordinate `i : Fin k`, the **multiset over replacement vertices
  `w : V`** of the pair

  `(colour (t[i := w]),  fun j => G.adj (t j) w)`

  — the colour obtained by substituting `w` into coordinate `i`, **together
  with the weight profile of `w` against every coordinate of the tuple** in
  the graph `G`.

This is the weighted-graph analogue of `kWlStep` in
`Graphplay.Algorithm.WLRefinement` and `kRefineStep` in
`Graphplay.Integrations.WLRefinement`, with the adjacency data carried
explicitly so the step reads the graph: two tuples can only stay
colour-merged through a round if their substitution colours *and* the
substituted vertices' adjacency/weight profiles agree as multisets. -/
def kWlWeightedStep {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graphplay.WeightedGraph V) (k : ℕ)
    {I : Type w}
    (colour : (Fin k → V) → I) :
    (Fin k → V) → I × (Fin k → Multiset (I × (Fin k → ℂ))) :=
  fun t =>
    (colour t, fun i =>
      Finset.univ.val.map fun w : V =>
        (colour (Function.update t i w), fun j => G.adj (t j) w))

/-- Push a colour relabelling `e : I ≃ J` through the output of one weighted
k-WL step: relabel the head colour and the colour component of every
(substituted-colour, weight-profile) pair, leaving the weight profiles
untouched.  Used to compare the step data of two *different* graphs up to a
renaming of colours. -/
def kWlStepRelabel {I J : Type w} (e : I ≃ J) {k : ℕ} :
    I × (Fin k → Multiset (I × (Fin k → ℂ))) →
      J × (Fin k → Multiset (J × (Fin k → ℂ))) :=
  fun p => (e p.1, fun i => (p.2 i).map fun q => (e q.1, q.2))

/-- `colour` is a **k-WL-stable** colouring of `V^k` for the weighted graph
`G`: it is a fixed point of the weighted k-WL refinement step
`kWlWeightedStep` — one further round neither splits nor merges any colour
class.  Spelled as an iff (mirroring `Graphplay.Integrations.WLRefinement.
IsKWLStable`): two tuples receive the same refined colour exactly when they
already share a colour.

The definition **reads the graph**: the refinement step records, for each
coordinate and each replacement vertex `w`, the substituted colour together
with `w`'s weight profile `fun j => G.adj (t j) w` against the tuple.  So a
colouring is stable only when its colour classes are invariant under
adjacency-aware refinement — e.g. the constant colouring is stable on a
regular 0/1 weighting (every adjacency row has the same entry multiset,
`constColour_isKWLStable`) but *not* on a weighting whose rows have two
distinct entry multisets, which the step immediately separates. -/
def IsKWLStable {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graphplay.WeightedGraph V) (k : ℕ)
    {I : Type w} [Fintype I] [DecidableEq I]
    (colour : (Fin k → V) → I) : Prop :=
  ∀ u v : Fin k → V,
    kWlWeightedStep G k colour u = kWlWeightedStep G k colour v ↔
      colour u = colour v

/-- A 0/1-valued vector with exactly `d` ones has entry multiset
`d • {1} + (card V − d) • {0}`: the normal form used to compare the adjacency
rows of regular graphs under the weighted k-WL step. -/
lemma map_ite_row_multiset {V : Type u} [Fintype V] [DecidableEq V]
    (f : V → ℂ) (P : V → Prop) [DecidablePred P] (d : ℕ)
    (hf : ∀ w, f w = if P w then 1 else 0)
    (hd : (Finset.univ.filter P).card = d) :
    Finset.univ.val.map f
      = Multiset.replicate d (1 : ℂ)
        + Multiset.replicate (Fintype.card V - d) 0 := by
  have hsplit : Finset.univ.val
      = Multiset.filter P Finset.univ.val
        + Multiset.filter (fun w => ¬ P w) Finset.univ.val :=
    (Multiset.filter_add_not P Finset.univ.val).symm
  have hcard1 : Multiset.card (Multiset.filter P Finset.univ.val) = d := by
    rw [← Finset.filter_val]; exact hd
  have hcard2 : Multiset.card
      (Multiset.filter (fun w => ¬ P w) Finset.univ.val)
      = Fintype.card V - d := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset V)) (p := P)
    rw [Finset.card_univ] at h
    rw [← Finset.filter_val]
    show (Finset.univ.filter fun w => ¬ P w).card = Fintype.card V - d
    omega
  calc Finset.univ.val.map f
      = (Multiset.filter P Finset.univ.val).map f
        + (Multiset.filter (fun w => ¬ P w) Finset.univ.val).map f := by
        rw [← Multiset.map_add, ← hsplit]
    _ = Multiset.replicate d (1 : ℂ)
        + Multiset.replicate (Fintype.card V - d) 0 := by
        congr 1
        · rw [Multiset.map_congr rfl
            (fun w hw => by rw [hf w, ite_eq_left (Multiset.mem_filter.mp hw).2]),
            Multiset.map_const', hcard1]
        · rw [Multiset.map_congr rfl
            (fun w hw => by rw [hf w, ite_eq_right (Multiset.mem_filter.mp hw).2]),
            Multiset.map_const', hcard2]

/-- On the 0/1 weighting of a **2-regular** graph on `Fin 6`, the weighted
1-WL step sends the constant colouring of every tuple to one and the same
normal form: head colour `()`, and per-coordinate multiset "two ones, four
zeros" (each row of a 2-regular 0/1 adjacency matrix has exactly that entry
multiset).  This is the computation behind both the stability of the constant
colouring (`constColour_isKWLStable`) and the cross-graph step matching in
`cfi_1wl_indistinguishable`. -/
lemma kWlWeightedStep_const_unit (G : Graphplay.SimpleGraph (Fin 6))
    [DecidableRel G.Adj]
    (hreg : ∀ i : Fin 6, (Finset.univ.filter (fun j => G.Adj i j)).card = 2)
    (t : Fin 1 → Fin 6) :
    kWlWeightedStep (cfiWeighted G) 1 (fun _ : Fin 1 → Fin 6 => ()) t
      = ((), fun _ : Fin 1 =>
          (Multiset.replicate 2 (1 : ℂ) + Multiset.replicate 4 0).map
            (fun c => ((), fun _ : Fin 1 => c))) := by
  have hrow : Finset.univ.val.map (fun w => (cfiWeighted G).adj (t 0) w)
      = Multiset.replicate 2 (1 : ℂ) + Multiset.replicate 4 0 := by
    have h := map_ite_row_multiset
      (f := fun w => (cfiWeighted G).adj (t 0) w)
      (P := fun w => G.Adj (t 0) w) (d := 2)
      (fun w => by by_cases h : G.Adj (t 0) w <;> simp [cfiWeighted, h])
      (hreg (t 0))
    simpa using h
  unfold kWlWeightedStep
  refine congrArg (Prod.mk ()) ?_
  funext i
  have hcomp : Finset.univ.val.map
        (fun w : Fin 6 => ((), fun j : Fin 1 => (cfiWeighted G).adj (t j) w))
      = (Finset.univ.val.map (fun w => (cfiWeighted G).adj (t 0) w)).map
          (fun c : ℂ => ((), fun _ : Fin 1 => c)) := by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl (fun w _ => by
      simp only [Function.comp_apply]
      refine congrArg (Prod.mk ()) ?_
      funext j
      rw [Subsingleton.elim j (0 : Fin 1)])
  rw [hcomp, hrow]

/-- On the 0/1 weighting of a 2-regular graph on `Fin 6`, the constant
colouring of `Fin 1 → Fin 6` is 1-WL-stable: every adjacency row
has the same entry multiset (two ones, four zeros), so the adjacency-aware
refinement step cannot split the single colour class.  Regularity is doing
real work here — on a weighting with two distinct row multisets the constant
colouring is *not* stable for this definition. -/
lemma constColour_isKWLStable (G : Graphplay.SimpleGraph (Fin 6))
    [DecidableRel G.Adj]
    (hreg : ∀ i : Fin 6, (Finset.univ.filter (fun j => G.Adj i j)).card = 2) :
    IsKWLStable (cfiWeighted G) 1 (fun _ : Fin 1 → Fin 6 => ()) := by
  intro u v
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [kWlWeightedStep_const_unit G hreg u, kWlWeightedStep_const_unit G hreg v]

/-- **1-WL cannot distinguish `C₆` from `2·K₃` (concrete CFI witness, dimension 1).**

There exist two **non-isomorphic** Graphplay graphs `G, H` on `Fin 6`, both
`2`-regular, equipped with their complex adjacency Hamiltonians `GW, HW`, and a
`1`-WL-stable colouring of `Fin 1 → Fin 6` on each (the constant colour, which is
the colour-refinement fixed point of a *regular* graph) that **agree under
a colour relabelling** — so 1-WL produces identical output on the two graphs and
cannot witness their non-isomorphism.

The conclusion pins down the *actual* witnesses `G := cfiC6`, `H := cfi2K3`.
The regularity conjuncts (`cfiC6_regular`, `cfi2K3_regular`) certify
that "constant 1-WL colour" is the *correct* colour-refinement output — for a
`d`-regular graph 1-WL starts from the (constant) degree colour and refines a class
only by neighbour-colour multiset, so it never refines past the single class.
The stability witnesses *use* 2-regularity (`constColour_isKWLStable` —
every adjacency row must have the same entry multiset), and the final conjunct
matches not just the colours but the **entire refinement-step data** of the two
graphs (`kWlStepRelabel`-intertwining), so the weight profiles that 1-WL sees on
`C₆` and on `2·K₃` really are indistinguishable.  The non-isomorphism conjunct
(`cfi2K3_not_iso_cfiC6`) certifies the graphs differ (`2·K₃` has a
triangle, `C₆` does not).  This is the fully-proved `k = 1` instance of the CFI
lower bound `cfi_kwl_lower_bound`. -/
theorem cfi_1wl_indistinguishable :
    ∃ (G H : Graphplay.SimpleGraph (Fin 6))
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      -- the graphs are non-isomorphic
      (¬ Nonempty (toMathlib G ≃g toMathlib H)) ∧
      -- both are 2-regular (so the 1-WL colour is constant)
      (∀ i : Fin 6, (Finset.univ.filter (fun j => G.Adj i j)).card = 2) ∧
      (∀ i : Fin 6, (Finset.univ.filter (fun j => H.Adj i j)).card = 2) ∧
      -- yet 1-WL produces matching stable colourings of `Fin 1 → V`,
      -- with matching refinement-step data
      ∃ (GW HW : Graphplay.WeightedGraph (Fin 6))
        (I : Type) (_ : Fintype I) (_ : DecidableEq I)
        (cG cH : (Fin 1 → Fin 6) → I)
        (_hcG : IsKWLStable GW 1 cG) (_hcH : IsKWLStable HW 1 cH) (e : I ≃ I),
        (∀ t : Fin 1 → Fin 6, e (cG t) = cH t) ∧
        (∀ t : Fin 1 → Fin 6,
          kWlStepRelabel e (kWlWeightedStep GW 1 cG t)
            = kWlWeightedStep HW 1 cH t) := by
  classical
  -- Witnesses `G := cfi2K3`, `H := cfiC6` (order chosen to match the
  -- non-isomorphism lemma `cfi2K3_not_iso_cfiC6 : ¬ (toMathlib cfi2K3 ≃g toMathlib cfiC6)`).
  refine ⟨cfi2K3, cfiC6, inferInstance, inferInstance,
    cfi2K3_not_iso_cfiC6, cfi2K3_regular, cfiC6_regular,
    cfiWeighted cfi2K3, cfiWeighted cfiC6, Unit, inferInstance, inferInstance,
    (fun _ => ()), (fun _ => ()),
    constColour_isKWLStable cfi2K3 cfi2K3_regular,
    constColour_isKWLStable cfiC6 cfiC6_regular,
    Equiv.refl Unit, fun t => rfl, fun t => ?_⟩
  -- Both step outputs reduce to the same normal form (two ones, four zeros
  -- per row), because *both* graphs are 2-regular; relabelling by the
  -- identity is then transparent.
  rw [kWlWeightedStep_const_unit cfi2K3 cfi2K3_regular t,
    kWlWeightedStep_const_unit cfiC6 cfiC6_regular t]
  simp only [kWlStepRelabel, Equiv.refl_apply, Multiset.map_map]
  rfl

/-! ### The Cai–Fürer–Immerman-type `k`-WL lower bound (`k ≥ 2`)

Built from the twisted parity-lift pair `X₀(K_{k+2})`, `X⋆(K_{k+2})` of
`Graphplay.Algorithm.ParityWL`:
- non-isomorphism holds by $\mathbb{F}_2$ coset duality (`ParityWL.cfiGraphZero_not_iso_star`);
- the canonical weighted `k`-WL iterates `kWlWIter` agree along a single tuple
  bijection at every round, because the vertex bijection `ParityWL.cfiStepBijection`
  preserves both the substituted colours and the weight profiles in all coordinates
  `i : Fin k`;
- the iterates stabilise after finitely many rounds by monotone partition cardinality
  on the finite space `Fin k → V`, which also yields matching stable colourings. -/

/-- A Mathlib simple graph as a `Graphplay.SimpleGraph`. -/
def ofMathlib {V : Type u} (G : _root_.SimpleGraph V) :
    Graphplay.SimpleGraph V where
  Adj := G.Adj
  symm := fun h => G.symm.symm _ _ h
  irrefl := G.loopless.irrefl

/-- The `0/1` weighting of a simple graph. -/
noncomputable def toUnitWeighted {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graphplay.SimpleGraph V) : Graphplay.WeightedGraph V where
  adj := fun i j => if G.Adj i j then 1 else 0
  herm := by
    ext i j
    dsimp [Matrix.conjTranspose, Matrix.transpose, Matrix.map]
    by_cases h : G.Adj j i
    · rw [ite_eq_left h, ite_eq_left (G.symm h)]; simp
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (G.symm hc))]; simp
  loopless := by intro v; simp [G.irrefl v]

/-- The unit weighting is supported exactly on the edges. -/
theorem toUnitWeighted_faithful {V : Type u} [Fintype V] [DecidableEq V]
    (G : Graphplay.SimpleGraph V) (x y : V) :
    (toUnitWeighted G).adj x y ≠ 0 ↔ G.Adj x y := by
  by_cases h : G.Adj x y <;> simp [toUnitWeighted, h]

/-- Colour type of the canonical weighted `k`-WL iterate at round `r`. -/
def kWlWType (k : ℕ) : ℕ → Type
  | 0 => Fin k → Fin k → Bool × Bool
  | r + 1 => kWlWType k r × (Fin k → Multiset (kWlWType k r × (Fin k → ℂ)))

/-- Round `0` of weighted `k`-WL: the atomic type of a tuple (equalities and
nonzero weights among its entries). -/
noncomputable def kWlWInit {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k : ℕ) (t : Fin k → V) : kWlWType k 0 :=
  fun i j => (decide (t i = t j), decide (GW.adj (t i) (t j) ≠ 0))

/-- The **canonical weighted `k`-WL iterate**: `r` rounds of `kWlWeightedStep` from the
atomic-type colouring `kWlWInit`. -/
noncomputable def kWlWIter {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k : ℕ) :
    ∀ r : ℕ, (Fin k → V) → kWlWType k r
  | 0 => kWlWInit GW k
  | r + 1 => kWlWeightedStep GW k (kWlWIter GW k r)

private theorem kWlWIter_fst_eq {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k r : ℕ) (t : Fin k → V) :
    (kWlWIter GW k (r + 1) t).1 = kWlWIter GW k r t := rfl

private theorem kWlWIter_eq_of_succ_eq {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k r : ℕ) {u v : Fin k → V}
    (h : kWlWIter GW k (r + 1) u = kWlWIter GW k (r + 1) v) :
    kWlWIter GW k r u = kWlWIter GW k r v :=
  congrArg Prod.fst h

private theorem kWlWIter_zero_eq_of_eq {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k : ℕ) :
    ∀ r : ℕ, ∀ {u v : Fin k → V}, kWlWIter GW k r u = kWlWIter GW k r v →
      kWlWIter GW k 0 u = kWlWIter GW k 0 v
  | 0, _, _, h => h
  | r + 1, _, _, h => kWlWIter_zero_eq_of_eq GW k r (kWlWIter_eq_of_succ_eq GW k r h)

private theorem kWlW_image_card_mono {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k r : ℕ) :
    (Finset.univ.image (kWlWIter GW k r)).card
      ≤ (Finset.univ.image (kWlWIter GW k (r + 1))).card := by
  let π : kWlWType k (r + 1) → kWlWType k r := fun p => p.1
  have hImg : (Finset.univ.image (kWlWIter GW k (r + 1))).image π
      = Finset.univ.image (kWlWIter GW k r) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨kWlWIter GW k (r + 1) t, ⟨t, rfl⟩, rfl⟩
  rw [← hImg]
  exact Finset.card_image_le

private theorem kWlW_exists_stabilize {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k : ℕ) :
    ∃ N : ℕ,
      (Finset.univ.image (kWlWIter GW k N)).card
        = (Finset.univ.image (kWlWIter GW k (N + 1))).card := by
  have hstep : ∀ m : ℕ,
      (∃ r < m, (Finset.univ.image (kWlWIter GW k r)).card
        = (Finset.univ.image (kWlWIter GW k (r + 1))).card) ∨
      m ≤ (Finset.univ.image (kWlWIter GW k m)).card := by
    intro m
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with ⟨r, hr, heq⟩ | hle
      · exact Or.inl ⟨r, Nat.lt_succ_of_lt hr, heq⟩
      · have hmono := kWlW_image_card_mono GW k n
        by_cases heq : (Finset.univ.image (kWlWIter GW k n)).card
            = (Finset.univ.image (kWlWIter GW k (n + 1))).card
        · exact Or.inl ⟨n, Nat.lt_succ_self n, heq⟩
        · exact Or.inr (by omega)
  rcases hstep (Fintype.card (Fin k → V) + 1) with ⟨r, _, heq⟩ | hge
  · exact ⟨r, heq⟩
  · exfalso
    have hle : (Finset.univ.image (kWlWIter GW k (Fintype.card (Fin k → V) + 1))).card
        ≤ Fintype.card (Fin k → V) := by
      calc (Finset.univ.image (kWlWIter GW k (Fintype.card (Fin k → V) + 1))).card
          ≤ (Finset.univ : Finset (Fin k → V)).card := Finset.card_image_le
        _ = Fintype.card (Fin k → V) := Finset.card_univ
    omega

private theorem kWlW_stable_of_card_eq {V : Type} [Fintype V] [DecidableEq V]
    (GW : Graphplay.WeightedGraph V) (k N : ℕ)
    (hcard : (Finset.univ.image (kWlWIter GW k N)).card
      = (Finset.univ.image (kWlWIter GW k (N + 1))).card) :
    ∀ u v : Fin k → V,
      kWlWeightedStep GW k (kWlWIter GW k N) u = kWlWeightedStep GW k (kWlWIter GW k N) v ↔
        kWlWIter GW k N u = kWlWIter GW k N v := by
  let π : kWlWType k (N + 1) → kWlWType k N := fun p => p.1
  have hImg : (Finset.univ.image (kWlWIter GW k (N + 1))).image π
      = Finset.univ.image (kWlWIter GW k N) := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩; exact ⟨kWlWIter GW k (N + 1) t, ⟨t, rfl⟩, rfl⟩
  have hcard' : ((Finset.univ.image (kWlWIter GW k (N + 1))).image π).card
      = (Finset.univ.image (kWlWIter GW k (N + 1))).card := by
    rw [hImg, hcard]
  have hinj : Set.InjOn π (Finset.univ.image (kWlWIter GW k (N + 1)) : Set (kWlWType k (N + 1))) :=
    Finset.injOn_of_card_image_eq hcard'
  intro u v
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro heq
    exact hinj
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u)))
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      heq

private theorem kWlStepRelabel_refl {I : Type w} {k : ℕ}
    (p : I × (Fin k → Multiset (I × (Fin k → ℂ)))) :
    kWlStepRelabel (Equiv.refl I) p = p := by
  rcases p with ⟨a, f⟩
  apply Prod.ext
  · rfl
  · funext i
    simp [kWlStepRelabel]

/-- The even parity lift `X₀(K_{k+2})` as a `Graphplay.SimpleGraph`. -/
def cfiPairZero (k : ℕ) : Graphplay.SimpleGraph (ParityWL.CfiVertex k) :=
  ofMathlib (ParityWL.cfiGraphZero k)

/-- The odd parity lift `X⋆(K_{k+2})`, transported to the same vertex type. -/
def cfiPairStar (k : ℕ) : Graphplay.SimpleGraph (ParityWL.CfiVertex k) :=
  ofMathlib (ParityWL.cfiGraphStar k)

/-- **`IsCFIGraph k G`**: `G` has a non-isomorphic partner on the same vertex set that
canonical weighted `k`-WL cannot separate from it, in the sense that the colour
histograms of `kWlWIter` on the unit weightings coincide at every round. -/
def IsCFIGraph (k : ℕ) {V : Type} [Fintype V] [DecidableEq V]
    (G : Graphplay.SimpleGraph V) : Prop :=
  ∃ H : Graphplay.SimpleGraph V,
    (¬ Nonempty (toMathlib G ≃g toMathlib H)) ∧
    ∀ r : ℕ, Finset.univ.val.map (kWlWIter (toUnitWeighted G) k r)
      = Finset.univ.val.map (kWlWIter (toUnitWeighted H) k r)

/-- **The parity-lift pair over `K_{k+2}` is `k`-WL-indistinguishable (`k ≥ 2`).**
`cfiPairZero k` and `cfiPairStar k` are non-isomorphic, their canonical weighted `k`-WL
histograms agree at **every round**, and the common stable partition is non-trivial: the
round-`N` colourings `cG`, `cH` at a stabilization round are `IsKWLStable`, non-constant,
and have identical refinement-step histograms. -/
theorem cfiPair_kwl_indistinguishable (k : ℕ) (hk : 2 ≤ k) :
    (¬ Nonempty (toMathlib (cfiPairZero k) ≃g toMathlib (cfiPairStar k))) ∧
    (∀ r : ℕ,
      Finset.univ.val.map (kWlWIter (toUnitWeighted (cfiPairZero k)) k r)
        = Finset.univ.val.map (kWlWIter (toUnitWeighted (cfiPairStar k)) k r)) ∧
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
      (cG cH : (Fin k → ParityWL.CfiVertex k) → I)
      (_hcG : IsKWLStable (toUnitWeighted (cfiPairZero k)) k cG)
      (_hcH : IsKWLStable (toUnitWeighted (cfiPairStar k)) k cH)
      (_hnontrivG : ∃ s t : Fin k → ParityWL.CfiVertex k, cG s ≠ cG t)
      (_hnontrivH : ∃ s t : Fin k → ParityWL.CfiVertex k, cH s ≠ cH t)
      (e : I ≃ I),
      Finset.univ.val.map
          (fun t : Fin k → ParityWL.CfiVertex k =>
            kWlStepRelabel e (kWlWeightedStep (toUnitWeighted (cfiPairZero k)) k cG t))
        = Finset.univ.val.map
            (fun t : Fin k → ParityWL.CfiVertex k =>
              kWlWeightedStep (toUnitWeighted (cfiPairStar k)) k cH t) := by
  classical
  let V := ParityWL.CfiVertex k
  let G : Graphplay.SimpleGraph V := cfiPairZero k
  let H : Graphplay.SimpleGraph V := cfiPairStar k
  let GW := toUnitWeighted G
  let HW := toUnitWeighted H
  let eV := ParityWL.kmLiftVertexEquiv (m := k + 2) (by omega)
  have hnot_iso : ¬ Nonempty (toMathlib G ≃g toMathlib H) := by
    rintro ⟨iso⟩
    have hG : toMathlib G = ParityWL.cfiGraphZero k := by ext x y; rfl
    have hH : toMathlib H = ParityWL.cfiGraphStar k := by ext x y; rfl
    rw [hG, hH] at iso
    exact ParityWL.cfiGraphZero_not_iso_star (by omega : 1 ≤ k) ⟨iso⟩
  -- Key CFI weighted-tower invariance: `CfiTupleRel x y → kWlWIter GW k r x = kWlWIter HW k r (eV.symm ∘ y)`
  have hinv : ∀ (r : ℕ)
      (x : Fin k → V)
      (y : Fin k → ParityWL.ParityLiftVertex (ParityWL.KmGraph (k + 2)) (ParityWL.defectZero (by omega))),
      ParityWL.CfiTupleRel x y →
      kWlWIter GW k r x = kWlWIter HW k r (fun i => eV.symm (y i)) := by
    intro r
    induction r with
    | zero =>
      intro x y hrel
      funext i j
      have hat := ParityWL.cfiTupleRel_preserves_atomic hrel i j
      dsimp only [kWlWIter, kWlWInit]
      simp only [Prod.mk.injEq, decide_eq_decide]
      refine ⟨?_, ?_⟩
      · rw [hat.1]
        exact ⟨fun h => congrArg eV.symm h, fun h => eV.symm.injective h⟩
      · rw [toUnitWeighted_faithful G, toUnitWeighted_faithful H]
        change (ParityWL.parityLiftGraph (ParityWL.KmGraph (k + 2)) 0).Adj (x i) (x j) ↔
          (ParityWL.parityLiftGraph (ParityWL.KmGraph (k + 2)) (ParityWL.defectZero (by omega))).Adj
            (eV (eV.symm (y i))) (eV (eV.symm (y j)))
        simp [hat.2]
    | succ m ih =>
      intro x y hrel
      obtain ⟨β, hβ_adj, hβ_rel⟩ := ParityWL.cfiStepBijection hrel
      dsimp only [kWlWIter, kWlWeightedStep]
      apply Prod.ext
      · exact ih x y hrel
      · dsimp only
        funext i
        let β' : V ≃ V := β.trans eV.symm
        rw [← ParityWL.multiset_map_univ_equiv β'
          (fun w => (kWlWIter HW k m (Function.update (fun j => eV.symm (y j)) i w),
            fun j => HW.adj (eV.symm (y j)) w))]
        refine Multiset.map_congr rfl fun w _ => ?_
        have hupd : Function.update (fun j => eV.symm (y j)) i (β' w)
            = fun j => eV.symm (Function.update y i (β w) j) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [β']
          · simp [Function.update_of_ne hji]
        apply Prod.ext
        · rw [hupd]
          exact ih (Function.update x i w) (Function.update y i (β w)) (hβ_rel w i)
        · funext j
          have hadj_iff : G.Adj (x j) w ↔ H.Adj (eV.symm (y j)) (β' w) := by
            change (ParityWL.parityLiftGraph (ParityWL.KmGraph (k + 2)) 0).Adj (x j) w ↔
              (ParityWL.parityLiftGraph (ParityWL.KmGraph (k + 2)) (ParityWL.defectZero (by omega))).Adj
                (eV (eV.symm (y j))) (eV (eV.symm (β w)))
            simp [hβ_adj w j]
          dsimp only [GW, HW, toUnitWeighted]
          by_cases hadj : G.Adj (x j) w
          · rw [ite_eq_left hadj, ite_eq_left (hadj_iff.mp hadj)]
          · rw [ite_eq_right hadj, ite_eq_right (fun h => hadj (hadj_iff.mpr h))]
  -- Global tuple bijection `Φ'` matching `kWlWIter` at every round.
  let Φ' : (Fin k → V) ≃ (Fin k → V) :=
    (ParityWL.cfiTupleBijection k).trans (Equiv.arrowCongr (Equiv.refl (Fin k)) eV.symm)
  have hΦ'_eq : ∀ (r : ℕ) (x : Fin k → V),
      kWlWIter GW k r x = kWlWIter HW k r (Φ' x) := fun r x =>
    hinv r x (ParityWL.cfiTupleBijection k x) (ParityWL.cfiTupleBijection_rel k x)
  have himg_eq : ∀ r : ℕ,
      Finset.univ.image (kWlWIter GW k r) = Finset.univ.image (kWlWIter HW k r) := by
    intro r
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨Φ' x, (hΦ'_eq r x).symm⟩
    · rintro ⟨y, rfl⟩; exact ⟨Φ'.symm y, by simpa using hΦ'_eq r (Φ'.symm y)⟩
  -- A stabilization round `N` for `GW` also stabilizes `HW`.
  obtain ⟨N, hstabG_card⟩ := kWlW_exists_stabilize GW k
  have hstabH_card : (Finset.univ.image (kWlWIter HW k N)).card
      = (Finset.univ.image (kWlWIter HW k (N + 1))).card := by
    rw [← himg_eq N, ← himg_eq (N + 1)]; exact hstabG_card
  have hstabG_raw := kWlW_stable_of_card_eq GW k N hstabG_card
  have hstabH_raw := kWlW_stable_of_card_eq HW k N hstabH_card
  -- Finite colour alphabet `I` = attained round-`N` colours
  let I : Type := {c : kWlWType k N // c ∈ Finset.univ.image (kWlWIter GW k N)}
  let : Fintype I := Finset.fintypeCoeSort _
  let cG : (Fin k → V) → I := fun t =>
    ⟨kWlWIter GW k N t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  let cH : (Fin k → V) → I := fun t =>
    ⟨kWlWIter HW k N t, by rw [himg_eq N]; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩
  -- Lifting step equality between `I` and `kWlWType k N` via `Subtype.val`
  have hstep_map : ∀ (W : Graphplay.WeightedGraph V) (c : (Fin k → V) → I) (t : Fin k → V),
      (kWlWeightedStep W k (fun s => (c s).1) t)
        = ((kWlWeightedStep W k c t).1.1,
           fun i => ((kWlWeightedStep W k c t).2 i).map fun q => (q.1.1, q.2)) := by
    intro W c t
    apply Prod.ext
    · rfl
    · funext i
      dsimp only [kWlWeightedStep]
      rw [Multiset.map_map]
      rfl
  have hstep_inj : ∀ {W : Graphplay.WeightedGraph V} {c₁ c₂ : (Fin k → V) → I} {u v : Fin k → V},
      kWlWeightedStep W k (fun s => (c₁ s).1) u = kWlWeightedStep W k (fun s => (c₂ s).1) v →
      kWlWeightedStep W k c₁ u = kWlWeightedStep W k c₂ v := by
    intro W c₁ c₂ u v h
    have hf : (fun q : I × (Fin k → ℂ) => (q.1.1, q.2))
        |> Function.Injective := by
      rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Subtype.ext heq.1) heq.2
    rw [hstep_map W c₁ u, hstep_map W c₂ v] at h
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst h)
    · funext i
      exact Multiset.map_injective hf (congrFun (congrArg Prod.snd h) i)
  have hcG : IsKWLStable GW k cG := by
    intro u v
    constructor
    · intro h
      have hraw : kWlWeightedStep GW k (kWlWIter GW k N) u
          = kWlWeightedStep GW k (kWlWIter GW k N) v := by
        change kWlWeightedStep GW k (fun s => (cG s).1) u = kWlWeightedStep GW k (fun s => (cG s).1) v
        rw [hstep_map, hstep_map, h]
      exact Subtype.ext ((hstabG_raw u v).mp hraw)
    · intro h
      have hraw : kWlWeightedStep GW k (fun s => (cG s).1) u
          = kWlWeightedStep GW k (fun s => (cG s).1) v :=
        (hstabG_raw u v).mpr (congrArg Subtype.val h)
      exact hstep_inj hraw
  have hcH : IsKWLStable HW k cH := by
    intro u v
    constructor
    · intro h
      have hraw : kWlWeightedStep HW k (kWlWIter HW k N) u
          = kWlWeightedStep HW k (kWlWIter HW k N) v := by
        change kWlWeightedStep HW k (fun s => (cH s).1) u = kWlWeightedStep HW k (fun s => (cH s).1) v
        rw [hstep_map, hstep_map, h]
      exact Subtype.ext ((hstabH_raw u v).mp hraw)
    · intro h
      have hraw : kWlWeightedStep HW k (fun s => (cH s).1) u
          = kWlWeightedStep HW k (fun s => (cH s).1) v :=
        (hstabH_raw u v).mpr (congrArg Subtype.val h)
      exact hstep_inj hraw
  -- Non-triviality (`2 ≤ k`): constant tuple vs tuple with `t 0 ≠ t 1`
  let v₀ : V := ⟨⟨0, by omega⟩, ⟨fun _ => 0, by simp⟩⟩
  let v₁ : V := ⟨⟨1, by omega⟩, ⟨fun _ => 0, by simp⟩⟩
  have hv01 : v₀ ≠ v₁ := by
    intro heq
    have h1 := congrArg Sigma.fst heq
    simp [v₀, v₁] at h1
  let s₀ : Fin k → V := fun _ => v₀
  let t₀ : Fin k → V := fun i => if i = ⟨0, by omega⟩ then v₀ else v₁
  have hs0_ne_t0 : ∀ W : Graphplay.WeightedGraph V, kWlWIter W k N s₀ ≠ kWlWIter W k N t₀ := by
    intro W heq
    have h0 := kWlWIter_zero_eq_of_eq W k N heq
    have h01 := congrArg Prod.fst (congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩)
    have hne01 : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    simp [kWlWIter, kWlWInit, s₀, t₀, hne01, hv01] at h01
  have hnontrivG : ∃ s t : Fin k → V, cG s ≠ cG t :=
    ⟨s₀, t₀, fun h => hs0_ne_t0 GW (congrArg Subtype.val h)⟩
  have hnontrivH : ∃ s t : Fin k → V, cH s ≠ cH t :=
    ⟨s₀, t₀, fun h => hs0_ne_t0 HW (congrArg Subtype.val h)⟩
  -- Step-histogram agreement with `e := Equiv.refl I` via bijection `Φ'`
  have hall : ∀ r : ℕ,
      Finset.univ.val.map (kWlWIter GW k r) = Finset.univ.val.map (kWlWIter HW k r) := by
    intro r
    rw [← ParityWL.multiset_map_univ_equiv Φ' (kWlWIter HW k r)]
    exact Multiset.map_congr rfl fun x _ => hΦ'_eq r x
  refine ⟨hnot_iso, hall,
    I, inferInstance, inferInstance, cG, cH, hcG, hcH, hnontrivG, hnontrivH,
    Equiv.refl I, ?_⟩
  rw [← ParityWL.multiset_map_univ_equiv Φ' (fun t => kWlWeightedStep HW k cH t)]
  refine Multiset.map_congr rfl fun x _ => ?_
  rw [kWlStepRelabel_refl]
  have hraw : kWlWeightedStep GW k (fun s => (cG s).1) x
      = kWlWeightedStep HW k (fun s => (cH s).1) (Φ' x) := hΦ'_eq (N + 1) x
  have hf : Function.Injective (fun q : I × (Fin k → ℂ) => (q.1.1, q.2)) := by
    rintro ⟨a₁, w₁⟩ ⟨a₂, w₂⟩ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext (Subtype.ext heq.1) heq.2
  rw [hstep_map GW cG x, hstep_map HW cH (Φ' x)] at hraw
  apply Prod.ext
  · exact Subtype.ext (congrArg Prod.fst hraw)
  · funext i
    exact Multiset.map_injective hf (congrFun (congrArg Prod.snd hraw) i)

/-- The even parity lift of `K_{k+2}` is a CFI graph at dimension `k`, for every `k ≥ 2`. -/
theorem cfiPairZero_isCFIGraph (k : ℕ) (hk : 2 ≤ k) : IsCFIGraph k (cfiPairZero k) :=
  ⟨cfiPairStar k, (cfiPair_kwl_indistinguishable k hk).1,
    (cfiPair_kwl_indistinguishable k hk).2.1⟩

/-- **Cai–Fürer–Immerman-type `k`-WL lower bound (`k ≥ 2`)**: for every fixed arity
`k ≥ 2` there is a pair of **non-isomorphic** graphs `G, H` on a common vertex type with
**faithful** weightings `GW, HW` such that
1. the canonical weighted `k`-WL colour histograms of `GW` and `HW` coincide at every
   round (`kWlWIter`), and
2. there are non-trivial `k`-WL-stable colourings `cG, cH` whose refinement-step
   histograms agree under `kWlStepRelabel`.
Clause 1 is the indistinguishability statement; clause 2 exhibits the common stable
partition.  The witness is `cfiPair_kwl_indistinguishable`. -/
theorem cfi_kwl_lower_bound :
    ∀ k : ℕ, 2 ≤ k → ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (G H : Graphplay.SimpleGraph V),
      (¬ Nonempty (toMathlib G ≃g toMathlib H)) ∧
      ∃ (GW HW : Graphplay.WeightedGraph V),
        (∀ x y : V, GW.adj x y ≠ 0 ↔ G.Adj x y) ∧
        (∀ x y : V, HW.adj x y ≠ 0 ↔ H.Adj x y) ∧
        (∀ r : ℕ,
          Finset.univ.val.map (kWlWIter GW k r) = Finset.univ.val.map (kWlWIter HW k r)) ∧
        ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I)
          (cG cH : (Fin k → V) → I)
          (_hcG : IsKWLStable GW k cG) (_hcH : IsKWLStable HW k cH)
          (_hnontrivG : ∃ s t : Fin k → V, cG s ≠ cG t)
          (_hnontrivH : ∃ s t : Fin k → V, cH s ≠ cH t)
          (e : I ≃ I),
          Finset.univ.val.map
              (fun t : Fin k → V =>
                kWlStepRelabel e (kWlWeightedStep GW k cG t))
            = Finset.univ.val.map
                (fun t : Fin k → V => kWlWeightedStep HW k cH t) :=
  fun k hk =>
    ⟨ParityWL.CfiVertex k, inferInstance, inferInstance, cfiPairZero k, cfiPairStar k,
      (cfiPair_kwl_indistinguishable k hk).1,
      toUnitWeighted (cfiPairZero k), toUnitWeighted (cfiPairStar k),
      toUnitWeighted_faithful _, toUnitWeighted_faithful _,
      (cfiPair_kwl_indistinguishable k hk).2.1,
      (cfiPair_kwl_indistinguishable k hk).2.2⟩

end WLOrbit
end Graphplay
