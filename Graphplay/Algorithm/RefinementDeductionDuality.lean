/-
# Graphplay.Algorithm.RefinementDeductionDuality — 1-WL as the coarsest counting
bisimulation, and the exact refinement leg against the lossy deduction leg

1. **Counting bisimulation and 1-WL (§1–§2)**.
   For a finite simple graph `G`, a relation `R` is a **counting bisimulation**
   (`IsCountingBisim G R`) when `R x y` yields a bijection
   `G.neighborSet x ≃ G.neighborSet y` preserving `R`.  This is bisimulation for the
   neighbour-multiset (bag) functor on the graph itself.
   - Every counting bisimulation `R`, with no equivalence or pre-refinement assumption,
     has an equitable equivalence closure (`equitable_of_isCountingBisim`), hence is
     refined by `wlStableColoring G` (`isCountingBisim_refines_wlStable`).
   - Every `EquitablePartition`, in particular `wlStableColoring G`, is a counting
     bisimulation (`equitable_isCountingBisim`, `wlStable_isCountingBisim`).
   - `CountingBisimilar G x y ↔ WL.wlStableColoring G x = WL.wlStableColoring G y`
     (`countingBisimilar_iff_wlStable`).
   - With `wlSetoidStep G : Setoid V →o Setoid V` the partition-level refinement step,
     `OrderHom.gfp (wlSetoidStep G) = wlStableSetoid G = countingBisimilarSetoid G`,
     and the gfp is reached by the Kleene iteration from `⊤` after `Fintype.card V`
     steps (`wlSetoidStep_iterate_card_eq_gfp`).

   Two neighbouring notions are different and are kept apart here.
   - **Relational bisimulation** (`IsRelBisim`, the powerset functor: every neighbour
     of `x` is matched by some neighbour of `y` and conversely) is the notion whose
     coarsest partition the Paige–Tarjan algorithm computes.  Every counting
     bisimulation is a relational one (`IsCountingBisim.isRelBisim`), and the inclusion
     is strict: on a graph without isolated vertices the total relation is a relational
     bisimulation, while counting bisimilar vertices have equal degree
     (`relBisimilar_not_countingBisimilar_of_degree_ne`, witnessed on the 3-vertex path
     by `pathThree_relBisimilar_not_countingBisimilar`).  The counting notion is the one
     that matches 1-WL, i.e. colour refinement.
   - `Bisimulation.IsBisim` is a Moore bisimulation on `EquitablePartition.vertexCoalg P`,
     whose observation (the branching profile into the cells of `P`) is defined from a
     given equitable partition `P`.  The results here do not pass through that
     coalgebra: they concern relations on the graph with no partition given in advance.
   All statements start from the trivial partition; refinement from a prescribed
   initial colouring is not treated.

2. **Galois insertions for partitions (§3)**.
   - `ranzatoTapparoGI`: `inducePart ⊣ satDomain` between families of state predicates
     `Set (Set V)` and partitions `(Setoid V)ᵒᵈ`, with `inducePart (satDomain P) = P`.
     This is the elementary partition/saturated-domain insertion underlying the
     Ranzato–Tapparo account of partition refinement; their characterisation of the
     coarsest bisimulation through forward-complete shells is not formalised.
   - `cellUniformGI`: the same insertion for complex subspaces `Submodule ℂ (V → ℂ)`,
     whose upper adjoint `cellUniformSubmodule` agrees with
     `EquitablePartition.cellUniformSubspace`.
   - **`wlStableSetoid G` is the coarsest partition whose cell-uniform subspace is
     invariant under the adjacency operator**
     (`wlStableSetoid_isGreatest_cellUniform_adj_invariant`): the stable partition has
     the invariance (`wlStable_cellUniform_adj_invariant`), and any partition with the
     invariance is a counting bisimulation, hence equitable and refined by 1-WL
     (`cellUniform_adj_invariant_le_wlStable`).

3. **Exact refinement against lossy deduction (§4)**.
   `refinement_exact_deduction_lossy` places the two legs side by side.  On the
   refinement leg a partition survives the round trip through its abstract domain
   unchanged.  On the deduction leg the per-cell abstraction `α ⊣ γ` of
   `LatticeDeduction` loses relational information: the parity solution set
   `x₀ ⊕ x₁ ⊕ x₂ = 0` is not a product of cell domains, and `γ (α S)` is the whole
   cube (`gamma_alpha_paritySet`).
-/

import Graphplay.Algorithm.WLRefinement
import Graphplay.Integrations.LatticeDeduction
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Setoid.Basic

open scoped BigOperators

namespace Graphplay
namespace RefinementDeduction

/-! ## §1. Quantitative / Counting Coalgebraic Bisimulation ↔ 1-WL Stable Partition -/

section CountingBisimulation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Quantitative / counting coalgebraic bisimulation** of a simple graph `G`
viewed as a multiset coalgebra `v ↦ N_G(v)`: two `R`-related vertices admit a
bijection between their neighbor sets preserving `R`.

No reflexivity, symmetry, transitivity, or pre-refinement hypothesis is placed
on `R`. -/
def IsCountingBisim (G : _root_.SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∀ x y : V, R x y →
    ∃ e : G.neighborSet x ≃ G.neighborSet y, ∀ w : G.neighborSet x, R w.1 (e w).1

/-- **Counting bisimilarity**: the union of all counting bisimulations on `G`. -/
def CountingBisimilar (G : _root_.SimpleGraph V) (x y : V) : Prop :=
  ∃ R : V → V → Prop, IsCountingBisim G R ∧ R x y

omit [Fintype V] [DecidableEq V] in
/-- Equivalence closure preserves the counting-bisimulation property. -/
theorem isCountingBisim_eqvGen (G : _root_.SimpleGraph V) {R : V → V → Prop}
    (hR : IsCountingBisim G R) :
    IsCountingBisim G (Relation.EqvGen R) := by
  intro x y hxy
  induction hxy with
  | rel a b hab =>
    obtain ⟨e, he⟩ := hR a b hab
    exact ⟨e, fun w => Relation.EqvGen.rel _ _ (he w)⟩
  | refl a =>
    exact ⟨Equiv.refl _, fun _ => Relation.EqvGen.refl _⟩
  | symm a b _ ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨e.symm, fun w => ?_⟩
    have hw := he (e.symm w)
    rw [e.apply_symm_apply] at hw
    exact Relation.EqvGen.symm _ _ hw
  | trans a b c _ _ ih1 ih2 =>
    obtain ⟨e1, he1⟩ := ih1
    obtain ⟨e2, he2⟩ := ih2
    exact ⟨e1.trans e2, fun w => Relation.EqvGen.trans _ _ _ (he1 w) (he2 (e1 w))⟩

/-- Any counting bisimulation equivalence relation induces an `EquitablePartition`
of `toWeighted G` on its quotient. -/
noncomputable def equitableOfSetoidCountingBisim
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Setoid V) [DecidableRel S.r] [DecidableEq (Quotient S)]
    (hS : IsCountingBisim G S.r) :
    @EquitablePartition V _ _ (Graphplay.SimpleGraph.toWeighted G) (Quotient S)
      (Quotient.fintype S) _ := by
  classical
  letI : Fintype (Quotient S) := Quotient.fintype S
  refine
    { cells := fun v => Quotient.mk S v
      uniform := ?_ }
  intro i j x y hx hy
  have hxy : S.r x y := Quotient.exact (hx.trans hy.symm)
  obtain ⟨e, he⟩ := hS x y hxy
  have hsum : ∀ u : V,
      (∑ z : V, if Quotient.mk S z = j then (Graphplay.SimpleGraph.toWeighted G).adj u z else 0)
        = (Fintype.card {w : G.neighborSet u // Quotient.mk S w.1 = j} : ℂ) := by
    intro u
    have hcard :
        Fintype.card {w : G.neighborSet u // Quotient.mk S w.1 = j}
          = (Finset.univ.filter (fun z : V => G.Adj u z ∧ Quotient.mk S z = j)).card := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨z, hz⟩, hzj⟩ => ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hzj⟩⟩
          invFun := fun ⟨z, hz⟩ =>
            let h := (Finset.mem_filter.mp hz).2
            ⟨⟨z, h.1⟩, h.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hcard, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzj : Quotient.mk S z = j <;> by_cases hadj : G.Adj u z <;>
      simp [hzj, hadj, Graphplay.SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply]
  rw [hsum x, hsum y]
  congr 1
  refine Fintype.card_congr
    { toFun := fun ⟨w, hw⟩ => ⟨e w, by
        rw [← hw]
        exact (Quotient.sound (he w)).symm⟩
      invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
        rw [← hw]
        have hrel := he (e.symm w)
        rw [e.apply_symm_apply] at hrel
        exact Quotient.sound hrel⟩
      left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }

/-- Every counting bisimulation (arbitrary relation `R`) has an equitable
equivalence closure. -/
noncomputable def equitable_of_isCountingBisim
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {R : V → V → Prop} [DecidableRel (Relation.EqvGen.setoid R).r]
    [DecidableEq (Quotient (Relation.EqvGen.setoid R))]
    (hR : IsCountingBisim G R) :
    @EquitablePartition V _ _ (Graphplay.SimpleGraph.toWeighted G)
      (Quotient (Relation.EqvGen.setoid R))
      (Quotient.fintype (Relation.EqvGen.setoid R)) _ :=
  equitableOfSetoidCountingBisim G (Relation.EqvGen.setoid R) (isCountingBisim_eqvGen G hR)

/-- **Forward half**: every counting bisimulation `R` on `G` refines
the 1-WL stable coloring `WL.wlStableColoring G`. -/
theorem isCountingBisim_refines_wlStable [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {R : V → V → Prop} (hR : IsCountingBisim G R)
    {x y : V} (hxy : R x y) :
    WL.wlStableColoring G x = WL.wlStableColoring G y := by
  classical
  let S : Setoid V := Relation.EqvGen.setoid R
  let : Fintype (Quotient S) := Quotient.fintype S
  let P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G) (Quotient S) :=
    equitableOfSetoidCountingBisim G S (isCountingBisim_eqvGen G hR)
  have hcell : P.cells x = P.cells y :=
    Quotient.sound (s := S) (Relation.EqvGen.rel x y hxy)
  exact WL.wlRefine_coarsestEquitable G P x y hcell

/-- **Converse half (equitable ⟹ counting bisimulation)**: the cell-equality
relation of any `EquitablePartition` of `toWeighted G` is a counting bisimulation. -/
theorem equitable_isCountingBisim
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G) I) :
    IsCountingBisim G (fun x y => P.cells x = P.cells y) := by
  classical
  intro x y hxy
  have hfiber_card : ∀ j : I,
      Fintype.card {w : G.neighborSet x // P.cells w.1 = j}
        = Fintype.card {w : G.neighborSet y // P.cells w.1 = j} := by
    intro j
    have hsum : ∀ u : V,
        (Fintype.card {w : G.neighborSet u // P.cells w.1 = j} : ℂ)
          = ∑ z : V, if P.cells z = j then (Graphplay.SimpleGraph.toWeighted G).adj u z else 0 := by
      intro u
      have hcard :
          Fintype.card {w : G.neighborSet u // P.cells w.1 = j}
            = (Finset.univ.filter (fun z : V => G.Adj u z ∧ P.cells z = j)).card := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨z, hz⟩, hzj⟩ => ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz, hzj⟩⟩
            invFun := fun ⟨z, hz⟩ =>
              let h := (Finset.mem_filter.mp hz).2
              ⟨⟨z, h.1⟩, h.2⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [hcard, Finset.card_filter]
      push_cast
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hzj : P.cells z = j <;> by_cases hadj : G.Adj u z <;>
        simp [hzj, hadj, Graphplay.SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply]
    have heqC :
        (Fintype.card {w : G.neighborSet x // P.cells w.1 = j} : ℂ)
          = (Fintype.card {w : G.neighborSet y // P.cells w.1 = j} : ℂ) := by
      rw [hsum x, hsum y]
      exact P.uniform (P.cells x) j x y rfl hxy.symm
    exact_mod_cast heqC
  let eFib : ∀ j : I,
      {w : G.neighborSet x // P.cells w.1 = j} ≃ {w : G.neighborSet y // P.cells w.1 = j} :=
    fun j => Fintype.equivOfCardEq (hfiber_card j)
  let eTotal : G.neighborSet x ≃ G.neighborSet y :=
    (Equiv.sigmaFiberEquiv (fun w : G.neighborSet x => P.cells w.1)).symm.trans
      ((Equiv.sigmaCongrRight eFib).trans
        (Equiv.sigmaFiberEquiv (fun w : G.neighborSet y => P.cells w.1)))
  refine ⟨eTotal, fun w => ?_⟩
  exact (eFib (P.cells w.1) ⟨w, rfl⟩).2.symm

/-- The 1-WL stable coloring kernel is itself a counting bisimulation. -/
theorem wlStable_isCountingBisim [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    IsCountingBisim G (fun x y => WL.wlStableColoring G x = WL.wlStableColoring G y) := by
  obtain ⟨P, hP⟩ := WL.wlRefine_isEquitable G (WL.wlStableRound G) (le_refl _)
  intro x y hxy
  obtain ⟨e, he⟩ := equitable_isCountingBisim G P x y ((hP x y).mpr hxy)
  exact ⟨e, fun w => (hP w.1 (e w).1).mp (he w)⟩

/-- **1-WL is the coarsest counting bisimulation**:
two vertices are counting-bisimilar iff they share the same 1-WL stable color. -/
theorem countingBisimilar_iff_wlStable [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    CountingBisimilar G x y ↔ WL.wlStableColoring G x = WL.wlStableColoring G y := by
  constructor
  · rintro ⟨R, hR, hxy⟩
    exact isCountingBisim_refines_wlStable G hR hxy
  · intro hxy
    exact ⟨fun a b => WL.wlStableColoring G a = WL.wlStableColoring G b,
      wlStable_isCountingBisim G, hxy⟩

/-- Counting bisimilarity is itself the coarsest counting bisimulation on `G`. -/
theorem countingBisimilar_isCountingBisim [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    IsCountingBisim G (CountingBisimilar G) := by
  intro x y hxy
  obtain ⟨e, he⟩ := wlStable_isCountingBisim G x y ((countingBisimilar_iff_wlStable G x y).mp hxy)
  exact ⟨e, fun w => (countingBisimilar_iff_wlStable G w.1 (e w).1).mpr (he w)⟩

/-! ### Relational bisimulation is strictly coarser -/

/-- **Relational bisimulation** (bisimulation for the powerset functor): `R`-related
vertices can match each other's neighbours up to `R`, with no multiplicity condition.
The coarsest such partition is what the Paige–Tarjan algorithm computes. -/
def IsRelBisim (G : _root_.SimpleGraph V) (R : V → V → Prop) : Prop :=
  ∀ x y : V, R x y →
    (∀ x' : V, G.Adj x x' → ∃ y' : V, G.Adj y y' ∧ R x' y')
    ∧ (∀ y' : V, G.Adj y y' → ∃ x' : V, G.Adj x x' ∧ R x' y')

omit [Fintype V] [DecidableEq V] in
/-- Every counting bisimulation is a relational bisimulation. -/
theorem IsCountingBisim.isRelBisim {G : _root_.SimpleGraph V} {R : V → V → Prop}
    (h : IsCountingBisim G R) : IsRelBisim G R := by
  intro x y hxy
  obtain ⟨e, he⟩ := h x y hxy
  refine ⟨fun x' hx' => ⟨(e ⟨x', hx'⟩).1, (e ⟨x', hx'⟩).2, he ⟨x', hx'⟩⟩, fun y' hy' => ?_⟩
  refine ⟨(e.symm ⟨y', hy'⟩).1, (e.symm ⟨y', hy'⟩).2, ?_⟩
  have h' := he (e.symm ⟨y', hy'⟩)
  rwa [e.apply_symm_apply] at h'

omit [DecidableEq V] in
/-- Counting-bisimilar vertices have equal degree. -/
theorem IsCountingBisim.degree_eq {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    {R : V → V → Prop} (h : IsCountingBisim G R) {x y : V} (hxy : R x y) :
    G.degree x = G.degree y := by
  obtain ⟨e, -⟩ := h x y hxy
  rw [← G.card_neighborSet_eq_degree x, ← G.card_neighborSet_eq_degree y]
  exact Fintype.card_congr e

omit [DecidableEq V] in
/-- **Relational bisimilarity does not imply counting bisimilarity.**  On a graph with
no isolated vertex the total relation is a relational bisimulation, so any two vertices
are relationally bisimilar; vertices of different degree are not counting bisimilar. -/
theorem relBisimilar_not_countingBisimilar_of_degree_ne
    {G : _root_.SimpleGraph V} [DecidableRel G.Adj]
    (hiso : ∀ x : V, ∃ y : V, G.Adj x y) {x y : V} (hdeg : G.degree x ≠ G.degree y) :
    (∃ R : V → V → Prop, IsRelBisim G R ∧ R x y) ∧ ¬ CountingBisimilar G x y := by
  refine ⟨⟨fun _ _ => True, fun a b _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩, trivial⟩, ?_⟩
  · obtain ⟨b', hb'⟩ := hiso b
    exact ⟨b', hb', trivial⟩
  · obtain ⟨a', ha'⟩ := hiso a
    exact ⟨a', ha', trivial⟩
  · rintro ⟨R, hR, hxy⟩
    exact hdeg (hR.degree_eq hxy)

/-- The path `1 — 0 — 2` on three vertices. -/
def pathThree : _root_.SimpleGraph (Fin 3) :=
  _root_.SimpleGraph.fromRel fun a b => a = 0 ∧ b ≠ 0

instance : DecidableRel pathThree.Adj := fun a b =>
  decidable_of_iff _ (_root_.SimpleGraph.fromRel_adj _ a b).symm

/-- On the 3-vertex path the centre and an endpoint are relationally bisimilar and not
counting bisimilar. -/
theorem pathThree_relBisimilar_not_countingBisimilar :
    (∃ R : Fin 3 → Fin 3 → Prop, IsRelBisim pathThree R ∧ R 0 1)
    ∧ ¬ CountingBisimilar pathThree 0 1 :=
  relBisimilar_not_countingBisimilar_of_degree_ne (by decide) (by decide)

/-! ### The bag coalgebra

A graph is a coalgebra `V → Multiset V` for the finite-multiset (bag) functor, sending a
vertex to its bag of neighbours.  The functor lifts a relation `R` on `V` to
`Multiset.Rel R` on bags, and a bisimulation of the coalgebra is a relation carried into
its own lifting.  This is the standard coalgebraic definition; it coincides with
`IsCountingBisim`, so 1-WL computes bisimilarity for the bag coalgebra of the graph. -/

/-- The **bag coalgebra** of a graph: a vertex is sent to the multiset of its neighbours. -/
def nbrBag (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) : Multiset V :=
  (G.neighborFinset x).val

/-- A **bisimulation of the bag coalgebra**: related vertices have neighbour bags related
by the multiset lifting `Multiset.Rel R`. -/
def IsBagBisim (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (R : V → V → Prop) : Prop :=
  ∀ x y : V, R x y → Multiset.Rel R (nbrBag G x) (nbrBag G y)

omit [Fintype V] [DecidableEq V] in
/-- A multiset relation is witnessed by two lists related entrywise. -/
theorem exists_forall₂_of_multiset_rel {α β : Type*} {r : α → β → Prop}
    {s : Multiset α} {t : Multiset β} (h : Multiset.Rel r s t) :
    ∃ (l₁ : List α) (l₂ : List β),
      (l₁ : Multiset α) = s ∧ (l₂ : Multiset β) = t ∧ List.Forall₂ r l₁ l₂ := by
  induction h with
  | zero => exact ⟨[], [], rfl, rfl, List.Forall₂.nil⟩
  | cons hab _ ih =>
    obtain ⟨l₁, l₂, rfl, rfl, h⟩ := ih
    exact ⟨_ :: l₁, _ :: l₂, rfl, rfl, List.Forall₂.cons hab h⟩

omit [DecidableEq V] in
theorem nbrBag_eq_map (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    nbrBag G x = (Finset.univ : Finset (G.neighborSet x)).val.map Subtype.val := by
  have h : G.neighborFinset x
      = (Finset.univ : Finset (G.neighborSet x)).map (Function.Embedding.subtype _) := by
    ext v; simp
  rw [nbrBag, h, Finset.map_val]
  rfl

/-- **The multiset lifting on neighbour bags is a neighbour bijection.**  The bags of
`x` and `y` are `Multiset.Rel R`-related exactly when some bijection between the two
neighbour sets preserves `R`. -/
theorem multisetRel_nbrBag_iff (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Prop) (x y : V) :
    Multiset.Rel R (nbrBag G x) (nbrBag G y)
      ↔ ∃ e : G.neighborSet x ≃ G.neighborSet y, ∀ w : G.neighborSet x, R w.1 (e w).1 := by
  constructor
  · intro h
    obtain ⟨l₁, l₂, h₁, h₂, hF⟩ := exists_forall₂_of_multiset_rel h
    have hn₁ : l₁.Nodup := by
      have := (G.neighborFinset x).nodup
      rwa [show (G.neighborFinset x).val = (l₁ : Multiset V) from h₁.symm,
        Multiset.coe_nodup] at this
    have hn₂ : l₂.Nodup := by
      have := (G.neighborFinset y).nodup
      rwa [show (G.neighborFinset y).val = (l₂ : Multiset V) from h₂.symm,
        Multiset.coe_nodup] at this
    have hm₁ : ∀ v : V, v ∈ G.neighborSet x ↔ v ∈ l₁ := by
      intro v
      rw [← Multiset.mem_coe, h₁, nbrBag, Finset.mem_val, _root_.SimpleGraph.mem_neighborFinset]
      rfl
    have hm₂ : ∀ v : V, v ∈ G.neighborSet y ↔ v ∈ l₂ := by
      intro v
      rw [← Multiset.mem_coe, h₂, nbrBag, Finset.mem_val, _root_.SimpleGraph.mem_neighborFinset]
      rfl
    have hlen : l₁.length = l₂.length := hF.length_eq
    let e : G.neighborSet x ≃ G.neighborSet y :=
      (Equiv.subtypeEquivRight hm₁).trans
        ((hn₁.getEquiv l₁).symm.trans
          ((finCongr hlen).trans
            ((hn₂.getEquiv l₂).trans (Equiv.subtypeEquivRight hm₂).symm)))
    refine ⟨e, fun w => ?_⟩
    set i : Fin l₁.length := (hn₁.getEquiv l₁).symm ⟨w.1, (hm₁ w.1).mp w.2⟩ with hi
    have hw : l₁.get i = w.1 :=
      congrArg Subtype.val ((hn₁.getEquiv l₁).apply_symm_apply ⟨w.1, (hm₁ w.1).mp w.2⟩)
    have hrel : R (l₁.get i) (l₂.get (finCongr hlen i)) :=
      (List.forall₂_iff_get.mp hF).2 i.1 i.2 (finCongr hlen i).2
    rw [hw] at hrel
    exact hrel
  · rintro ⟨e, he⟩
    have hy : nbrBag G y
        = (Finset.univ : Finset (G.neighborSet x)).val.map (fun w => (e w).1) := by
      rw [nbrBag_eq_map, ← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
      rfl
    rw [nbrBag_eq_map G x, hy, Multiset.rel_map]
    exact Multiset.rel_refl_of_refl_on fun w _ => he w

/-- **Bisimulations of the bag coalgebra are the counting bisimulations.** -/
theorem isBagBisim_iff_isCountingBisim (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (R : V → V → Prop) : IsBagBisim G R ↔ IsCountingBisim G R :=
  forall_congr' fun x => forall_congr' fun y =>
    imp_congr_right fun _ => multisetRel_nbrBag_iff G R x y

/-- **1-WL is bisimilarity of the bag coalgebra**: two vertices are related by some
bisimulation of `nbrBag G` exactly when they have the same 1-WL stable colour. -/
theorem bagBisimilar_iff_wlStable [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (∃ R : V → V → Prop, IsBagBisim G R ∧ R x y)
      ↔ WL.wlStableColoring G x = WL.wlStableColoring G y := by
  rw [← countingBisimilar_iff_wlStable]
  exact exists_congr fun R => and_congr_left fun _ => isBagBisim_iff_isCountingBisim G R

/-! ## §2. 1-WL as a Monotone Knaster–Tarski Operator on `Setoid V` -/

/-- The setoid induced by the 1-WL stable coloring. -/
def wlStableSetoid [LinearOrder V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Setoid V :=
  Setoid.ker (WL.wlStableColoring G)

/-- Counting bisimilarity packaged as a `Setoid V`. -/
def countingBisimilarSetoid [LinearOrder V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Setoid V where
  r := CountingBisimilar G
  iseqv :=
    ⟨fun x => (countingBisimilar_iff_wlStable G x x).mpr rfl,
     fun h => (countingBisimilar_iff_wlStable G _ _).mpr
       ((countingBisimilar_iff_wlStable G _ _).mp h).symm,
     fun h1 h2 => (countingBisimilar_iff_wlStable G _ _).mpr
       (((countingBisimilar_iff_wlStable G _ _).mp h1).trans
         ((countingBisimilar_iff_wlStable G _ _).mp h2))⟩

/-- **Partition-level 1-WL refinement operator** on the complete lattice `Setoid V`:
`x` and `y` remain equivalent after one step iff they were `S`-equivalent and have
the same neighbor count into every `S`-equivalence class. -/
noncomputable def wlSetoidStepFun (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (S : Setoid V) : Setoid V := by
  classical
  exact
    { r := fun x y =>
        S.r x y ∧ ∀ z₀ : V,
          (Finset.univ.filter fun w : V => G.Adj x w ∧ S.r z₀ w).card
            = (Finset.univ.filter fun w : V => G.Adj y w ∧ S.r z₀ w).card
      iseqv :=
        ⟨fun x => ⟨S.refl x, fun _ => rfl⟩,
         fun ⟨h1, h2⟩ => ⟨S.symm h1, fun z₀ => (h2 z₀).symm⟩,
         fun ⟨h1, h2⟩ ⟨h3, h4⟩ => ⟨S.trans h1 h3, fun z₀ => (h2 z₀).trans (h4 z₀)⟩⟩ }

omit [DecidableEq V] in
/-- `wlSetoidStepFun G` is reductive (`wlSetoidStepFun G S ≤ S`). -/
theorem wlSetoidStepFun_le (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Setoid V) :
    wlSetoidStepFun G S ≤ S := fun _ _ h => h.1

omit [DecidableEq V] in
/-- `wlSetoidStepFun G` is monotone on `Setoid V`: if `S₁` refines `S₂`, each `S₂`-class
is a disjoint union of `S₁`-classes, so matching `S₁`-class neighbor counts implies
matching `S₂`-class neighbor counts. -/
theorem wlSetoidStepFun_mono (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (wlSetoidStepFun G) := by
  classical
  intro S₁ S₂ hle x y ⟨hxy1, hcnt1⟩
  refine ⟨hle hxy1, fun z₀ => ?_⟩
  let : Fintype (Quotient S₁) := Quotient.fintype S₁
  let : DecidableEq (Quotient S₁) := Classical.decEq _
  have hpart : ∀ u : V,
      (Finset.univ.filter fun w : V => G.Adj u w ∧ S₂.r z₀ w).card
        = ∑ q : Quotient S₁,
            (Finset.univ.filter fun w : V =>
              (G.Adj u w ∧ S₂.r z₀ w) ∧ Quotient.mk S₁ w = q).card := by
    intro u
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk S₁)
        (fun w _ => Finset.mem_univ (Quotient.mk S₁ w))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext w
    simp [Finset.mem_filter]
  rw [hpart x, hpart y]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h rep =>
    by_cases hrep : S₂.r z₀ rep
    · have hfilt : ∀ u : V,
          (Finset.univ.filter fun w : V =>
            (G.Adj u w ∧ S₂.r z₀ w) ∧ Quotient.mk S₁ w = Quotient.mk S₁ rep)
            = Finset.univ.filter fun w : V => G.Adj u w ∧ S₁.r rep w := by
        intro u
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
        constructor
        · rintro ⟨⟨hadj, _⟩, hw⟩
          exact ⟨hadj, S₁.symm hw⟩
        · rintro ⟨hadj, hw⟩
          exact ⟨⟨hadj, S₂.trans hrep (hle hw)⟩, S₁.symm hw⟩
      rw [hfilt x, hfilt y]
      exact hcnt1 rep
    · have hempty : ∀ u : V,
          (Finset.univ.filter fun w : V =>
            (G.Adj u w ∧ S₂.r z₀ w) ∧ Quotient.mk S₁ w = Quotient.mk S₁ rep) = ∅ := by
        intro u
        rw [Finset.filter_eq_empty_iff]
        intro w _ ⟨⟨_, hz₂w⟩, hqw⟩
        have hwr : S₁.r w rep := Quotient.exact hqw
        exact hrep (S₂.trans hz₂w (hle hwr))
      rw [hempty x, hempty y]

/-- **1-WL refinement as a monotone `OrderHom` on `Setoid V`**. -/
noncomputable def wlSetoidStep (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Setoid V →o Setoid V where
  toFun := wlSetoidStepFun G
  monotone' := wlSetoidStepFun_mono G

omit [DecidableEq V] in
/-- A setoid `S` is a post-fixpoint of `wlSetoidStep G` iff `S.r` is a counting
bisimulation on `G`. -/
theorem le_wlSetoidStep_iff_isCountingBisim
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Setoid V) :
    S ≤ wlSetoidStep G S ↔ IsCountingBisim G S.r := by
  classical
  constructor
  · intro hpost x y hxy
    have hstep := hpost hxy
    let : Fintype (Quotient S) := Quotient.fintype S
    let : DecidableEq (Quotient S) := Classical.decEq _
    have hfib : ∀ q : Quotient S,
        Fintype.card {w : G.neighborSet x // Quotient.mk S w.1 = q}
          = Fintype.card {w : G.neighborSet y // Quotient.mk S w.1 = q} := by
      intro q
      induction q using Quotient.inductionOn with
      | h rep =>
        have hcard : ∀ u : V,
            Fintype.card {w : G.neighborSet u // Quotient.mk S w.1 = Quotient.mk S rep}
              = (Finset.univ.filter fun w : V => G.Adj u w ∧ S.r rep w).card := by
          intro u
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨⟨w, hw⟩, hq⟩ =>
                ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, S.symm (Quotient.exact hq)⟩⟩
              invFun := fun ⟨w, hw⟩ =>
                let h := (Finset.mem_filter.mp hw).2
                ⟨⟨w, h.1⟩, Quotient.sound (S.symm h.2)⟩
              left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [hcard x, hcard y]
        exact hstep.2 rep
    let eFib : ∀ q : Quotient S,
        {w : G.neighborSet x // Quotient.mk S w.1 = q}
          ≃ {w : G.neighborSet y // Quotient.mk S w.1 = q} :=
      fun q => Fintype.equivOfCardEq (hfib q)
    let eTotal : G.neighborSet x ≃ G.neighborSet y :=
      (Equiv.sigmaFiberEquiv (fun w : G.neighborSet x => Quotient.mk S w.1)).symm.trans
        ((Equiv.sigmaCongrRight eFib).trans
          (Equiv.sigmaFiberEquiv (fun w : G.neighborSet y => Quotient.mk S w.1)))
    refine ⟨eTotal, fun w => ?_⟩
    have hq : Quotient.mk S (eTotal w).1 = Quotient.mk S w.1 :=
      (eFib (Quotient.mk S w.1) ⟨w, rfl⟩).2
    exact S.symm (Quotient.exact hq)
  · intro hbisim x y hxy
    refine ⟨hxy, fun z₀ => ?_⟩
    obtain ⟨e, he⟩ := hbisim x y hxy
    have hcard : ∀ u : V,
        (Finset.univ.filter fun w : V => G.Adj u w ∧ S.r z₀ w).card
          = Fintype.card {w : G.neighborSet u // S.r z₀ w.1} := by
      intro u
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨w, hw⟩ =>
            let h := (Finset.mem_filter.mp hw).2
            ⟨⟨w, h.1⟩, h.2⟩
          invFun := fun ⟨⟨w, hw⟩, hz⟩ =>
            ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw, hz⟩⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    rw [hcard x, hcard y]
    refine Fintype.card_congr
      { toFun := fun ⟨w, hw⟩ => ⟨e w, S.trans hw (he w)⟩
        invFun := fun ⟨w, hw⟩ => ⟨e.symm w, by
          have hrel := he (e.symm w)
          rw [e.apply_symm_apply] at hrel
          exact S.trans hw (S.symm hrel)⟩
        left_inv := fun ⟨w, _⟩ => Subtype.ext (e.symm_apply_apply w)
        right_inv := fun ⟨w, _⟩ => Subtype.ext (e.apply_symm_apply w) }

/-- Every iterate `(wlSetoidStep G)^[n] ⊤` induces the same partition as `WL.wlRefine G n`. -/
theorem wlSetoidStep_iterate_iff_wlRefine [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    ∀ x y : V, ((wlSetoidStep G)^[n] (⊤ : Setoid V)).r x y
      ↔ WL.wlRefine G n x = WL.wlRefine G n y := by
  classical
  induction n with
  | zero =>
    intro x y
    show (⊤ : Setoid V).r x y ↔ WL.wlRefine G 0 x = WL.wlRefine G 0 y
    simp [WL.wlRefine, WL.wlIterColor]
  | succ m ih =>
    intro x y
    rw [Function.iterate_succ_apply', WL.wlRefine_succ_kernel G m x y]
    change (((wlSetoidStep G)^[m] ⊤).r x y ∧
        ∀ z₀ : V,
          (Finset.univ.filter fun w : V => G.Adj x w ∧ ((wlSetoidStep G)^[m] ⊤).r z₀ w).card
            = (Finset.univ.filter fun w : V => G.Adj y w ∧ ((wlSetoidStep G)^[m] ⊤).r z₀ w).card)
      ↔ WL.wlStep G (WL.wlRefine G m) x = WL.wlStep G (WL.wlRefine G m) y
    simp only [WL.wlStep, Prod.mk.injEq, ih x y]
    apply and_congr_right
    intro _
    rw [Multiset.ext]
    have hcount_eq : ∀ (u z₀ : V),
        Multiset.count (WL.wlRefine G m z₀)
            ((Finset.univ.filter (fun w => G.Adj u w)).val.map (WL.wlRefine G m))
          = (Finset.univ.filter fun w : V => G.Adj u w ∧ ((wlSetoidStep G)^[m] ⊤).r z₀ w).card := by
      intro u z₀
      rw [Multiset.count_map, Finset.filter_val, Multiset.filter_filter, Finset.card_def,
        Finset.filter_val]
      congr 1
      refine Multiset.filter_congr fun w _ => ?_
      rw [ih z₀ w]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    constructor
    · intro h z₀
      by_cases hz : ∃ v : V, WL.wlRefine G m v = z₀
      · obtain ⟨v, rfl⟩ := hz
        rw [hcount_eq x v, hcount_eq y v]
        exact h v
      · push Not at hz
        have hzero : ∀ u : V,
            Multiset.count z₀
              ((Finset.univ.filter (fun w => G.Adj u w)).val.map (WL.wlRefine G m)) = 0 := by
          intro u
          rw [Multiset.count_eq_zero]
          intro hmem
          obtain ⟨v, _, hv⟩ := Multiset.mem_map.mp hmem
          exact hz v hv
        rw [hzero x, hzero y]
    · intro h z₀
      rw [← hcount_eq x z₀, ← hcount_eq y z₀]
      exact h (WL.wlRefine G m z₀)

/-- **Knaster–Tarski form of 1-WL**: in the complete lattice `Setoid V`, the greatest
fixed point of `wlSetoidStep G` equals the 1-WL stable partition `wlStableSetoid G`,
which equals the coarsest counting bisimulation `countingBisimilarSetoid G`. -/
theorem gfp_wlSetoidStep_eq_wlStable_eq_bisimilar [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    OrderHom.gfp (wlSetoidStep G) = wlStableSetoid G
    ∧ wlStableSetoid G = countingBisimilarSetoid G := by
  have hbisim_eq : wlStableSetoid G = countingBisimilarSetoid G := by
    ext x y
    exact (countingBisimilar_iff_wlStable G x y).symm
  refine ⟨?_, hbisim_eq⟩
  apply le_antisymm
  · -- `gfp ≤ wlStableSetoid`: `gfp` is a fixed point, hence a counting bisimulation
    have hpost : OrderHom.gfp (wlSetoidStep G) ≤ wlSetoidStep G (OrderHom.gfp (wlSetoidStep G)) :=
      le_of_eq (OrderHom.map_gfp (wlSetoidStep G)).symm
    have hbisim : IsCountingBisim G (OrderHom.gfp (wlSetoidStep G)).r :=
      (le_wlSetoidStep_iff_isCountingBisim G _).mp hpost
    intro x y hxy
    exact isCountingBisim_refines_wlStable G hbisim hxy
  · -- `wlStableSetoid ≤ gfp`: `wlStableSetoid` is a counting bisimulation, hence post-fixpoint
    apply OrderHom.le_gfp
    rw [le_wlSetoidStep_iff_isCountingBisim]
    exact wlStable_isCountingBisim G

/-- **The Kleene iteration reaches the greatest fixed point after `Fintype.card V`
steps**: `(wlSetoidStep G)^[card V] ⊤ = gfp (wlSetoidStep G)`. -/
theorem wlSetoidStep_iterate_card_eq_gfp [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (wlSetoidStep G)^[Fintype.card V] (⊤ : Setoid V) = OrderHom.gfp (wlSetoidStep G) := by
  rw [(gfp_wlSetoidStep_eq_wlStable_eq_bisimilar G).1]
  ext x y
  exact wlSetoidStep_iterate_iff_wlRefine G (Fintype.card V) x y

end CountingBisimulation

/-! ## §3. Ranzato–Tapparo Galois Insertions: Abstract Domains & Cell-Uniform Subspaces -/

section RanzatoTapparo

variable {V : Type*}

/-- **Ranzato–Tapparo partition abstraction** `α_RT : Set (Set V) → (Setoid V)ᵒᵈ`:
given a family of state predicates (an abstract domain `D ⊆ ℘(V)`), form its
indistinguishability equivalence relation (`x ≈ y ↔ ∀ S ∈ D, x ∈ S ↔ y ∈ S`),
viewed in the refinement order `(Setoid V)ᵒᵈ` (coarser `≤` finer). -/
def inducePart (D : Set (Set V)) : (Setoid V)ᵒᵈ :=
  OrderDual.toDual
    { r := fun x y => ∀ S ∈ D, x ∈ S ↔ y ∈ S
      iseqv :=
        ⟨fun _ _ _ => Iff.rfl,
         fun h S hS => (h S hS).symm,
         fun h1 h2 S hS => (h1 S hS).trans (h2 S hS)⟩ }

/-- **Ranzato–Tapparo saturated abstract domain** `γ_RT : (Setoid V)ᵒᵈ → Set (Set V)`:
the complete Boolean subalgebra of `P`-saturated subsets of `V` (unions of `P`-blocks). -/
def satDomain (P : (Setoid V)ᵒᵈ) : Set (Set V) :=
  {S : Set V | ∀ x y : V, (OrderDual.ofDual P).r x y → (x ∈ S ↔ y ∈ S)}

/-- **Ranzato–Tapparo Galois Connection**: `inducePart ⊣ satDomain` between the
abstract-domain lattice `Set (Set V)` and the partition refinement lattice `(Setoid V)ᵒᵈ`. -/
theorem ranzatoTapparo_gc :
    GaloisConnection (inducePart (V := V)) satDomain := by
  intro D P
  change (OrderDual.ofDual P ≤ OrderDual.ofDual (inducePart D)) ↔ (D ⊆ satDomain P)
  constructor
  · intro h S hS x y hxy
    exact h hxy S hS
  · intro h x y hxy S hS
    exact h hS x y hxy

/-- **Exactness (insertion property)**: recovering the partition from its
saturated abstract domain returns the exact same partition, `α_RT (γ_RT P) = P`. -/
theorem inducePart_satDomain (P : (Setoid V)ᵒᵈ) :
    inducePart (satDomain P) = P := by
  apply le_antisymm
  · exact ranzatoTapparo_gc.l_u_le P
  · change (OrderDual.ofDual (inducePart (satDomain P))) ≤ OrderDual.ofDual P
    intro x y hxy
    let blockX : Set V := {z : V | (OrderDual.ofDual P).r x z}
    have hsat : blockX ∈ satDomain P := by
      intro a b hab
      exact ⟨fun ha => (OrderDual.ofDual P).trans ha hab,
             fun hb => (OrderDual.ofDual P).trans hb ((OrderDual.ofDual P).symm hab)⟩
    exact (hxy blockX hsat).mp ((OrderDual.ofDual P).refl x)

/-- **The partition / saturated-domain Galois insertion** between abstract domains
`Set (Set V)` and partitions `(Setoid V)ᵒᵈ`. -/
def ranzatoTapparoGI : GaloisInsertion (inducePart (V := V)) satDomain :=
  GaloisInsertion.monotoneIntro ranzatoTapparo_gc.monotone_u ranzatoTapparo_gc.monotone_l
    ranzatoTapparo_gc.le_u_l inducePart_satDomain

/-! ### Complex Cell-Uniform Subspace Galois Insertion (Quantum-Walk Leg) -/

/-- The **cell-uniform subspace** of a partition `P : Setoid V`: complex functions
`V → ℂ` constant on every `P`-equivalence class. -/
def cellUniformSubmodule (P : Setoid V) : Submodule ℂ (V → ℂ) where
  carrier := {f : V → ℂ | ∀ x y : V, P.r x y → f x = f y}
  add_mem' := fun hf hg x y hxy => by simp [hf x y hxy, hg x y hxy]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ hf x y hxy => by simp [hf x y hxy]

/-- Partition induced by a complex subspace `W : Submodule ℂ (V → ℂ)`:
two vertices are equivalent iff every vector `f ∈ W` agrees on them. -/
def subspacePart (W : Submodule ℂ (V → ℂ)) : (Setoid V)ᵒᵈ :=
  OrderDual.toDual
    { r := fun x y => ∀ f ∈ W, f x = f y
      iseqv :=
        ⟨fun _ _ _ => rfl,
         fun h f hf => (h f hf).symm,
         fun h1 h2 f hf => (h1 f hf).trans (h2 f hf)⟩ }

/-- Upper adjoint: `P ↦ cellUniformSubmodule (ofDual P)`. -/
def cellUniformUpper (P : (Setoid V)ᵒᵈ) : Submodule ℂ (V → ℂ) :=
  cellUniformSubmodule (OrderDual.ofDual P)

/-- **Galois connection `subspacePart ⊣ cellUniformUpper`** between complex
subspaces `Submodule ℂ (V → ℂ)` and partitions `(Setoid V)ᵒᵈ`. -/
theorem cellUniform_gc :
    GaloisConnection (subspacePart (V := V)) cellUniformUpper := by
  intro W P
  change (OrderDual.ofDual P ≤ OrderDual.ofDual (subspacePart W)) ↔ (W ≤ cellUniformUpper P)
  constructor
  · intro h f hf x y hxy
    exact h hxy f hf
  · intro h x y hxy f hf
    exact h hf x y hxy

/-- **Exactness (insertion property)** on complex cell-uniform subspaces:
`subspacePart (cellUniformUpper P) = P` (witnessed by block indicator vectors). -/
theorem subspacePart_cellUniformUpper (P : (Setoid V)ᵒᵈ) :
    subspacePart (cellUniformUpper P) = P := by
  classical
  apply le_antisymm
  · exact cellUniform_gc.l_u_le P
  · change OrderDual.ofDual (subspacePart (cellUniformUpper P)) ≤ OrderDual.ofDual P
    intro x y hxy
    let indX : V → ℂ := fun z => if (OrderDual.ofDual P).r x z then 1 else 0
    have hind : indX ∈ cellUniformUpper P := by
      intro a b hab
      show (if (OrderDual.ofDual P).r x a then (1 : ℂ) else 0) =
           (if (OrderDual.ofDual P).r x b then (1 : ℂ) else 0)
      have hiff : (OrderDual.ofDual P).r x a ↔ (OrderDual.ofDual P).r x b :=
        ⟨fun ha => (OrderDual.ofDual P).trans ha hab,
         fun hb => (OrderDual.ofDual P).trans hb ((OrderDual.ofDual P).symm hab)⟩
      simp [hiff]
    have heq := hxy indX hind
    simp only [indX, (OrderDual.ofDual P).refl x, ite_true] at heq
    by_contra hnot
    simp [hnot] at heq

/-- **Cell-Uniform Subspace Galois Insertion**: exact insertion between
`Submodule ℂ (V → ℂ)` and `(Setoid V)ᵒᵈ`. -/
def cellUniformGI : GaloisInsertion (subspacePart (V := V)) cellUniformUpper :=
  GaloisInsertion.monotoneIntro cellUniform_gc.monotone_u cellUniform_gc.monotone_l
    cellUniform_gc.le_u_l subspacePart_cellUniformUpper

/-- **Exact bridge to `EquitablePartition.cellUniformSubspace`**:
for any equitable partition `P : EquitablePartition G I`, its spanned subspace
`P.cellUniformSubspace` equals `cellUniformSubmodule (Setoid.ker P.cells)`. -/
theorem cellUniformSubspace_eq_cellUniformSubmodule
    [Fintype V] [DecidableEq V] {G : WeightedGraph V}
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) :
    P.cellUniformSubspace = cellUniformSubmodule (Setoid.ker P.cells) := by
  classical
  apply le_antisymm
  · rw [EquitablePartition.cellUniformSubspace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩ x y hxy
    change P.cells x = P.cells y at hxy
    simp [EquitablePartition.cellUniformVec, hxy]
  · intro f hf
    let coef : I → ℂ := fun i =>
      if h : ∃ v : V, P.cells v = i then
        f h.choose * ((Real.sqrt (P.cellCard i) : ℝ) : ℂ)
      else 0
    have hdecomp : f = ∑ i : I, coef i • P.cellUniformVec i := by
      funext v
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single (P.cells v)]
      · simp only [Pi.smul_apply, smul_eq_mul, coef, EquitablePartition.cellUniformVec, ite_true]
        have hex : ∃ w : V, P.cells w = P.cells v := ⟨v, rfl⟩
        rw [dite_eq_left hex]
        have hfv : f hex.choose = f v := hf hex.choose v hex.choose_spec
        rw [hfv]
        have hpos : (0 : ℝ) < P.cellCard (P.cells v) := P.cellCard_cells_pos v
        have hsq : ((Real.sqrt (P.cellCard (P.cells v)) : ℝ) : ℂ) ≠ 0 := by
          rw [Ne, Complex.ofReal_eq_zero]
          exact ne_of_gt (Real.sqrt_pos.mpr hpos)
        field_simp
      · intro i _ hi
        simp only [Pi.smul_apply, smul_eq_mul, EquitablePartition.cellUniformVec]
        rw [ite_eq_right (Ne.symm hi), mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (coef i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Adjacency invariance of the 1-WL cell-uniform subspace**:
the upper adjoint `cellUniformSubmodule (wlStableSetoid G)` is invariant under
the graph adjacency operator `(toWeighted G).adj.mulVec`. -/
theorem wlStable_cellUniform_adj_invariant
    [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (v : V → ℂ) (hv : v ∈ cellUniformSubmodule (wlStableSetoid G)) :
    (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v
      ∈ cellUniformSubmodule (wlStableSetoid G) := by
  obtain ⟨P, hP, hinv⟩ := WL.wlStable_commutes_adj G
  have hker : Setoid.ker P.cells = wlStableSetoid G := by
    ext x y
    exact hP x y
  rw [← hker, ← cellUniformSubspace_eq_cellUniformSubmodule P] at hv ⊢
  exact hinv v hv

/-- **Adjacency invariance forces the refinement condition.**  If the cell-uniform
subspace of a partition `S` is invariant under the adjacency operator, then `S` is a
post-fixed point of the 1-WL step: applying the operator to the indicator of an
`S`-class counts neighbours in that class, and invariance makes the count constant on
`S`-classes. -/
theorem le_wlSetoidStep_of_cellUniform_adj_invariant
    [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Setoid V)
    (hinv : ∀ v ∈ cellUniformSubmodule S,
      (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v ∈ cellUniformSubmodule S) :
    S ≤ wlSetoidStep G S := by
  classical
  intro x y hxy
  refine ⟨hxy, fun z₀ => ?_⟩
  let ind : V → ℂ := fun z => if S.r z₀ z then 1 else 0
  have hind : ind ∈ cellUniformSubmodule S := by
    intro a b hab
    have hiff : S.r z₀ a ↔ S.r z₀ b :=
      ⟨fun h => S.trans h hab, fun h => S.trans h (S.symm hab)⟩
    show (if S.r z₀ a then (1 : ℂ) else 0) = (if S.r z₀ b then (1 : ℂ) else 0)
    simp [hiff]
  have hmul : ∀ u : V,
      (Graphplay.SimpleGraph.toWeighted G).adj.mulVec ind u
        = ((Finset.univ.filter fun w : V => G.Adj u w ∧ S.r z₀ w).card : ℂ) := by
    intro u
    show ∑ w : V, (Graphplay.SimpleGraph.toWeighted G).adj u w * ind w = _
    rw [Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases h1 : G.Adj u w <;> by_cases h2 : S.r z₀ w <;>
      simp [ind, h1, h2, Graphplay.SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply]
  have h := hinv ind hind x y hxy
  rw [hmul x, hmul y] at h
  exact_mod_cast h

/-- **Converse to `wlStable_cellUniform_adj_invariant`**: a partition whose cell-uniform
subspace is adjacency-invariant is a counting bisimulation, hence equitable
(`equitableOfSetoidCountingBisim`) and refined by the 1-WL stable partition. -/
theorem cellUniform_adj_invariant_le_wlStable
    [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (S : Setoid V)
    (hinv : ∀ v ∈ cellUniformSubmodule S,
      (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v ∈ cellUniformSubmodule S) :
    S ≤ wlStableSetoid G := by
  intro x y hxy
  exact isCountingBisim_refines_wlStable G
    ((le_wlSetoidStep_iff_isCountingBisim G S).mp
      (le_wlSetoidStep_of_cellUniform_adj_invariant G S hinv)) hxy

/-- **The 1-WL stable partition is the coarsest partition whose cell-uniform subspace is
invariant under the adjacency operator.** -/
theorem wlStableSetoid_isGreatest_cellUniform_adj_invariant
    [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    IsGreatest
      {S : Setoid V | ∀ v ∈ cellUniformSubmodule S,
        (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v ∈ cellUniformSubmodule S}
      (wlStableSetoid G) :=
  ⟨wlStable_cellUniform_adj_invariant G,
    fun S hS => cellUniform_adj_invariant_le_wlStable G S hS⟩

end RanzatoTapparo

/-! ## §4. Exact refinement against lossy deduction -/

section DualitySynthesis

open Graphplay.Integrations.LatticeDeduction

/-- The solution set of the 3-cell parity constraint `x₀ ⊕ x₁ ⊕ x₂ = 0`. -/
def paritySet : Set (Str Bool 3) := {s | xor (xor (s 0) (s 1)) (s 2) = false}

/-- The per-cell abstraction of the parity solution set concretises to the whole cube:
each cell takes both values, and the grid domain cannot record the parity relation. -/
theorem gamma_alpha_paritySet : gamma (alpha paritySet) = (Set.univ : Set (Str Bool 3)) := by
  have h1 : ∀ b : Bool, (![b, b, false] : Str Bool 3) ∈ paritySet := by
    intro b; cases b <;> simp [paritySet]
  have h2 : ∀ b : Bool, (![b, false, b] : Str Bool 3) ∈ paritySet := by
    intro b; cases b <;> simp [paritySet]
  ext t
  simp only [mem_gamma, mem_alpha, Set.mem_univ, iff_true]
  intro i
  fin_cases i
  · exact ⟨![t 0, t 0, false], h1 _, rfl⟩
  · exact ⟨![t 1, t 1, false], h1 _, rfl⟩
  · exact ⟨![t 2, false, t 2], h2 _, rfl⟩

/-- **The deduction abstraction is lossy on a non-rectangular set**: `γ (α S) ≠ S` for
the parity solution set, which omits `(true, false, false)`. -/
theorem gamma_alpha_paritySet_ne : gamma (alpha paritySet) ≠ paritySet := by
  intro h
  have hmem : (![true, false, false] : Str Bool 3) ∈ paritySet := by
    rw [← h, gamma_alpha_paritySet]; exact Set.mem_univ _
  simp [paritySet] at hmem

/-- **Exact refinement, lossy deduction.**  Both legs are greatest-fixed-point
computations through a Galois connection; they differ in what the abstraction keeps.
1. **Refinement**: 1-WL is the Knaster–Tarski gfp of `wlSetoidStep G`, reached after
   `Fintype.card V` Kleene steps, and equals the coarsest counting bisimulation.
2. A partition is recovered exactly from its saturated abstract domain and from its
   cell-uniform subspace (`α ∘ γ = id`).
3. The stable partition is the coarsest partition whose cell-uniform subspace is
   invariant under the adjacency operator, the subspace on which the quantum walk
   reduces to its quotient.
4. **Deduction**: `alpha ⊣ gamma` on the grid domain is a Galois connection under which
   the parity solution set is not recovered, `γ (α S) ≠ S`. -/
theorem refinement_exact_deduction_lossy
    {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    (OrderHom.gfp (wlSetoidStep G) = wlStableSetoid G
      ∧ (wlSetoidStep G)^[Fintype.card V] (⊤ : Setoid V) = OrderHom.gfp (wlSetoidStep G)
      ∧ wlStableSetoid G = countingBisimilarSetoid G)
    ∧ ((∀ P : (Setoid V)ᵒᵈ, inducePart (satDomain P) = P)
      ∧ (∀ P : (Setoid V)ᵒᵈ, subspacePart (cellUniformUpper P) = P))
    ∧ IsGreatest
        {S : Setoid V | ∀ v ∈ cellUniformSubmodule S,
          (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v ∈ cellUniformSubmodule S}
        (wlStableSetoid G)
    ∧ ((∀ (W : Type) (k : ℕ), GaloisConnection (alpha (V := W) (k := k)) gamma)
      ∧ ∃ S : Set (Str Bool 3), gamma (alpha S) ≠ S) :=
  ⟨⟨(gfp_wlSetoidStep_eq_wlStable_eq_bisimilar G).1, wlSetoidStep_iterate_card_eq_gfp G,
      (gfp_wlSetoidStep_eq_wlStable_eq_bisimilar G).2⟩,
    ⟨inducePart_satDomain, subspacePart_cellUniformUpper⟩,
    wlStableSetoid_isGreatest_cellUniform_adj_invariant G,
    ⟨fun _ _ => alpha_gc_gamma, paritySet, gamma_alpha_paritySet_ne⟩⟩

end DualitySynthesis

end RefinementDeduction
end Graphplay
