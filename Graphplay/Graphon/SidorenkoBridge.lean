/-
# Graphplay.Graphon.SidorenkoBridge

**The 35-vertex, 66-edge incidence graph of the finite Sidorenko counterexample.**

The graph `sidorenkoGraph` is the bipartite point–face incidence graph of the
22 triples on 13 points of *A counterexample to Sidorenko's conjecture*
(OpenAI Math `f161`, Table 1).  This file records the triple system together
with its bit labelling and proves the structural certificate of
Proposition 2.1 of that paper:

1. every point pair covered by a face lies in exactly two faces, there are 33
   such pairs, and the face-neighbour graph is connected;
2. each of the six bit classes consists of 11 faces covering all 13 points and
   admits an exposure order in which every face after the first shares a pair
   with an earlier face and introduces exactly one new point;
3. the two faces on a common pair differ in at least one bit position, and for
   some pair in more than one;
4. colour refinement (1-dimensional Weisfeiler–Leman) individualises every
   vertex of the incidence graph, so the graph is asymmetric.

It also records the degree profile `(4, 6, 4, 6, 5, 4, 5, 5, 5, 6, 5, 6, 5)` of
the points and the connectedness of the incidence graph.

The last sections transfer Sidorenko's inequality between finite graphs and
graphons.  A finite violation of `t(F, G) ≥ t(K₂, G) ^ e(F)` yields a `[0, 1]`-valued
graphon violating it (`exists_graphon_violation_of_finite`); conversely, sampling a
random graph from a violating graphon yields a finite violation
(`exists_finiteViolation_of_graphon`), so the two forms are equivalent
(`exists_finiteViolation_iff_exists_graphonViolation`).  In particular `P₃` and
`K_{2,s}`, for which the graphon inequality holds, admit no finite violation.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Graphplay.Algorithm.WLRefinement
import Graphplay.Graphon.CutNormDynamics
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Analysis.SpecificLimits.Basic

open scoped BigOperators

namespace Graphplay
namespace Sidorenko

/-! ## The triple system and its incidence graph -/

/-- The 22 triples on `Fin 13` of the finite Sidorenko counterexample
(`f161`, Table 1). -/
def sidorenkoFaces : Fin 22 → Finset (Fin 13) := ![
  {0, 1, 3}, {0, 1, 9}, {0, 2, 3}, {0, 2, 9}, {1, 3, 10}, {1, 7, 10},
  {1, 7, 12}, {1, 9, 12}, {2, 3, 4}, {2, 4, 9}, {3, 4, 11}, {3, 10, 11},
  {4, 8, 9}, {4, 8, 11}, {5, 6, 7}, {5, 6, 11}, {5, 7, 10}, {5, 10, 11},
  {6, 7, 12}, {6, 8, 11}, {6, 8, 12}, {8, 9, 12}]

/-- The three-bit label of each face (`f161`, Table 1, positions read left to
right). -/
def sidorenkoBits : Fin 22 → Fin 3 → Bool := ![
  ![false, false, false], ![false, true, false], ![false, false, true],
  ![true, true, false], ![false, false, true], ![false, false, false],
  ![true, false, false], ![true, true, false], ![true, false, true],
  ![true, false, false], ![true, true, true], ![true, false, true],
  ![true, false, true], ![false, true, true], ![false, false, false],
  ![true, true, false], ![false, true, false], ![true, true, true],
  ![false, false, true], ![false, true, false], ![false, true, true],
  ![true, true, true]]

/-- Vertex set `Fin 13 ⊕ Fin 22` of the point–face incidence graph. -/
abbrev SidorenkoVertex := Fin 13 ⊕ Fin 22

/-- Point–face incidence relation. -/
def sidorenkoIncidence : SidorenkoVertex → SidorenkoVertex → Prop
  | .inl point, .inr face => point ∈ sidorenkoFaces face
  | .inr face, .inl point => point ∈ sidorenkoFaces face
  | _, _ => False

instance instDecidableRelSidorenkoIncidence : DecidableRel sidorenkoIncidence
  | .inl point, .inr face => inferInstanceAs (Decidable (point ∈ sidorenkoFaces face))
  | .inr face, .inl point => inferInstanceAs (Decidable (point ∈ sidorenkoFaces face))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The 35-vertex, 66-edge bipartite incidence graph `H` of `f161`. -/
def sidorenkoGraph : _root_.SimpleGraph SidorenkoVertex where
  Adj := sidorenkoIncidence
  symm := ⟨fun left right => by cases left <;> cases right <;> simp [sidorenkoIncidence]⟩
  loopless := ⟨fun vertex => by cases vertex <;> simp [sidorenkoIncidence]⟩

instance instDecidableRelSidorenkoGraphAdj : DecidableRel sidorenkoGraph.Adj :=
  instDecidableRelSidorenkoIncidence

@[simp] theorem sidorenkoGraph_adj_inl_inr (i : Fin 13) (f : Fin 22) :
    sidorenkoGraph.Adj (.inl i) (.inr f) ↔ i ∈ sidorenkoFaces f := Iff.rfl

@[simp] theorem sidorenkoGraph_adj_inr_inl (f : Fin 22) (i : Fin 13) :
    sidorenkoGraph.Adj (.inr f) (.inl i) ↔ i ∈ sidorenkoFaces f := Iff.rfl

@[simp] theorem sidorenkoGraph_not_adj_inl_inl (i k : Fin 13) :
    ¬ sidorenkoGraph.Adj (.inl i) (.inl k) := id

@[simp] theorem sidorenkoGraph_not_adj_inr_inr (f g : Fin 22) :
    ¬ sidorenkoGraph.Adj (.inr f) (.inr g) := id

/-- `sidorenkoGraph` has `13 + 22 = 35` vertices. -/
theorem card_sidorenkoVertex : Fintype.card SidorenkoVertex = 35 := by
  decide +kernel

/-- Every face has exactly three points. -/
theorem card_sidorenkoFaces (f : Fin 22) : (sidorenkoFaces f).card = 3 := by
  fin_cases f <;> decide +kernel

/-- Every face vertex of `sidorenkoGraph` has degree `3`. -/
theorem sidorenkoGraph_face_degree (f : Fin 22) :
    sidorenkoGraph.degree (.inr f) = 3 := by
  fin_cases f <;> decide +kernel

/-- The degrees of the 13 points. -/
def sidorenkoPointDegree : Fin 13 → ℕ := ![4, 6, 4, 6, 5, 4, 5, 5, 5, 6, 5, 6, 5]

/-- **Degree profile.**  The point `i` has degree `sidorenkoPointDegree i` in
`sidorenkoGraph`. -/
theorem sidorenkoGraph_point_degree (i : Fin 13) :
    sidorenkoGraph.degree (.inl i) = sidorenkoPointDegree i := by
  fin_cases i <;> decide +kernel

/-- `sidorenkoGraph` has `22 × 3 = 66` edges. -/
theorem sidorenkoGraph_edgeFinset_card : sidorenkoGraph.edgeFinset.card = 66 := by
  decide +kernel

/-- The two-colouring of `sidorenkoGraph` by its parts. -/
def sidorenkoBipartition : sidorenkoGraph.Coloring (Fin 2) :=
  _root_.SimpleGraph.Coloring.mk
    (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) v)
    (fun {u v} hadj => by
      cases u <;> cases v <;> simp at hadj ⊢)

theorem sidorenkoGraph_colorable_two : sidorenkoGraph.Colorable 2 :=
  ⟨sidorenkoBipartition⟩

theorem sidorenkoGraph_isBipartite : sidorenkoGraph.IsBipartite :=
  sidorenkoGraph_colorable_two

/-! ## Connectedness from a rooted parent certificate -/

/-- A graph with a root, a parent map along edges, and a rank that strictly
decreases along the parent map is connected. -/
theorem connected_of_parent {V : Type*} (G : _root_.SimpleGraph V) (root : V)
    (parent : V → V) (rank : V → ℕ)
    (h : ∀ v, v ≠ root → G.Adj v (parent v) ∧ rank (parent v) < rank v) :
    G.Connected := by
  have key : ∀ n v, rank v = n → G.Reachable v root := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases hroot : v = root
      · subst hroot; exact _root_.SimpleGraph.Reachable.refl _
      · obtain ⟨hadj, hlt⟩ := h v hroot
        exact hadj.reachable.trans (ih _ (hv ▸ hlt) _ rfl)
  exact (_root_.SimpleGraph.connected_iff _).2
    ⟨fun u v => (key _ u rfl).trans (key _ v rfl).symm, ⟨root⟩⟩

/-- **The incidence graph is connected.** -/
theorem sidorenkoGraph_connected : sidorenkoGraph.Connected := by
  refine connected_of_parent sidorenkoGraph (.inr 0)
    (Sum.elim (fun i => .inr (![0, 0, 2, 0, 8, 16, 14, 5, 12, 1, 4, 10, 6] i))
      (fun f => .inl (![0, 0, 0, 0, 1, 1, 1, 1, 3, 9, 3, 3, 9, 4, 7, 11, 10, 10, 7, 11, 12, 9] f)))
    (Sum.elim ![1, 1, 3, 1, 3, 5, 5, 3, 5, 3, 3, 3, 3]
      ![0, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4]) ?_
  decide +kernel

/-! ## Proposition 2.1 (1): pairs, codegrees, and the face-neighbour graph -/

/-- The faces containing both points `i` and `k`. -/
def pairFaces (i k : Fin 13) : Finset (Fin 22) :=
  Finset.univ.filter fun f => i ∈ sidorenkoFaces f ∧ k ∈ sidorenkoFaces f

/-- The covered point pairs `E`, as ordered pairs `i < k`. -/
def sidorenkoPairs : Finset (Fin 13 × Fin 13) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ (pairFaces p.1 p.2).Nonempty

/-- **Pair-codegree profile.**  Two distinct points lie together in no face or
in exactly two faces. -/
theorem card_pairFaces (i k : Fin 13) (hik : i ≠ k) :
    (pairFaces i k).card = 0 ∨ (pairFaces i k).card = 2 := by
  revert i k
  decide +kernel

/-- Every covered pair lies in exactly two faces. -/
theorem card_pairFaces_of_mem {p : Fin 13 × Fin 13} (hp : p ∈ sidorenkoPairs) :
    (pairFaces p.1 p.2).card = 2 := by
  simp only [sidorenkoPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  rcases card_pairFaces p.1 p.2 hp.1.ne with h | h
  · exact absurd (Finset.card_eq_zero.1 h) hp.2.ne_empty
  · exact h

/-- There are `33` covered pairs. -/
theorem card_sidorenkoPairs : sidorenkoPairs.card = 33 := by
  decide +kernel

/-- The common neighbours in `sidorenkoGraph` of two points are the faces
containing both, so two distinct points have codegree `0` or `2`. -/
theorem sidorenkoGraph_point_codegree (i k : Fin 13) (hik : i ≠ k) :
    (Finset.univ.filter fun w =>
        sidorenkoGraph.Adj (.inl i) w ∧ sidorenkoGraph.Adj (.inl k) w).card = 0 ∨
      (Finset.univ.filter fun w =>
        sidorenkoGraph.Adj (.inl i) w ∧ sidorenkoGraph.Adj (.inl k) w).card = 2 := by
  have hmap : (Finset.univ.filter fun w =>
        sidorenkoGraph.Adj (.inl i) w ∧ sidorenkoGraph.Adj (.inl k) w)
      = (pairFaces i k).map Function.Embedding.inr := by
    ext w
    cases w with
    | inl j => simp
    | inr f => simp [pairFaces]
  rw [hmap, Finset.card_map]
  exact card_pairFaces i k hik

/-- Two distinct faces share at most one pair, hence at most two points. -/
theorem card_inter_sidorenkoFaces_le (f g : Fin 22) (hfg : f ≠ g) :
    (sidorenkoFaces f ∩ sidorenkoFaces g).card ≤ 2 := by
  revert f g
  decide +kernel

/-- The face-neighbour graph: two distinct faces are adjacent when they share a
point pair. -/
def faceNeighborGraph : _root_.SimpleGraph (Fin 22) where
  Adj f g := f ≠ g ∧ 2 ≤ (sidorenkoFaces f ∩ sidorenkoFaces g).card
  symm := ⟨fun f g h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun f h => h.1 rfl⟩

instance instDecidableRelFaceNeighborGraphAdj : DecidableRel faceNeighborGraph.Adj :=
  fun f g => inferInstanceAs (Decidable (f ≠ g ∧ 2 ≤ (sidorenkoFaces f ∩ sidorenkoFaces g).card))

/-- Every face has exactly three face-neighbours, one across each of its pairs. -/
theorem faceNeighborGraph_degree (f : Fin 22) : faceNeighborGraph.degree f = 3 := by
  fin_cases f <;> decide +kernel

/-- **The face-neighbour graph is connected.** -/
theorem faceNeighborGraph_connected : faceNeighborGraph.Connected := by
  refine connected_of_parent faceNeighborGraph 0
    ![0, 0, 0, 1, 0, 4, 7, 1, 2, 3, 8, 4, 9, 10, 16, 17, 5, 11, 6, 20, 21, 7]
    ![0, 1, 1, 2, 1, 2, 3, 2, 2, 3, 3, 2, 4, 4, 4, 4, 3, 3, 4, 5, 4, 3] ?_
  decide +kernel

/-! ## Proposition 2.1 (2): bit classes and exposure orders -/

/-- The faces whose bit at position `pos` equals `b`. -/
def bitClass (pos : Fin 3) (b : Bool) : Finset (Fin 22) :=
  Finset.univ.filter fun f => sidorenkoBits f pos = b

/-- A list of faces is an *exposure order* when every face after the first
shares a pair with an earlier face and introduces exactly one new point. -/
def IsExposureOrder (l : List (Fin 22)) : Prop :=
  ∀ t : Fin l.length, 0 < t.val →
    (∃ s : Fin l.length, s < t ∧
      2 ≤ (sidorenkoFaces (l.get t) ∩ sidorenkoFaces (l.get s)).card) ∧
    (sidorenkoFaces (l.get t) \ (l.take t).toFinset.biUnion sidorenkoFaces).card = 1

instance (l : List (Fin 22)) : Decidable (IsExposureOrder l) := by
  unfold IsExposureOrder; infer_instance

/-- The exposure orders of the six bit classes (`f161`, Table 2). -/
def exposureOrder : Fin 3 → Bool → List (Fin 22)
  | 0, false => [0, 1, 2, 4, 5, 16, 14, 18, 20, 19, 13]
  | 0, true => [3, 9, 8, 10, 11, 17, 15, 12, 21, 7, 6]
  | 1, false => [0, 2, 8, 9, 12, 4, 11, 5, 6, 18, 14]
  | 1, true => [1, 3, 7, 21, 20, 19, 13, 10, 15, 17, 16]
  | 2, false => [0, 1, 3, 9, 7, 6, 5, 16, 14, 15, 19]
  | 2, true => [2, 8, 10, 11, 4, 17, 13, 12, 21, 20, 18]

/-- Each bit class consists of `11` faces. -/
theorem card_bitClass (pos : Fin 3) (b : Bool) : (bitClass pos b).card = 11 := by
  revert pos b
  decide +kernel

/-- Each bit class covers all `13` points. -/
theorem bitClass_biUnion (pos : Fin 3) (b : Bool) :
    (bitClass pos b).biUnion sidorenkoFaces = Finset.univ := by
  revert pos b
  decide +kernel

/-- `exposureOrder pos b` enumerates the bit class `bitClass pos b` without
repetition and is an exposure order. -/
theorem exposureOrder_spec (pos : Fin 3) (b : Bool) :
    (exposureOrder pos b).Nodup ∧ (exposureOrder pos b).toFinset = bitClass pos b ∧
      IsExposureOrder (exposureOrder pos b) := by
  revert pos b
  decide +kernel

/-- **Proposition 2.1 (2).**  Each bit class has `11` faces covering all `13`
points and admits an exposure order. -/
theorem bitClass_exposure (pos : Fin 3) (b : Bool) :
    (bitClass pos b).card = 11 ∧ (bitClass pos b).biUnion sidorenkoFaces = Finset.univ ∧
      ∃ l : List (Fin 22), l.Nodup ∧ l.toFinset = bitClass pos b ∧ IsExposureOrder l :=
  ⟨card_bitClass pos b, bitClass_biUnion pos b, _, exposureOrder_spec pos b⟩

/-! ## Proposition 2.1 (3): bit separation across every pair -/

/-- The number of bit positions at which two faces differ; `a_e` of `f161` (2.1)
is one third of this number for the two faces on the pair `e`. -/
def bitDistance (f g : Fin 22) : ℕ :=
  (Finset.univ.filter fun pos => sidorenkoBits f pos ≠ sidorenkoBits g pos).card

/-- The two faces on a common pair differ in at least one bit position. -/
theorem one_le_bitDistance_of_adj {f g : Fin 22} (h : faceNeighborGraph.Adj f g) :
    1 ≤ bitDistance f g := by
  revert f g
  decide +kernel

/-- The two faces `{0, 2, 3}` and `{0, 2, 9}` on the pair `{0, 2}` differ in all
three bit positions. -/
theorem exists_adj_bitDistance_gt_one :
    ∃ f g : Fin 22, faceNeighborGraph.Adj f g ∧ 1 < bitDistance f g :=
  ⟨2, 3, by decide +kernel⟩

/-! ## Proposition 2.1 (4): colour refinement is discrete -/

section ColourRefinement

open WL

/-- Refinement is monotone: if every `c`-class lies in a `d`-class, then every
class of `wlStep G c` lies in a class of `wlStep G d`. -/
theorem wlStep_refines_of_refines {V : Type*} [Fintype V] [DecidableEq V]
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {c : V → α} {d : V → β}
    (h : ∀ x y, c x = c y → d x = d y) (x y : V)
    (hxy : wlStep G c x = wlStep G c y) : wlStep G d x = wlStep G d y := by
  classical
  have hfac : Function.FactorsThrough d c := fun a b hab => h a b hab
  have hd : d = Function.extend c d (fun _ => d x) ∘ c := by
    funext v
    exact (hfac.extend_apply _ v).symm
  have h1 : c x = c y := congrArg Prod.fst hxy
  have h2 : (Finset.univ.filter fun w => G.Adj x w).val.map c
      = (Finset.univ.filter fun w => G.Adj y w).val.map c := congrArg Prod.snd hxy
  unfold wlStep
  rw [Prod.mk.injEq]
  refine ⟨h _ _ h1, ?_⟩
  rw [hd, ← Multiset.map_map, ← Multiset.map_map, h2]

/-- A chain of colourings, each refined by one refinement step applied to the
previous one and starting from a constant colouring, bounds the Weisfeiler–Leman
iterates from below: the `n`-th iterate refines the `n`-th colouring. -/
theorem wlRefine_refines_chain {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (d : ℕ → V → ℕ)
    (h0 : ∀ x y, d 0 x = d 0 y)
    (hstep : ∀ n x y, wlStep G (d n) x = wlStep G (d n) y → d (n + 1) x = d (n + 1) y)
    (n : ℕ) (x y : V) (hxy : wlRefine G n x = wlRefine G n y) : d n x = d n y := by
  induction n generalizing x y with
  | zero => exact h0 x y
  | succ n ih =>
    exact hstep n x y
      (wlStep_refines_of_refines G ih x y ((wlRefine_succ_kernel G n x y).1 hxy))

/-- The linear order on `Fin 13 ⊕ Fin 22` listing points before faces. -/
def sidorenkoVertexRank : SidorenkoVertex → ℕ :=
  Sum.elim (fun i => i.val) (fun f => f.val + 13)

theorem sidorenkoVertexRank_injective : Function.Injective sidorenkoVertexRank := by
  rintro (a | a) (b | b) h <;> simp [sidorenkoVertexRank] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · have := a.isLt; omega
  · have := b.isLt; omega
  · exact congrArg Sum.inr (Fin.ext h)

/-- Points before faces, each part in its natural order. -/
@[reducible] def sidorenkoVertexLinearOrder : LinearOrder SidorenkoVertex :=
  LinearOrder.lift' sidorenkoVertexRank sidorenkoVertexRank_injective

/-- The colour classes after one, two, three and four refinement rounds. -/
def sidorenkoRound : ℕ → SidorenkoVertex → ℕ
  | 0 => fun _ => 0
  | 1 => Sum.elim ![0, 1, 0, 1, 2, 0, 2, 2, 2, 1, 2, 1, 2] (fun _ => 3)
  | 2 => Sum.elim ![0, 1, 0, 1, 2, 0, 2, 2, 2, 1, 2, 1, 2]
      ![3, 3, 4, 4, 5, 6, 6, 5, 7, 7, 5, 5, 6, 6, 8, 7, 8, 7, 9, 6, 9, 6]
  | 3 => Sum.elim (fun i => i.val)
      ![13, 13, 14, 14, 15, 16, 16, 15, 17, 17, 15, 15, 16, 16, 18, 17, 18, 17, 19, 16, 19, 16]
  | _ => sidorenkoVertexRank

theorem sidorenkoRound_step_zero (x y : SidorenkoVertex)
    (h : wlStep sidorenkoGraph (sidorenkoRound 0) x = wlStep sidorenkoGraph (sidorenkoRound 0) y) :
    sidorenkoRound 1 x = sidorenkoRound 1 y := by
  revert x y
  decide +kernel

theorem sidorenkoRound_step_one (x y : SidorenkoVertex)
    (h : wlStep sidorenkoGraph (sidorenkoRound 1) x = wlStep sidorenkoGraph (sidorenkoRound 1) y) :
    sidorenkoRound 2 x = sidorenkoRound 2 y := by
  revert x y
  decide +kernel

theorem sidorenkoRound_step_two (x y : SidorenkoVertex)
    (h : wlStep sidorenkoGraph (sidorenkoRound 2) x = wlStep sidorenkoGraph (sidorenkoRound 2) y) :
    sidorenkoRound 3 x = sidorenkoRound 3 y := by
  revert x y
  decide +kernel

theorem sidorenkoRound_step_three (x y : SidorenkoVertex)
    (h : wlStep sidorenkoGraph (sidorenkoRound 3) x = wlStep sidorenkoGraph (sidorenkoRound 3) y) :
    sidorenkoRound 4 x = sidorenkoRound 4 y := by
  revert x y
  decide +kernel

theorem sidorenkoRound_step (n : ℕ) (x y : SidorenkoVertex)
    (h : wlStep sidorenkoGraph (sidorenkoRound n) x = wlStep sidorenkoGraph (sidorenkoRound n) y) :
    sidorenkoRound (n + 1) x = sidorenkoRound (n + 1) y := by
  match n with
  | 0 => exact sidorenkoRound_step_zero x y h
  | 1 => exact sidorenkoRound_step_one x y h
  | 2 => exact sidorenkoRound_step_two x y h
  | 3 => exact sidorenkoRound_step_three x y h
  | n + 4 =>
    have h1 : sidorenkoRound (n + 4) x = sidorenkoRound (n + 4) y := congrArg Prod.fst h
    exact h1

attribute [local instance] sidorenkoVertexLinearOrder

/-- **Colour refinement individualises every vertex after four rounds.** -/
theorem sidorenkoGraph_wlRefine_injective {n : ℕ} (hn : 4 ≤ n) :
    Function.Injective (wlRefine sidorenkoGraph n) := by
  intro x y hxy
  have h4 : wlRefine sidorenkoGraph 4 x = wlRefine sidorenkoGraph 4 y :=
    wlRefine_refines_of_le sidorenkoGraph hn x y hxy
  exact sidorenkoVertexRank_injective
    (wlRefine_refines_chain sidorenkoGraph sidorenkoRound (fun _ _ => rfl)
      sidorenkoRound_step 4 x y h4)

/-- **Proposition 2.1 (4).**  The stable colouring of colour refinement on
`sidorenkoGraph` is discrete. -/
theorem sidorenkoGraph_wlStable_discrete :
    Function.Injective (wlStableColoring sidorenkoGraph) :=
  sidorenkoGraph_wlRefine_injective (by rw [wlStableRound, card_sidorenkoVertex]; norm_num)

/-- **Asymmetry.**  The incidence graph has no automorphism other than the
identity. -/
theorem sidorenkoGraph_asymmetric (σ : sidorenkoGraph ≃g sidorenkoGraph)
    (v : SidorenkoVertex) : σ v = v :=
  wlStable_discrete_imp_rigid sidorenkoGraph
    (fun _ _ h => sidorenkoGraph_wlStable_discrete h) σ v

/-- The same conclusion in the form of `f161`: starting from the colouring that
separates the two parts, four refinement steps give all `35` vertices distinct
colours. -/
theorem sidorenkoGraph_partRefinement_injective :
    Function.Injective
      (wlStep sidorenkoGraph (wlStep sidorenkoGraph (wlStep sidorenkoGraph
        (wlStep sidorenkoGraph (fun v : SidorenkoVertex => v.isLeft))))) := by
  intro x y h
  refine sidorenkoVertexRank_injective (sidorenkoRound_step_three x y ?_)
  refine wlStep_refines_of_refines sidorenkoGraph (fun a b hab => ?_) x y h
  refine sidorenkoRound_step_two a b ?_
  refine wlStep_refines_of_refines sidorenkoGraph (fun a b hab => ?_) a b hab
  refine sidorenkoRound_step_one a b ?_
  refine wlStep_refines_of_refines sidorenkoGraph (fun a b hab => ?_) a b hab
  refine sidorenkoRound_step_zero a b ?_
  exact wlStep_refines_of_refines sidorenkoGraph (fun _ _ _ => rfl) a b hab


/-- **1-WL discrete ⇒ no nontrivial equitable partition.**  Every equitable
partition of `sidorenkoGraph` is discrete (its cell map is injective).  Follows
from the coarsest-equitable characterisation (`wlRefine_coarsestEquitable`):
every equitable partition refines the stable colouring, and
`sidorenkoGraph_wlStable_discrete` makes the stable colouring injective. -/
theorem sidorenkoGraph_no_nontrivial_equitablePartition
    {I : Type*} [Fintype I] [DecidableEq I]
    (P : Graphplay.EquitablePartition (Graphplay.SimpleGraph.toWeighted sidorenkoGraph) I) :
    Function.Injective P.cells := by
  intro x y hxy
  have href := wlRefine_coarsestEquitable sidorenkoGraph P
  exact sidorenkoGraph_wlStable_discrete (href x y hxy)

end ColourRefinement


/-! ## Finite and graphon forms of Sidorenko's inequality -/

section GraphonBridge

open Graphon MeasureTheory

variable {k : ℕ} (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj]

/-- A finite graph `G` **violates Sidorenko's inequality** for `F` when
`t(F, G) < t(K₂, G) ^ e(F)`. -/
def FiniteViolation {n : ℕ} (G : _root_.SimpleGraph (Fin n)) : Prop :=
  homDensity F G < homDensity (⊤ : _root_.SimpleGraph (Fin 2)) G ^ F.edgeFinset.card

/-- A graphon `W` **violates Sidorenko's inequality** for `F` when
`t(F, W) < t(K₂, W) ^ e(F)`. -/
def GraphonViolation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (W : Graphon Ω μ) : Prop :=
  graphonHomDensity F W
    < graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ F.edgeFinset.card

/-- A finite graph violates Sidorenko's inequality for `F` exactly when its step
graphon does. -/
theorem finiteViolation_iff_stepGraphon {n : ℕ} [NeZero n] (G : _root_.SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    FiniteViolation F G ↔ GraphonViolation F (stepGraphonOfSimpleGraph G) := by
  unfold FiniteViolation GraphonViolation
  rw [graphonHomDensity_stepGraphonOfSimpleGraph, graphonHomDensity_stepGraphonOfSimpleGraph]

/-- **Finite-to-graphon transfer.**  A finite violation of Sidorenko's inequality
yields a `[0, 1]`-valued graphon on the unit interval violating it. -/
theorem exists_graphon_violation_of_finite {n : ℕ} [NeZero n]
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] (h : FiniteViolation F G) :
    ∃ W : Graphon ℝ unitIntervalMeasure, W.IsUnitValued ∧ GraphonViolation F W :=
  ⟨stepGraphonOfSimpleGraph G, isUnitValued_stepGraphonOfSimpleGraph G,
    (finiteViolation_iff_stepGraphon F G).mp h⟩

/-- **Non-forcing bridge.**  If Sidorenko's inequality holds for `F` on every
`[0, 1]`-valued graphon of the unit interval, no finite graph violates it. -/
theorem not_finiteViolation_of_graphon
    (hF : ∀ W : Graphon ℝ unitIntervalMeasure, W.IsUnitValued → ¬ GraphonViolation F W)
    {n : ℕ} [NeZero n] (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ¬ FiniteViolation F G := fun h =>
  let ⟨W, hW, hv⟩ := exists_graphon_violation_of_finite F G h
  hF W hW hv

/-- The path `P₃` satisfies Sidorenko's inequality on every finite graph. -/
theorem not_finiteViolation_pathGraph_three {n : ℕ} [NeZero n]
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ¬ FiniteViolation (_root_.SimpleGraph.pathGraph 3) G := by
  refine not_finiteViolation_of_graphon _ (fun W hW hv => ?_) G
  have h := sq_edgeDensity_le_graphonHomDensity_pathGraph_three hW
  have hcard : (_root_.SimpleGraph.pathGraph 3).edgeFinset.card = 2 := by decide +kernel
  unfold GraphonViolation at hv
  rw [hcard] at hv
  exact absurd h (not_le.mpr hv)

end GraphonBridge

/-! ## `K_{2,s}` has no finite violation -/

section CompleteBipartiteTwo

open Graphon MeasureTheory

theorem card_edgeFinset_completeBipartiteTwo (s : ℕ) :
    (completeBipartiteTwo s).edgeFinset.card = 2 * s := by
  rw [← card_orderedEdges, orderedEdges_completeBipartiteTwo, Finset.card_product,
    Finset.card_image_of_injective (f := fun j : Fin s => j.succ.succ) Finset.univ
      (fun a b h => Fin.succ_injective _ (Fin.succ_injective _ h)),
    Finset.card_pair Fin.zero_ne_one, Finset.card_univ, Fintype.card_fin]

/-- The complete bipartite graph `K_{2,s}` satisfies Sidorenko's inequality on every
finite graph. -/
theorem not_finiteViolation_completeBipartiteTwo (s : ℕ) {n : ℕ} [NeZero n]
    (G : _root_.SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ¬ FiniteViolation (completeBipartiteTwo s) G := by
  refine not_finiteViolation_of_graphon _ (fun W hW hv => ?_) G
  have h := edgeDensity_pow_le_graphonHomDensity_completeBipartiteTwo hW s
  unfold GraphonViolation at hv
  rw [card_edgeFinset_completeBipartiteTwo] at hv
  exact absurd h (not_le.mpr hv)

end CompleteBipartiteTwo

/-! ## From a graphon violation to a finite violation

Sample `N` points `x` from the graphon and, given the points, join `u < v` independently
with probability `W(x_u, x_v)`.  The expected density of `F` in the resulting graph is at
most `t(F, W)` plus the fraction of non-injective maps `V(F) → Fin N`, while by Jensen the
expected `e(F)`-th power of its edge density is at least `(ρ t(K₂, W)) ^ e(F)` with
`ρ → 1`.  For large `N` some outcome is therefore a finite violation. -/

section Sampling

open Graphon MeasureTheory

variable {N : ℕ}

/-- The probability of the edge pattern `c` when the pair `e` is present independently
with probability `w e`. -/
noncomputable def coinWeight (w : Fin N × Fin N → ℝ) (c : Fin N × Fin N → Bool) : ℝ :=
  ∏ e, if c e then w e else 1 - w e

theorem coinWeight_nonneg {w : Fin N × Fin N → ℝ} (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1)
    (c : Fin N × Fin N → Bool) : 0 ≤ coinWeight w c :=
  Finset.prod_nonneg fun e _ => by split_ifs <;> linarith [(hw e).1, (hw e).2]

/-- The probability that all pairs of `S` are present is the product of their
probabilities. -/
theorem sum_coinWeight_mul_prod (w : Fin N × Fin N → ℝ) (S : Finset (Fin N × Fin N)) :
    ∑ c, coinWeight w c * ∏ e ∈ S, (if c e then (1 : ℝ) else 0) = ∏ e ∈ S, w e := by
  have h1 : ∀ c : Fin N × Fin N → Bool,
      coinWeight w c * ∏ e ∈ S, (if c e then (1 : ℝ) else 0)
        = ∏ e, (if c e then w e else 1 - w e)
            * (if e ∈ S then (if c e then (1 : ℝ) else 0) else 1) := by
    intro c
    rw [coinWeight, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  simp_rw [h1]
  have h2 := Finset.prod_univ_sum (fun _ : Fin N × Fin N => (Finset.univ : Finset Bool))
    (fun e b => (if b then w e else 1 - w e)
      * (if e ∈ S then (if b then (1 : ℝ) else 0) else 1))
  rw [Fintype.piFinset_univ] at h2
  rw [← h2, ← Fintype.prod_ite_mem S w]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [Fintype.sum_bool]
  by_cases he : e ∈ S <;> simp [he]

theorem sum_coinWeight (w : Fin N × Fin N → ℝ) : ∑ c, coinWeight w c = 1 := by
  simpa using sum_coinWeight_mul_prod w ∅

/-- The simple graph on `Fin N` with edge pattern `c`: `u < v` are joined when
`c (u, v)` holds. -/
def coinGraph (c : Fin N × Fin N → Bool) : _root_.SimpleGraph (Fin N) where
  Adj a b := a ≠ b ∧ c (min a b, max a b) = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [min_comm, max_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (c : Fin N × Fin N → Bool) : DecidableRel (coinGraph c).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ c (min a b, max a b) = true))

variable {k : ℕ} (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj]

/-- The indicator that `φ` is a graph homomorphism `F → G`. -/
noncomputable def homInd (G : _root_.SimpleGraph (Fin N)) (φ : Fin k → Fin N) : ℝ :=
  open Classical in if ∀ a b, F.Adj a b → G.Adj (φ a) (φ b) then 1 else 0

theorem homInd_nonneg (G : _root_.SimpleGraph (Fin N)) (φ : Fin k → Fin N) :
    0 ≤ homInd F G φ := by
  unfold homInd; split_ifs <;> norm_num

theorem homInd_le_one (G : _root_.SimpleGraph (Fin N)) (φ : Fin k → Fin N) :
    homInd F G φ ≤ 1 := by
  unfold homInd; split_ifs <;> norm_num

theorem homInd_eq_prod (G : _root_.SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (φ : Fin k → Fin N) :
    homInd F G φ = ∏ p ∈ orderedEdges F, (if G.Adj (φ p.1) (φ p.2) then (1 : ℝ) else 0) := by
  unfold homInd
  split_ifs with H
  · exact (Finset.prod_eq_one fun p hp => by simp [H _ _ (mem_orderedEdges.mp hp).2]).symm
  · push Not at H
    obtain ⟨a, b, hab, hn⟩ := H
    rcases lt_or_gt_of_ne hab.ne with hlt | hgt
    · exact (Finset.prod_eq_zero (i := (a, b)) (mem_orderedEdges.mpr ⟨hlt, hab⟩)
        (by simp [hn])).symm
    · have hn' : ¬ G.Adj (φ b) (φ a) := fun h => hn h.symm
      exact (Finset.prod_eq_zero (i := (b, a)) (mem_orderedEdges.mpr ⟨hgt, hab.symm⟩)
        (by simp [hn'])).symm

theorem homDensity_eq_sum_homInd (G : _root_.SimpleGraph (Fin N)) :
    homDensity F G = (∑ φ : Fin k → Fin N, homInd F G φ) / (N : ℝ) ^ k := by
  classical
  unfold homInd
  rw [homDensity, homCount, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole,
    Nat.card_fin, Nat.card_fin]

/-- The unordered pair `{φ a, φ b}`, listed increasingly. -/
def edgeImage (φ : Fin k → Fin N) (p : Fin k × Fin k) : Fin N × Fin N :=
  (min (φ p.1) (φ p.2), max (φ p.1) (φ p.2))

theorem edgeImage_injOn {φ : Fin k → Fin N} (hφ : Function.Injective φ) :
    ∀ p ∈ orderedEdges F, ∀ q ∈ orderedEdges F, edgeImage φ p = edgeImage φ q → p = q := by
  rintro ⟨a, b⟩ hp ⟨a', b'⟩ hq h
  have hab : a < b := (mem_orderedEdges.mp hp).1
  have hab' : a' < b' := (mem_orderedEdges.mp hq).1
  simp only [edgeImage, Prod.mk.injEq] at h
  rcases le_total (φ a) (φ b) with h1 | h1 <;> rcases le_total (φ a') (φ b') with h2 | h2
  · rw [min_eq_left h1, max_eq_right h1, min_eq_left h2, max_eq_right h2] at h
    exact Prod.ext (hφ h.1) (hφ h.2)
  · rw [min_eq_left h1, max_eq_right h1, min_eq_right h2, max_eq_left h2] at h
    have e1 : a = b' := hφ h.1
    have e2 : b = a' := hφ h.2
    rw [e1, e2] at hab
    exact absurd hab (lt_asymm hab')
  · rw [min_eq_right h1, max_eq_left h1, min_eq_left h2, max_eq_right h2] at h
    have e1 : b = a' := hφ h.1
    have e2 : a = b' := hφ h.2
    rw [e1, e2] at hab
    exact absurd hab (lt_asymm hab')
  · rw [min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2] at h
    exact Prod.ext (hφ h.2) (hφ h.1)

/-- For an injective `φ`, the probability that `φ` is a homomorphism into the random
graph is the product of the edge probabilities along the image of `F`. -/
theorem sum_coinWeight_mul_homInd_of_injective (w : Fin N × Fin N → ℝ) {φ : Fin k → Fin N}
    (hφ : Function.Injective φ) :
    ∑ c, coinWeight w c * homInd F (coinGraph c) φ
      = ∏ p ∈ orderedEdges F, w (edgeImage φ p) := by
  have hind : ∀ c : Fin N × Fin N → Bool, homInd F (coinGraph c) φ
      = ∏ e ∈ (orderedEdges F).image (edgeImage φ), (if c e then (1 : ℝ) else 0) := by
    intro c
    rw [homInd_eq_prod, Finset.prod_image (edgeImage_injOn F hφ)]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hne : φ p.1 ≠ φ p.2 := fun h => (mem_orderedEdges.mp hp).1.ne (hφ h)
    have hiff : (coinGraph c).Adj (φ p.1) (φ p.2) ↔ c (edgeImage φ p) = true :=
      ⟨fun h => h.2, fun h => ⟨hne, h⟩⟩
    simp only [hiff]
  simp_rw [hind]
  rw [sum_coinWeight_mul_prod, Finset.prod_image (edgeImage_injOn F hφ)]

theorem sum_coinWeight_mul_homInd_nonneg {w : Fin N × Fin N → ℝ}
    (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (φ : Fin k → Fin N) :
    0 ≤ ∑ c, coinWeight w c * homInd F (coinGraph c) φ :=
  Finset.sum_nonneg fun c _ => mul_nonneg (coinWeight_nonneg hw c) (homInd_nonneg F _ φ)

theorem sum_coinWeight_mul_homInd_le_one {w : Fin N × Fin N → ℝ}
    (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (φ : Fin k → Fin N) :
    ∑ c, coinWeight w c * homInd F (coinGraph c) φ ≤ 1 := by
  calc ∑ c, coinWeight w c * homInd F (coinGraph c) φ
      ≤ ∑ c, coinWeight w c * 1 := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (homInd_le_one F _ φ) (coinWeight_nonneg hw c)
    _ = 1 := by simp [sum_coinWeight]

/-- The expected homomorphism density in the random graph, as an average over maps. -/
theorem sum_coinWeight_mul_homDensity (w : Fin N × Fin N → ℝ) :
    ∑ c, coinWeight w c * homDensity F (coinGraph c)
      = (∑ φ : Fin k → Fin N, ∑ c, coinWeight w c * homInd F (coinGraph c) φ) / (N : ℝ) ^ k := by
  simp_rw [homDensity_eq_sum_homInd, mul_div_assoc', Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

/-- The fraction of injective maps `Fin k → Fin N`. -/
noncomputable def injFrac (k N : ℕ) : ℝ := (N.descFactorial k : ℝ) / (N : ℝ) ^ k

theorem injFrac_nonneg (k N : ℕ) : 0 ≤ injFrac k N := by
  unfold injFrac; positivity

theorem injFrac_le_one (k N : ℕ) : injFrac k N ≤ 1 := by
  unfold injFrac
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Nat.descFactorial_le_pow N k

theorem tendsto_injFrac (k : ℕ) : Filter.Tendsto (injFrac k) Filter.atTop (nhds 1) := by
  have hlow : Filter.Tendsto (fun N : ℕ => (1 + (1 - (k : ℝ)) / (N : ℝ)) ^ k)
      Filter.atTop (nhds 1) := by
    have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 - (k : ℝ))).const_add 1).pow k
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun N => injFrac_le_one k N)
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with N hN
  have hk : k ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hcast : ((N + 1 - k : ℕ) : ℝ) = (N : ℝ) + 1 - k := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hle : ((N + 1 - k : ℕ) : ℝ) ^ k ≤ (N.descFactorial k : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial N k
  have heq : (1 + (1 - (k : ℝ)) / (N : ℝ)) ^ k = ((N : ℝ) + 1 - k) ^ k / (N : ℝ) ^ k := by
    rw [← div_pow]; congr 1; field_simp; ring
  unfold injFrac
  rw [heq, ← hcast]
  exact div_le_div_of_nonneg_right hle (by positivity)

open Classical in
theorem card_filter_injective (k N : ℕ) :
    ((Finset.univ.filter fun φ : Fin k → Fin N => Function.Injective φ).card : ℝ)
      = injFrac k N * (N : ℝ) ^ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [injFrac, Function.injective_of_subsingleton]
    · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
      simp [injFrac, hk.ne']
  · have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    unfold injFrac
    rw [div_mul_cancel₀ _ (pow_ne_zero k hNpos.ne'), ← Fintype.card_subtype,
      Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding (Fin k) (Fin N)),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Reading off coordinates along an injective map preserves a product of probability
measures. -/
theorem measurePreserving_comp_injective [IsProbabilityMeasure μ] {φ : Fin k → Fin N}
    (hφ : Function.Injective φ) :
    MeasurePreserving (fun (x : Fin N → Ω) (a : Fin k) => x (φ a))
      (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin k => μ) := by
  classical
  have hm : Measurable fun (x : Fin N → Ω) (a : Fin k) => x (φ a) :=
    Measurable.of_eval fun a => measurable_pi_apply _
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  have hpre : (fun (x : Fin N → Ω) (a : Fin k) => x (φ a)) ⁻¹' (Set.pi Set.univ s)
      = Set.pi Set.univ fun j => if h : ∃ a, φ a = j then s h.choose else Set.univ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx j
      split_ifs with h
      · have := hx h.choose
        rwa [h.choose_spec] at this
      · trivial
    · intro hx a
      have h : ∃ a', φ a' = φ a := ⟨a, rfl⟩
      have := hx (φ a)
      rw [dite_eq_left_of_eq_true (eq_true h)] at this
      have ha : h.choose = a := hφ h.choose_spec
      rwa [ha] at this
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi,
    ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image φ))]
  · rw [Finset.prod_image fun a _ b _ h => hφ h]
    refine Finset.prod_congr rfl fun a _ => ?_
    have h : ∃ a', φ a' = φ a := ⟨a, rfl⟩
    have ha : h.choose = a := hφ h.choose_spec
    rw [dite_eq_left_of_eq_true (eq_true h)]
    exact congrArg (fun b => μ (s b)) ha
  · intro j _ hj
    have hn : ¬ ∃ a, φ a = j := fun ⟨a, ha⟩ =>
      hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    rw [dite_eq_right_of_eq_false (eq_false hn), measure_univ]

/-- The edge product of `F` in `W` along the sample points `x ∘ φ`. -/
noncomputable def pull (W : Graphon Ω μ) (φ : Fin k → Fin N) (x : Fin N → Ω) : ℝ :=
  ∏ p ∈ orderedEdges F, (W.kernel (x (φ p.1)) (x (φ p.2))).re

theorem measurable_pull (W : Graphon Ω μ) (φ : Fin k → Fin N) : Measurable (pull F W φ) :=
  Finset.measurable_prod _ fun p _ => measurable_edgeFactor W (φ p.1) (φ p.2)

theorem pull_nonneg {W : Graphon Ω μ} (hW : W.IsUnitValued) (φ : Fin k → Fin N)
    (x : Fin N → Ω) : 0 ≤ pull F W φ x :=
  Finset.prod_nonneg fun _ _ => (hW _ _).2.1

theorem pull_le_one {W : Graphon Ω μ} (hW : W.IsUnitValued) (φ : Fin k → Fin N)
    (x : Fin N → Ω) : pull F W φ x ≤ 1 :=
  (Finset.prod_le_prod₀ (fun _ _ => (hW _ _).2.1) fun _ _ => (hW _ _).2.2).trans_eq
    Finset.prod_const_one

theorem integrable_pull [IsProbabilityMeasure μ] {W : Graphon Ω μ} (hW : W.IsUnitValued)
    (φ : Fin k → Fin N) : Integrable (pull F W φ) (Measure.pi fun _ : Fin N => μ) :=
  integrable_of_measurable_of_abs_le (measurable_pull F W φ) (C := 1) fun x => by
    rw [abs_of_nonneg (pull_nonneg F hW φ x)]; exact pull_le_one F hW φ x

/-- Along an injective map, the edge product integrates to the homomorphism density. -/
theorem integral_pull_of_injective [IsProbabilityMeasure μ] (W : Graphon Ω μ)
    {φ : Fin k → Fin N} (hφ : Function.Injective φ) :
    ∫ x, pull F W φ x ∂(Measure.pi fun _ : Fin N => μ) = graphonHomDensity F W := by
  have hg : Measurable fun y : Fin k → Ω =>
      ∏ p ∈ orderedEdges F, (W.kernel (y p.1) (y p.2)).re :=
    Finset.measurable_prod _ fun p _ => measurable_edgeFactor W p.1 p.2
  have hmp := measurePreserving_comp_injective (μ := μ) hφ
  rw [graphonHomDensity, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
  rfl

theorem kernel_re_edgeImage (W : Graphon Ω μ) (φ : Fin k → Fin N) (x : Fin N → Ω)
    (p : Fin k × Fin k) :
    (W.kernel (x (edgeImage φ p).1) (x (edgeImage φ p).2)).re
      = (W.kernel (x (φ p.1)) (x (φ p.2))).re := by
  unfold edgeImage
  rcases le_total (φ p.1) (φ p.2) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, kernel_re_symm]

omit [DecidableRel F.Adj] in
theorem homDensity_nonneg (G : _root_.SimpleGraph (Fin N)) : 0 ≤ homDensity F G := by
  unfold homDensity; positivity

open Classical in
/-- **Graphon-to-finite transfer.**  If a `[0, 1]`-valued graphon on a probability space
violates Sidorenko's inequality for `F`, so does some finite graph. -/
theorem exists_finiteViolation_of_graphon [IsProbabilityMeasure μ] {W : Graphon Ω μ}
    (hW : W.IsUnitValued) (h : GraphonViolation F W) :
    ∃ (N : ℕ) (_ : NeZero N) (G : _root_.SimpleGraph (Fin N)), FiniteViolation F G := by
  set m : ℕ := F.edgeFinset.card with hm
  set t : ℝ := graphonHomDensity F W with ht
  set p : ℝ := graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W with hp
  have hlt : t < p ^ m := h
  have ht0 : 0 ≤ t := integral_nonneg fun x => Finset.prod_nonneg fun _ _ => (hW _ _).2.1
  obtain ⟨r, hr1, hr2⟩ := exists_between hlt
  have hT1 : Filter.Tendsto (fun N : ℕ => t + (1 - injFrac k N)) Filter.atTop (nhds t) := by
    have := ((tendsto_injFrac k).const_sub 1).const_add t
    simpa using this
  have hT2 : Filter.Tendsto (fun N : ℕ => (injFrac 2 N * p) ^ m) Filter.atTop
      (nhds (p ^ m)) := by
    have := ((tendsto_injFrac 2).mul_const p).pow m
    simpa using this
  obtain ⟨N, ⟨hN1, hN2⟩, hN3⟩ := (((hT1.eventually (gt_mem_nhds hr1)).and
    (hT2.eventually (lt_mem_nhds hr2))).and (Filter.eventually_ge_atTop 1)).exists
  have hNlt : t + (1 - injFrac k N) < (injFrac 2 N * p) ^ m := hN1.trans hN2
  have : NeZero N := ⟨by omega⟩
  refine ⟨N, inferInstance, ?_⟩
  by_contra hno
  push Not at hno
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN3
  have hck : ((Finset.univ.filter fun φ : Fin k → Fin N => Function.Injective φ).card : ℝ)
      = injFrac k N * (N : ℝ) ^ k := card_filter_injective k N
  have hc2 : ((Finset.univ.filter fun φ : Fin 2 → Fin N => Function.Injective φ).card : ℝ)
      = injFrac 2 N * (N : ℝ) ^ 2 := card_filter_injective 2 N
  set Ik := Finset.univ.filter fun φ : Fin k → Fin N => Function.Injective φ with hIk
  set I2 := Finset.univ.filter fun φ : Fin 2 → Fin N => Function.Injective φ with hI2
  have hnotk : ((Finset.univ.filter fun φ : Fin k → Fin N => ¬ Function.Injective φ).card : ℝ)
      = (N : ℝ) ^ k - Ik.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun φ : Fin k → Fin N => Function.Injective φ)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hcard
    have hcard' : (Ik.card : ℝ)
        + ((Finset.univ.filter fun φ : Fin k → Fin N => ¬ Function.Injective φ).card : ℝ)
        = (N : ℝ) ^ k := by exact_mod_cast hcard
    linarith
  set A : (Fin N → Ω) → ℝ := fun x => ∑ φ ∈ Ik, pull F W φ x with hA
  set B : (Fin N → Ω) → ℝ := fun x =>
    (∑ ψ ∈ I2, pull (⊤ : _root_.SimpleGraph (Fin 2)) W ψ x) / (N : ℝ) ^ 2 with hB
  have hB0 : ∀ x, 0 ≤ B x := fun x =>
    div_nonneg (Finset.sum_nonneg fun ψ _ => pull_nonneg _ hW ψ x) (by positivity)
  have hB1 : ∀ x, B x ≤ 1 := by
    intro x
    refine div_le_one_of_le₀ ?_ (by positivity)
    calc ∑ ψ ∈ I2, pull (⊤ : _root_.SimpleGraph (Fin 2)) W ψ x
        ≤ ∑ ψ ∈ I2, (1 : ℝ) := Finset.sum_le_sum fun ψ _ => pull_le_one _ hW ψ x
      _ = injFrac 2 N * (N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hc2]
      _ ≤ 1 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (injFrac_le_one 2 N) (by positivity)
      _ = (N : ℝ) ^ 2 := one_mul _
  -- Pointwise, the expected defect of the random graph is nonnegative.
  have hU : ∀ x, 0 ≤ (A x + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k - B x ^ m := by
    intro x
    set w : Fin N × Fin N → ℝ := fun e => (W.kernel (x e.1) (x e.2)).re with hw
    have hw01 : ∀ e, 0 ≤ w e ∧ w e ≤ 1 := fun e => (hW _ _).2
    have hEinj : ∀ {j : ℕ} (F' : _root_.SimpleGraph (Fin j)) [DecidableRel F'.Adj]
        (φ : Fin j → Fin N), Function.Injective φ →
        ∑ c, coinWeight w c * homInd F' (coinGraph c) φ = pull F' W φ x := by
      intro j F' _ φ hφ
      rw [sum_coinWeight_mul_homInd_of_injective F' w hφ]
      exact Finset.prod_congr rfl fun q _ => kernel_re_edgeImage W φ x q
    have h1 : ∑ c, coinWeight w c * homDensity F (coinGraph c)
        ≤ (A x + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k := by
      rw [sum_coinWeight_mul_homDensity]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun φ : Fin k → Fin N => Function.Injective φ)]
      refine add_le_add (le_of_eq (Finset.sum_congr rfl fun φ hφ =>
        hEinj F φ (Finset.mem_filter.mp hφ).2)) ?_
      calc ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin N => ¬ Function.Injective φ),
            ∑ c, coinWeight w c * homInd F (coinGraph c) φ
          ≤ ∑ φ ∈ Finset.univ.filter (fun φ : Fin k → Fin N => ¬ Function.Injective φ),
              (1 : ℝ) := Finset.sum_le_sum fun φ _ => sum_coinWeight_mul_homInd_le_one F hw01 φ
        _ = (N : ℝ) ^ k - Ik.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hnotk]
    have h2 : B x ≤ ∑ c, coinWeight w c
        * homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (coinGraph c) := by
      rw [sum_coinWeight_mul_homDensity]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun φ : Fin 2 → Fin N => Function.Injective φ)]
      have hEq : ∑ ψ ∈ I2, pull (⊤ : _root_.SimpleGraph (Fin 2)) W ψ x
          = ∑ φ ∈ I2, ∑ c, coinWeight w c
              * homInd (⊤ : _root_.SimpleGraph (Fin 2)) (coinGraph c) φ :=
        Finset.sum_congr rfl fun φ hφ => (hEinj ⊤ φ (Finset.mem_filter.mp hφ).2).symm
      rw [hEq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun φ _ =>
        sum_coinWeight_mul_homInd_nonneg ⊤ hw01 φ)
    have h3 : (∑ c, coinWeight w c
          * homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (coinGraph c)) ^ m
        ≤ ∑ c, coinWeight w c
          * homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (coinGraph c) ^ m :=
      Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _
        (fun c _ => coinWeight_nonneg hw01 c) (sum_coinWeight w)
        (fun c _ => homDensity_nonneg _ _) m
    have h4 := (pow_le_pow_left₀ (hB0 x) h2 m).trans h3
    have h5 : ∑ c, coinWeight w c
          * homDensity (⊤ : _root_.SimpleGraph (Fin 2)) (coinGraph c) ^ m
        ≤ ∑ c, coinWeight w c * homDensity F (coinGraph c) :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (not_lt.mp (hno (coinGraph c))) (coinWeight_nonneg hw01 c)
    linarith
  -- Integrating over the sample points contradicts the choice of `N`.
  have hAi : Integrable A (Measure.pi fun _ : Fin N => μ) :=
    integrable_finsetSum _ fun φ _ => integrable_pull F hW φ
  have hAint : ∫ x, A x ∂(Measure.pi fun _ : Fin N => μ) = Ik.card * t := by
    simp only [hA]
    rw [integral_finsetSum _ fun φ _ => integrable_pull F hW φ,
      Finset.sum_congr rfl fun φ hφ =>
        integral_pull_of_injective F W (Finset.mem_filter.mp hφ).2,
      Finset.sum_const, nsmul_eq_mul]
  have hBm : Measurable B :=
    (Finset.measurable_sum _ fun ψ _ => measurable_pull _ W ψ).div_const _
  have hBint : ∫ x, B x ∂(Measure.pi fun _ : Fin N => μ) = injFrac 2 N * p := by
    simp only [hB]
    rw [integral_div, integral_finsetSum _ fun ψ _ => integrable_pull _ hW ψ,
      Finset.sum_congr rfl fun ψ hψ =>
        integral_pull_of_injective _ W (Finset.mem_filter.mp hψ).2,
      Finset.sum_const, nsmul_eq_mul, hc2]
    field_simp
    rw [hp]
  have hJ := pow_integral_le_integral_pow (ν := Measure.pi fun _ : Fin N => μ) hBm hB0 hB1 m
  have hBmi : Integrable (fun x => B x ^ m) (Measure.pi fun _ : Fin N => μ) :=
    integrable_of_measurable_of_abs_le (hBm.pow_const m) (C := 1) fun x => by
      rw [abs_of_nonneg (pow_nonneg (hB0 x) m)]
      exact pow_le_one₀ (hB0 x) (hB1 x)
  have hint := integral_nonneg (μ := Measure.pi fun _ : Fin N => μ) hU
  have hsplit : ∫ x, ((A x + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k - B x ^ m)
        ∂(Measure.pi fun _ : Fin N => μ)
      = (Ik.card * t + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k
        - ∫ x, B x ^ m ∂(Measure.pi fun _ : Fin N => μ) := by
    have hf : Integrable (fun x => (A x + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k)
        (Measure.pi fun _ : Fin N => μ) := (hAi.add (integrable_const _)).div_const _
    rw [integral_sub hf hBmi, integral_div,
      integral_add hAi (integrable_const _), hAint, integral_const]
    simp
  have hfrac : (Ik.card * t + ((N : ℝ) ^ k - Ik.card)) / (N : ℝ) ^ k
      = injFrac k N * t + (1 - injFrac k N) := by
    rw [hck]; field_simp
  have hρt : injFrac k N * t ≤ t := by
    nlinarith [injFrac_le_one k N, injFrac_nonneg k N]
  rw [hsplit, hfrac] at hint
  rw [hBint] at hJ
  linarith

/-- **Finite and graphon forms of Sidorenko's inequality are equivalent**: some finite
graph violates the inequality for `F` exactly when some `[0, 1]`-valued graphon on the unit
interval does. -/
theorem exists_finiteViolation_iff_exists_graphonViolation :
    (∃ (N : ℕ) (_ : NeZero N) (G : _root_.SimpleGraph (Fin N)), FiniteViolation F G)
      ↔ ∃ W : Graphon ℝ unitIntervalMeasure, W.IsUnitValued ∧ GraphonViolation F W := by
  classical
  constructor
  · rintro ⟨N, hN, G, hG⟩
    exact exists_graphon_violation_of_finite F G hG
  · rintro ⟨W, hW, hv⟩
    exact exists_finiteViolation_of_graphon F hW hv

end Sampling

/-! ## The incidence graph on `Fin 35` -/

section Fin35

open Graphon MeasureTheory

/-- `sidorenkoGraph` relabelled on `Fin 35 = Fin (13 + 22)` through `finSumFinEquiv`, so that it
can serve as the pattern graph of `FiniteViolation` and `GraphonViolation`. -/
def sidorenkoGraphFin35 : _root_.SimpleGraph (Fin 35) :=
  sidorenkoGraph.comap (finSumFinEquiv (m := 13) (n := 22)).symm

/-- Adjacency on `Fin 35` is decided classically, so that elaboration never evaluates the
incidence table; the edge count is transported along `sidorenkoGraphIsoFin35`. -/
noncomputable instance instDecidableRelSidorenkoGraphFin35Adj :
    DecidableRel sidorenkoGraphFin35.Adj :=
  Classical.decRel _

/-- The relabelling is a graph isomorphism. -/
def sidorenkoGraphIsoFin35 : sidorenkoGraph ≃g sidorenkoGraphFin35 :=
  (_root_.SimpleGraph.Iso.comap (finSumFinEquiv (m := 13) (n := 22)).symm sidorenkoGraph).symm

theorem card_edgeFinset_sidorenkoGraphFin35 : sidorenkoGraphFin35.edgeFinset.card = 66 := by
  rw [← sidorenkoGraphIsoFin35.card_edgeFinset_eq, sidorenkoGraph_edgeFinset_card]

/-- The incidence graph has more than half as many edges as vertices: `35 < 2 · 66`. -/
theorem two_mul_card_edgeFinset_sidorenkoGraphFin35 :
    35 < 2 * sidorenkoGraphFin35.edgeFinset.card := by
  rw [card_edgeFinset_sidorenkoGraphFin35]; norm_num

/-- The finite-to-graphon equivalence instantiated at the incidence graph of `f161`.  This only
transfers violations between the two settings; it does not assert that a violation exists. -/
theorem sidorenkoGraphFin35_finiteViolation_iff :
    (∃ (N : ℕ) (_ : NeZero N) (G : _root_.SimpleGraph (Fin N)),
        FiniteViolation sidorenkoGraphFin35 G)
      ↔ ∃ W : Graphon ℝ unitIntervalMeasure, W.IsUnitValued ∧
        GraphonViolation sidorenkoGraphFin35 W :=
  exists_finiteViolation_iff_exists_graphonViolation sidorenkoGraphFin35

end Fin35

end Sidorenko
end Graphplay

