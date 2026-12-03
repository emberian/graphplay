/-
# Graphplay.Algorithm.ParityWL — Unconditional `f133` Parity Lifts, Bounded-Treewidth
Homomorphism Indistinguishability, and Cai–Fürer–Immerman `k`-WL Lower Bounds

This module develops the $\mathbb{F}_2$ parity-lift theory (`parityLiftGraph`,
`parityLiftTemplateGraph`, §0) through:

1. **§1. General $\mathbb{F}_2$ Homomorphism Coset Duality (`f133` Lemma 3.2)**:
   For any finite template graph `T`, base graph `G`, type homomorphism `τ : G →g T`,
   parity vector `b : A → ZMod 2`, and finite pattern graph `F`:
   - Each base homomorphism `φ : F →g G` has lift fiber bijective to the affine
     solution set of a `ZMod 2`-linear system `liftMatrix T G τ φ z = liftRHS T G τ b φ`
     (either empty or an affine translate of `LinearMap.ker (liftMatrix T G τ φ)`).
   - Consequently `homCount F (X 0) ≥ homCount F (X b)`, with strict inequality
     **iff** there exist `φ : F →g G`, vertex weights `s : U → ZMod 2`, and symmetric
     edge weights `r : U → U → ZMod 2` satisfying the dual certificate equations (3.1)
     and `∑ x, s x * b (τ (φ x)) = 1`.
   - When `T` is connected and `b = e_{u₀}`, every template type `u` has odd global
     mass `typeMass (τ ∘ φ) s u univ = 1` (equation (3.2)).

2. **§2. Finite Tree Decompositions, Identical-Bag Contraction, & Odd-Side Orientation**:
   - `TreeDecomposition F t`: finite tree decomposition of bag size `≤ t`.
   - `TreeDecomposition.exists_reduced`: contracts edges joining identical bags via
     `SimpleGraph.isTree_iff_connected_and_card`, producing a reduced decomposition
     whose every edge separator `bag u ∩ bag v` has size `≤ t - 1`.
   - `exists_sink_of_tree_orientation`: every orientation of a finite tree has a sink.
   - Exact disjoint decomposition `V(F) = B ⊔ ⨆_{u ~ v*} A_u` around a sink bag `B`,
     with every boundary edge of `A_u` landing in `S_u = B ∩ bag u`.

3. **§3. `f133` Choice Systems, Template `T_t`, Positive Witness & Choice Extraction
   (`f133` Lemmas 3.3 & 4.1)**:
   - `ChoiceSystem t`, `f133Template t`, `choiceBaseGraph cs`, `choiceTypeHom cs`,
     `choiceLiftZero cs`, `choiceLiftStar cs`.
   - **Lemma 3.3 (`hasChoice_imp_homCount_template_gt`)**: a successful choice yields
     `homCount (f133Template t) (choiceLiftStar cs) < homCount (f133Template t) (choiceLiftZero cs)`.
   - **Lemma 4.1 (`choice_extraction_of_dualCert`)**: any dual certificate on a graph `F`
     admitting a `TreeDecomposition F t` extracts a successful choice in `cs`.
   - **Bounded-bag equality (`not_hasChoice_imp_homCount_eq`)**: if `¬ cs.HasChoice`,
     then `homCount F (choiceLiftZero cs) = homCount F (choiceLiftStar cs)` for every
     `F` of bag size `≤ t`.

4. **§4. Direct Twisted-Parity CFI Construction on `K_{k+2}` (`k ≥ 1`)**:
   - Edge-mask flips `flipRaw η` on `parityLiftGraph K_{k+2} b`, proving
     `X₀(K_{k+2}) ≇ X⋆(K_{k+2})` (via Lemma 3.2 on `F = K_{k+2}`), bounded-bag
     homomorphism equality for all bag size `≤ k + 1`, and direct bijection-game
     `k`-WL indistinguishability for:
     - separate oblivious `k`-WL (`WL.KWlIndistinguishable k`, discharging `WL.CfiLowerBound`),
     - joint `k`-WL (`KWlJointIndistinguishable k`),
     - weighted adjacency-aware `k`-WL (`WLOrbit.cfi_kwl_lower_bound`),
     - equitable quotients & cell-uniform CTQW propagators (`parityLift_cellUniform_evolve_eq`).

5. **§5. `f133` Homomorphism Interfaces & Theorem 1.2 (Lemmas 2.2, 2.3 & Theorem 1.2)**:
   - **Lemma 2.3 (`homCount_template_eq_of_separate_round1`, `homCount_template_eq_of_joint_round2`)**:
     for every `k ≥ 4`, the round-1 separate `k`-WL color histogram determines `homCount (f133Template k) X`,
     and the round-2 joint `k`-WL color histogram determines `homCount (f133Template (k + 1)) X`.
   - **Lemma 2.2 (`kWlSeparate_indistinguishable_of_homCount_eq`, `kWlJoint_indistinguishable_of_homCount_eq`)**:
     self-contained rooted-count `ℚ`-algebra (`RootedTD`, star gluing, separate replacement,
     Lagrange interpolation) proving that equal homomorphism counts from all graphs of bag size `≤ k`
     (resp. `≤ k + 1`) imply separate (resp. joint) `k`-WL indistinguishability.
   - **Theorem 1.2 (`choiceLift_kWlSeparate_iff_not_hasChoice`, `choiceLift_kWlJoint_iff_not_hasChoice`)**:
     `X₀(cs) ≡_k X⋆(cs) ↔ ¬ cs.HasChoice` for all `k ≥ 4`, with separation already
     visible at round 1 (separate) and round 2 (joint).  The two lifts have equal order
     (`card_choiceLift_eq`), bounded by `A * f133FiberMass t` when every domain and label
     set has at most `A` elements (`card_choiceLift_le`).

## Scope

Theorem 1.2 is formalised in the common-colour-names implementation: the two graphs are
refined separately and their round-`r` histograms compared.  The paper's second
implementation, comparing pure-tuple histograms inside the disjoint union `X₀ ⊔ X⋆`
(the union halves of Lemmas 2.2 and 2.3), is not formalised, and neither are
Theorem 1.3 and Proposition 5.4.  The order bound is stated with
`f133FiberMass t = ∑ v, 2 ^ (deg v - 1)` over the template; evaluating the degrees
(`t - 1 + 3 * (t - 1).choose 2` at a main vertex, `3` at a helper) gives the paper's
`M_t = t * 2 ^ (t - 2 + 3 * (t - 1).choose 2) + 12 * t.choose 3`, an evaluation that is
not carried out here.

The pair in §4 is the parity lift of `K_{k+2}`: it has `(k + 2) * 2 ^ k` vertices, so
it shows that the `k`-WL dimension needed grows at least logarithmically in the order.
The linear bound of Cai, Fürer and Immerman needs a bounded-degree base of large
treewidth and is not derived.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.Algorithm.WLRefinement

open scoped BigOperators

namespace Graphplay
namespace ParityWL

/-! ## §0. $\mathbb{F}_2$ Parity Lifts as Equitable Fiber Bundles

The parity lift `parityLiftGraph G b`, its template-indexed generalization
`parityLiftTemplateGraph T G τ b`, and the equitable base projection whose quotient and
cell-uniform quantum-walk propagator do not depend on the parity vector `b`. -/

section ParityLifts

open scoped Matrix

/-- Affine hyperplane bijection over `ZMod 2`: fixing a pivot index `a₀ : α`
identifies `{f : α → ZMod 2 // ∑ a, f a = c}` with unrestricted functions on
`{a : α // a ≠ a₀}`, proving cardinality `2 ^ (|α| - 1)` independently of the
target sum `c`. -/
def zmod2HyperplaneEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (a₀ : α) (c : ZMod 2) :
    {f : α → ZMod 2 // ∑ a, f a = c} ≃ ({a : α // a ≠ a₀} → ZMod 2) where
  toFun f := fun x => f.1 x.1
  invFun g :=
    ⟨fun a => if h : a = a₀ then c - ∑ x : {a : α // a ≠ a₀}, g x else g ⟨a, h⟩, by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ a₀]
      simp only [dite_true]
      have hsub :
          (∑ x : {a : α // a ≠ a₀},
            (if h : x.1 = a₀ then c - ∑ y : {a : α // a ≠ a₀}, g y else g ⟨x.1, h⟩))
            = ∑ x : {a : α // a ≠ a₀}, g x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hx : x.1 ≠ a₀ := x.2
        simp [hx]
      rw [hsub, sub_add_cancel]⟩
  left_inv f := by
    ext a
    by_cases ha : a = a₀
    · subst ha
      simp only [dite_true]
      have hf := f.2
      rw [Fintype.sum_eq_add_sum_subtype_ne f.1 a] at hf
      calc c - ∑ x : {b : α // b ≠ a}, f.1 x.1
          = (f.1 a + ∑ x : {b : α // b ≠ a}, f.1 x.1) - ∑ x : {b : α // b ≠ a}, f.1 x.1 := by
            rw [hf]
        _ = f.1 a := add_sub_cancel_right _ _
    · simp [ha]
  right_inv g := by
    funext x
    have hx : x.1 ≠ a₀ := x.2
    simp [hx]

theorem card_zmod2Hyperplane {α : Type*} [Fintype α] [DecidableEq α]
    (hne : 1 ≤ Fintype.card α) (c : ZMod 2) :
    Fintype.card {f : α → ZMod 2 // ∑ a, f a = c} = 2 ^ (Fintype.card α - 1) := by
  have hpos : 0 < Fintype.card α := Nat.lt_of_lt_of_le Nat.zero_lt_one hne
  obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hpos
  have hsub : Fintype.card {a : α // a ≠ a₀} = Fintype.card α - 1 := by
    have hopt := Fintype.card_congr (Equiv.optionSubtypeNe a₀)
    rw [Fintype.card_option] at hopt
    omega
  rw [Fintype.card_congr (zmod2HyperplaneEquiv a₀ c), Fintype.card_fun, ZMod.card 2, hsub]

/-- Fiber parity tags at vertex `u` in `G`: edge-incident `ZMod 2` labels on
`G.neighborSet u` summing to `b u`. -/
abbrev ParityTag {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) (u : V) : Type _ :=
  {z : G.neighborSet u → ZMod 2 // ∑ w, z w = b u}

/-- Vertex type of the $\mathbb{F}_2$ parity lift of `G` with parity vector `b`. -/
abbrev ParityLiftVertex {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) : Type _ :=
  (u : V) × ParityTag G b u

/-- The $\mathbb{F}_2$ parity lift graph of `G`: two lifted vertices `(u, z)` and `(v, z')` are
adjacent iff `G.Adj u v` and their incident edge bits agree (`z(v) = z'(u)`). -/
def parityLiftGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) :
    _root_.SimpleGraph (ParityLiftVertex G b) where
  Adj x y := ∃ h : G.Adj x.1 y.1, x.2.1 ⟨y.1, h⟩ = y.2.1 ⟨x.1, h.symm⟩
  symm := ⟨fun _ _ ⟨h, heq⟩ => ⟨h.symm, heq.symm⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x.1 h⟩

instance instDecidableRelParityLiftAdj {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) :
    DecidableRel (parityLiftGraph G b).Adj :=
  fun x y =>
    if h : G.Adj x.1 y.1 then
      if heq : x.2.1 ⟨y.1, h⟩ = y.2.1 ⟨x.1, h.symm⟩ then
        isTrue ⟨h, heq⟩
      else
        isFalse (fun ⟨h', heq'⟩ => heq (by convert heq'))
    else
      isFalse (fun ⟨h', _⟩ => h h')

/-- General template-indexed parity lift for an
arbitrary graph homomorphism `τ : G →g T`. -/
def parityLiftTemplateGraph {A V : Type*} [Fintype A] [DecidableEq A]
    (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2) :
    _root_.SimpleGraph ((u : V) × ParityTag T b (τ u)) where
  Adj x y := ∃ h : G.Adj x.1 y.1, x.2.1 ⟨τ y.1, τ.map_adj h⟩ = y.2.1 ⟨τ x.1, τ.map_adj h.symm⟩
  symm := ⟨fun _ _ ⟨h, heq⟩ => ⟨h.symm, heq.symm⟩⟩
  loopless := ⟨fun x ⟨h, _⟩ => G.loopless.irrefl x.1 h⟩

/-- **Fiber cardinality of `ParityTag`**: every vertex `u` with `1 ≤ G.degree u`
has fiber cardinality `2 ^ (G.degree u - 1)`, completely independent of `b`. -/
theorem card_parityTag {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (u : V) (hdeg : 1 ≤ G.degree u) :
    Fintype.card (ParityTag G b u) = 2 ^ (G.degree u - 1) := by
  have hcard : Fintype.card (G.neighborSet u) = G.degree u := G.card_neighborSet_eq_degree u
  have hne : 1 ≤ Fintype.card (G.neighborSet u) := by omega
  simpa [ParityTag, hcard] using card_zmod2Hyperplane hne (b u)

/-- **Order of a template parity lift**: when every type in the image of `τ` has a
neighbour in the template, the lift has `∑ u, 2 ^ (deg (τ u) - 1)` vertices, whatever the
parity vector `b`. -/
theorem card_parityLiftTemplateVertex {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]
    (T : _root_.SimpleGraph A) [DecidableRel T.Adj] (τ : V → A) (b : A → ZMod 2)
    (hdeg : ∀ u : V, 1 ≤ T.degree (τ u)) :
    Fintype.card ((u : V) × ParityTag T b (τ u)) = ∑ u : V, 2 ^ (T.degree (τ u) - 1) := by
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl fun u _ => card_parityTag T b (τ u) (hdeg u)

/-- Two template parity lifts over the same base have the same order. -/
theorem card_parityLiftTemplateVertex_eq {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]
    (T : _root_.SimpleGraph A) [DecidableRel T.Adj] (τ : V → A) (b₁ b₂ : A → ZMod 2)
    (hdeg : ∀ u : V, 1 ≤ T.degree (τ u)) :
    Fintype.card ((u : V) × ParityTag T b₁ (τ u))
      = Fintype.card ((u : V) × ParityTag T b₂ (τ u)) := by
  rw [card_parityLiftTemplateVertex T τ b₁ hdeg, card_parityLiftTemplateVertex T τ b₂ hdeg]

/-- **Order bound for a template parity lift**: if every type has at most `N` base
vertices above it, the lift has at most `N * ∑ a, 2 ^ (deg a - 1)` vertices. -/
theorem card_parityLiftTemplateVertex_le {A V : Type*} [Fintype A] [DecidableEq A] [Fintype V]
    (T : _root_.SimpleGraph A) [DecidableRel T.Adj] (τ : V → A) (b : A → ZMod 2)
    (hdeg : ∀ u : V, 1 ≤ T.degree (τ u)) (N : ℕ)
    (hfib : ∀ a : A, (Finset.univ.filter fun u : V => τ u = a).card ≤ N) :
    Fintype.card ((u : V) × ParityTag T b (τ u)) ≤ N * ∑ a : A, 2 ^ (T.degree a - 1) := by
  rw [card_parityLiftTemplateVertex T τ b hdeg,
    ← Finset.sum_fiberwise_of_maps_to (g := τ) (t := Finset.univ)
      (fun u _ => Finset.mem_univ (τ u)),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  calc ∑ u ∈ Finset.univ.filter (fun u : V => τ u = a), 2 ^ (T.degree (τ u) - 1)
      = ∑ _u ∈ Finset.univ.filter (fun u : V => τ u = a), 2 ^ (T.degree a - 1) :=
        Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]
    _ = (Finset.univ.filter fun u : V => τ u = a).card * 2 ^ (T.degree a - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ N * 2 ^ (T.degree a - 1) := Nat.mul_le_mul_right _ (hfib a)

/-- Fixing one coordinate `u₀ : G.neighborSet v` of a parity tag at `v` to a
prescribed bit `val : ZMod 2` bijects onto the affine hyperplane on the remaining
`G.degree v - 1` neighbors summing to `b v - val`. -/
def parityTagFixedCoordEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (v : V) (u₀ : G.neighborSet v) (val : ZMod 2) :
    {z' : ParityTag G b v // z'.1 u₀ = val} ≃
      {g : {w : G.neighborSet v // w ≠ u₀} → ZMod 2 // ∑ w, g w = b v - val} where
  toFun z' :=
    ⟨fun w => z'.1.1 w.1, by
      have hz := z'.1.2
      rw [Fintype.sum_eq_add_sum_subtype_ne z'.1.1 u₀, z'.2] at hz
      calc ∑ w : {w : G.neighborSet v // w ≠ u₀}, z'.1.1 w.1
          = (val + ∑ w : {w : G.neighborSet v // w ≠ u₀}, z'.1.1 w.1) - val :=
            (add_sub_cancel_left _ _).symm
        _ = b v - val := by rw [hz]⟩
  invFun g :=
    ⟨⟨fun w => if h : w = u₀ then val else g.1 ⟨w, h⟩, by
        rw [Fintype.sum_eq_add_sum_subtype_ne _ u₀]
        simp only [dite_true]
        have hsub :
            (∑ w : {w : G.neighborSet v // w ≠ u₀},
              (if h : w.1 = u₀ then val else g.1 ⟨w.1, h⟩))
              = ∑ w : {w : G.neighborSet v // w ≠ u₀}, g.1 w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          have hw : w.1 ≠ u₀ := w.2
          simp [hw]
        rw [hsub, g.2, add_sub_cancel]⟩,
      by simp⟩
  left_inv z' := by
    ext w
    by_cases hw : w = u₀
    · subst hw
      simpa using z'.2.symm
    · simp [hw]
  right_inv g := by
    ext w
    have hw : w.1 ≠ u₀ := w.2
    simp [hw]

/-- **Inter-fiber degree uniformity**: for adjacent `u ~ v` in `G` with
`2 ≤ G.degree v` and any `(u, z)` in fiber `u`, the number of parity tags `z'`
in fiber `v` adjacent to `(u, z)` is `2 ^ (G.degree v - 2)`, independent of both
`z` and `b`. -/
theorem card_parityTag_fixed_coord {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (v : V) (hdeg : 2 ≤ G.degree v) (u₀ : G.neighborSet v) (val : ZMod 2) :
    Fintype.card {z' : ParityTag G b v // z'.1 u₀ = val} = 2 ^ (G.degree v - 2) := by
  rw [Fintype.card_congr (parityTagFixedCoordEquiv G b v u₀ val)]
  have hcardN : Fintype.card (G.neighborSet v) = G.degree v := G.card_neighborSet_eq_degree v
  have hcardSub : Fintype.card {w : G.neighborSet v // w ≠ u₀} = G.degree v - 1 := by
    have hopt := Fintype.card_congr (Equiv.optionSubtypeNe u₀)
    rw [Fintype.card_option, hcardN] at hopt
    omega
  have hne : 1 ≤ Fintype.card {w : G.neighborSet v // w ≠ u₀} := by omega
  rw [card_zmod2Hyperplane hne (b v - val), hcardSub]
  exact congrArg (2 ^ ·) (by omega)

/-- Exact neighbor count from any lifted vertex `x` into fiber `v` under
`2 ≤ G.degree v`. -/
theorem parityLift_fiber_neighbor_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (x : ParityLiftVertex G b) (v : V) (hdeg : 2 ≤ G.degree v) :
    (Finset.univ.filter
      (fun y : ParityLiftVertex G b => y.1 = v ∧ (parityLiftGraph G b).Adj x y)).card
      = if G.Adj x.1 v then 2 ^ (G.degree v - 2) else 0 := by
  by_cases hadj : G.Adj x.1 v
  · simp only [hadj, ite_true]
    let e :
        {y : ParityLiftVertex G b // y.1 = v ∧ (parityLiftGraph G b).Adj x y} ≃
          {z' : ParityTag G b v // z'.1 ⟨x.1, hadj.symm⟩ = x.2.1 ⟨v, hadj⟩} :=
      { toFun := fun ⟨⟨v', z'⟩, hv', hxy⟩ =>
          ⟨hv' ▸ z', by
            subst hv'
            rcases hxy with ⟨_, heq⟩
            exact heq.symm⟩
        invFun := fun ⟨z', hz'⟩ => ⟨⟨v, z'⟩, rfl, ⟨hadj, hz'.symm⟩⟩
        left_inv := fun ⟨⟨v', z'⟩, hv', _⟩ => by
          subst hv'
          rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Fintype.card_coe]
    have hcoe :
        Fintype.card (Finset.univ.filter
          (fun y : ParityLiftVertex G b => y.1 = v ∧ (parityLiftGraph G b).Adj x y))
          = Fintype.card {y : ParityLiftVertex G b // y.1 = v ∧ (parityLiftGraph G b).Adj x y} := by
      refine Fintype.card_congr ?_
      exact
        { toFun := fun y => ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
          invFun := fun y => ⟨y.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcoe, Fintype.card_congr e]
    exact card_parityTag_fixed_coord G b v hdeg ⟨x.1, hadj.symm⟩ (x.2.1 ⟨v, hadj⟩)
  · simp only [hadj, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _ ⟨hyv, hxy⟩
    rcases hxy with ⟨h', _⟩
    rw [hyv] at h'
    exact hadj h'

/-- Branching sum of the weighted parity lift from `x` into cell `v`. -/
theorem parityLift_branching_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (x : ParityLiftVertex G b) (v : V) (hdeg : 2 ≤ G.degree v) :
    (∑ y : ParityLiftVertex G b,
      if y.1 = v then (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b)).adj x y else 0)
      = if G.Adj x.1 v then ((2 ^ (G.degree v - 2) : ℕ) : ℂ) else 0 := by
  have hterm :
      ∀ y : ParityLiftVertex G b,
        (if y.1 = v then (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b)).adj x y else 0)
          = if y.1 = v ∧ (parityLiftGraph G b).Adj x y then (1 : ℂ) else 0 := by
    intro y
    change (if y.1 = v then ((parityLiftGraph G b).adjMatrix ℂ) x y else 0) = _
    rw [_root_.SimpleGraph.adjMatrix_apply]
    by_cases hy : y.1 = v <;> by_cases ha : (parityLiftGraph G b).Adj x y <;> simp [hy, ha]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    parityLift_fiber_neighbor_card G b x v hdeg]
  by_cases h : G.Adj x.1 v <;> simp [h]

/-- **Equitable bundle construction**:
whenever every vertex of `G` has degree at least `2`, the base projection
`Sigma.fst : ParityLiftVertex G b → V` is an equitable partition of
`SimpleGraph.toWeighted (parityLiftGraph G b)`. -/
noncomputable def parityLiftEquitablePartition {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) :
    EquitablePartition (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b)) V where
  cells := Sigma.fst
  uniform := by
    intro u v x y hx hy
    rw [parityLift_branching_eq G b x v (hdeg v), parityLift_branching_eq G b y v (hdeg v),
      hx, hy]

/-- Cell cardinality of `parityLiftEquitablePartition` at `u` equals
`2 ^ (G.degree u - 1)` for every parity vector `b`. -/
theorem parityLiftEquitablePartition_cellCard {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) (u : V) :
    (parityLiftEquitablePartition G b hdeg).cellCard u = ((2 ^ (G.degree u - 1) : ℕ) : ℝ) := by
  unfold EquitablePartition.cellCard parityLiftEquitablePartition
  congr 1
  let e : {x : ParityLiftVertex G b // x.1 = u} ≃ ParityTag G b u :=
    { toFun := fun ⟨⟨u', z⟩, hu⟩ => hu ▸ z
      invFun := fun z => ⟨⟨u, z⟩, rfl⟩
      left_inv := fun ⟨⟨u', z⟩, hu⟩ => by subst hu; rfl
      right_inv := fun _ => rfl }
  have hcoe :
      (Finset.univ.filter (fun w : ParityLiftVertex G b => w.1 = u)).card
        = Fintype.card {x : ParityLiftVertex G b // x.1 = u} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun w => ⟨w.1, (Finset.mem_filter.mp w.2).2⟩
        invFun := fun w => ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  change (Finset.univ.filter (fun w : ParityLiftVertex G b => w.1 = u)).card = _
  rw [hcoe, Fintype.card_congr e]
  have h1 : 1 ≤ G.degree u := by have := hdeg u; omega
  exact card_parityTag G b u h1

theorem parityLiftEquitablePartition_cellCard_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) (u : V) :
    (parityLiftEquitablePartition G b hdeg).cellCard u ≠ 0 := by
  rw [parityLiftEquitablePartition_cellCard]
  exact Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))

/-- Explicit quotient matrix formula for any $\mathbb{F}_2$ parity lift. -/
theorem parityLiftEquitablePartition_quotient_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2)
    (hdeg : ∀ u : V, 2 ≤ G.degree u) (u v : V) :
    (parityLiftEquitablePartition G b hdeg).quotient u v
      = if G.Adj u v then ((2 ^ (G.degree v - 2) : ℕ) : ℂ) else 0 := by
  have h1 : 1 ≤ G.degree u := by have := hdeg u; omega
  have hpos : 0 < Fintype.card (ParityTag G b u) := by
    rw [card_parityTag G b u h1]
    exact pow_pos (by decide) _
  obtain ⟨z₀⟩ := Fintype.card_pos_iff.mp hpos
  rw [(parityLiftEquitablePartition G b hdeg).quotient_apply u v ⟨u, z₀⟩ rfl]
  exact parityLift_branching_eq G b ⟨u, z₀⟩ v (hdeg v)

/-- **Parity-Invariance of Quotient Matrices**: the raw quotient matrix of
`parityLiftGraph G b` is identical for all parity assignments `b₁, b₂`. -/
theorem parityLift_quotient_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b₁ b₂ : V → ZMod 2) (hdeg : ∀ u : V, 2 ≤ G.degree u) :
    (parityLiftEquitablePartition G b₁ hdeg).quotient
      = (parityLiftEquitablePartition G b₂ hdeg).quotient := by
  ext u v
  rw [parityLiftEquitablePartition_quotient_apply, parityLiftEquitablePartition_quotient_apply]

/-- **Parity-Invariance of Symmetric Quotients**: the Hermitian symmetric quotient
`symmQuotient` of `parityLiftGraph G b` is identical for all `b₁, b₂`. -/
theorem parityLift_symmQuotient_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b₁ b₂ : V → ZMod 2) (hdeg : ∀ u : V, 2 ≤ G.degree u) :
    (parityLiftEquitablePartition G b₁ hdeg).symmQuotient
      = (parityLiftEquitablePartition G b₂ hdeg).symmQuotient := by
  ext u v
  unfold EquitablePartition.symmQuotient
  rw [parityLiftEquitablePartition_cellCard, parityLiftEquitablePartition_cellCard,
    parityLiftEquitablePartition_cellCard, parityLiftEquitablePartition_cellCard,
    parityLift_quotient_eq G b₁ b₂ hdeg]

/-- **CTQW Indistinguishability of $\mathbb{F}_2$ Parity Lifts**: for any base
graph `G` with minimum degree at least `2` and any two parity assignments
`b₁, b₂ : V → ZMod 2`, the cell-uniform quantum walk propagators
`B₁ᴴ * evolve₁ τ * B₁` and `B₂ᴴ * evolve₂ τ * B₂` agree identically at every
real time `τ : ℝ`. -/
theorem parityLift_cellUniform_evolve_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (b₁ b₂ : V → ZMod 2) (hdeg : ∀ u : V, 2 ≤ G.degree u) (τ : ℝ) :
    let P₁ := parityLiftEquitablePartition G b₁ hdeg
    let P₂ := parityLiftEquitablePartition G b₂ hdeg
    P₁.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₁)).evolve τ * P₁.cellEmbed
      = P₂.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₂)).evolve τ * P₂.cellEmbed := by
  intro P₁ P₂
  set s : ℂ := -(Complex.I * (τ : ℂ))
  have h₁ : P₁.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₁)).evolve τ * P₁.cellEmbed
      = NormedSpace.exp (s • P₁.symmQuotient) := by
    calc P₁.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₁)).evolve τ * P₁.cellEmbed
        = P₁.cellEmbedᴴ * (NormedSpace.exp (s • (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₁)).adj) * P₁.cellEmbed) := by
          rw [WeightedGraph.evolve, Matrix.mul_assoc]
      _ = P₁.cellEmbedᴴ * (P₁.cellEmbed * NormedSpace.exp (s • P₁.symmQuotient)) := by
          rw [P₁.exp_smul_adj_mul_cellEmbed s]
      _ = (P₁.cellEmbedᴴ * P₁.cellEmbed) * NormedSpace.exp (s • P₁.symmQuotient) := by
          rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (s • P₁.symmQuotient) := by
          rw [P₁.cellEmbed_conjTranspose_mul_cellEmbed
            (parityLiftEquitablePartition_cellCard_ne_zero G b₁ hdeg), Matrix.one_mul]
  have h₂ : P₂.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₂)).evolve τ * P₂.cellEmbed
      = NormedSpace.exp (s • P₂.symmQuotient) := by
    calc P₂.cellEmbedᴴ * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₂)).evolve τ * P₂.cellEmbed
        = P₂.cellEmbedᴴ * (NormedSpace.exp (s • (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₂)).adj) * P₂.cellEmbed) := by
          rw [WeightedGraph.evolve, Matrix.mul_assoc]
      _ = P₂.cellEmbedᴴ * (P₂.cellEmbed * NormedSpace.exp (s • P₂.symmQuotient)) := by
          rw [P₂.exp_smul_adj_mul_cellEmbed s]
      _ = (P₂.cellEmbedᴴ * P₂.cellEmbed) * NormedSpace.exp (s • P₂.symmQuotient) := by
          rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (s • P₂.symmQuotient) := by
          rw [P₂.cellEmbed_conjTranspose_mul_cellEmbed
            (parityLiftEquitablePartition_cellCard_ne_zero G b₂ hdeg), Matrix.one_mul]
  rw [h₁, h₂, parityLift_symmQuotient_eq G b₁ b₂ hdeg]

end ParityLifts

/-! ## §0′. Elementary `ZMod 2` & Homomorphism Count Utilities -/

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact absurd rfl h
  · rfl

theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide

theorem zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> decide

open scoped Classical

/-- `Fintype` instance on graph homomorphisms between finite simple graphs. -/
noncomputable abbrev homFintype {U W : Type*} [Fintype U] [Fintype W]
    (F : _root_.SimpleGraph U) (X : _root_.SimpleGraph W) : Fintype (F →g X) :=
  Fintype.ofInjective (fun f : F →g X => (f : U → W)) DFunLike.coe_injective

/-- Number of graph homomorphisms `F →g X` between finite simple graphs. -/
noncomputable def homCount {U W : Type*} [Fintype U] [Fintype W]
    (F : _root_.SimpleGraph U) (X : _root_.SimpleGraph W) : ℕ :=
  @Fintype.card (F →g X) (homFintype F X)

/-- Isomorphic target graphs have identical homomorphism counts from every source `F`. -/
theorem homCount_eq_of_iso {U W₁ W₂ : Type*} [Fintype U] [Fintype W₁] [Fintype W₂]
    (F : _root_.SimpleGraph U) {X : _root_.SimpleGraph W₁} {Y : _root_.SimpleGraph W₂}
    (e : X ≃g Y) : homCount F X = homCount F Y := by
  let : Fintype (F →g X) := homFintype F X
  let : Fintype (F →g Y) := homFintype F Y
  refine Fintype.card_congr
    { toFun := fun f => e.toHom.comp f
      invFun := fun g => e.symm.toHom.comp g
      left_inv := fun f => by ext x; simp
      right_inv := fun g => by ext x; simp }

/-- Different homomorphism counts from some finite source `F` certify non-isomorphism. -/
theorem not_iso_of_homCount_ne {U W₁ W₂ : Type*} [Fintype U] [Fintype W₁] [Fintype W₂]
    (F : _root_.SimpleGraph U) {X : _root_.SimpleGraph W₁} {Y : _root_.SimpleGraph W₂}
    (hne : homCount F X ≠ homCount F Y) : ¬ Nonempty (X ≃g Y) := by
  rintro ⟨e⟩
  exact hne (homCount_eq_of_iso F e)

/-! ## §1. General $\mathbb{F}_2$ Homomorphism Coset Duality (`f133` Lemma 3.2) -/

section CosetDuality

variable {A V U : Type*} [Fintype A] [DecidableEq A] [Fintype V] [DecidableEq V]
  [Fintype U] [DecidableEq U]

/-- Vertex type of the template-indexed parity lift `parityLiftTemplateGraph T G τ b`. -/
abbrev TemplateLiftVertex (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    {G : _root_.SimpleGraph V} (τ : G →g T) (b : A → ZMod 2) : Type _ :=
  (u : V) × ParityTag T b (τ u)

/-- Base projection homomorphism `X_b →g G`. -/
def templateLiftProj (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2) :
    parityLiftTemplateGraph T G τ b →g G where
  toFun x := x.1
  map_rel' := fun ⟨h, _⟩ => h

/-- Lift fiber of homomorphisms `ψ : F →g X_b` projecting to a fixed base hom `φ : F →g G`. -/
def LiftFiber (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) (φ : F →g G) : Type _ :=
  {ψ : F →g parityLiftTemplateGraph T G τ b // ∀ x : U, (ψ x).1 = φ x}

omit [DecidableEq U] in
/-- Total homomorphism count decomposes as the sum of lift-fiber cardinalities
over all base homomorphisms `φ : F →g G`. -/
theorem homCount_templateLift_eq_sum (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) :
    letI : Fintype (F →g G) := homFintype F G
    letI : ∀ φ : F →g G, Fintype (LiftFiber T G τ b F φ) := fun _ =>
      letI : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
        homFintype F (parityLiftTemplateGraph T G τ b)
      Subtype.fintype _
    homCount F (parityLiftTemplateGraph T G τ b)
      = ∑ φ : F →g G, Fintype.card (LiftFiber T G τ b F φ) := by
  classical
  let : Fintype (F →g G) := homFintype F G
  let : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
    homFintype F (parityLiftTemplateGraph T G τ b)
  let : ∀ φ : F →g G, Fintype (LiftFiber T G τ b F φ) := fun _ => Subtype.fintype _
  unfold homCount
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ψ => ⟨(templateLiftProj T G τ b).comp ψ, ⟨ψ, fun _ => rfl⟩⟩
      invFun := fun p => p.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨φ, ⟨ψ, hψ⟩⟩ => by
        have hcomp : (templateLiftProj T G τ b).comp ψ = φ := by
          ext x; exact hψ x
        cases hcomp
        rfl }

/-- Unconstrained source-indexed tag variables `z_{x, a'}` (`x ∈ U`, `a' ∈ N_T(a x)`). -/
abbrev TagSpace (T : _root_.SimpleGraph A) (a : U → A) : Type _ :=
  (x : U) → T.neighborSet (a x) → ZMod 2

/-- Constraint codomain `(U → ZMod 2) × (F.edgeSet → ZMod 2)`. -/
abbrev ConstraintSpace (F : _root_.SimpleGraph U) : Type _ :=
  (U → ZMod 2) × (F.edgeSet → ZMod 2)

/-- Symmetric edge-agreement functional `z_{x, a(y)} + z_{y, a(x)}` on `U × U`. -/
noncomputable def edgeEval (T : _root_.SimpleGraph A) (F : _root_.SimpleGraph U)
    (a : U → A) (ha : ∀ {x y : U}, F.Adj x y → T.Adj (a x) (a y))
    (z : TagSpace T a) (x y : U) : ZMod 2 :=
  if h : F.Adj x y then
    z x ⟨a y, ha h⟩ + z y ⟨a x, ha h.symm⟩
  else 0

omit [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U] in
theorem edgeEval_symm (T : _root_.SimpleGraph A) (F : _root_.SimpleGraph U)
    (a : U → A) (ha : ∀ {x y : U}, F.Adj x y → T.Adj (a x) (a y))
    (z : TagSpace T a) (x y : U) :
    edgeEval T F a ha z x y = edgeEval T F a ha z y x := by
  unfold edgeEval
  by_cases h : F.Adj x y
  · rw [dite_eq_left h, dite_eq_left h.symm, add_comm]
  · have h' : ¬ F.Adj y x := fun hba => h hba.symm
    rw [dite_eq_right h, dite_eq_right h']

/-- The vertex-parity linear map `z ↦ (x ↦ ∑_{a' ∈ N_T(a x)} z x a')`. -/
noncomputable def vertexLinear (T : _root_.SimpleGraph A) [DecidableRel T.Adj] (a : U → A) :
    TagSpace T a →ₗ[ZMod 2] (U → ZMod 2) where
  toFun z x := ∑ a' : T.neighborSet (a x), z x a'
  map_add' z₁ z₂ := by
    funext x
    simp [Finset.sum_add_distrib]
  map_smul' c z := by
    funext x
    simp [Finset.mul_sum]

/-- The edge-agreement linear map `z ↦ (e ↦ z_{x, a(y)} + z_{y, a(x)})`. -/
noncomputable def edgeLinear (T : _root_.SimpleGraph A) (F : _root_.SimpleGraph U)
    (a : U → A) (ha : ∀ {x y : U}, F.Adj x y → T.Adj (a x) (a y)) :
    TagSpace T a →ₗ[ZMod 2] (F.edgeSet → ZMod 2) where
  toFun z e := Sym2.lift ⟨edgeEval T F a ha z, edgeEval_symm T F a ha z⟩ e.1
  map_add' z₁ z₂ := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, Pi.add_apply, edgeEval]
      by_cases h : F.Adj x y
      · simp only [dite_eq_left h]
        ring
      · simp [dite_eq_right h]
  map_smul' c z := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      simp only [Sym2.lift_mk, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, edgeEval]
      by_cases h : F.Adj x y
      · simp only [dite_eq_left h]
        ring
      · simp [dite_eq_right h]

/-- Combined linear operator `M_φ : TagSpace T (τ ∘ φ) →ₗ[ZMod 2] ConstraintSpace F`. -/
noncomputable def liftMatrix (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (F : _root_.SimpleGraph U) (φ : F →g G) :
    TagSpace T (fun x => τ (φ x)) →ₗ[ZMod 2] ConstraintSpace F :=
  LinearMap.prod
    (vertexLinear T (fun x => τ (φ x)))
    (edgeLinear T F (fun x => τ (φ x)) (fun h => τ.map_adj (φ.map_adj h)))

/-- Right-hand side vector `c_b = (x ↦ b (τ (φ x)), 0)` of the parity-lift system. -/
def liftRHS (T : _root_.SimpleGraph A) (G : _root_.SimpleGraph V) (τ : G →g T)
    (b : A → ZMod 2) (F : _root_.SimpleGraph U) (φ : F →g G) : ConstraintSpace F :=
  (fun x => b (τ (φ x)), 0)

/-- **Exact identification of lift fibers with linear-system solution sets**:
for fixed `φ : F →g G`, lifts `ψ : F →g X_b` over `φ` biject with solutions
`z ∈ TagSpace` of `liftMatrix T G τ F φ z = liftRHS T G τ b F φ`. -/
noncomputable def liftFiberEquivSolutions (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) (φ : F →g G) :
    LiftFiber T G τ b F φ ≃
      {z : TagSpace T (fun x => τ (φ x)) //
        liftMatrix T G τ F φ z = liftRHS T G τ b F φ} where
  toFun := fun ⟨ψ, hψ⟩ =>
    ⟨fun x a' => (ψ x).2.1 ⟨a'.1, by rw [hψ x]; exact a'.2⟩, by
      apply Prod.ext
      · funext x
        have hsum := (ψ x).2.2
        have hcast : ∀ (u₁ u₂ : V) (hu : u₁ = u₂) (tag : ParityTag T b (τ u₁)),
            (∑ a' : T.neighborSet (τ u₂), tag.1 ⟨a'.1, by rw [hu]; exact a'.2⟩) = b (τ u₂) := by
          rintro u₁ _ rfl tag
          exact tag.2
        exact hcast (ψ x).1 (φ x) (hψ x) (ψ x).2
      · funext ⟨e, he⟩
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : F.Adj x y := he
          change edgeEval T F (fun x => τ (φ x)) (fun h => τ.map_adj (φ.map_adj h))
            (fun x a' => (ψ x).2.1 ⟨a'.1, by rw [hψ x]; exact a'.2⟩) x y = 0
          unfold edgeEval
          rw [dite_eq_left hxy, zmod2_add_eq_zero_iff]
          obtain ⟨_, heq⟩ := ψ.map_adj hxy
          have hpx := hψ x
          have hpy := hψ y
          have h1 : ∀ (u : V) (hu : (ψ x).1 = u) (v : V) (hv : (ψ y).1 = v)
              (huv : G.Adj (ψ x).1 (ψ y).1)
              (heq' : (ψ x).2.1 ⟨τ (ψ y).1, τ.map_adj huv⟩ = (ψ y).2.1 ⟨τ (ψ x).1, τ.map_adj huv.symm⟩),
              (ψ x).2.1 ⟨τ v, by rw [← hv]; exact τ.map_adj huv⟩
                = (ψ y).2.1 ⟨τ u, by rw [← hu]; exact τ.map_adj huv.symm⟩ := by
            rintro _ rfl _ rfl _ heq'
            exact heq'
          exact h1 (φ x) hpx (φ y) hpy (by rcases ψ.map_adj hxy with ⟨h, _⟩; exact h) heq⟩
  invFun := fun ⟨z, hz⟩ =>
    ⟨{ toFun := fun x => ⟨φ x, ⟨z x, congrFun (congrArg Prod.fst hz) x⟩⟩
       map_rel' := fun {x y} hxy => by
         refine ⟨φ.map_adj hxy, ?_⟩
         have hedge := congrFun (congrArg Prod.snd hz) ⟨s(x, y), hxy⟩
         change edgeEval T F (fun x => τ (φ x)) (fun h => τ.map_adj (φ.map_adj h)) z x y = 0 at hedge
         unfold edgeEval at hedge
         rw [dite_eq_left hxy, zmod2_add_eq_zero_iff] at hedge
         exact hedge },
     fun _ => rfl⟩
  left_inv := fun ⟨ψ, hψ⟩ => by
    apply Subtype.ext
    ext x
    · exact (hψ x).symm
    · have hsub : ∀ (u : V) (hu : (ψ x).1 = u) (tag : ParityTag T b (τ (ψ x).1)),
          HEq (⟨fun a' => tag.1 ⟨a'.1, by rw [hu]; exact a'.2⟩, by
            subst hu; exact tag.2⟩ : ParityTag T b (τ u)) tag := by
        rintro _ rfl ⟨f, hf⟩
        exact HEq.rfl
      exact hsub (φ x) (hψ x) (ψ x).2
  right_inv := fun ⟨z, hz⟩ => by
    apply Subtype.ext
    funext x a'
    rfl

/-- **Affine Coset Cardinality Lemma**:
for every `φ : F →g G`:
- the zero-parity fiber has cardinality `Fintype.card (LinearMap.ker (liftMatrix T G τ F φ)) ≥ 1`;
- for any `b`, if `liftRHS b ∈ range M_φ`, the fiber has the exact same cardinality as `b = 0`;
- if `liftRHS b ∉ range M_φ`, the fiber is empty (cardinality `0`). -/
theorem card_liftFiber_zero (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T)
    (F : _root_.SimpleGraph U) (φ : F →g G) :
    letI : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
      homFintype F (parityLiftTemplateGraph T G τ 0)
    letI : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
    Fintype.card (LiftFiber T G τ 0 F φ)
      = Fintype.card (LinearMap.ker (liftMatrix T G τ F φ)) := by
  classical
  let : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
    homFintype F (parityLiftTemplateGraph T G τ 0)
  let : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
  rw [Fintype.card_congr (liftFiberEquivSolutions T G τ 0 F φ)]
  refine Fintype.card_congr
    { toFun := fun ⟨z, hz⟩ => ⟨z, by
        rw [LinearMap.mem_ker]
        exact hz⟩
      invFun := fun ⟨z, hz⟩ => ⟨z, by
        rw [LinearMap.mem_ker] at hz
        exact hz⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

theorem card_liftFiber_zero_pos (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T)
    (F : _root_.SimpleGraph U) (φ : F →g G) :
    letI : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
      homFintype F (parityLiftTemplateGraph T G τ 0)
    letI : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
    0 < Fintype.card (LiftFiber T G τ 0 F φ) := by
  classical
  let : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
    homFintype F (parityLiftTemplateGraph T G τ 0)
  let : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
  rw [card_liftFiber_zero T G τ F φ]
  exact Fintype.card_pos_iff.mpr ⟨⟨0, Submodule.zero_mem _⟩⟩

theorem card_liftFiber_eq_of_mem_range (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) (φ : F →g G)
    (hmem : liftRHS T G τ b F φ ∈ LinearMap.range (liftMatrix T G τ F φ)) :
    letI : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
      homFintype F (parityLiftTemplateGraph T G τ b)
    letI : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
      homFintype F (parityLiftTemplateGraph T G τ 0)
    letI : Fintype (LiftFiber T G τ b F φ) := Subtype.fintype _
    letI : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
    Fintype.card (LiftFiber T G τ b F φ) = Fintype.card (LiftFiber T G τ 0 F φ) := by
  classical
  let : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
    homFintype F (parityLiftTemplateGraph T G τ b)
  let : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
    homFintype F (parityLiftTemplateGraph T G τ 0)
  let : Fintype (LiftFiber T G τ b F φ) := Subtype.fintype _
  let : Fintype (LiftFiber T G τ 0 F φ) := Subtype.fintype _
  obtain ⟨z₀, hz₀⟩ := hmem
  rw [card_liftFiber_zero T G τ F φ,
    Fintype.card_congr (liftFiberEquivSolutions T G τ b F φ)]
  refine Fintype.card_congr
    { toFun := fun ⟨z, hz⟩ => ⟨z - z₀, by
        rw [LinearMap.mem_ker, map_sub, hz, hz₀, sub_self]⟩
      invFun := fun ⟨w, hw⟩ => ⟨w + z₀, by
        rw [LinearMap.mem_ker] at hw
        rw [map_add, hw, zero_add, hz₀]⟩
      left_inv := fun ⟨z, _⟩ => Subtype.ext (sub_add_cancel z z₀)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (add_sub_cancel_right w z₀) }

theorem card_liftFiber_eq_zero_of_notMem_range (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) (φ : F →g G)
    (hnot : liftRHS T G τ b F φ ∉ LinearMap.range (liftMatrix T G τ F φ)) :
    letI : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
      homFintype F (parityLiftTemplateGraph T G τ b)
    letI : Fintype (LiftFiber T G τ b F φ) := Subtype.fintype _
    Fintype.card (LiftFiber T G τ b F φ) = 0 := by
  classical
  let : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
    homFintype F (parityLiftTemplateGraph T G τ b)
  let : Fintype (LiftFiber T G τ b F φ) := Subtype.fintype _
  rw [Fintype.card_congr (liftFiberEquivSolutions T G τ b F φ), Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨z, hz⟩ => hnot ⟨z, hz⟩⟩

/-- **`f133` Lemma 3.2 (inequality)**: `homCount F X_b ≤ homCount F X_0` for every
finite pattern graph `F` and parity vector `b`. -/
theorem homCount_parityLift_le (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) :
    homCount F (parityLiftTemplateGraph T G τ b)
      ≤ homCount F (parityLiftTemplateGraph T G τ 0) := by
  classical
  let : Fintype (F →g G) := homFintype F G
  let : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
    homFintype F (parityLiftTemplateGraph T G τ b)
  let : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
    homFintype F (parityLiftTemplateGraph T G τ 0)
  let : ∀ φ : F →g G, Fintype (LiftFiber T G τ b F φ) := fun _ => Subtype.fintype _
  let : ∀ φ : F →g G, Fintype (LiftFiber T G τ 0 F φ) := fun _ => Subtype.fintype _
  rw [homCount_templateLift_eq_sum T G τ b F, homCount_templateLift_eq_sum T G τ 0 F]
  refine Finset.sum_le_sum fun φ _ => ?_
  by_cases hmem : liftRHS T G τ b F φ ∈ LinearMap.range (liftMatrix T G τ F φ)
  · exact le_of_eq (card_liftFiber_eq_of_mem_range T G τ b F φ hmem)
  · rw [card_liftFiber_eq_zero_of_notMem_range T G τ b F φ hmem]
    exact Nat.zero_le _

/-- Strict inequality holds iff at least one base homomorphism `φ : F →g G` has
an inconsistent parity-lift linear system (`liftRHS ∉ range liftMatrix`). -/
theorem homCount_parityLift_lt_iff_exists_notMem_range
    (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) :
    homCount F (parityLiftTemplateGraph T G τ b)
      < homCount F (parityLiftTemplateGraph T G τ 0) ↔
      ∃ φ : F →g G, liftRHS T G τ b F φ ∉ LinearMap.range (liftMatrix T G τ F φ) := by
  classical
  let : Fintype (F →g G) := homFintype F G
  let : Fintype (F →g parityLiftTemplateGraph T G τ b) :=
    homFintype F (parityLiftTemplateGraph T G τ b)
  let : Fintype (F →g parityLiftTemplateGraph T G τ 0) :=
    homFintype F (parityLiftTemplateGraph T G τ 0)
  let : ∀ φ : F →g G, Fintype (LiftFiber T G τ b F φ) := fun _ => Subtype.fintype _
  let : ∀ φ : F →g G, Fintype (LiftFiber T G τ 0 F φ) := fun _ => Subtype.fintype _
  rw [homCount_templateLift_eq_sum T G τ b F, homCount_templateLift_eq_sum T G τ 0 F]
  constructor
  · intro hlt
    by_contra hall
    push Not at hall
    have heq : (∑ φ : F →g G, Fintype.card (LiftFiber T G τ b F φ))
        = ∑ φ : F →g G, Fintype.card (LiftFiber T G τ 0 F φ) :=
      Finset.sum_congr rfl fun φ _ => card_liftFiber_eq_of_mem_range T G τ b F φ (hall φ)
    omega
  · rintro ⟨φ₀, hφ₀⟩
    refine Finset.sum_lt_sum (fun φ _ => ?_) ⟨φ₀, Finset.mem_univ φ₀, ?_⟩
    · by_cases hmem : liftRHS T G τ b F φ ∈ LinearMap.range (liftMatrix T G τ F φ)
      · exact le_of_eq (card_liftFiber_eq_of_mem_range T G τ b F φ hmem)
      · rw [card_liftFiber_eq_zero_of_notMem_range T G τ b F φ hmem]
        exact Nat.zero_le _
    · rw [card_liftFiber_eq_zero_of_notMem_range T G τ b F φ₀ hφ₀]
      exact card_liftFiber_zero_pos T G τ F φ₀

/-- **$\mathbb{F}_2$ Farkas / Fredholm Alternative**: a vector `c` lies outside
`LinearMap.range M` iff some `ZMod 2`-linear functional vanishes on `range M`
and evaluates to `1` on `c`. -/
theorem notMem_range_iff_exists_dual {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module (ZMod 2) V₁]
    [AddCommGroup V₂] [Module (ZMod 2) V₂]
    (M : V₁ →ₗ[ZMod 2] V₂) (c : V₂) :
    c ∉ LinearMap.range M ↔
      ∃ Λ : Module.Dual (ZMod 2) V₂, (∀ z : V₁, Λ (M z) = 0) ∧ Λ c = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro hnot
    let Q := V₂ ⧸ LinearMap.range M
    let q : V₂ →ₗ[ZMod 2] Q := Submodule.mkQ (LinearMap.range M)
    have hqc : q c ≠ 0 := by
      intro h0
      exact hnot ((Submodule.Quotient.mk_eq_zero (LinearMap.range M)).mp h0)
    let B := Module.Basis.ofVectorSpace (ZMod 2) Q
    have hex : ∃ i, B.repr (q c) i ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hqc
      apply B.repr.injective
      ext i
      simpa using hzero i
    obtain ⟨i, hi⟩ := hex
    refine ⟨(B.coord i).comp q, fun z => ?_, zmod2_eq_one_of_ne_zero hi⟩
    simp only [LinearMap.comp_apply]
    have hqz : q (M z) = 0 :=
      (Submodule.Quotient.mk_eq_zero (LinearMap.range M)).mpr ⟨z, rfl⟩
    rw [hqz, map_zero]
  · rintro ⟨Λ, hker, hone⟩ ⟨z, rfl⟩
    rw [hker z] at hone
    exact zero_ne_one hone

/-- **Dual parity certificate (`f133` Equation (3.1))**:
vertex weights `s : U → ZMod 2` and symmetric edge weights `r : U → U → ZMod 2`
such that for every source vertex `x` and adjacent template type `a' ∈ N_T(a x)`,
the sum of `r x y` over `F`-neighbors `y` of `x` with type `a y = a'` equals `s x`. -/
def IsDualCert (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    (a : U → A) (s : U → ZMod 2) (r : U → U → ZMod 2) : Prop :=
  (∀ x y : U, r x y = r y x) ∧
  ∀ (x : U) (a' : T.neighborSet (a x)),
    (∑ y ∈ Finset.univ.filter (fun y : U => F.Adj x y ∧ a y = a'.1), r x y) = s x

omit [Fintype V] [DecidableEq V] in
/-- Evaluating a functional `(s, r')` on `liftMatrix z` expands to the sum over
`(x, a')` of `z x a' * (s x + ∑_{y ~ x, a y = a'} r x y)`. -/
private theorem dual_eval_liftMatrix (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T)
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] (φ : F →g G)
    (s : U → ZMod 2) (r' : F.edgeSet → ZMod 2) :
    let a : U → A := fun x => τ (φ x)
    let r : U → U → ZMod 2 := fun x y => if h : F.Adj x y then r' ⟨s(x, y), h⟩ else 0
    (∀ z : TagSpace T a,
      (∑ x : U, s x * (liftMatrix T G τ F φ z).1 x)
        + (∑ e : F.edgeSet, r' e * (liftMatrix T G τ F φ z).2 e) = 0)
    ↔ IsDualCert T F a s r := by
  classical
  intro a r
  have hr_symm : ∀ x y : U, r x y = r y x := by
    intro x y
    by_cases h : F.Adj x y
    · simp only [r, dite_eq_left h, dite_eq_left h.symm]
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · have h' : ¬ F.Adj y x := fun hyx => h hyx.symm
      simp [r, dite_eq_right h, dite_eq_right h']
  have hsingle : ∀ (x₀ : U) (a₀' : T.neighborSet (a x₀)),
      let δ : TagSpace T a := fun x a' =>
        if hx : x = x₀ then if a' = hx ▸ a₀' then 1 else 0 else 0
      (∑ x : U, s x * (liftMatrix T G τ F φ δ).1 x)
        + (∑ e : F.edgeSet, r' e * (liftMatrix T G τ F φ δ).2 e)
        = s x₀ + ∑ y ∈ Finset.univ.filter (fun y : U => F.Adj x₀ y ∧ a y = a₀'.1), r x₀ y := by
    intro x₀ a₀' δ
    congr 1
    · -- vertex sum picks out `x = x₀` and `a' = a₀'`
      rw [Finset.sum_eq_single x₀]
      · change s x₀ * (∑ a' : T.neighborSet (a x₀), δ x₀ a') = s x₀
        have hinner : (∑ a' : T.neighborSet (a x₀), δ x₀ a') = 1 := by
          rw [Finset.sum_eq_single a₀']
          · simp [δ]
          · intro b _ hb; simp [δ, hb]
          · intro h; exact absurd (Finset.mem_univ a₀') h
        rw [hinner, mul_one]
      · intro x _ hx
        change s x * (∑ a' : T.neighborSet (a x), δ x a') = 0
        have h0 : (∑ a' : T.neighborSet (a x), δ x a') = 0 :=
          Finset.sum_eq_zero fun a' _ => by simp [δ, hx]
        rw [h0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x₀) h
    · -- edge sum picks out edges `s(x₀, y)` with `F.Adj x₀ y ∧ a y = a₀'.1`
      let S_y : Finset U := Finset.univ.filter (fun y : U => F.Adj x₀ y ∧ a y = a₀'.1)
      let S_e : Finset F.edgeSet := S_y.attach.image fun ⟨y, hy⟩ =>
        ⟨s(x₀, y), (Finset.mem_filter.mp hy).2.1⟩
      have houtside : ∀ e : F.edgeSet, e ∉ S_e →
          r' e * (liftMatrix T G τ F φ δ).2 e = 0 := by
        intro ⟨e, he⟩ hnot
        induction e using Sym2.ind with
        | _ u v =>
          have huv : F.Adj u v := he
          change r' ⟨s(u, v), he⟩ *
            edgeEval T F a (fun h => τ.map_adj (φ.map_adj h)) δ u v = 0
          unfold edgeEval
          rw [dite_eq_left huv]
          have h1 : δ u ⟨a v, τ.map_adj (φ.map_adj huv)⟩ = 0 := by
            by_cases hu : u = x₀
            · subst hu
              by_cases hav : a v = a₀'.1
              · exfalso
                apply hnot
                refine Finset.mem_image.mpr ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv, hav⟩⟩,
                  Finset.mem_attach _ _, rfl⟩
              · have hne' : (⟨a v, τ.map_adj (φ.map_adj huv)⟩ : T.neighborSet (a u)) ≠ a₀' :=
                  fun h => hav (congrArg Subtype.val h)
                simp [δ, hne']
            · simp [δ, hu]
          have h2 : δ v ⟨a u, τ.map_adj (φ.map_adj huv.symm)⟩ = 0 := by
            by_cases hv : v = x₀
            · subst hv
              by_cases hau : a u = a₀'.1
              · exfalso
                apply hnot
                refine Finset.mem_image.mpr
                  ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, huv.symm, hau⟩⟩,
                    Finset.mem_attach _ _, Subtype.ext Sym2.eq_swap⟩
              · have hne' : (⟨a u, τ.map_adj (φ.map_adj huv.symm)⟩ : T.neighborSet (a v)) ≠ a₀' :=
                  fun h => hau (congrArg Subtype.val h)
                simp [δ, hne']
            · simp [δ, hv]
          rw [h1, h2, add_zero, mul_zero]
      rw [← Finset.sum_subset (Finset.subset_univ S_e) (fun e _ he => houtside e he)]
      rw [Finset.sum_image]
      · rw [← Finset.sum_attach S_y (fun y => r x₀ y)]
        refine Finset.sum_congr rfl fun ⟨y, hy⟩ _ => ?_
        have hy' := (Finset.mem_filter.mp hy).2
        have hxy : F.Adj x₀ y := hy'.1
        have hay : a y = a₀'.1 := hy'.2
        have hne : y ≠ x₀ := (F.ne_of_adj hxy).symm
        change r' ⟨s(x₀, y), hxy⟩ *
          edgeEval T F a (fun h => τ.map_adj (φ.map_adj h)) δ x₀ y = r x₀ y
        unfold edgeEval
        rw [dite_eq_left hxy]
        have h1 : δ x₀ ⟨a y, τ.map_adj (φ.map_adj hxy)⟩ = 1 := by
          have heq : (⟨a y, τ.map_adj (φ.map_adj hxy)⟩ : T.neighborSet (a x₀)) = a₀' :=
            Subtype.ext hay
          simp [δ, heq]
        have h2 : δ y ⟨a x₀, τ.map_adj (φ.map_adj hxy.symm)⟩ = 0 := by
          simp [δ, hne]
        rw [h1, h2, add_zero, mul_one]
        simp [r, dite_eq_left hxy]
      · intro ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩ _ heq
        have h1 : F.Adj x₀ y₁ := (Finset.mem_filter.mp hy₁).2.1
        have hsym : s(x₀, y₁) = s(x₀, y₂) := congrArg Subtype.val heq
        rcases Sym2.eq_iff.mp hsym with ⟨_, h⟩ | ⟨_, h⟩
        · exact Subtype.ext h
        · exact absurd h.symm (F.ne_of_adj h1)
  constructor
  · intro hall
    refine ⟨hr_symm, fun x₀ a₀' => ?_⟩
    let δ : TagSpace T a := fun x a' =>
      if hx : x = x₀ then if a' = hx ▸ a₀' then 1 else 0 else 0
    have h0 := hall δ
    rw [hsingle x₀ a₀'] at h0
    exact ((zmod2_add_eq_zero_iff _ _).mp h0).symm
  · intro ⟨_, hcert⟩ z
    -- Expand `z = ∑ x₀, ∑ a₀', z x₀ a₀' • δ_{x₀, a₀'}`
    let δ : (x₀ : U) → T.neighborSet (a x₀) → TagSpace T a := fun x₀ a₀' x a' =>
      if hx : x = x₀ then if a' = hx ▸ a₀' then 1 else 0 else 0
    have hz_eq : z = ∑ x₀ : U, ∑ a₀' : T.neighborSet (a x₀), z x₀ a₀' • δ x₀ a₀' := by
      funext x a'
      rw [Finset.sum_apply, Finset.sum_apply]
      rw [Finset.sum_eq_single x]
      · rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single a']
        · simp [δ]
        · intro b _ hb; simp [δ, hb.symm]
        · intro h; exact absurd (Finset.mem_univ a') h
      · intro x₀ _ hx₀
        rw [Finset.sum_apply, Finset.sum_apply]
        exact Finset.sum_eq_zero fun a₀' _ => by simp [δ, hx₀.symm]
      · intro h; exact absurd (Finset.mem_univ x) h
    let Ψ : TagSpace T a →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun w =>
          (∑ x : U, s x * (liftMatrix T G τ F φ w).1 x)
            + (∑ e : F.edgeSet, r' e * (liftMatrix T G τ F φ w).2 e)
        map_add' := fun w₁ w₂ => by
          simp only [map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun c w => by
          simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          have h1 : (∑ x : U, s x * (c * (liftMatrix T G τ F φ w).1 x))
              = c * ∑ x : U, s x * (liftMatrix T G τ F φ w).1 x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          have h2 : (∑ e : F.edgeSet, r' e * (c * (liftMatrix T G τ F φ w).2 e))
              = c * ∑ e : F.edgeSet, r' e * (liftMatrix T G τ F φ w).2 e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          rw [h1, h2, ← mul_add] }
    change Ψ z = 0
    rw [hz_eq, map_sum]
    refine Finset.sum_eq_zero fun x₀ _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun a₀' _ => ?_
    rw [map_smul, smul_eq_mul]
    have hδ0 : Ψ (δ x₀ a₀') = 0 := by
      change (∑ x : U, s x * (liftMatrix T G τ F φ (δ x₀ a₀')).1 x)
        + (∑ e : F.edgeSet, r' e * (liftMatrix T G τ F φ (δ x₀ a₀')).2 e) = 0
      rw [hsingle x₀ a₀', hcert x₀ a₀', zmod2_add_self]
    rw [hδ0, mul_zero]

/-- **Theorem (`f133` Lemma 3.2 — Full Homomorphism Coset Duality)**:
`homCount F (parityLiftTemplateGraph T G τ b) < homCount F (parityLiftTemplateGraph T G τ 0)`
holds **iff** there exist a base homomorphism `φ : F →g G`, vertex weights `s : U → ZMod 2`,
and symmetric edge weights `r : U → U → ZMod 2` satisfying the dual certificate
equations (3.1) and `∑ x : U, s x * b (τ (φ x)) = 1`. -/
theorem homCount_parityLift_lt_iff_dualCert (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (G : _root_.SimpleGraph V) (τ : G →g T) (b : A → ZMod 2)
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] :
    homCount F (parityLiftTemplateGraph T G τ b)
      < homCount F (parityLiftTemplateGraph T G τ 0) ↔
      ∃ (φ : F →g G) (s : U → ZMod 2) (r : U → U → ZMod 2),
        IsDualCert T F (fun x => τ (φ x)) s r ∧
        (∑ x : U, s x * b (τ (φ x))) = 1 := by
  classical
  rw [homCount_parityLift_lt_iff_exists_notMem_range]
  constructor
  · rintro ⟨φ, hnot⟩
    obtain ⟨Λ, hker, hone⟩ := (notMem_range_iff_exists_dual (liftMatrix T G τ F φ)
      (liftRHS T G τ b F φ)).mp hnot
    let s : U → ZMod 2 := fun x => Λ (Pi.single x 1, 0)
    let r' : F.edgeSet → ZMod 2 := fun e => Λ (0, Pi.single e 1)
    have hΛ : ∀ (vw : ConstraintSpace F),
        Λ vw = (∑ x : U, s x * vw.1 x) + (∑ e : F.edgeSet, r' e * vw.2 e) := by
      rintro ⟨v, w⟩
      have hdecomp : (v, w) =
          (∑ x : U, v x • (Pi.single x (1 : ZMod 2), (0 : F.edgeSet → ZMod 2)))
          + (∑ e : F.edgeSet, w e • ((0 : U → ZMod 2), Pi.single e (1 : ZMod 2))) := by
        apply Prod.ext
        · funext y
          simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
          rw [Finset.sum_eq_single y]
          · simp
          · intro x _ hxy; simp [Pi.single_eq_of_ne hxy.symm]
          · intro h; exact absurd (Finset.mem_univ y) h
        · funext e₀
          simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
          rw [Finset.sum_eq_single e₀]
          · simp
          · intro e _ hee; simp [Pi.single_eq_of_ne hee.symm]
          · intro h; exact absurd (Finset.mem_univ e₀) h
      conv_lhs => rw [hdecomp]
      rw [map_add, map_sum, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      · refine Finset.sum_congr rfl fun e _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    let r : U → U → ZMod 2 := fun x y => if h : F.Adj x y then r' ⟨s(x, y), h⟩ else 0
    have hcert : IsDualCert T F (fun x => τ (φ x)) s r :=
      (dual_eval_liftMatrix T G τ F φ s r').mp fun z => by
        rw [← hΛ (liftMatrix T G τ F φ z), hker z]
    refine ⟨φ, s, r, hcert, ?_⟩
    rw [hΛ (liftRHS T G τ b F φ)] at hone
    simpa [liftRHS] using hone
  · rintro ⟨φ, s, r, hcert, hodd⟩
    refine ⟨φ, (notMem_range_iff_exists_dual (liftMatrix T G τ F φ)
      (liftRHS T G τ b F φ)).mpr ?_⟩
    let r' : F.edgeSet → ZMod 2 := fun e => Sym2.lift ⟨r, hcert.1⟩ e.1
    have hr_eq : ∀ x y : U,
        (if h : F.Adj x y then r' ⟨s(x, y), h⟩ else 0) = if F.Adj x y then r x y else 0 := by
      intro x y
      by_cases h : F.Adj x y
      · simp [r', h]
      · simp [h]
    have hcert' : IsDualCert T F (fun x => τ (φ x)) s
        (fun x y => if h : F.Adj x y then r' ⟨s(x, y), h⟩ else 0) := by
      refine ⟨fun x y => by
        dsimp only
        rw [hr_eq x y, hr_eq y x]
        by_cases h : F.Adj x y
        · simp [h, h.symm, hcert.1 x y]
        · have h' : ¬ F.Adj y x := fun hyx => h hyx.symm
          simp [h, h'], fun x a' => ?_⟩
      rw [← hcert.2 x a']
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : F.Adj x y := (Finset.mem_filter.mp hy).2.1
      simp [r', hxy]
    let Λ : Module.Dual (ZMod 2) (ConstraintSpace F) :=
      { toFun := fun vw => (∑ x : U, s x * vw.1 x) + (∑ e : F.edgeSet, r' e * vw.2 e)
        map_add' := fun vw₁ vw₂ => by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun c vw => by
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : (∑ x : U, s x * (c * vw.1 x)) = c * ∑ x : U, s x * vw.1 x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
          have h2 : (∑ e : F.edgeSet, r' e * (c * vw.2 e)) = c * ∑ e : F.edgeSet, r' e * vw.2 e := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => by ring
          rw [h1, h2, ← mul_add] }
    refine ⟨Λ, (dual_eval_liftMatrix T G τ F φ s r').mpr hcert', ?_⟩
    simpa [Λ, liftRHS] using hodd

/-- Type mass `m_u(Y) = ∑_{x ∈ Y, a x = u} s x` in `ZMod 2` (`f133` Equation (3.2)). -/
def typeMass (a : U → A) (s : U → ZMod 2) (u : A) (Y : Finset U) : ZMod 2 :=
  ∑ x ∈ Y.filter (fun x => a x = u), s x

omit [Fintype A] [Fintype U] in
/-- Type mass is additive over disjoint sets. -/
theorem typeMass_union_disjoint (a : U → A) (s : U → ZMod 2) (u : A)
    {Y₁ Y₂ : Finset U} (hdisj : Disjoint Y₁ Y₂) :
    typeMass a s u (Y₁ ∪ Y₂) = typeMass a s u Y₁ + typeMass a s u Y₂ := by
  unfold typeMass
  rw [Finset.filter_union, Finset.sum_union]
  exact Finset.disjoint_filter_filter hdisj

omit [Fintype A] [DecidableEq U] in
/-- **Local mass conservation (`f133` Lemma 3.2 / Lemma 4.1)**:
if `T.Adj u v` and no `F`-edge between `a⁻¹(u)` and `a⁻¹(v)` crosses the boundary of `Y`,
then `typeMass a s u Y = typeMass a s v Y`. -/
theorem typeMass_eq_of_closed_uv (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    {a : U → A} {s : U → ZMod 2} {r : U → U → ZMod 2}
    (hcert : IsDualCert T F a s r)
    {u v : A} (huv : T.Adj u v) (Y : Finset U)
    (hclosed_u : ∀ x ∈ Y, a x = u → ∀ y : U, F.Adj x y → a y = v → y ∈ Y)
    (hclosed_v : ∀ y ∈ Y, a y = v → ∀ x : U, F.Adj y x → a x = u → x ∈ Y) :
    typeMass a s u Y = typeMass a s v Y := by
  unfold typeMass
  have hL : (∑ x ∈ Y.filter (fun x => a x = u), s x)
      = ∑ x ∈ Y.filter (fun x => a x = u),
          ∑ y ∈ Y.filter (fun y => a y = v), if F.Adj x y then r x y else 0 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxY : x ∈ Y := (Finset.mem_filter.mp hx).1
    have hax : a x = u := (Finset.mem_filter.mp hx).2
    rw [← hcert.2 x ⟨v, hax ▸ huv⟩]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxy, hay⟩
      exact ⟨⟨hclosed_u x hxY hax y hxy hay, hay⟩, hxy⟩
    · rintro ⟨⟨_, hay⟩, hxy⟩
      exact ⟨hxy, hay⟩
  have hR : (∑ y ∈ Y.filter (fun y => a y = v), s y)
      = ∑ y ∈ Y.filter (fun y => a y = v),
          ∑ x ∈ Y.filter (fun x => a x = u), if F.Adj x y then r x y else 0 := by
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
    have hay : a y = v := (Finset.mem_filter.mp hy).2
    rw [← hcert.2 y ⟨u, hay ▸ huv.symm⟩]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun x _ => hcert.1 y x)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyx, hax⟩
      exact ⟨⟨hclosed_v y hyY hay x hyx hax, hax⟩, hyx.symm⟩
    · rintro ⟨⟨_, hax⟩, hxy⟩
      exact ⟨hxy.symm, hax⟩
  rw [hL, hR, Finset.sum_comm]

omit [Fintype A] [DecidableEq U] in
/-- Global mass equality across any template edge `T.Adj u v`. -/
theorem typeMass_univ_eq_of_adj (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    {a : U → A} {s : U → ZMod 2} {r : U → U → ZMod 2}
    (hcert : IsDualCert T F a s r) {u v : A} (huv : T.Adj u v) :
    typeMass a s u Finset.univ = typeMass a s v Finset.univ :=
  typeMass_eq_of_closed_uv T F hcert huv Finset.univ
    (fun _ _ _ _ _ _ => Finset.mem_univ _)
    (fun _ _ _ _ _ _ => Finset.mem_univ _)

omit [Fintype A] [DecidableEq U] in
/-- **`f133` Equation (3.2)**: if `T` is connected and some type `u₀` has global
mass `1`, then every template type `u : A` has global mass `1`. -/
theorem typeMass_univ_eq_one_of_connected (T : _root_.SimpleGraph A) [DecidableRel T.Adj]
    (hconn : T.Connected) (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    {a : U → A} {s : U → ZMod 2} {r : U → U → ZMod 2}
    (hcert : IsDualCert T F a s r) {u₀ : A} (hu₀ : typeMass a s u₀ Finset.univ = 1) :
    ∀ u : A, typeMass a s u Finset.univ = 1 := by
  intro u
  obtain ⟨p⟩ := hconn u₀ u
  induction p with
  | nil => exact hu₀
  | @cons w₁ w₂ w₃ hadj _ ih =>
    exact ih ((typeMass_univ_eq_of_adj T F hcert hadj).symm.trans hu₀)

end CosetDuality

/-! ## §2. Tree Decompositions, Bag-Edge Contraction, & Odd-Side Orientation -/

section TreeDecompositions

/-- A finite **tree decomposition** of `F : SimpleGraph U` with bag size at most `t`
(equivalently treewidth at most `t - 1`). -/
structure TreeDecomposition {U : Type*} (F : _root_.SimpleGraph U) (t : ℕ) where
  Node : Type
  [nodeFintype : Fintype Node]
  [nodeDecEq : DecidableEq Node]
  tree : _root_.SimpleGraph Node
  [treeDecRel : DecidableRel tree.Adj]
  isTree : tree.IsTree
  bag : Node → Finset U
  bag_card_le : ∀ v : Node, (bag v).card ≤ t
  edge_covered : ∀ {x y : U}, F.Adj x y → ∃ v : Node, x ∈ bag v ∧ y ∈ bag v
  vertex_nonempty : ∀ x : U, ∃ v : Node, x ∈ bag v
  vertex_connected : ∀ (x : U) (v w : Node), x ∈ bag v → x ∈ bag w →
    ∀ (p : tree.Walk v w), p.IsPath → ∀ u ∈ p.support, x ∈ bag u

attribute [instance] TreeDecomposition.nodeFintype TreeDecomposition.nodeDecEq
  TreeDecomposition.treeDecRel

/-- A tree decomposition is **reduced** if no two adjacent tree nodes have the exact same bag. -/
def TreeDecomposition.IsReduced {U : Type*} {F : _root_.SimpleGraph U} {t : ℕ}
    (td : TreeDecomposition F t) : Prop :=
  ∀ u v : td.Node, td.tree.Adj u v → td.bag u ≠ td.bag v

/-- In a reduced tree decomposition of bag size `≤ t`, every edge separator
`bag u ∩ bag v` has size at most `t - 1`. -/
theorem TreeDecomposition.reduced_sep_card_le {U : Type*} [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ}
    (td : TreeDecomposition F t) (hred : td.IsReduced)
    {u v : td.Node} (huv : td.tree.Adj u v) :
    (td.bag u ∩ td.bag v).card ≤ t - 1 := by
  have hsub_u : td.bag u ∩ td.bag v ⊆ td.bag u := Finset.inter_subset_left
  have hsub_v : td.bag u ∩ td.bag v ⊆ td.bag v := Finset.inter_subset_right
  have hne : td.bag u ≠ td.bag v := hred u v huv
  have hlt : (td.bag u ∩ td.bag v).card < t := by
    by_contra hge
    push Not at hge
    have hcu : (td.bag u ∩ td.bag v).card = (td.bag u).card :=
      le_antisymm (Finset.card_le_card hsub_u) (le_trans (td.bag_card_le u) hge)
    have hcv : (td.bag u ∩ td.bag v).card = (td.bag v).card :=
      le_antisymm (Finset.card_le_card hsub_v) (le_trans (td.bag_card_le v) hge)
    have hequ : td.bag u ∩ td.bag v = td.bag u := Finset.eq_of_subset_of_card_le hsub_u (le_of_eq hcu.symm)
    have heqv : td.bag u ∩ td.bag v = td.bag v := Finset.eq_of_subset_of_card_le hsub_v (le_of_eq hcv.symm)
    exact hne (hequ.symm.trans heqv)
  omega

/-- Contracting one tree edge `(u₀, v₀)` with `bag u₀ = bag v₀` produces a strictly
smaller `TreeDecomposition F t` on `{w : td.Node // w ≠ v₀}`. -/
private noncomputable def contractIdenticalEdge {U : Type*} [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ}
    (td : TreeDecomposition F t) (u₀ v₀ : td.Node)
    (huv : td.tree.Adj u₀ v₀) (hbag : td.bag u₀ = td.bag v₀) :
    TreeDecomposition F t := by
  classical
  let Node' := {w : td.Node // w ≠ v₀}
  let u₀' : Node' := ⟨u₀, td.tree.ne_of_adj huv⟩
  let f : td.Node → Node' := fun w => if h : w = v₀ then u₀' else ⟨w, h⟩
  have hf_val : ∀ w : td.Node, (f w).1 = if w = v₀ then u₀ else w := by
    intro w; by_cases h : w = v₀ <;> simp [f, u₀', h]
  let adj' : Node' → Node' → Prop := fun a b =>
    a ≠ b ∧ (td.tree.Adj a.1 b.1 ∨ (a = u₀' ∧ td.tree.Adj v₀ b.1) ∨ (b = u₀' ∧ td.tree.Adj a.1 v₀))
  let T' : _root_.SimpleGraph Node' :=
    { Adj := adj'
      symm := ⟨fun a b ⟨hne, h⟩ => by
        refine ⟨hne.symm, ?_⟩
        rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr ⟨rfl, h.symm⟩)
        · exact Or.inr (Or.inl ⟨rfl, h.symm⟩)⟩
      loopless := ⟨fun a ⟨hne, _⟩ => hne rfl⟩ }
  -- Helper: mapping a `td.tree`-walk to a `T'`-walk via `f`
  have hmap_adj : ∀ {x y : td.Node}, td.tree.Adj x y → f x = f y ∨ T'.Adj (f x) (f y) := by
    intro x y hxy
    by_cases hfx : f x = f y
    · exact Or.inl hfx
    · refine Or.inr ⟨hfx, ?_⟩
      by_cases hx : x = v₀
      · have hy : y ≠ v₀ := by rw [← hx]; exact (td.tree.ne_of_adj hxy).symm
        refine Or.inr (Or.inl ⟨by simp [f, hx], ?_⟩)
        simpa [f, hy, hx] using hxy
      · by_cases hy : y = v₀
        · refine Or.inr (Or.inr ⟨by simp [f, hy], ?_⟩)
          simpa [f, hx, hy] using hxy
        · exact Or.inl (by simpa [f, hx, hy] using hxy)
  have hreach' : ∀ (a b : Node'), T'.Reachable a b := by
    intro a b
    obtain ⟨p⟩ := td.isTree.connected a.1 b.1
    have hmap_walk : ∀ {x y : td.Node}, td.tree.Walk x y → T'.Reachable (f x) (f y) := by
      intro x y q
      induction q with
      | nil => exact _root_.SimpleGraph.Reachable.refl _
      | @cons x₁ x₂ x₃ hadj _ ih =>
        rcases hmap_adj hadj with heq | hadj'
        · rwa [heq]
        · exact (_root_.SimpleGraph.Adj.reachable hadj').trans ih
    have hfa : f a.1 = a := by simp [f, a.2]
    have hfb : f b.1 = b := by simp [f, b.2]
    rw [← hfa, ← hfb]
    exact hmap_walk p
  have hconn' : T'.Connected := @SimpleGraph.Connected.mk _ _ hreach' ⟨u₀'⟩
  -- No vertex `w ≠ u₀, v₀` is adjacent to both `u₀` and `v₀` (two distinct paths `u₀ → w` vs `u₀ → v₀ → w`)
  have hno_tri : ∀ w : td.Node, ¬ (td.tree.Adj u₀ w ∧ td.tree.Adj v₀ w) := by
    intro w ⟨huw, hvw⟩
    have hp1 : (_root_.SimpleGraph.Walk.cons huw _root_.SimpleGraph.Walk.nil).IsPath := by
      simp [_root_.SimpleGraph.Walk.isPath_def, td.tree.ne_of_adj huw]
    have hp2 : (_root_.SimpleGraph.Walk.cons huv
        (_root_.SimpleGraph.Walk.cons hvw _root_.SimpleGraph.Walk.nil)).IsPath := by
      simp [_root_.SimpleGraph.Walk.isPath_def, td.tree.ne_of_adj huv,
        td.tree.ne_of_adj huw, td.tree.ne_of_adj hvw]
    have heq := (td.isTree.existsUnique_path u₀ w).unique hp1 hp2
    have hlen := congrArg _root_.SimpleGraph.Walk.length heq
    simp at hlen
  -- Edge count: `T'.edgeFinset.card + 1 = Fintype.card Node'` via bijection with `td.tree.edgeFinset \ {s(u₀, v₀)}`
  have hcard_edges : T'.edgeFinset.card + 1 = Fintype.card Node' := by
    have hT_card : td.tree.edgeFinset.card + 1 = Fintype.card td.Node := td.isTree.card_edgeFinset
    have hNode'_card : Fintype.card Node' + 1 = Fintype.card td.Node := by
      have h := Fintype.card_congr (Equiv.optionSubtypeNe v₀)
      rw [Fintype.card_option] at h
      exact h
    have huv_mem : s(u₀, v₀) ∈ td.tree.edgeFinset := by
      rw [_root_.SimpleGraph.mem_edgeFinset]
      exact huv
    have herase_card : (td.tree.edgeFinset.erase s(u₀, v₀)).card + 1 = td.tree.edgeFinset.card := by
      have hpos : 0 < td.tree.edgeFinset.card := Finset.card_pos.mpr ⟨s(u₀, v₀), huv_mem⟩
      rw [Finset.card_erase_of_mem huv_mem]
      omega
    -- Map `Sym2.map f` bijects `td.tree.edgeFinset.erase s(u₀, v₀)` onto `T'.edgeFinset`
    have hbij : T'.edgeFinset.card = (td.tree.edgeFinset.erase s(u₀, v₀)).card := by
      symm
      refine Finset.card_bij (fun e _ => e.map f) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_erase, _root_.SimpleGraph.mem_edgeFinset] at he
        rcases he with ⟨hne_uv, hedge⟩
        rw [_root_.SimpleGraph.mem_edgeFinset]
        induction e using Sym2.ind with
        | _ x y =>
          have hxy : td.tree.Adj x y := hedge
          rw [Sym2.map_mk]
          rcases hmap_adj hxy with hfeq | hadj'
          · exfalso
            by_cases hx : x = v₀
            · have hy : y ≠ v₀ := by rw [← hx]; exact (td.tree.ne_of_adj hxy).symm
              have hfx : f x = u₀' := by simp [f, hx]
              have hfy : f y = ⟨y, hy⟩ := by simp [f, hy]
              rw [hfx, hfy] at hfeq
              have hyu : y = u₀ := (congrArg Subtype.val hfeq).symm
              rw [hx, hyu] at hne_uv
              exact hne_uv Sym2.eq_swap
            · by_cases hy : y = v₀
              · have hfx : f x = ⟨x, hx⟩ := by simp [f, hx]
                have hfy : f y = u₀' := by simp [f, hy]
                rw [hfx, hfy] at hfeq
                have hxu : x = u₀ := congrArg Subtype.val hfeq
                rw [hxu, hy] at hne_uv
                exact hne_uv rfl
              · have hfx : f x = ⟨x, hx⟩ := by simp [f, hx]
                have hfy : f y = ⟨y, hy⟩ := by simp [f, hy]
                rw [hfx, hfy] at hfeq
                exact td.tree.ne_of_adj hxy (congrArg Subtype.val hfeq)
          · exact hadj'
      · intro e₁ he₁ e₂ he₂ hmap
        rw [Finset.mem_erase, _root_.SimpleGraph.mem_edgeFinset] at he₁ he₂
        induction e₁ using Sym2.ind with
        | _ x₁ y₁ =>
          induction e₂ using Sym2.ind with
          | _ x₂ y₂ =>
            have h1 : td.tree.Adj x₁ y₁ := he₁.2
            have h2 : td.tree.Adj x₂ y₂ := he₂.2
            rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hmap
            have hstep : ∀ {a₁ b₁ a₂ b₂ : td.Node},
                td.tree.Adj a₁ b₁ → td.tree.Adj a₂ b₂ →
                s(a₁, b₁) ≠ s(u₀, v₀) → s(a₂, b₂) ≠ s(u₀, v₀) →
                f a₁ = f a₂ → f b₁ = f b₂ → s(a₁, b₁) = s(a₂, b₂) := by
              intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne1 hne2 hfa hfb
              have hfinj : ∀ {p q : td.Node}, f p = f q → p = q ∨ (p = u₀ ∧ q = v₀) ∨ (p = v₀ ∧ q = u₀) := by
                intro p q hpq
                have hval := congrArg Subtype.val hpq
                by_cases hp : p = v₀ <;> by_cases hq : q = v₀
                · exact Or.inl (hp.trans hq.symm)
                · simp only [f, dite_eq_left hp, dite_eq_right hq, u₀'] at hval
                  exact Or.inr (Or.inr ⟨hp, hval.symm⟩)
                · simp only [f, dite_eq_right hp, dite_eq_left hq, u₀'] at hval
                  exact Or.inr (Or.inl ⟨hval, hq⟩)
                · simp only [f, dite_eq_right hp, dite_eq_right hq] at hval
                  exact Or.inl hval
              rcases hfinj hfa with haeq | ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩ <;>
                rcases hfinj hfb with hbeq | ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
              · rw [haeq, hbeq]
              · rw [haeq, hb1] at ha₁; rw [hb2] at ha₂
                exact absurd ⟨ha₁.symm, ha₂.symm⟩ (hno_tri a₂)
              · rw [haeq, hb1] at ha₁; rw [hb2] at ha₂
                exact absurd ⟨ha₂.symm, ha₁.symm⟩ (hno_tri a₂)
              · rw [ha1, hbeq] at ha₁; rw [ha2] at ha₂
                exact absurd ⟨ha₁, ha₂⟩ (hno_tri b₂)
              · rw [ha1, hb1] at ha₁
                exact absurd ha₁ (td.tree.loopless.irrefl u₀)
              · rw [ha1, hb1] at hne1
                exact absurd rfl hne1
              · rw [ha1, hbeq] at ha₁; rw [ha2] at ha₂
                exact absurd ⟨ha₂, ha₁⟩ (hno_tri b₂)
              · rw [ha1, hb1] at hne1
                exact absurd Sym2.eq_swap hne1
              · rw [ha1, hb1] at ha₁
                exact absurd ha₁ (td.tree.loopless.irrefl v₀)
            rcases hmap with ⟨hfa, hfb⟩ | ⟨hfa, hfb⟩
            · exact hstep h1 h2 he₁.1 he₂.1 hfa hfb
            · rw [Sym2.eq_swap (a := x₂) (b := y₂)]
              exact hstep h1 h2.symm he₁.1 (by rw [Sym2.eq_swap]; exact he₂.1) hfa hfb
      · intro e' he'
        rw [_root_.SimpleGraph.mem_edgeFinset] at he'
        induction e' using Sym2.ind with
        | _ a b =>
          rcases he' with ⟨hne, hadj | ⟨rfl, hadj⟩ | ⟨rfl, hadj⟩⟩
          · refine ⟨s(a.1, b.1), Finset.mem_erase.mpr ⟨?_, _root_.SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
            · intro hs
              rcases Sym2.eq_iff.mp hs with ⟨_, h⟩ | ⟨h, _⟩
              · exact b.2 h
              · exact a.2 h
            · simp [f, a.2, b.2]
          · refine ⟨s(v₀, b.1), Finset.mem_erase.mpr ⟨?_, _root_.SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
            · intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨_, h⟩
              · exact (td.tree.ne_of_adj huv).symm h
              · exact hne (Subtype.ext h.symm)
            · simp [f, b.2]
          · refine ⟨s(a.1, v₀), Finset.mem_erase.mpr ⟨?_, _root_.SimpleGraph.mem_edgeFinset.mpr hadj⟩, ?_⟩
            · intro hs
              rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨_, h⟩
              · exact hne (Subtype.ext h)
              · exact (td.tree.ne_of_adj huv).symm h
            · simp [f, a.2]
    omega
  have hisTree' : T'.IsTree := by
    rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hconn', ?_⟩
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card]
    exact hcard_edges
  have hbag_f : ∀ w : td.Node, td.bag (f w).1 = td.bag w := by
    intro w
    by_cases hw : w = v₀
    · subst hw; simp [f, u₀', hbag]
    · simp [f, hw]
  refine
    { Node := Node'
      tree := T'
      isTree := hisTree'
      bag := fun a => td.bag a.1
      bag_card_le := fun a => td.bag_card_le a.1
      edge_covered := fun hxy => by
        obtain ⟨w, hx, hy⟩ := td.edge_covered hxy
        exact ⟨f w, by rw [hbag_f]; exact hx, by rw [hbag_f]; exact hy⟩
      vertex_nonempty := fun x => by
        obtain ⟨w, hx⟩ := td.vertex_nonempty x
        exact ⟨f w, by rw [hbag_f]; exact hx⟩
      vertex_connected := fun x a b ha hb p hp c hc => by
        obtain ⟨r, hr_path⟩ := (td.isTree.existsUnique_path a.1 b.1).exists
        have hmap_supp : ∀ {w₁ w₂ : td.Node} (q : td.tree.Walk w₁ w₂),
            ∃ q' : T'.Walk (f w₁) (f w₂), ∀ z' ∈ q'.support, ∃ z ∈ q.support, f z = z' := by
          intro w₁ w₂ q
          induction q with
          | @nil u =>
            refine ⟨_root_.SimpleGraph.Walk.nil, fun z' hz' => ?_⟩
            simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz'
            exact ⟨u, by simp, hz'.symm⟩
          | @cons y₁ y₂ y₃ hadj q_tail ih =>
            obtain ⟨q', hq'⟩ := ih
            rcases hmap_adj hadj with hfeq | hadj'
            · refine ⟨hfeq.symm ▸ q', fun z' hz' => ?_⟩
              have hcast_mem : ∀ {p₁ p₂ : Node'} (he : p₂ = p₁) (w : T'.Walk p₂ (f y₃)),
                  z' ∈ (he ▸ w).support → z' ∈ w.support := by
                rintro _ _ rfl _ h; exact h
              obtain ⟨z, hz, rfl⟩ := hq' z' (hcast_mem hfeq.symm q' hz')
              exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
            · refine ⟨_root_.SimpleGraph.Walk.cons hadj' q', fun z' hz' => ?_⟩
              simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hz'
              rcases hz' with rfl | hz't
              · exact ⟨y₁, List.mem_cons_self, rfl⟩
              · obtain ⟨z, hz, rfl⟩ := hq' z' hz't
                exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
        obtain ⟨q', hq'⟩ := hmap_supp r
        have hfa : f a.1 = a := by simp [f, a.2]
        have hfb : f b.1 = b := by simp [f, b.2]
        have hwalk_eq : ∀ {a₁ b₁ a₂ b₂ : Node'} (ea : a₁ = a₂) (eb : b₁ = b₂)
            (w : T'.Walk a₁ b₁) (p' : T'.Walk a₂ b₂) (_hp' : p'.IsPath),
            c ∈ p'.support → c ∈ w.support := by
          rintro a₁ b₁ _ _ rfl rfl w p' hp' hcp
          have hbp : w.toPath = ⟨p', hp'⟩ :=
            (hisTree'.isAcyclic.subsingleton_path a₁ b₁).elim w.toPath ⟨p', hp'⟩
          have hbp' : w.toPath.1 = p' := congrArg Subtype.val hbp
          rw [← hbp'] at hcp
          exact _root_.SimpleGraph.Walk.support_bypass_subset_support w hcp
        have hc_q' : c ∈ q'.support := hwalk_eq hfa hfb q' p hp hc
        obtain ⟨z, hz_supp, hfz⟩ := hq' c hc_q'
        have hxz : x ∈ td.bag z := td.vertex_connected x a.1 b.1 ha hb r hr_path z hz_supp
        have hbag_c : td.bag c.1 = td.bag z := by
          rw [← hfz, hbag_f]
        rw [hbag_c]
        exact hxz }

/-- **Existence of a reduced tree decomposition**: every `TreeDecomposition F t`
reduces to one in which adjacent bags are distinct (so every edge separator has
size at most `t - 1`). -/
theorem TreeDecomposition.exists_reduced {U : Type*} [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ} (td : TreeDecomposition F t) :
    ∃ td' : TreeDecomposition F t, td'.IsReduced := by
  classical
  suffices h : ∀ n : ℕ, ∀ td : TreeDecomposition F t, Fintype.card td.Node = n →
      ∃ td' : TreeDecomposition F t, td'.IsReduced from h (Fintype.card td.Node) td rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro td hcard
    by_cases hred : td.IsReduced
    · exact ⟨td, hred⟩
    · unfold TreeDecomposition.IsReduced at hred
      push Not at hred
      obtain ⟨u₀, v₀, huv, hbag⟩ := hred
      let td₁ := contractIdenticalEdge td u₀ v₀ huv hbag
      have hcard₁ : Fintype.card td₁.Node < n := by
        have hopt := Fintype.card_congr (Equiv.optionSubtypeNe v₀)
        rw [Fintype.card_option, hcard] at hopt
        change Fintype.card {w : td.Node // w ≠ v₀} < n
        omega
      exact ih (Fintype.card td₁.Node) hcard₁ td₁ rfl

/-! ### Tree Edge Splitting & Sink Existence -/

/-- Side predicate of an oriented tree edge `u → v`: node `w` lies on the `v`-side
of `(u, v)` iff `v` appears on the unique path from `u` to `w`. -/
noncomputable def onVSide {Node : Type*} {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    (u v w : Node) : Prop :=
  v ∈ (hT.existsUnique_path u w).choose.support

theorem onVSide_self_left {Node : Type*} {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    {u v : Node} (huv : T.Adj u v) : ¬ onVSide hT u v u := by
  unfold onVSide
  have hnil : (hT.existsUnique_path u u).choose = _root_.SimpleGraph.Walk.nil :=
    (hT.existsUnique_path u u).unique (hT.existsUnique_path u u).choose_spec.1
      _root_.SimpleGraph.Walk.IsPath.nil
  rw [hnil]
  simp [T.ne_of_adj huv |>.symm]

theorem onVSide_self_right {Node : Type*} {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    (u v : Node) : onVSide hT u v v := by
  unfold onVSide
  exact _root_.SimpleGraph.Walk.end_mem_support _

/-- For any edge `u ~ v` in a tree and any node `w`, `w` lies on the `v`-side of `(u, v)`
iff `u` does not lie on the `u`-side of `(v, u)` (exact complementarity). -/
theorem onVSide_iff_not_swap {Node : Type*} {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    {u v : Node} (huv : T.Adj u v) (w : Node) :
    onVSide hT u v w ↔ ¬ onVSide hT v u w := by
  unfold onVSide
  set p := (hT.existsUnique_path u w).choose with hp_def
  have hp : p.IsPath := (hT.existsUnique_path u w).choose_spec.1
  set q := (hT.existsUnique_path v w).choose with hq_def
  have hq : q.IsPath := (hT.existsUnique_path v w).choose_spec.1
  constructor
  · intro hv hu
    -- If `v ∈ p.support` and `u ∈ q.support`, then `p` is `cons huv q` (since `q` avoids `u`? No,
    -- look at lengths: `u ∉ q.support` would give `cons huv q` is a path from `u` to `w`, hence `= p`)
    -- More directly: `p.length` vs `q.length`.
    -- From `v ∈ p.support`, `p.dropUntil v hv` is a path from `v` to `w`, so it equals `q`.
    have hdrop_p : p.dropUntil v hv = q :=
      (hT.existsUnique_path v w).unique (hp.dropUntil hv) hq
    have hdrop_q : q.dropUntil u hu = p :=
      (hT.existsUnique_path u w).unique (hq.dropUntil hu) hp
    have hlen1 : q.length < p.length := by
      rw [← hdrop_p]
      have hne : v ≠ u := (T.ne_of_adj huv).symm
      have htake := p.take_spec hv
      have hlen_add := congrArg _root_.SimpleGraph.Walk.length htake
      rw [_root_.SimpleGraph.Walk.length_append] at hlen_add
      have hpos : 0 < (p.takeUntil v hv).length := by
        cases h : p.takeUntil v hv with
        | nil => exact absurd rfl hne.symm
        | cons _ _ => simp
      omega
    have hlen2 : p.length < q.length := by
      rw [← hdrop_q]
      have hne : u ≠ v := T.ne_of_adj huv
      have htake := q.take_spec hu
      have hlen_add := congrArg _root_.SimpleGraph.Walk.length htake
      rw [_root_.SimpleGraph.Walk.length_append] at hlen_add
      have hpos : 0 < (q.takeUntil u hu).length := by
        cases h : q.takeUntil u hu with
        | nil => exact absurd rfl hne.symm
        | cons _ _ => simp
      omega
    omega
  · intro hnot_u
    have hcons : (_root_.SimpleGraph.Walk.cons huv q).IsPath :=
      hq.cons hnot_u
    have heq : p = _root_.SimpleGraph.Walk.cons huv q :=
      (hT.existsUnique_path u w).unique hp hcons
    rw [heq]
    simp [_root_.SimpleGraph.Walk.start_mem_support]

/-- If `w₁` is on the `u`-side and `w₂` is on the `v`-side of tree edge `(u, v)`,
then the unique path from `w₁` to `w₂` passes through both `u` and `v`. -/
theorem mem_path_of_opposite_sides {Node : Type*} {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    {u v : Node} (huv : T.Adj u v) {w₁ w₂ : Node}
    (h1 : ¬ onVSide hT u v w₁) (h2 : onVSide hT u v w₂) :
    u ∈ (hT.existsUnique_path w₁ w₂).choose.support ∧
    v ∈ (hT.existsUnique_path w₁ w₂).choose.support := by
  set p₁ := (hT.existsUnique_path u w₁).choose
  have hp₁ : p₁.IsPath := (hT.existsUnique_path u w₁).choose_spec.1
  set q₂ := (hT.existsUnique_path v w₂).choose
  have hq₂ : q₂.IsPath := (hT.existsUnique_path v w₂).choose_spec.1
  have hv_not_p₁ : v ∉ p₁.support := h1
  have hu_not_q₂ : u ∉ q₂.support := (onVSide_iff_not_swap hT huv w₂).mp h2
  have hdisj : ∀ z, z ∈ p₁.support → z ∈ q₂.support → False := by
    intro z hz₁ hz₂
    have hpz := hp₁.takeUntil hz₁
    have hqz := hq₂.takeUntil hz₂
    have hno_v : v ∉ (p₁.takeUntil z hz₁).support := fun hv =>
      hv_not_p₁ (_root_.SimpleGraph.Walk.support_takeUntil_subset_support p₁ hz₁ hv)
    have hno_u : u ∉ (q₂.takeUntil z hz₂).support := fun hu =>
      hu_not_q₂ (_root_.SimpleGraph.Walk.support_takeUntil_subset_support q₂ hz₂ hu)
    have hcons : (_root_.SimpleGraph.Walk.cons huv (q₂.takeUntil z hz₂)).IsPath := hqz.cons hno_u
    have heq := (hT.existsUnique_path u z).unique hpz hcons
    apply hno_v
    rw [heq]
    simp [_root_.SimpleGraph.Walk.start_mem_support]
  let r : T.Walk w₁ w₂ := p₁.reverse.append (_root_.SimpleGraph.Walk.cons huv q₂)
  have hr_path : r.IsPath := by
    rw [_root_.SimpleGraph.Walk.isPath_def]
    rw [_root_.SimpleGraph.Walk.support_append]
    simp only [_root_.SimpleGraph.Walk.support_cons, List.tail_cons]
    rw [List.nodup_append]
    refine ⟨hp₁.reverse.support_nodup, hq₂.support_nodup, ?_⟩
    intro z₁ hz₁ z₂ hz₂ heq
    subst heq
    rw [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
    exact hdisj z₁ hz₁ hz₂
  have heq_r : (hT.existsUnique_path w₁ w₂).choose = r :=
    (hT.existsUnique_path w₁ w₂).unique (hT.existsUnique_path w₁ w₂).choose_spec.1 hr_path
  rw [heq_r]
  refine ⟨?_, ?_⟩
  · rw [_root_.SimpleGraph.Walk.support_append]
    simp only [_root_.SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append]
    exact Or.inl (by rw [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse]; exact _root_.SimpleGraph.Walk.start_mem_support p₁)
  · rw [_root_.SimpleGraph.Walk.support_append]
    simp only [_root_.SimpleGraph.Walk.support_cons, List.tail_cons, List.mem_append]
    exact Or.inr (_root_.SimpleGraph.Walk.start_mem_support q₂)

/-- **Two-side vertex partition across a tree edge `(u, v)`**:
define `edgeSide td h` to be all graph vertices `x ∉ bag u ∩ bag v` occurring in
some bag on the `v`-side of `(u, v)`. -/
noncomputable def edgeSide {U : Type*} [Fintype U] [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ} (td : TreeDecomposition F t)
    (u v : td.Node) : Finset U :=
  Finset.univ.filter fun x : U =>
    x ∉ td.bag u ∩ td.bag v ∧ ∃ w : td.Node, onVSide td.isTree u v w ∧ x ∈ td.bag w

/-- `edgeSide td u v` and `edgeSide td v u` are disjoint, and together with
`bag u ∩ bag v` they partition `Finset.univ : Finset U`, with no `F`-edges
crossing between them. -/
theorem edgeSide_partition {U : Type*} [Fintype U] [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ} (td : TreeDecomposition F t)
    {u v : td.Node} (huv : td.tree.Adj u v) :
    let S := td.bag u ∩ td.bag v
    let A_v := edgeSide td u v
    let A_u := edgeSide td v u
    Disjoint A_v A_u
    ∧ Disjoint S A_v
    ∧ Disjoint S A_u
    ∧ S ∪ A_v ∪ A_u = Finset.univ
    ∧ (∀ x ∈ A_v, ∀ y ∈ A_u, ¬ F.Adj x y) := by
  classical
  intro S A_v A_u
  have hdisj_vu : Disjoint A_v A_u := by
    rw [Finset.disjoint_left]
    intro x hxv hxu
    obtain ⟨hnotS, w₂, hw₂, hxw₂⟩ := (Finset.mem_filter.mp hxv).2
    obtain ⟨_, w₁, hw₁, hxw₁⟩ := (Finset.mem_filter.mp hxu).2
    have hw₁' : ¬ onVSide td.isTree u v w₁ := fun h =>
      (onVSide_iff_not_swap td.isTree huv w₁).mp h hw₁
    have hmem := mem_path_of_opposite_sides td.isTree huv hw₁' hw₂
    have hpath := (td.isTree.existsUnique_path w₁ w₂).choose_spec.1
    have hxu_bag : x ∈ td.bag u := td.vertex_connected x w₁ w₂ hxw₁ hxw₂ _ hpath u hmem.1
    have hxv_bag : x ∈ td.bag v := td.vertex_connected x w₁ w₂ hxw₁ hxw₂ _ hpath v hmem.2
    exact hnotS (Finset.mem_inter.mpr ⟨hxu_bag, hxv_bag⟩)
  have hdisj_Sv : Disjoint S A_v := by
    rw [Finset.disjoint_left]
    intro x hxS hxv
    exact (Finset.mem_filter.mp hxv).2.1 hxS
  have hdisj_Su : Disjoint S A_u := by
    rw [Finset.disjoint_left]
    intro x hxS hxu
    have hS' : td.bag v ∩ td.bag u = S := Finset.inter_comm _ _
    exact (Finset.mem_filter.mp hxu).2.1 (hS'.symm ▸ hxS)
  have hcover : S ∪ A_v ∪ A_u = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inl hxS)
    · obtain ⟨w, hxw⟩ := td.vertex_nonempty x
      by_cases hw : onVSide td.isTree u v w
      · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS, w, hw, hxw⟩))
      · have hw' : onVSide td.isTree v u w := by
          by_contra hnot
          exact hw ((onVSide_iff_not_swap td.isTree huv w).mpr hnot)
        have hnotS' : x ∉ td.bag v ∩ td.bag u := by
          rwa [Finset.inter_comm]
        exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hnotS', w, hw', hxw⟩)
  have hno_cross : ∀ x ∈ A_v, ∀ y ∈ A_u, ¬ F.Adj x y := by
    intro x hxv y hyu hxy
    obtain ⟨w, hxw, hyw⟩ := td.edge_covered hxy
    by_cases hw : onVSide td.isTree u v w
    · -- `y` is in `bag w` on `v`-side AND in `A_u`!
      have hyS : y ∉ S := fun hs => Finset.disjoint_left.mp hdisj_Su hs hyu
      have hyv : y ∈ A_v := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyS, w, hw, hyw⟩
      exact Finset.disjoint_left.mp hdisj_vu hyv hyu
    · have hw' : onVSide td.isTree v u w := by
        by_contra hnot
        exact hw ((onVSide_iff_not_swap td.isTree huv w).mpr hnot)
      have hxS' : x ∉ td.bag v ∩ td.bag u := by
        rw [Finset.inter_comm]
        exact (Finset.mem_filter.mp hxv).2.1
      have hxu : x ∈ A_u := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxS', w, hw', hxw⟩
      exact Finset.disjoint_left.mp hdisj_vu hxv hxu
  exact ⟨hdisj_vu, hdisj_Sv, hdisj_Su, hcover, hno_cross⟩

/-- Helper predicate: every step along a walk is oriented forward by `dir`. -/
private def IsDirectedWalk {Node : Type*} {T : _root_.SimpleGraph Node}
    (dir : ∀ u v : Node, T.Adj u v → Bool) : ∀ {a b : Node}, T.Walk a b → Prop
  | _, _, .nil => True
  | _, _, .cons h q => dir _ _ h = true ∧ IsDirectedWalk dir q

private theorem isDirectedWalk_concat {Node : Type*} {T : _root_.SimpleGraph Node}
    {dir : ∀ u v : Node, T.Adj u v → Bool}
    {a b c : Node} {p : T.Walk a b} {hbc : T.Adj b c}
    (hp : IsDirectedWalk dir p) (hdir : dir b c hbc = true) :
    IsDirectedWalk dir (p.concat hbc) := by
  induction p with
  | nil => exact ⟨hdir, trivial⟩
  | cons h q ih => exact ⟨hp.1, ih hp.2 hdir⟩

private theorem isDirectedWalk_concat_last {Node : Type*} {T : _root_.SimpleGraph Node}
    {dir : ∀ u v : Node, T.Adj u v → Bool}
    {a b c : Node} {r : T.Walk a b} {hbc : T.Adj b c}
    (hr : IsDirectedWalk dir (r.concat hbc)) :
    dir b c hbc = true := by
  induction r with
  | nil => exact hr.1
  | cons _ _ ih => exact ih hr.2

private theorem isDirectedWalk_reverse_fst {Node : Type*} {T : _root_.SimpleGraph Node}
    {dir : ∀ u v : Node, T.Adj u v → Bool}
    {a b w : Node} {p : T.Walk a b} {hbw : T.Adj b w} {q : T.Walk w a}
    (hp : IsDirectedWalk dir p)
    (hrev : p.reverse = _root_.SimpleGraph.Walk.cons hbw q) :
    dir w b hbw.symm = true := by
  have h1 : p = q.reverse.concat hbw.symm := by
    have hr := congrArg _root_.SimpleGraph.Walk.reverse hrev
    rw [_root_.SimpleGraph.Walk.reverse_reverse, _root_.SimpleGraph.Walk.reverse_cons] at hr
    exact hr
  rw [h1] at hp
  exact isDirectedWalk_concat_last hp

/-- **Sink existence in any oriented finite tree**:
if every edge `u ~ v` of a finite tree is given a unique direction (`dir u v h = !(dir v u h.symm)`),
there exists a sink node `v*` with no outgoing edges (`∀ u h, dir v* u h = false`). -/
theorem exists_sink_of_tree_orientation {Node : Type*} [Fintype Node] [DecidableEq Node]
    {T : _root_.SimpleGraph Node} (hT : T.IsTree)
    (dir : ∀ u v : Node, T.Adj u v → Bool)
    (hanti : ∀ u v (h : T.Adj u v), dir u v h = !(dir v u h.symm)) :
    ∃ v : Node, ∀ u (h : T.Adj v u), dir v u h = false := by
  classical
  have hstep : ∀ (n : ℕ) (s v : Node) (p : T.Walk s v),
      p.IsPath → IsDirectedWalk dir p →
      p.length + n ≥ Fintype.card Node →
      ∃ sink : Node, ∀ u (h : T.Adj sink u), dir sink u h = false := by
    intro n
    induction n with
    | zero =>
      intro s v p hp _ hlen
      have hle : p.support.length ≤ Fintype.card Node :=
        hp.support_nodup.length_le_card
      rw [_root_.SimpleGraph.Walk.length_support] at hle
      omega
    | succ m ih =>
      intro s v p hp hdir hlen
      by_cases hsink : ∀ u (h : T.Adj v u), dir v u h = false
      · exact ⟨v, hsink⟩
      · push Not at hsink
        obtain ⟨u, hvu, hdir_vu⟩ := hsink
        have htrue : dir v u hvu = true := by
          cases hd : dir v u hvu
          · exact absurd hd hdir_vu
          · rfl
        have hu_not_mem : u ∉ p.support := by
          intro hu_mem
          have hrev_path : p.reverse.IsPath := hp.reverse
          have hu_rev : u ∈ p.reverse.support := by
            rw [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse]
            exact hu_mem
          cases hrev : p.reverse with
          | nil =>
            rw [hrev] at hu_rev
            simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hu_rev
            exact T.ne_of_adj hvu hu_rev.symm
          | @cons _ w _ hvw q_tail =>
            have hw_eq : w = u := by
              rw [hrev] at hrev_path hu_rev
              simp only [_root_.SimpleGraph.Walk.support_cons, List.mem_cons] at hu_rev
              rcases hu_rev with rfl | hu_tail
              · exact absurd rfl (T.ne_of_adj hvu)
              · by_contra hwu
                have hq_path : q_tail.IsPath := hrev_path.of_cons
                have hv_not_q : v ∉ q_tail.support := by
                  have hnd := hrev_path.support_nodup
                  rw [_root_.SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
                  exact hnd.1
                let q1 := q_tail.takeUntil u hu_tail
                have hq1_path : q1.IsPath := hq_path.takeUntil hu_tail
                have hv_not_q1 : v ∉ q1.support := fun hv =>
                  hv_not_q (_root_.SimpleGraph.Walk.support_takeUntil_subset_support q_tail hu_tail hv)
                have hp1 : (_root_.SimpleGraph.Walk.cons hvu _root_.SimpleGraph.Walk.nil).IsPath := by
                  simp [_root_.SimpleGraph.Walk.isPath_def, T.ne_of_adj hvu]
                have hp2 : (_root_.SimpleGraph.Walk.cons hvw q1).IsPath := hq1_path.cons hv_not_q1
                have heq := (hT.existsUnique_path v u).unique hp1 hp2
                have hlen_eq := congrArg _root_.SimpleGraph.Walk.length heq
                simp only [_root_.SimpleGraph.Walk.length_cons, _root_.SimpleGraph.Walk.length_nil] at hlen_eq
                have hq1_nil : q1.length = 0 := by omega
                cases hq1_eq : q1 with
                | nil => exact hwu rfl
                | cons _ _ => rw [hq1_eq] at hq1_nil; simp at hq1_nil
            subst hw_eq
            have hdir_uv : dir w v hvw.symm = true := isDirectedWalk_reverse_fst hdir hrev
            have hcontra := hanti v w hvu
            rw [htrue, hdir_uv] at hcontra
            simp at hcontra
        exact ih s u (p.concat hvu) (hp.concat hu_not_mem hvu)
          (isDirectedWalk_concat hdir htrue)
          (by rw [_root_.SimpleGraph.Walk.length_concat]; omega)
  obtain ⟨v₀⟩ := hT.connected.nonempty
  exact hstep (Fintype.card Node) v₀ v₀ _root_.SimpleGraph.Walk.nil
    _root_.SimpleGraph.Walk.IsPath.nil trivial (by simp)

/-- **Outer-side disjoint partition around any node `v*` of a tree decomposition**:
`Finset.univ` is the disjoint union of `B = bag v*` and the outer sides
`edgeSide td v* u` over all tree neighbors `u` of `v*`. -/
theorem outerSides_partition_around_node {U : Type*} [Fintype U] [DecidableEq U]
    {F : _root_.SimpleGraph U} {t : ℕ} (td : TreeDecomposition F t) (v₀ : td.Node) :
    let B := td.bag v₀
    let nbrs := td.tree.neighborFinset v₀
    (∀ u ∈ nbrs, Disjoint B (edgeSide td v₀ u))
    ∧ (∀ u₁ ∈ nbrs, ∀ u₂ ∈ nbrs, u₁ ≠ u₂ → Disjoint (edgeSide td v₀ u₁) (edgeSide td v₀ u₂))
    ∧ (B ∪ nbrs.biUnion (fun u => edgeSide td v₀ u) = Finset.univ)
    ∧ (∀ u ∈ nbrs, ∀ x ∈ edgeSide td v₀ u, ∀ y : U, F.Adj x y →
        y ∈ edgeSide td v₀ u ∨ y ∈ B ∩ td.bag u) := by
  classical
  intro B nbrs
  have hdisj_B : ∀ u ∈ nbrs, Disjoint B (edgeSide td v₀ u) := by
    intro u hu
    rw [Finset.disjoint_left]
    intro x hxB hxu
    obtain ⟨hnotS, w, hw, hxw⟩ := (Finset.mem_filter.mp hxu).2
    have hpath := (td.isTree.existsUnique_path v₀ w).choose_spec.1
    have hxu_bag : x ∈ td.bag u := td.vertex_connected x v₀ w hxB hxw _ hpath u hw
    exact hnotS (Finset.mem_inter.mpr ⟨hxB, hxu_bag⟩)
  have hdisj_sides : ∀ u₁ ∈ nbrs, ∀ u₂ ∈ nbrs, u₁ ≠ u₂ →
      Disjoint (edgeSide td v₀ u₁) (edgeSide td v₀ u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    have h1 : td.tree.Adj v₀ u₁ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu₁
    have h2 : td.tree.Adj v₀ u₂ := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu₂
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨hnotS1, w₁, hw₁, hxw₁⟩ := (Finset.mem_filter.mp hx1).2
    obtain ⟨_, w₂, hw₂, hxw₂⟩ := (Finset.mem_filter.mp hx2).2
    have hw₂_not : ¬ onVSide td.isTree v₀ u₁ w₂ := by
      intro hw₂_u1
      set p := (td.isTree.existsUnique_path v₀ w₂).choose
      have hp : p.IsPath := (td.isTree.existsUnique_path v₀ w₂).choose_spec.1
      have heq1 := td.isTree.isAcyclic.eq_snd_of_adj_start hp h1 hw₂_u1
      have heq2 := td.isTree.isAcyclic.eq_snd_of_adj_start hp h2 hw₂
      exact hne (heq1.trans heq2.symm)
    have hmem := mem_path_of_opposite_sides td.isTree h1 hw₂_not hw₁
    have hpath := (td.isTree.existsUnique_path w₂ w₁).choose_spec.1
    have hxB : x ∈ td.bag v₀ := td.vertex_connected x w₂ w₁ hxw₂ hxw₁ _ hpath v₀ hmem.1
    have hxu₁ : x ∈ td.bag u₁ := td.vertex_connected x w₂ w₁ hxw₂ hxw₁ _ hpath u₁ hmem.2
    exact hnotS1 (Finset.mem_inter.mpr ⟨hxB, hxu₁⟩)
  have hcover : B ∪ nbrs.biUnion (fun u => edgeSide td v₀ u) = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, iff_true]
    by_cases hxB : x ∈ B
    · exact Or.inl hxB
    · right
      obtain ⟨w, hxw⟩ := td.vertex_nonempty x
      set p := (td.isTree.existsUnique_path v₀ w).choose with hp_def
      cases hp : p with
      | nil => exact absurd hxw hxB
      | @cons _ u _ hvu q =>
        refine ⟨u, (_root_.SimpleGraph.mem_neighborFinset _ _ _).mpr hvu, ?_⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, fun h => hxB (Finset.mem_inter.mp h).1, w, ?_, hxw⟩
        unfold onVSide
        rw [← hp_def, hp]
        simp [_root_.SimpleGraph.Walk.start_mem_support]
  have hnbr : ∀ u ∈ nbrs, ∀ x ∈ edgeSide td v₀ u, ∀ y : U, F.Adj x y →
      y ∈ edgeSide td v₀ u ∨ y ∈ B ∩ td.bag u := by
    intro u hu x hx y hxy
    have hvu : td.tree.Adj v₀ u := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu
    have hpart := edgeSide_partition td hvu
    have hy_mem : y ∈ (B ∩ td.bag u) ∪ edgeSide td v₀ u ∪ edgeSide td u v₀ := by
      rw [hpart.2.2.2.1]; exact Finset.mem_univ y
    simp only [Finset.mem_union] at hy_mem
    rcases hy_mem with (hyS | hyA) | hyOther
    · exact Or.inr hyS
    · exact Or.inl hyA
    · exact absurd hxy (hpart.2.2.2.2 x hx y hyOther)
  exact ⟨hdisj_B, hdisj_sides, hcover, hnbr⟩

end TreeDecompositions

/-! ## §3. `f133` Choice Systems, Template `T_t`, Positive Witness & Extraction
(`f133` Lemmas 3.3 & 4.1) -/

section F133ChoiceSystem

/-- **Simultaneous Choice System (`f133` Definition 1.1)**:
`t` finite domains `Dom i` with pair-label sets `Label hij` (`i < j`) and
projection maps `projLeft hij : Dom i → Label hij`, `projRight hij : Dom j → Label hij`. -/
structure ChoiceSystem (t : ℕ) where
  Dom : Fin t → Type
  [domFintype : ∀ i, Fintype (Dom i)]
  [domDecEq : ∀ i, DecidableEq (Dom i)]
  Label : ∀ {i j : Fin t}, i < j → Type
  [labelFintype : ∀ {i j} (h : i < j), Fintype (Label h)]
  [labelDecEq : ∀ {i j} (h : i < j), DecidableEq (Label h)]
  projLeft : ∀ {i j : Fin t} (h : i < j), Dom i → Label h
  projRight : ∀ {i j : Fin t} (h : i < j), Dom j → Label h

attribute [instance] ChoiceSystem.domFintype ChoiceSystem.domDecEq
  ChoiceSystem.labelFintype ChoiceSystem.labelDecEq

/-- A **successful choice** picks one element per domain agreeing on every pair label. -/
def ChoiceSystem.HasChoice {t : ℕ} (cs : ChoiceSystem t) : Prop :=
  ∃ d : ∀ i : Fin t, cs.Dom i,
    ∀ {i j : Fin t} (h : i < j), cs.projLeft h (d i) = cs.projRight h (d j)

/-- Vertex type of the `f133` template `T_t` (`f133` Definition 2.1):
`t` main vertices `main i` plus one helper `helper i j ℓ` for every `i < j` and `ℓ ∉ {i, j}`. -/
inductive TemplateVertex (t : ℕ) : Type where
  | main (i : Fin t)
  | helper (i j ℓ : Fin t) (hij : i < j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
  deriving DecidableEq

noncomputable instance instFintypeTemplateVertex (t : ℕ) : Fintype (TemplateVertex t) := by
  let S := Fin t ⊕ {p : Fin t × Fin t × Fin t // p.1 < p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1}
  refine Fintype.ofEquiv S
    { toFun := fun s => match s with
        | Sum.inl i => .main i
        | Sum.inr ⟨⟨i, j, ℓ⟩, h1, h2, h3⟩ => .helper i j ℓ h1 h2 h3
      invFun := fun v => match v with
        | .main i => Sum.inl i
        | .helper i j ℓ h1 h2 h3 => Sum.inr ⟨⟨i, j, ℓ⟩, h1, h2, h3⟩
      left_inv := fun s => by rcases s with i | ⟨⟨i, j, ℓ⟩, h1, h2, h3⟩ <;> rfl
      right_inv := fun v => by cases v <;> rfl }

/-- **The `f133` template graph `T_t`**:
main vertices form a clique; each helper `helper i j ℓ` is adjacent precisely to
`main i`, `main j`, and `main ℓ`. -/
def f133Template (t : ℕ) : _root_.SimpleGraph (TemplateVertex t) where
  Adj u v :=
    match u, v with
    | .main i, .main j => i ≠ j
    | .helper i j ℓ _ _ _, .main m => m = i ∨ m = j ∨ m = ℓ
    | .main m, .helper i j ℓ _ _ _ => m = i ∨ m = j ∨ m = ℓ
    | .helper _ _ _ _ _ _, .helper _ _ _ _ _ _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp_all [ne_comm]⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp_all⟩

instance instDecidableRelF133Template (t : ℕ) : DecidableRel (f133Template t).Adj := by
  intro u v
  cases u <;> cases v <;> dsimp [f133Template] <;> infer_instance

/-- For `t ≥ 3`, `f133Template t` is connected (every helper reaches `main i`, and
all main vertices form a clique). -/
theorem f133Template_connected {t : ℕ} (ht : 3 ≤ t) : (f133Template t).Connected := by
  have h0 : 0 < t := by omega
  let m0 : TemplateVertex t := .main ⟨0, h0⟩
  have hreach_m0 : ∀ v : TemplateVertex t, (f133Template t).Reachable v m0 := by
    intro v
    cases v with
    | main i =>
      by_cases hi : i = ⟨0, h0⟩
      · subst hi; exact _root_.SimpleGraph.Reachable.refl _
      · exact _root_.SimpleGraph.Adj.reachable (show i ≠ ⟨0, h0⟩ from hi)
    | helper i j ℓ hij hℓi hℓj =>
      have hhi : (f133Template t).Adj (.helper i j ℓ hij hℓi hℓj) (.main i) := Or.inl rfl
      by_cases hi : i = ⟨0, h0⟩
      · subst hi; exact _root_.SimpleGraph.Adj.reachable hhi
      · exact (_root_.SimpleGraph.Adj.reachable hhi).trans
          (_root_.SimpleGraph.Adj.reachable (show i ≠ ⟨0, h0⟩ from hi))
  exact @_root_.SimpleGraph.Connected.mk _ _
    (fun u v => (hreach_m0 u).trans (hreach_m0 v).symm) ⟨m0⟩

/-- Vertex type of the `f133` base graph `G(cs)`. -/
inductive BaseVertex {t : ℕ} (cs : ChoiceSystem t) : Type where
  | main (i : Fin t) (d : cs.Dom i)
  | helper (i j ℓ : Fin t) (hij : i < j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j) (q : cs.Label hij)

noncomputable instance instDecidableEqBaseVertex {t : ℕ} (cs : ChoiceSystem t) :
    DecidableEq (BaseVertex cs) := Classical.decEq _

noncomputable instance instFintypeBaseVertex {t : ℕ} (cs : ChoiceSystem t) :
    Fintype (BaseVertex cs) := by
  let S := ((i : Fin t) × cs.Dom i) ⊕
    ((p : {p : Fin t × Fin t × Fin t // p.1 < p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1}) ×
      cs.Label p.2.1)
  refine Fintype.ofEquiv S
    { toFun := fun s => match s with
        | Sum.inl ⟨i, d⟩ => .main i d
        | Sum.inr ⟨⟨⟨i, j, ℓ⟩, h1, h2, h3⟩, q⟩ => .helper i j ℓ h1 h2 h3 q
      invFun := fun v => match v with
        | .main i d => Sum.inl ⟨i, d⟩
        | .helper i j ℓ h1 h2 h3 q => Sum.inr ⟨⟨⟨i, j, ℓ⟩, h1, h2, h3⟩, q⟩
      left_inv := fun s => by rcases s with ⟨i, d⟩ | ⟨⟨⟨i, j, ℓ⟩, h1, h2, h3⟩, q⟩ <;> rfl
      right_inv := fun v => by cases v <;> rfl }

/-- Template type projection `τ : BaseVertex cs → TemplateVertex t`. -/
def baseType {t : ℕ} {cs : ChoiceSystem t} : BaseVertex cs → TemplateVertex t
  | .main i _ => .main i
  | .helper i j ℓ hij hℓi hℓj _ => .helper i j ℓ hij hℓi hℓj

/-- **The `f133` base graph `G(cs)`** (`f133` Section 3):
- `(main i d) ~ (main j e)` iff their shared pair-label agrees;
- `(helper i j ℓ q) ~ (main i d)` iff `q = projLeft hij d`;
- `(helper i j ℓ q) ~ (main j e)` iff `q = projRight hij e`;
- `(helper i j ℓ q) ~ (main ℓ f)` unrestricted. -/
def choiceBaseGraph {t : ℕ} (cs : ChoiceSystem t) : _root_.SimpleGraph (BaseVertex cs) where
  Adj u v :=
    match u, v with
    | .main i d, .main j e =>
        (∃ h : i < j, cs.projLeft h d = cs.projRight h e) ∨
        (∃ h : j < i, cs.projLeft h e = cs.projRight h d)
    | .helper i j ℓ hij _ _ q, .main m f =>
        (∃ hm : m = i, q = cs.projLeft hij (hm ▸ f)) ∨
        (∃ hm : m = j, q = cs.projRight hij (hm ▸ f)) ∨
        m = ℓ
    | .main m f, .helper i j ℓ hij _ _ q =>
        (∃ hm : m = i, q = cs.projLeft hij (hm ▸ f)) ∨
        (∃ hm : m = j, q = cs.projRight hij (hm ▸ f)) ∨
        m = ℓ
    | .helper _ _ _ _ _ _ _, .helper _ _ _ _ _ _ _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> dsimp at h ⊢
    · exact h.symm
    · exact h
    · exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> dsimp at h
    · rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩ <;> exact lt_irrefl _ hlt⟩

/-- The type homomorphism `τ : choiceBaseGraph cs →g f133Template t`. -/
def choiceTypeHom {t : ℕ} (cs : ChoiceSystem t) :
    choiceBaseGraph cs →g f133Template t where
  toFun := baseType
  map_rel' := by
    intro u v h
    cases u <;> cases v <;> dsimp [baseType, f133Template, choiceBaseGraph] at h ⊢
    · rcases h with ⟨hlt, _⟩ | ⟨hlt, _⟩
      · exact ne_of_lt hlt
      · exact ne_of_gt hlt
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)

/-- Single-defect parity vector `e_{main 0} : TemplateVertex t → ZMod 2`. -/
def mainZeroParity {t : ℕ} (ht : 0 < t) : TemplateVertex t → ZMod 2 :=
  fun v => if v = TemplateVertex.main ⟨0, ht⟩ then 1 else 0

/-- Homogeneous parity lift `X₀(cs)` (`b = 0`). -/
noncomputable abbrev choiceLiftZero {t : ℕ} (cs : ChoiceSystem t) :=
  parityLiftTemplateGraph (f133Template t) (choiceBaseGraph cs) (choiceTypeHom cs) 0

/-- Twisted parity lift `X⋆(cs)` (`b = e_{main 0}`). -/
noncomputable abbrev choiceLiftStar {t : ℕ} (cs : ChoiceSystem t) (ht : 0 < t) :=
  parityLiftTemplateGraph (f133Template t) (choiceBaseGraph cs) (choiceTypeHom cs)
    (mainZeroParity ht)

/-- For `t ≥ 2` every vertex of the template `T_t` has a neighbour. -/
theorem f133Template_degree_pos {t : ℕ} (ht : 2 ≤ t) (v : TemplateVertex t) :
    1 ≤ (f133Template t).degree v := by
  rw [Nat.succ_le_iff, _root_.SimpleGraph.degree_pos_iff_exists_adj]
  cases v with
  | main i =>
    by_cases hi : i = ⟨0, by omega⟩
    · exact ⟨.main ⟨1, by omega⟩, show i ≠ ⟨1, by omega⟩ by
        rw [hi]; simp [Fin.ext_iff]⟩
    · exact ⟨.main ⟨0, by omega⟩, show i ≠ ⟨0, by omega⟩ from hi⟩
  | helper i j ℓ hij hℓi hℓj =>
    exact ⟨.main i, show i = i ∨ i = j ∨ i = ℓ from Or.inl rfl⟩

/-- Each template type has at most `N` base vertices above it when every domain and
every label set has at most `N` elements. -/
theorem card_baseType_fiber_le {t : ℕ} (cs : ChoiceSystem t) (N : ℕ)
    (hDom : ∀ i : Fin t, Fintype.card (cs.Dom i) ≤ N)
    (hLab : ∀ {i j : Fin t} (h : i < j), Fintype.card (cs.Label h) ≤ N)
    (v : TemplateVertex t) :
    (Finset.univ.filter fun u : BaseVertex cs => baseType u = v).card ≤ N := by
  classical
  cases v with
  | main i =>
    have hsub : (Finset.univ.filter fun u : BaseVertex cs => baseType u = .main i)
        ⊆ Finset.univ.image (fun d : cs.Dom i => BaseVertex.main i d) := by
      intro u hu
      have h := (Finset.mem_filter.mp hu).2
      cases u with
      | main i' d =>
        simp only [baseType, TemplateVertex.main.injEq] at h
        subst h
        exact Finset.mem_image_of_mem _ (Finset.mem_univ d)
      | helper i' j' ℓ' hij' hℓi' hℓj' q => simp [baseType] at h
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hDom i))
  | helper i j ℓ hij hℓi hℓj =>
    have hsub : (Finset.univ.filter fun u : BaseVertex cs => baseType u = .helper i j ℓ hij hℓi hℓj)
        ⊆ Finset.univ.image
            (fun q : cs.Label hij => BaseVertex.helper i j ℓ hij hℓi hℓj q) := by
      intro u hu
      have h := (Finset.mem_filter.mp hu).2
      cases u with
      | main i' d => simp [baseType] at h
      | helper i' j' ℓ' hij' hℓi' hℓj' q =>
        simp only [baseType, TemplateVertex.helper.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Finset.mem_image_of_mem _ (Finset.mem_univ q)
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by rw [Finset.card_univ]; exact hLab hij))

/-- The **fibre mass** of the template `T_t`: `M_t = ∑ v, 2 ^ (deg v - 1)`, the number of
lift vertices above one base vertex of each type. -/
noncomputable def f133FiberMass (t : ℕ) : ℕ :=
  ∑ v : TemplateVertex t, 2 ^ ((f133Template t).degree v - 1)

/-- **Equal order** (`f133` Theorem 1.2): for `t ≥ 2` the lifts `X₀(cs)` and `X⋆(cs)` have
the same number of vertices.  (At `t = 1` the template is a single isolated vertex and
the twisted lift is empty.) -/
theorem card_choiceLift_eq {t : ℕ} (ht : 2 ≤ t) (cs : ChoiceSystem t) :
    Fintype.card ((u : BaseVertex cs) × ParityTag (f133Template t) 0 (choiceTypeHom cs u))
      = Fintype.card ((u : BaseVertex cs) ×
          ParityTag (f133Template t) (mainZeroParity (by omega)) (choiceTypeHom cs u)) :=
  card_parityLiftTemplateVertex_eq (f133Template t) (choiceTypeHom cs) 0
    (mainZeroParity (by omega)) fun _ => f133Template_degree_pos ht _

/-- **Order bound** (`f133` Theorem 1.2): if every domain and every label set has at
most `A` elements, each lift has at most `A * M_t` vertices. -/
theorem card_choiceLift_le {t : ℕ} (ht : 2 ≤ t) (cs : ChoiceSystem t)
    (b : TemplateVertex t → ZMod 2) (A : ℕ)
    (hDom : ∀ i : Fin t, Fintype.card (cs.Dom i) ≤ A)
    (hLab : ∀ {i j : Fin t} (h : i < j), Fintype.card (cs.Label h) ≤ A) :
    Fintype.card ((u : BaseVertex cs) × ParityTag (f133Template t) b (choiceTypeHom cs u))
      ≤ A * f133FiberMass t :=
  card_parityLiftTemplateVertex_le (f133Template t) (choiceTypeHom cs) b
    (fun _ => f133Template_degree_pos ht _) A
    (fun v => card_baseType_fiber_le cs A hDom (fun h => hLab h) v)

/-- **`f133` Lemma 3.3 (Choice supplies witness)**:
if `cs` has a successful choice, then `homCount (f133Template t) (choiceLiftStar cs) < homCount (f133Template t) (choiceLiftZero cs)`. -/
theorem hasChoice_imp_homCount_template_gt {t : ℕ} (ht : 0 < t) (cs : ChoiceSystem t)
    (hchoice : cs.HasChoice) :
    homCount (f133Template t) (choiceLiftStar cs ht)
      < homCount (f133Template t) (choiceLiftZero cs) := by
  classical
  obtain ⟨d, hd⟩ := hchoice
  rw [homCount_parityLift_lt_iff_dualCert]
  let φ : f133Template t →g choiceBaseGraph cs :=
    { toFun := fun v => match v with
        | .main i => .main i (d i)
        | .helper i j ℓ hij hℓi hℓj => .helper i j ℓ hij hℓi hℓj (cs.projLeft hij (d i))
      map_rel' := by
        intro u v huv
        cases u with
        | main i =>
          cases v with
          | main j =>
            dsimp [f133Template] at huv
            dsimp [choiceBaseGraph]
            rcases lt_or_gt_of_ne huv with hlt | hgt
            · exact Or.inl ⟨hlt, hd hlt⟩
            · exact Or.inr ⟨hgt, hd hgt⟩
          | helper i' j' ℓ' hij' hℓi' hℓj' =>
            dsimp [f133Template] at huv
            dsimp [choiceBaseGraph]
            rcases huv with rfl | rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, hd hij'⟩)
            · exact Or.inr (Or.inr rfl)
        | helper i j ℓ hij hℓi hℓj =>
          cases v with
          | main m =>
            dsimp [f133Template] at huv
            dsimp [choiceBaseGraph]
            rcases huv with rfl | rfl | rfl
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr (Or.inl ⟨rfl, hd hij⟩)
            · exact Or.inr (Or.inr rfl)
          | helper _ _ _ _ _ _ => exact huv }
  have hτφ : ∀ x : TemplateVertex t, choiceTypeHom cs (φ x) = x := by
    intro x; cases x <;> rfl
  refine ⟨φ, fun _ => 1, fun _ _ => 1, ⟨fun _ _ => rfl, fun x a' => ?_⟩, ?_⟩
  · have hfilt : Finset.univ.filter
        (fun y : TemplateVertex t => (f133Template t).Adj x y ∧ choiceTypeHom cs (φ y) = a'.1)
        = {a'.1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hτφ, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro rfl
        have hax : choiceTypeHom cs (φ x) = x := hτφ x
        have ha2 : (f133Template t).Adj (choiceTypeHom cs (φ x)) a'.1 := a'.2
        rw [hax] at ha2
        exact ⟨ha2, rfl⟩
    rw [hfilt, Finset.sum_singleton]
  · rw [Finset.sum_eq_single (TemplateVertex.main ⟨0, ht⟩)]
    · simp [hτφ, mainZeroParity]
    · intro x _ hx
      simp [hτφ, mainZeroParity, hx]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper extracting the domain element of a `BaseVertex` known to have type `main i`. -/
private def extractDom {t : ℕ} {cs : ChoiceSystem t} (v : BaseVertex cs) (i : Fin t)
    (h : baseType v = TemplateVertex.main i) : cs.Dom i :=
  match v, h with
  | .main _ d, h => (TemplateVertex.main.inj h) ▸ d

/-- Helper extracting the label of a `BaseVertex` known to have type `helper i j ℓ`. -/
private def extractLabel {t : ℕ} {cs : ChoiceSystem t} (v : BaseVertex cs)
    (i j ℓ : Fin t) (hij : i < j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    (h : baseType v = TemplateVertex.helper i j ℓ hij hℓi hℓj) : cs.Label hij :=
  match v, h with
  | .helper _ _ _ _ _ _ q, h => by
    have ⟨hi, hj, _⟩ := TemplateVertex.helper.inj h
    subst hi; subst hj; exact q

private theorem adj_main_main_proj {t : ℕ} {cs : ChoiceSystem t}
    {u v : BaseVertex cs} (hadj : (choiceBaseGraph cs).Adj u v)
    {i j : Fin t} (hij : i < j)
    (hu : baseType u = .main i) (hv : baseType v = .main j) :
    cs.projLeft hij (extractDom u i hu) = cs.projRight hij (extractDom v j hv) := by
  cases u with
  | helper _ _ _ _ _ _ _ => cases hu
  | main i' d =>
    cases v with
    | helper _ _ _ _ _ _ _ => cases hv
    | main j' e =>
      have hi : i' = i := TemplateVertex.main.inj hu
      have hj : j' = j := TemplateVertex.main.inj hv
      subst hi; subst hj
      rcases hadj with ⟨h1, heq⟩ | ⟨h2, _⟩
      · simpa [extractDom] using heq
      · exact absurd (lt_trans hij h2) (lt_irrefl _)

private theorem adj_helper_main_left {t : ℕ} {cs : ChoiceSystem t}
    {w u : BaseVertex cs} (hadj : (choiceBaseGraph cs).Adj w u)
    {i j ℓ : Fin t} (hij : i < j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    (hw : baseType w = .helper i j ℓ hij hℓi hℓj) (hu : baseType u = .main i) :
    extractLabel w i j ℓ hij hℓi hℓj hw = cs.projLeft hij (extractDom u i hu) := by
  cases w with
  | main _ _ => cases hw
  | helper i' j' ℓ' hij' hℓi' hℓj' q =>
    cases u with
    | helper _ _ _ _ _ _ _ => cases hu
    | main m d =>
      obtain ⟨rfl, rfl, rfl⟩ := TemplateVertex.helper.inj hw
      have hm : m = i' := TemplateVertex.main.inj hu
      subst hm
      rcases hadj with ⟨_, hq⟩ | ⟨hji, _⟩ | hℓ
      · simpa [extractLabel, extractDom] using hq
      · exact absurd hji (ne_of_lt hij)
      · exact absurd hℓ.symm hℓi

private theorem adj_helper_main_right {t : ℕ} {cs : ChoiceSystem t}
    {w v : BaseVertex cs} (hadj : (choiceBaseGraph cs).Adj w v)
    {i j ℓ : Fin t} (hij : i < j) (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j)
    (hw : baseType w = .helper i j ℓ hij hℓi hℓj) (hv : baseType v = .main j) :
    extractLabel w i j ℓ hij hℓi hℓj hw = cs.projRight hij (extractDom v j hv) := by
  cases w with
  | main _ _ => cases hw
  | helper i' j' ℓ' hij' hℓi' hℓj' q =>
    cases v with
    | helper _ _ _ _ _ _ _ => cases hv
    | main m e =>
      obtain ⟨rfl, rfl, rfl⟩ := TemplateVertex.helper.inj hw
      have hm : m = j' := TemplateVertex.main.inj hv
      subst hm
      rcases hadj with ⟨hij_eq, _⟩ | ⟨_, hq⟩ | hℓ
      · exact absurd hij_eq (ne_of_gt hij)
      · simpa [extractLabel, extractDom] using hq
      · exact absurd hℓ.symm hℓj

/-- **`f133` Lemma 4.1 (Choice Extraction from Bounded-Bag Dual Certificate)**:
let `t ≥ 3` and let `F` have a tree decomposition with bags of size at most `t`.
If `(φ, s, r)` is a dual parity certificate for `choiceLiftStar cs`, then `cs`
admits a successful choice. -/
theorem choice_extraction_of_dualCert {t : ℕ} (ht : 3 ≤ t) (cs : ChoiceSystem t)
    {U : Type*} [Fintype U] [DecidableEq U]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj]
    (td₀ : TreeDecomposition F t)
    (φ : F →g choiceBaseGraph cs) (s : U → ZMod 2) (r : U → U → ZMod 2)
    (hcert : IsDualCert (f133Template t) F (fun x => choiceTypeHom cs (φ x)) s r)
    (hodd : (∑ x : U, s x * mainZeroParity (by omega : 0 < t) (choiceTypeHom cs (φ x))) = 1) :
    cs.HasChoice := by
  classical
  have ht0 : 0 < t := by omega
  let a : U → TemplateVertex t := fun x => choiceTypeHom cs (φ x)
  -- Step 0: Global mass of every template type is `1` (Equation (3.2))
  have hm0 : typeMass a s (.main ⟨0, ht0⟩) Finset.univ = 1 := by
    unfold typeMass
    rw [← hodd]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : a x = .main ⟨0, ht0⟩ <;> simp [mainZeroParity, a, h]
  have hm_all : ∀ u : TemplateVertex t, typeMass a s u Finset.univ = 1 :=
    typeMass_univ_eq_one_of_connected (f133Template t) (f133Template_connected ht) F hcert hm0
  -- Step 1: Reduce the tree decomposition so every edge separator has size ≤ t - 1
  obtain ⟨td, hred⟩ := td₀.exists_reduced
  -- Helper: on any separator `S` with `|S| ≤ t - 1`, some main type `i` is absent from `S`
  have hex_absent : ∀ S : Finset U, S.card ≤ t - 1 →
      ∃ i : Fin t, ∀ x ∈ S, a x ≠ .main i := by
    intro S hS
    by_contra hall
    push Not at hall
    -- Inject `Fin t` into `S`, contradicting `S.card ≤ t - 1`
    have hinj : Function.Injective (fun i : Fin t => (hall i).choose) := by
      intro i₁ i₂ heq
      dsimp only at heq
      have h1 := (hall i₁).choose_spec.2
      have h2 := (hall i₂).choose_spec.2
      rw [heq] at h1
      exact TemplateVertex.main.inj (h1.symm.trans h2)
    have hle : Fintype.card (Fin t) ≤ S.card := by
      calc Fintype.card (Fin t)
          = (Finset.univ.image (fun i : Fin t => (hall i).choose)).card :=
            (Finset.card_image_of_injective Finset.univ hinj).symm
        _ ≤ S.card := Finset.card_le_card fun x hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact (hall i).choose_spec.1
    rw [Fintype.card_fin] at hle
    omega
  -- Helper: for any tree edge `(u, v)`, any two absent main types have the same mass on `edgeSide td u v`
  have hside_eq : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (i j : Fin t),
      (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ .main i) →
      (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ .main j) →
      typeMass a s (.main i) (edgeSide td u v) = typeMass a s (.main j) (edgeSide td u v) := by
    intro u v huv i j hi hj
    by_cases hij : i = j
    · subst hij; rfl
    · have hpart := edgeSide_partition td huv
      have hadj_ij : (f133Template t).Adj (.main i) (.main j) := hij
      refine typeMass_eq_of_closed_uv (f133Template t) F hcert hadj_ij
        (edgeSide td u v) ?_ ?_
      · intro x hx _ y hxy hay
        have hy_mem : y ∈ (td.bag u ∩ td.bag v) ∪ edgeSide td u v ∪ edgeSide td v u := by
          rw [hpart.2.2.2.1]; exact Finset.mem_univ y
        simp only [Finset.mem_union] at hy_mem
        rcases hy_mem with (hyS | hyA) | hyOther
        · exact absurd hay (hj y hyS)
        · exact hyA
        · exact absurd hxy (hpart.2.2.2.2 x hx y hyOther)
      · intro y hy _ x hyx hax
        have hx_mem : x ∈ (td.bag u ∩ td.bag v) ∪ edgeSide td u v ∪ edgeSide td v u := by
          rw [hpart.2.2.2.1]; exact Finset.mem_univ x
        simp only [Finset.mem_union] at hx_mem
        rcases hx_mem with (hxS | hxA) | hxOther
        · exact absurd hax (hi x hxS)
        · exact hxA
        · exact absurd hyx (hpart.2.2.2.2 y hy x hxOther)
  -- Helper: mass on `edgeSide td u v` + mass on `edgeSide td v u` = 1 for any absent main type `i`
  have hside_sum : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (i : Fin t),
      (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ .main i) →
      typeMass a s (.main i) (edgeSide td u v) + typeMass a s (.main i) (edgeSide td v u) = 1 := by
    intro u v huv i hi
    have hpart := edgeSide_partition td huv
    have hS0 : typeMass a s (.main i) (td.bag u ∩ td.bag v) = 0 := by
      unfold typeMass
      refine Finset.sum_eq_zero fun x hx => ?_
      exact absurd (Finset.mem_filter.mp hx).2 (hi x (Finset.mem_filter.mp hx).1)
    have h1 := hm_all (.main i)
    rw [← hpart.2.2.2.1,
      typeMass_union_disjoint a s (.main i) (Finset.disjoint_union_left.mpr ⟨hpart.2.2.1, hpart.1⟩),
      typeMass_union_disjoint a s (.main i) hpart.2.1, hS0, zero_add] at h1
    exact h1
  -- Step 2: Orient every tree edge `(u, v)` toward the side of mass 1
  let dir : ∀ u v : td.Node, td.tree.Adj u v → Bool := fun u v huv =>
    let i := (hex_absent (td.bag u ∩ td.bag v) (td.reduced_sep_card_le hred huv)).choose
    decide (typeMass a s (.main i) (edgeSide td u v) = 1)
  have hdir_eq : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (i : Fin t),
      (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ .main i) →
      dir u v huv = decide (typeMass a s (.main i) (edgeSide td u v) = 1) := by
    intro u v huv i hi
    dsimp only [dir]
    have hi₀ := (hex_absent (td.bag u ∩ td.bag v) (td.reduced_sep_card_le hred huv)).choose_spec
    rw [hside_eq huv _ i hi₀ hi]
  have hanti : ∀ u v (h : td.tree.Adj u v), dir u v h = !(dir v u h.symm) := by
    intro u v huv
    obtain ⟨i, hi⟩ := hex_absent (td.bag u ∩ td.bag v) (td.reduced_sep_card_le hred huv)
    have hi' : ∀ x ∈ td.bag v ∩ td.bag u, a x ≠ .main i := by
      intro x hx; exact hi x (Finset.mem_inter.mpr (Finset.mem_inter.mp hx).symm)
    rw [hdir_eq huv i hi, hdir_eq huv.symm i hi']
    have hsum := hside_sum huv i hi
    rcases zmod2_eq_zero_or_one (typeMass a s (.main i) (edgeSide td u v)) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (typeMass a s (.main i) (edgeSide td v u)) with h2 | h2 <;>
      rw [h1, h2] at hsum ⊢
    · exact absurd hsum (by decide)
    · simp
    · simp
    · exact absurd hsum (by decide)
  -- Step 3: Pick a sink node `v*` with bag `B`
  obtain ⟨v₀, hv₀⟩ := exists_sink_of_tree_orientation td.isTree dir hanti
  let B := td.bag v₀
  let nbrs := td.tree.neighborFinset v₀
  have houter := outerSides_partition_around_node td v₀
  -- On every outer side `A_u`, every main type `ℓ` absent from `S_u = B ∩ bag u` has `m_ℓ(A_u) = 0`
  have houter_zero : ∀ u ∈ nbrs, ∀ ℓ : Fin t,
      (∀ x ∈ B ∩ td.bag u, a x ≠ .main ℓ) →
      typeMass a s (.main ℓ) (edgeSide td v₀ u) = 0 := by
    intro u hu ℓ hℓ
    have hvu : td.tree.Adj v₀ u := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu
    have hfalse := hv₀ u hvu
    rw [hdir_eq hvu ℓ hℓ, decide_eq_false_iff_not] at hfalse
    rcases zmod2_eq_zero_or_one (typeMass a s (.main ℓ) (edgeSide td v₀ u)) with hm | hm
    · exact hm
    · exact absurd hm hfalse
  -- Step 4: Every main type `i : Fin t` must appear in `B`.
  have hall_in_B : ∀ i : Fin t, ∃ x ∈ B, a x = .main i := by
    intro i
    by_contra hnot
    push Not at hnot
    have hB0 : typeMass a s (.main i) B = 0 := by
      unfold typeMass
      exact Finset.sum_eq_zero fun x hx =>
        absurd (Finset.mem_filter.mp hx).2 (hnot x (Finset.mem_filter.mp hx).1)
    have hsides0 : typeMass a s (.main i) (nbrs.biUnion (fun u => edgeSide td v₀ u)) = 0 := by
      unfold typeMass
      rw [Finset.filter_biUnion, Finset.sum_biUnion]
      · refine Finset.sum_eq_zero fun u hu => ?_
        exact houter_zero u hu i fun x hx => hnot x (Finset.mem_inter.mp hx).1
      · intro u₁ hu₁ u₂ hu₂ hne
        exact Finset.disjoint_filter_filter (houter.2.1 u₁ hu₁ u₂ hu₂ hne)
    have hdisj_all : Disjoint B (nbrs.biUnion (fun u => edgeSide td v₀ u)) :=
      Finset.disjoint_left.mpr fun x hxB hxU => by
        obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (houter.1 u hu) hxB hxu
    have h1 := hm_all (.main i)
    rw [← houter.2.2.1, typeMass_union_disjoint a s (.main i) hdisj_all, hB0, hsides0, add_zero] at h1
    exact zero_ne_one h1
  -- Since `|B| ≤ t` and all `t` main types appear in `B`, `B` consists of EXACTLY one vertex `rep i`
  -- of each main type `i`, and no helper vertices.
  let rep : Fin t → U := fun i => (hall_in_B i).choose
  have hrep_mem : ∀ i, rep i ∈ B := fun i => (hall_in_B i).choose_spec.1
  have hrep_type : ∀ i, a (rep i) = .main i := fun i => (hall_in_B i).choose_spec.2
  have hrep_inj : Function.Injective rep := by
    intro i₁ i₂ heq
    have h1 := hrep_type i₁
    have h2 := hrep_type i₂
    rw [heq] at h1
    exact TemplateVertex.main.inj (h1.symm.trans h2)
  have hB_eq : B = Finset.univ.image rep := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hrep_mem i
    · rw [Finset.card_image_of_injective _ hrep_inj, Finset.card_fin]
      exact td.bag_card_le v₀
  -- Every vertex in `B` is `rep i` for its unique main type `i`.
  have hB_only_rep : ∀ x ∈ B, ∃ i : Fin t, x = rep i := by
    intro x hx
    rw [hB_eq] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨i, rfl⟩
  -- Step 5: Extract the candidate tuple `d i := extractDom (φ (rep i)) i (hrep_type i)` and
  -- prove pairwise label compatibility by contradiction (global mismatch test `P(Y)`).
  let d : ∀ i : Fin t, cs.Dom i := fun i => extractDom (φ (rep i)) i (hrep_type i)
  refine ⟨d, fun {i j} hij => ?_⟩
  by_contra hmismatch
  let α : cs.Label hij := cs.projLeft hij (d i)
  -- Label predicates `p_i` and `p_j` (in `ZMod 2`)
  let pi : U → ZMod 2 := fun x =>
    if h : a x = .main i then
      if cs.projLeft hij (extractDom (φ x) i h) ≠ α then 1 else 0
    else 0
  let pj : U → ZMod 2 := fun x =>
    if h : a x = .main j then
      if cs.projRight hij (extractDom (φ x) j h) = α then 1 else 0
    else 0
  let P : Finset U → ZMod 2 := fun Y =>
    (∑ x ∈ Y.filter (fun x => a x = .main i), s x * pi x)
      + (∑ x ∈ Y.filter (fun x => a x = .main j), s x * pj x)
  have hP_union : ∀ {Y₁ Y₂ : Finset U}, Disjoint Y₁ Y₂ → P (Y₁ ∪ Y₂) = P Y₁ + P Y₂ := by
    intro Y₁ Y₂ hd
    dsimp only [P]
    rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd),
      Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hd)]
    ring
  -- `pi` and `pj` vanish on `B` (hence on every `S_u ⊆ B`).
  have hpi_B : ∀ x ∈ B, pi x = 0 := by
    intro x hx
    obtain ⟨m, rfl⟩ := hB_only_rep x hx
    by_cases hm : m = i
    · subst hm
      simp [pi, hrep_type m, α, d]
    · have hne : a (rep m) ≠ .main i := by
        rw [hrep_type m]; intro h; exact hm (TemplateVertex.main.inj h)
      simp [pi, hne]
  have hpj_B : ∀ x ∈ B, pj x = 0 := by
    intro x hx
    obtain ⟨m, rfl⟩ := hB_only_rep x hx
    by_cases hm : m = j
    · subst hm
      have hne_α : cs.projRight hij (d m) ≠ α := Ne.symm hmismatch
      simp [pj, hrep_type m, d, hne_α]
    · have hne : a (rep m) ≠ .main j := by
        rw [hrep_type m]; intro h; exact hm (TemplateVertex.main.inj h)
      simp [pj, hne]
  have hPB : P B = 0 := by
    dsimp only [P]
    have h1 : (∑ x ∈ B.filter (fun x => a x = .main i), s x * pi x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hpi_B x (Finset.mem_filter.mp hx).1, mul_zero]
    have h2 : (∑ x ∈ B.filter (fun x => a x = .main j), s x * pj x) = 0 :=
      Finset.sum_eq_zero fun x hx => by rw [hpj_B x (Finset.mem_filter.mp hx).1, mul_zero]
    rw [h1, h2, add_zero]
  -- On every `ij`-edge `(x, y)` of `F`, `pi x + pj y = 1`.
  have hij_sum_one : ∀ {x y : U}, F.Adj x y → a x = .main i → a y = .main j →
      pi x + pj y = 1 := by
    intro x y hxy hax hay
    have hmatch : cs.projLeft hij (extractDom (φ x) i hax)
        = cs.projRight hij (extractDom (φ y) j hay) :=
      adj_main_main_proj (φ.map_adj hxy) hij hax hay
    simp only [pi, pj, dite_eq_left hax, dite_eq_left hay, hmatch]
    by_cases hα : cs.projRight hij (extractDom (φ y) j hay) = α <;> simp [hα]
  -- Global mismatch identity (`f133` Equation (4.1)): `P Finset.univ = 1`.
  have hP_univ : P Finset.univ = 1 := by
    dsimp only [P]
    have h1 : (∑ x ∈ Finset.univ.filter (fun x => a x = .main i), s x * pi x)
        = ∑ x ∈ Finset.univ.filter (fun x => a x = .main i),
            ∑ y ∈ Finset.univ.filter (fun y => a y = .main j),
              if F.Adj x y then r x y * pi x else 0 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : a x = .main i := (Finset.mem_filter.mp hx).2
      rw [← hcert.2 x ⟨.main j, by change (f133Template t).Adj (a x) (.main j); rw [hax]; exact ne_of_lt hij⟩,
        Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [a, and_comm]
    have h2 : (∑ y ∈ Finset.univ.filter (fun y => a y = .main j), s y * pj y)
        = ∑ x ∈ Finset.univ.filter (fun x => a x = .main i),
            ∑ y ∈ Finset.univ.filter (fun y => a y = .main j),
              if F.Adj x y then r x y * pj y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hay : a y = .main j := (Finset.mem_filter.mp hy).2
      rw [← hcert.2 y ⟨.main i, by change (f133Template t).Adj (a y) (.main i); rw [hay]; exact ne_of_gt hij⟩,
        Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun x _ => by rw [hcert.1 y x])
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hcomb : (∑ x ∈ Finset.univ.filter (fun x => a x = .main i),
        ((∑ y ∈ Finset.univ.filter (fun y => a y = .main j), if F.Adj x y then r x y * pi x else 0) +
         (∑ y ∈ Finset.univ.filter (fun y => a y = .main j), if F.Adj x y then r x y * pj y else 0)))
        = typeMass a s (.main i) Finset.univ := by
      unfold typeMass
      refine Finset.sum_congr rfl fun x hx => ?_
      have hax : a x = .main i := (Finset.mem_filter.mp hx).2
      rw [← Finset.sum_add_distrib,
        ← hcert.2 x ⟨.main j, by change (f133Template t).Adj (a x) (.main j); rw [hax]; exact ne_of_lt hij⟩]
      have hterm : ∀ y ∈ Finset.univ.filter (fun y => a y = .main j),
          (if F.Adj x y then r x y * pi x else 0) + (if F.Adj x y then r x y * pj y else 0)
            = if F.Adj x y then r x y else 0 := by
        intro y hy
        have hay : a y = .main j := (Finset.mem_filter.mp hy).2
        by_cases hxy : F.Adj x y
        · simp only [ite_eq_left hxy, ← mul_add, hij_sum_one hxy hax hay, mul_one]
        · simp [hxy]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext y; simp [a, and_comm]
    rw [hcomb, hm_all (.main i)]
  -- Step 6: Show `P (edgeSide td v₀ u) = 0` for every outer side `u ∈ nbrs`.
  have hP_outer : ∀ u ∈ nbrs, P (edgeSide td v₀ u) = 0 := by
    intro u hu
    have hvu : td.tree.Adj v₀ u := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu
    let A := edgeSide td v₀ u
    let S := B ∩ td.bag u
    obtain ⟨ℓ, hℓ⟩ := hex_absent S (td.reduced_sep_card_le hred hvu)
    have hmℓ : typeMass a s (.main ℓ) A = 0 := houter_zero u hu ℓ hℓ
    -- Helper: neighbors of `x ∈ A` lie in `A ∪ S`
    have hnbr_A : ∀ x ∈ A, ∀ y : U, F.Adj x y → y ∈ A ∨ y ∈ S :=
      fun x hx y hxy => houter.2.2.2 u hu x hx y hxy
    have hdisj_AS : Disjoint A S :=
      (houter.1 u hu).symm.mono_right Finset.inter_subset_left
    -- Case split on whether `ℓ = i`, `ℓ = j`, or `ℓ ∉ {i, j}`
    by_cases hℓi : ℓ = i
    · -- Case 1: `ℓ = i` (no `i`-vertex in `S`!)
      subst hℓi
      dsimp only [P]
      have h1 : (∑ x ∈ A.filter (fun x => a x = .main ℓ), s x * pi x)
          = ∑ x ∈ A.filter (fun x => a x = .main ℓ),
              ∑ y ∈ (A ∪ S).filter (fun y => a y = .main j),
                if F.Adj x y then r x y * pi x else 0 := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
        have hax : a x = .main ℓ := (Finset.mem_filter.mp hx).2
        rw [← hcert.2 x ⟨.main j, by change (f133Template t).Adj (a x) (.main j); rw [hax]; exact ne_of_lt hij⟩,
          Finset.sum_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨hxy, hay⟩ => ⟨⟨hnbr_A x hxA y hxy, hay⟩, hxy⟩,
               fun ⟨⟨_, hay⟩, hxy⟩ => ⟨hxy, hay⟩⟩
      have h2 : (∑ y ∈ A.filter (fun y => a y = .main j), s y * pj y)
          = ∑ x ∈ A.filter (fun x => a x = .main ℓ),
              ∑ y ∈ (A ∪ S).filter (fun y => a y = .main j),
                if F.Adj x y then r x y * pj y else 0 := by
        have hsum_AS : (∑ y ∈ A.filter (fun y => a y = .main j), s y * pj y)
            = ∑ y ∈ (A ∪ S).filter (fun y => a y = .main j),
                ∑ x ∈ A.filter (fun x => a x = .main ℓ),
                  if F.Adj x y then r x y * pj y else 0 := by
          rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_AS)]
          have hS_rhs : (∑ y ∈ S.filter (fun y => a y = .main j),
              ∑ x ∈ A.filter (fun x => a x = .main ℓ), if F.Adj x y then r x y * pj y else 0) = 0 :=
            Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun x _ => by
              rw [hpj_B y (Finset.inter_subset_left (Finset.mem_filter.mp hy).1), mul_zero, ite_self]
          rw [hS_rhs, add_zero]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
          have hay : a y = .main j := (Finset.mem_filter.mp hy).2
          rw [← hcert.2 y ⟨.main ℓ, by change (f133Template t).Adj (a y) (.main ℓ); rw [hay]; exact ne_of_gt hij⟩,
            Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun x _ => by rw [hcert.1 y x])
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hyx, hax⟩
            rcases hnbr_A y hyA x hyx with hxA | hxS
            · exact ⟨⟨hxA, hax⟩, hyx.symm⟩
            · exact absurd hax (hℓ x hxS)
          · rintro ⟨⟨_, hax⟩, hxy⟩
            exact ⟨hxy.symm, hax⟩
        rw [hsum_AS, Finset.sum_comm]
      rw [h1, h2, ← Finset.sum_add_distrib]
      have hEq : (∑ x ∈ A.filter (fun x => a x = .main ℓ),
          ((∑ y ∈ (A ∪ S).filter (fun y => a y = .main j), if F.Adj x y then r x y * pi x else 0) +
           (∑ y ∈ (A ∪ S).filter (fun y => a y = .main j), if F.Adj x y then r x y * pj y else 0)))
          = typeMass a s (.main ℓ) A := by
        unfold typeMass
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
        have hax : a x = .main ℓ := (Finset.mem_filter.mp hx).2
        rw [← Finset.sum_add_distrib,
          ← hcert.2 x ⟨.main j, by change (f133Template t).Adj (a x) (.main j); rw [hax]; exact ne_of_lt hij⟩]
        have hterm : ∀ y ∈ (A ∪ S).filter (fun y => a y = .main j),
            (if F.Adj x y then r x y * pi x else 0) + (if F.Adj x y then r x y * pj y else 0)
              = if F.Adj x y then r x y else 0 := by
          intro y hy
          have hay : a y = .main j := (Finset.mem_filter.mp hy).2
          by_cases hxy : F.Adj x y
          · simp only [ite_eq_left hxy, ← mul_add, hij_sum_one hxy hax hay, mul_one]
          · simp [hxy]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        exact ⟨fun ⟨⟨_, hay⟩, hxy⟩ => ⟨hxy, hay⟩,
               fun ⟨hxy, hay⟩ => ⟨⟨hnbr_A x hxA y hxy, hay⟩, hxy⟩⟩
      rw [hEq, hmℓ]
    · by_cases hℓj : ℓ = j
      · -- Case 2: `ℓ = j` (symmetric: no `j`-vertex in `S`!)
        subst hℓj
        dsimp only [P]
        have h2 : (∑ y ∈ A.filter (fun y => a y = .main ℓ), s y * pj y)
            = ∑ y ∈ A.filter (fun y => a y = .main ℓ),
                ∑ x ∈ (A ∪ S).filter (fun x => a x = .main i),
                  if F.Adj x y then r x y * pj y else 0 := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
          have hay : a y = .main ℓ := (Finset.mem_filter.mp hy).2
          rw [← hcert.2 y ⟨.main i, by change (f133Template t).Adj (a y) (.main i); rw [hay]; exact ne_of_gt hij⟩,
            Finset.sum_mul, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun x _ => by rw [hcert.1 y x])
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun ⟨hyx, hax⟩ => ⟨⟨hnbr_A y hyA x hyx, hax⟩, hyx.symm⟩,
                 fun ⟨⟨_, hax⟩, hxy⟩ => ⟨hxy.symm, hax⟩⟩
        have h1 : (∑ x ∈ A.filter (fun x => a x = .main i), s x * pi x)
            = ∑ y ∈ A.filter (fun y => a y = .main ℓ),
                ∑ x ∈ (A ∪ S).filter (fun x => a x = .main i),
                  if F.Adj x y then r x y * pi x else 0 := by
          have hsum_AS : (∑ x ∈ A.filter (fun x => a x = .main i), s x * pi x)
              = ∑ x ∈ (A ∪ S).filter (fun x => a x = .main i),
                  ∑ y ∈ A.filter (fun y => a y = .main ℓ),
                    if F.Adj x y then r x y * pi x else 0 := by
            rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_AS)]
            have hS_rhs : (∑ x ∈ S.filter (fun x => a x = .main i),
                ∑ y ∈ A.filter (fun y => a y = .main ℓ), if F.Adj x y then r x y * pi x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
                rw [hpi_B x (Finset.inter_subset_left (Finset.mem_filter.mp hx).1), mul_zero, ite_self]
            rw [hS_rhs, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
            have hax : a x = .main i := (Finset.mem_filter.mp hx).2
            rw [← hcert.2 x ⟨.main ℓ, by change (f133Template t).Adj (a x) (.main ℓ); rw [hax]; exact ne_of_lt hij⟩,
              Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext y
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxy, hay⟩
              rcases hnbr_A x hxA y hxy with hyA | hyS
              · exact ⟨⟨hyA, hay⟩, hxy⟩
              · exact absurd hay (hℓ y hyS)
            · rintro ⟨⟨_, hay⟩, hxy⟩
              exact ⟨hxy, hay⟩
          rw [hsum_AS, Finset.sum_comm]
        rw [h1, h2, ← Finset.sum_add_distrib]
        have hEq : (∑ y ∈ A.filter (fun y => a y = .main ℓ),
            ((∑ x ∈ (A ∪ S).filter (fun x => a x = .main i), if F.Adj x y then r x y * pi x else 0) +
             (∑ x ∈ (A ∪ S).filter (fun x => a x = .main i), if F.Adj x y then r x y * pj y else 0)))
            = typeMass a s (.main ℓ) A := by
          unfold typeMass
          refine Finset.sum_congr rfl fun y hy => ?_
          have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
          have hay : a y = .main ℓ := (Finset.mem_filter.mp hy).2
          rw [← Finset.sum_add_distrib,
            ← hcert.2 y ⟨.main i, by change (f133Template t).Adj (a y) (.main i); rw [hay]; exact ne_of_gt hij⟩]
          have hterm : ∀ x ∈ (A ∪ S).filter (fun x => a x = .main i),
              (if F.Adj x y then r x y * pi x else 0) + (if F.Adj x y then r x y * pj y else 0)
                = if F.Adj x y then r x y else 0 := by
            intro x hx
            have hax : a x = .main i := (Finset.mem_filter.mp hx).2
            by_cases hxy : F.Adj x y
            · simp only [ite_eq_left hxy, ← mul_add, hij_sum_one hxy hax hay, mul_one]
            · simp [hxy]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun x _ => hcert.1 x y)
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          exact ⟨fun ⟨⟨_, hax⟩, hxy⟩ => ⟨hxy.symm, hax⟩,
                 fun ⟨hyx, hax⟩ => ⟨⟨hnbr_A y hyA x hyx, hax⟩, hyx.symm⟩⟩
        rw [hEq, hmℓ]
      · -- Case 3: `ℓ ∉ {i, j}` — use helper `h = helper i j ℓ`! (`f133` lines 718–791)
        let h : TemplateVertex t := .helper i j ℓ hij hℓi hℓj
        have hh_not_S : ∀ z ∈ S, a z ≠ h := by
          intro z hz haz
          obtain ⟨m, rfl⟩ := hB_only_rep z (Finset.inter_subset_left hz)
          rw [hrep_type m] at haz
          dsimp only [h] at haz
          cases haz
        have hhi : (f133Template t).Adj (.main i) h := Or.inl rfl
        have hhj : (f133Template t).Adj (.main j) h := Or.inr (Or.inl rfl)
        have hhℓ : (f133Template t).Adj h (.main ℓ) := Or.inr (Or.inr rfl)
        -- First: `mh(A) = mℓ(A) = 0` since neither `h` nor `main ℓ` occurs in `S`.
        have hmh : typeMass a s h A = 0 := by
          rw [← hmℓ]
          refine typeMass_eq_of_closed_uv (f133Template t) F hcert hhℓ A ?_ ?_
          · intro w hw _ z hwz haz
            rcases hnbr_A w hw z hwz with hzA | hzS
            · exact hzA
            · exact absurd haz (hℓ z hzS)
          · intro z hz _ w hzw haw
            rcases hnbr_A z hz w hzw with hwA | hwS
            · exact hwA
            · exact absurd haw (hh_not_S w hwS)
        -- Second: `P(A) = mh(A)` via the zero boundary correction `CS = 0`.
        let HA := A.filter (fun w => a w = h)
        have hP_eq_mh : P A = typeMass a s h A := by
          dsimp only [P, typeMass]
          have h1 : (∑ x ∈ A.filter (fun x => a x = .main i), s x * pi x)
              = ∑ w ∈ HA, ∑ x ∈ (A ∪ S).filter (fun x => a x = .main i),
                  if F.Adj w x then r w x * pi x else 0 := by
            rw [Finset.sum_comm]
            rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_AS)]
            have hS0 : (∑ x ∈ S.filter (fun x => a x = .main i),
                ∑ w ∈ HA, if F.Adj w x then r w x * pi x else 0) = 0 :=
              Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun w _ => by
                rw [hpi_B x (Finset.inter_subset_left (Finset.mem_filter.mp hx).1), mul_zero, ite_self]
            rw [hS0, add_zero]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
            have hax : a x = .main i := (Finset.mem_filter.mp hx).2
            rw [← hcert.2 x ⟨h, by change (f133Template t).Adj (a x) h; rw [hax]; exact hhi⟩,
              Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun w _ => by rw [hcert.1 x w])
            ext w
            simp only [HA, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxw, haw⟩
              rcases hnbr_A x hxA w hxw with hwA | hwS
              · exact ⟨⟨hwA, haw⟩, hxw.symm⟩
              · exact absurd haw (hh_not_S w hwS)
            · rintro ⟨⟨_, haw⟩, hwx⟩
              exact ⟨hwx.symm, haw⟩
          have h2 : (∑ y ∈ A.filter (fun y => a y = .main j), s y * pj y)
              = ∑ w ∈ HA, ∑ y ∈ (A ∪ S).filter (fun y => a y = .main j),
                  if F.Adj w y then r w y * pj y else 0 := by
            rw [Finset.sum_comm]
            rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hdisj_AS)]
            have hS0 : (∑ y ∈ S.filter (fun y => a y = .main j),
                ∑ w ∈ HA, if F.Adj w y then r w y * pj y else 0) = 0 :=
              Finset.sum_eq_zero fun y hy => Finset.sum_eq_zero fun w _ => by
                rw [hpj_B y (Finset.inter_subset_left (Finset.mem_filter.mp hy).1), mul_zero, ite_self]
            rw [hS0, add_zero]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
            have hay : a y = .main j := (Finset.mem_filter.mp hy).2
            rw [← hcert.2 y ⟨h, by change (f133Template t).Adj (a y) h; rw [hay]; exact hhj⟩,
              Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun w _ => by rw [hcert.1 y w])
            ext w
            simp only [HA, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hyw, haw⟩
              rcases hnbr_A y hyA w hyw with hwA | hwS
              · exact ⟨⟨hwA, haw⟩, hyw.symm⟩
              · exact absurd haw (hh_not_S w hwS)
            · rintro ⟨⟨_, haw⟩, hwy⟩
              exact ⟨hwy.symm, haw⟩
          rw [h1, h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwA : w ∈ A := (Finset.mem_filter.mp hw).1
          have haw : a w = h := (Finset.mem_filter.mp hw).2
          let qw : cs.Label hij := extractLabel (φ w) i j ℓ hij hℓi hℓj haw
          -- Every `i`-neighbor `x` of `w` has `pi x = (if qw ≠ α then 1 else 0)`
          have hsum_i : (∑ x ∈ (A ∪ S).filter (fun x => a x = .main i),
              if F.Adj w x then r w x * pi x else 0)
              = (if qw ≠ α then 1 else 0) * s w := by
            rw [← hcert.2 w ⟨.main i, by change (f133Template t).Adj (a w) (.main i); rw [haw]; exact hhi.symm⟩,
              Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun x hx => ?_
            · ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              exact ⟨fun ⟨⟨_, hax⟩, hwx⟩ => ⟨hwx, hax⟩,
                     fun ⟨hwx, hax⟩ => ⟨⟨hnbr_A w hwA x hwx, hax⟩, hwx⟩⟩
            · have hwx : F.Adj w x := (Finset.mem_filter.mp hx).2.1
              have hax : a x = .main i := (Finset.mem_filter.mp hx).2.2
              have hq_eq : qw = cs.projLeft hij (extractDom (φ x) i hax) :=
                adj_helper_main_left (φ.map_adj hwx) hij hℓi hℓj haw hax
              simp only [pi, dite_eq_left hax, ← hq_eq, mul_comm]
          -- Every `j`-neighbor `y` of `w` has `pj y = (if qw = α then 1 else 0)`
          have hsum_j : (∑ y ∈ (A ∪ S).filter (fun y => a y = .main j),
              if F.Adj w y then r w y * pj y else 0)
              = (if qw = α then 1 else 0) * s w := by
            rw [← hcert.2 w ⟨.main j, by change (f133Template t).Adj (a w) (.main j); rw [haw]; exact hhj.symm⟩,
              Finset.mul_sum, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun y hy => ?_
            · ext y
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
              exact ⟨fun ⟨⟨_, hay⟩, hwy⟩ => ⟨hwy, hay⟩,
                     fun ⟨hwy, hay⟩ => ⟨⟨hnbr_A w hwA y hwy, hay⟩, hwy⟩⟩
            · have hwy : F.Adj w y := (Finset.mem_filter.mp hy).2.1
              have hay : a y = .main j := (Finset.mem_filter.mp hy).2.2
              have hq_eq : qw = cs.projRight hij (extractDom (φ y) j hay) :=
                adj_helper_main_right (φ.map_adj hwy) hij hℓi hℓj haw hay
              simp only [pj, dite_eq_left hay, ← hq_eq, mul_comm]
          rw [hsum_i, hsum_j]
          by_cases hqα : qw = α <;> simp [hqα]
        rw [hP_eq_mh, hmh]
  -- Step 7: Final contradiction `1 = P(univ) = P(B) + ∑_{u ∈ nbrs} P(A_u) = 0`.
  have hP_biUnion : P (nbrs.biUnion (fun u => edgeSide td v₀ u)) = 0 := by
    dsimp only [P]
    rw [Finset.filter_biUnion, Finset.sum_biUnion, Finset.filter_biUnion, Finset.sum_biUnion,
      ← Finset.sum_add_distrib]
    · exact Finset.sum_eq_zero fun u hu => hP_outer u hu
    · intro u₁ hu₁ u₂ hu₂ hne
      exact Finset.disjoint_filter_filter (houter.2.1 u₁ hu₁ u₂ hu₂ hne)
    · intro u₁ hu₁ u₂ hu₂ hne
      exact Finset.disjoint_filter_filter (houter.2.1 u₁ hu₁ u₂ hu₂ hne)
  have hdisj_all : Disjoint B (nbrs.biUnion (fun u => edgeSide td v₀ u)) :=
    Finset.disjoint_left.mpr fun x hxB hxU => by
      obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hxU
      exact Finset.disjoint_left.mp (houter.1 u hu) hxB hxu
  have h0 : P Finset.univ = 0 := by
    rw [← houter.2.2.1, hP_union hdisj_all, hPB, hP_biUnion, add_zero]
  rw [h0] at hP_univ
  exact zero_ne_one hP_univ

/-- **Bounded-Treewidth Homomorphism Equality (`f133` Theorem 1.2 core)**:
if a choice system `cs` (`t ≥ 3`) has no successful choice, then for every finite
simple graph `F` with a tree decomposition of bag size at most `t`,
`homCount F (choiceLiftZero cs) = homCount F (choiceLiftStar cs)`. -/
theorem not_hasChoice_imp_homCount_eq {t : ℕ} (ht : 3 ≤ t) (cs : ChoiceSystem t)
    (hno : ¬ cs.HasChoice) {U : Type*} [Fintype U] [DecidableEq U]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] (td : TreeDecomposition F t) :
    homCount F (choiceLiftZero cs) = homCount F (choiceLiftStar cs (by omega)) := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨φ, s, r, hcert, hodd⟩ :=
      (homCount_parityLift_lt_iff_dualCert (f133Template t) (choiceBaseGraph cs)
        (choiceTypeHom cs) (mainZeroParity (by omega)) F).mp hgt
    exact hno (choice_extraction_of_dualCert ht cs F td φ s r hcert hodd)
  · exact homCount_parityLift_le (f133Template t) (choiceBaseGraph cs)
      (choiceTypeHom cs) (mainZeroParity (by omega)) F

end F133ChoiceSystem

/-! ## §4. Direct Twisted-Parity CFI Construction on `K_{k+2}` (`k ≥ 1`)

Here we instantiate `parityLiftGraph` on the complete graph `K_m = ⊤`
(`m = k + 2 ≥ 3`) with parity vectors `0` and `e₀`.

Using the edge-mask flip group `flipRaw η`, we prove for all `k ≥ 1`:
1. `X₀(K_{k+2}) ≇ X⋆(K_{k+2})` (via Lemma 3.2 on `F = K_{k+2}`);
2. `homCount F X₀ = homCount F X⋆` for every `F` of bag size `≤ k + 1` (treewidth `≤ k`);
3. Direct bijection-game `k`-WL equivalence under **separate** (`WL.KWlIndistinguishable k`),
   **joint** (`KWlJointIndistinguishable k`), and **weighted adjacency-aware** `k`-WL,
   which proves `WL.CfiLowerBound` and feeds `WLOrbit.cfi_kwl_lower_bound`;
4. Identical equitable quotients and cell-uniform CTQW propagators
   (`parityLift_cellUniform_evolve_eq`).
-/

section DirectCFI

/-- Complete graph `K_m = ⊤` on `Fin m`. -/
abbrev KmGraph (m : ℕ) : _root_.SimpleGraph (Fin m) := ⊤

/-- Single parity defect `e₀ : Fin m → ZMod 2` at vertex `0`. -/
def defectZero {m : ℕ} (hm : 0 < m) : Fin m → ZMod 2 :=
  fun u => if u = ⟨0, hm⟩ then 1 else 0

theorem KmGraph_degree {m : ℕ} (u : Fin m) : (KmGraph m).degree u = m - 1 := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  have h : (KmGraph m).neighborFinset u = Finset.univ.erase u := by
    ext v; simp [ne_comm]
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]

theorem KmGraph_degree_ge_two {m : ℕ} (hm : 3 ≤ m) (u : Fin m) :
    2 ≤ (KmGraph m).degree u := by
  rw [KmGraph_degree]; omega

theorem KmGraph_connected {m : ℕ} (hm : 0 < m) : (KmGraph m).Connected :=
  @_root_.SimpleGraph.Connected.mk _ _ (fun u v => by
    by_cases h : u = v
    · subst h; exact _root_.SimpleGraph.Reachable.refl _
    · exact _root_.SimpleGraph.Adj.reachable h) ⟨⟨0, hm⟩⟩

/-- **Identity-template equivalence**: `parityLiftGraph G b` is canonically isomorphic
to `parityLiftTemplateGraph G G (.id) b`. -/
def parityLiftIsoTemplate {V : Type*} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (b : V → ZMod 2) :
    parityLiftGraph G b ≃g
      parityLiftTemplateGraph G G _root_.SimpleGraph.Hom.id b where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- **Non-isomorphism of `K_m` parity lifts (`m ≥ 3`)**:
`homCount K_m (parityLiftGraph K_m e₀) < homCount K_m (parityLiftGraph K_m 0)`,
so `X₀(K_m) ≇ X⋆(K_m)`. -/
theorem homCount_Km_parityLift_lt {m : ℕ} (hm : 3 ≤ m) :
    homCount (KmGraph m) (parityLiftGraph (KmGraph m) (defectZero (by omega)))
      < homCount (KmGraph m) (parityLiftGraph (KmGraph m) 0) := by
  have hm0 : 0 < m := by omega
  rw [homCount_eq_of_iso (KmGraph m) (parityLiftIsoTemplate (KmGraph m) (defectZero hm0)),
      homCount_eq_of_iso (KmGraph m) (parityLiftIsoTemplate (KmGraph m) 0),
      homCount_parityLift_lt_iff_dualCert]
  refine ⟨_root_.SimpleGraph.Hom.id, fun _ => 1, fun _ _ => 1, ⟨fun _ _ => rfl, fun x a' => ?_⟩, ?_⟩
  · have hfilt : Finset.univ.filter
        (fun y : Fin m => (KmGraph m).Adj x y ∧
          (@_root_.SimpleGraph.Hom.id _ (KmGraph m)) ((@_root_.SimpleGraph.Hom.id _ (KmGraph m)) y) = a'.1)
        = {a'.1} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelHom.id_apply,
        Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ a'.2, h⟩⟩
    rw [hfilt, Finset.sum_singleton]
  · rw [Finset.sum_eq_single ⟨0, hm0⟩]
    · simp [defectZero]
    · intro x _ hx; simp [defectZero, hx]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem parityLift_Km_not_iso {m : ℕ} (hm : 3 ≤ m) :
    ¬ Nonempty (parityLiftGraph (KmGraph m) 0 ≃g
      parityLiftGraph (KmGraph m) (defectZero (by omega))) :=
  not_iso_of_homCount_ne (KmGraph m) (ne_of_gt (homCount_Km_parityLift_lt hm))

/-- **Bounded-treewidth homomorphism equality on `K_m` (`m ≥ 3`)**:
for every finite graph `F` admitting a tree decomposition of bag size at most `m - 1`
(treewidth `≤ m - 2`), `homCount F X₀(K_m) = homCount F X⋆(K_m)`. -/
theorem homCount_Km_parityLift_eq_of_td {m : ℕ} (hm : 3 ≤ m)
    {U : Type*} [Fintype U] [DecidableEq U]
    (F : _root_.SimpleGraph U) [DecidableRel F.Adj] (td : TreeDecomposition F (m - 1)) :
    homCount F (parityLiftGraph (KmGraph m) 0)
      = homCount F (parityLiftGraph (KmGraph m) (defectZero (by omega))) := by
  classical
  have hm0 : 0 < m := by omega
  rw [homCount_eq_of_iso F (parityLiftIsoTemplate (KmGraph m) 0),
      homCount_eq_of_iso F (parityLiftIsoTemplate (KmGraph m) (defectZero hm0))]
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    obtain ⟨φ, s, r, hcert, hodd⟩ :=
      (homCount_parityLift_lt_iff_dualCert (KmGraph m) (KmGraph m)
        _root_.SimpleGraph.Hom.id (defectZero hm0) F).mp hgt
    let a : U → Fin m := fun x => φ x
    have hm_zero : typeMass a s ⟨0, hm0⟩ Finset.univ = 1 := by
      unfold typeMass
      rw [← hodd, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : a x = ⟨0, hm0⟩ <;> simp [defectZero, a, h]
    have hm_all : ∀ u : Fin m, typeMass a s u Finset.univ = 1 :=
      typeMass_univ_eq_one_of_connected (KmGraph m) (KmGraph_connected hm0) F hcert hm_zero
    -- Every bag (hence every separator) has card ≤ m - 1 < m, so some vertex of `K_m` is absent.
    have hex_absent : ∀ S : Finset U, S.card ≤ m - 1 → ∃ u : Fin m, ∀ x ∈ S, a x ≠ u := by
      intro S hS
      by_contra hall; push Not at hall
      have hinj : Function.Injective (fun u : Fin m => (hall u).choose) := by
        intro u₁ u₂ heq
        dsimp only at heq
        have h1 := (hall u₁).choose_spec.2
        have h2 := (hall u₂).choose_spec.2
        rw [heq] at h1; exact h1.symm.trans h2
      have hle : m ≤ S.card := by
        calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
          _ = (Finset.univ.image (fun u : Fin m => (hall u).choose)).card :=
              (Finset.card_image_of_injective Finset.univ hinj).symm
          _ ≤ S.card := Finset.card_le_card fun x hx => by
              obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
              exact (hall u).choose_spec.1
      omega
    have hside_eq : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (p q : Fin m),
        (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ p) →
        (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ q) →
        typeMass a s p (edgeSide td u v) = typeMass a s q (edgeSide td u v) := by
      intro u v huv p q hp hq
      by_cases hpq : p = q
      · subst hpq; rfl
      · have hpart := edgeSide_partition td huv
        refine typeMass_eq_of_closed_uv (KmGraph m) F hcert hpq (edgeSide td u v) ?_ ?_
        · intro x hx _ y hxy hay
          have hy_mem : y ∈ (td.bag u ∩ td.bag v) ∪ edgeSide td u v ∪ edgeSide td v u := by
            rw [hpart.2.2.2.1]; exact Finset.mem_univ y
          simp only [Finset.mem_union] at hy_mem
          rcases hy_mem with (hyS | hyA) | hyOther
          · exact absurd hay (hq y hyS)
          · exact hyA
          · exact absurd hxy (hpart.2.2.2.2 x hx y hyOther)
        · intro y hy _ x hyx hax
          have hx_mem : x ∈ (td.bag u ∩ td.bag v) ∪ edgeSide td u v ∪ edgeSide td v u := by
            rw [hpart.2.2.2.1]; exact Finset.mem_univ x
          simp only [Finset.mem_union] at hx_mem
          rcases hx_mem with (hxS | hxA) | hxOther
          · exact absurd hax (hp x hxS)
          · exact hxA
          · exact absurd hyx (hpart.2.2.2.2 y hy x hxOther)
    have hside_sum : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (p : Fin m),
        (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ p) →
        typeMass a s p (edgeSide td u v) + typeMass a s p (edgeSide td v u) = 1 := by
      intro u v huv p hp
      have hpart := edgeSide_partition td huv
      have hS0 : typeMass a s p (td.bag u ∩ td.bag v) = 0 := by
        unfold typeMass
        exact Finset.sum_eq_zero fun x hx =>
          absurd (Finset.mem_filter.mp hx).2 (hp x (Finset.mem_filter.mp hx).1)
      have h1 := hm_all p
      rw [← hpart.2.2.2.1,
        typeMass_union_disjoint a s p (Finset.disjoint_union_left.mpr ⟨hpart.2.2.1, hpart.1⟩),
        typeMass_union_disjoint a s p hpart.2.1, hS0, zero_add] at h1
      exact h1
    let dir : ∀ u v : td.Node, td.tree.Adj u v → Bool := fun u v _ =>
      let p := (hex_absent (td.bag u ∩ td.bag v)
        (le_trans (Finset.card_le_card Finset.inter_subset_left) (td.bag_card_le u))).choose
      decide (typeMass a s p (edgeSide td u v) = 1)
    have hdir_eq : ∀ {u v : td.Node} (huv : td.tree.Adj u v) (p : Fin m),
        (∀ x ∈ td.bag u ∩ td.bag v, a x ≠ p) →
        dir u v huv = decide (typeMass a s p (edgeSide td u v) = 1) := by
      intro u v huv p hp
      dsimp only [dir]
      have hp₀ := (hex_absent (td.bag u ∩ td.bag v)
        (le_trans (Finset.card_le_card Finset.inter_subset_left) (td.bag_card_le u))).choose_spec
      rw [hside_eq huv _ p hp₀ hp]
    have hanti : ∀ u v (h : td.tree.Adj u v), dir u v h = !(dir v u h.symm) := by
      intro u v huv
      obtain ⟨p, hp⟩ := hex_absent (td.bag u ∩ td.bag v)
        (le_trans (Finset.card_le_card Finset.inter_subset_left) (td.bag_card_le u))
      have hp' : ∀ x ∈ td.bag v ∩ td.bag u, a x ≠ p := by
        intro x hx; exact hp x (Finset.mem_inter.mpr (Finset.mem_inter.mp hx).symm)
      rw [hdir_eq huv p hp, hdir_eq huv.symm p hp']
      have hsum := hside_sum huv p hp
      rcases zmod2_eq_zero_or_one (typeMass a s p (edgeSide td u v)) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (typeMass a s p (edgeSide td v u)) with h2 | h2 <;>
        rw [h1, h2] at hsum ⊢
      · exact absurd hsum (by decide)
      · simp
      · simp
      · exact absurd hsum (by decide)
    obtain ⟨v₀, hv₀⟩ := exists_sink_of_tree_orientation td.isTree dir hanti
    obtain ⟨p₀, hp₀⟩ := hex_absent (td.bag v₀) (td.bag_card_le v₀)
    have houter := outerSides_partition_around_node td v₀
    have hB0 : typeMass a s p₀ (td.bag v₀) = 0 := by
      unfold typeMass
      exact Finset.sum_eq_zero fun x hx =>
        absurd (Finset.mem_filter.mp hx).2 (hp₀ x (Finset.mem_filter.mp hx).1)
    have hsides0 : typeMass a s p₀
        ((td.tree.neighborFinset v₀).biUnion (fun u => edgeSide td v₀ u)) = 0 := by
      unfold typeMass
      rw [Finset.filter_biUnion, Finset.sum_biUnion]
      · refine Finset.sum_eq_zero fun u hu => ?_
        have hvu : td.tree.Adj v₀ u := (_root_.SimpleGraph.mem_neighborFinset _ _ _).mp hu
        have hfalse := hv₀ u hvu
        rw [hdir_eq hvu p₀ (fun x hx => hp₀ x (Finset.mem_inter.mp hx).1),
          decide_eq_false_iff_not] at hfalse
        rcases zmod2_eq_zero_or_one (typeMass a s p₀ (edgeSide td v₀ u)) with hm' | hm'
        · exact hm'
        · exact absurd hm' hfalse
      · intro u₁ hu₁ u₂ hu₂ hne
        exact Finset.disjoint_filter_filter (houter.2.1 u₁ hu₁ u₂ hu₂ hne)
    have hdisj_all : Disjoint (td.bag v₀)
        ((td.tree.neighborFinset v₀).biUnion (fun u => edgeSide td v₀ u)) :=
      Finset.disjoint_left.mpr fun x hxB hxU => by
        obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.disjoint_left.mp (houter.1 u hu) hxB hxu
    have h1 := hm_all p₀
    rw [← houter.2.2.1, typeMass_union_disjoint a s p₀ hdisj_all, hB0, hsides0, add_zero] at h1
    exact zero_ne_one h1
  · exact homCount_parityLift_le (KmGraph m) (KmGraph m) _root_.SimpleGraph.Hom.id (defectZero hm0) F

/-! ### Edge-Mask Flip Group & Direct Bijection-Game `k`-WL Indistinguishability -/

/-- A symmetric irreflexive edge mask on `Fin m` over `ZMod 2`. -/
structure EdgeMask (m : ℕ) where
  bit : Fin m → Fin m → ZMod 2
  symm : ∀ u v, bit u v = bit v u
  irrefl : ∀ u, bit u u = 0

/-- Sum of two edge masks (componentwise XOR). -/
def EdgeMask.add {m : ℕ} (η₁ η₂ : EdgeMask m) : EdgeMask m where
  bit u v := η₁.bit u v + η₂.bit u v
  symm u v := by rw [η₁.symm, η₂.symm]
  irrefl u := by rw [η₁.irrefl, η₂.irrefl, add_zero]

/-- Zero edge mask. -/
def EdgeMask.zero (m : ℕ) : EdgeMask m where
  bit _ _ := 0
  symm _ _ := rfl
  irrefl _ := rfl

/-- Single-edge mask flipping `{a, b}` (or zero if `a = b`). -/
def EdgeMask.single {m : ℕ} (a b : Fin m) : EdgeMask m where
  bit u v := if a = b then 0 else if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0
  symm u v := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [ite_eq_right hab]
      by_cases h1 : (u = a ∧ v = b) ∨ (u = b ∧ v = a)
      · have h2 : (v = a ∧ u = b) ∨ (v = b ∧ u = a) := by tauto
        simp [h1, h2]
      · have h2 : ¬ ((v = a ∧ u = b) ∨ (v = b ∧ u = a)) := by tauto
        simp [h1, h2]
  irrefl u := by
    by_cases hab : a = b
    · simp [hab]
    · simp only [ite_eq_right hab]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact absurd rfl hab
      · rfl

/-- Boundary parity shift `(∂η)(u) = ∑_{w ≠ u} η(u, w)`. -/
def EdgeMask.boundary {m : ℕ} (η : EdgeMask m) (u : Fin m) : ZMod 2 :=
  ∑ w : (KmGraph m).neighborSet u, η.bit u w.1

theorem EdgeMask.boundary_add {m : ℕ} (η₁ η₂ : EdgeMask m) (u : Fin m) :
    (η₁.add η₂).boundary u = η₁.boundary u + η₂.boundary u := by
  simp [EdgeMask.boundary, EdgeMask.add, Finset.sum_add_distrib]

theorem EdgeMask.boundary_single {m : ℕ} (a b u : Fin m) :
    (EdgeMask.single a b).boundary u = (if u = a then 1 else 0) + (if u = b then 1 else 0) := by
  unfold EdgeMask.boundary EdgeMask.single
  by_cases hab : a = b
  · subst hab
    simp only [ite_true, Finset.sum_const_zero]
    by_cases hu : u = a <;> simp [hu, zmod2_add_self]
  · simp only [ite_eq_right hab]
    by_cases hua : u = a
    · subst hua
      have hub : u ≠ b := hab
      rw [Finset.sum_eq_single ⟨b, hub⟩]
      · simp [hub]
      · intro w _ hw
        have hwb : w.1 ≠ b := fun h => hw (Subtype.ext h)
        simp [hwb, hub]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hub : u = b
      · subst hub
        have hua' : u ≠ a := hua
        rw [Finset.sum_eq_single ⟨a, hua'⟩]
        · simp [hua']
        · intro w _ hw
          have hwa : w.1 ≠ a := fun h => hw (Subtype.ext h)
          simp [hwa, hua']
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · simp [hua, hub]
        · intro w _; simp [hua, hub]

/-- Ambient unconstrained tag vertex on `K_m`. -/
abbrev RawKmVertex (m : ℕ) := (u : Fin m) × ((KmGraph m).neighborSet u → ZMod 2)

/-- Forget parity proof to embed `ParityLiftVertex (KmGraph m) b` into `RawKmVertex m`. -/
def toRaw {m : ℕ} {b : Fin m → ZMod 2}
    (x : ParityLiftVertex (KmGraph m) b) : RawKmVertex m :=
  ⟨x.1, x.2.1⟩

theorem toRaw_injective {m : ℕ} {b : Fin m → ZMod 2} :
    Function.Injective (toRaw (m := m) (b := b)) := by
  rintro ⟨u₁, ⟨z₁, h₁⟩⟩ ⟨u₂, ⟨z₂, h₂⟩⟩ heq
  simp only [toRaw, Sigma.mk.inj_iff] at heq
  rcases heq with ⟨rfl, hz⟩
  cases eq_of_heq hz
  rfl

/-- Edge-mask flip action on `RawKmVertex m`. -/
def flipRaw {m : ℕ} (η : EdgeMask m) (x : RawKmVertex m) : RawKmVertex m :=
  ⟨x.1, fun w => x.2 w + η.bit x.1 w.1⟩

theorem flipRaw_involutive {m : ℕ} (η : EdgeMask m) (x : RawKmVertex m) :
    flipRaw η (flipRaw η x) = x := by
  cases x with
  | mk u z =>
    dsimp only [flipRaw]
    congr 1
    funext w
    simp [add_assoc, zmod2_add_self]

theorem flipRaw_add {m : ℕ} (η₁ η₂ : EdgeMask m) (x : RawKmVertex m) :
    flipRaw (η₁.add η₂) x = flipRaw η₁ (flipRaw η₂ x) := by
  cases x with
  | mk u z =>
    dsimp only [flipRaw, EdgeMask.add]
    congr 1
    funext w
    ring

theorem flipRaw_single_unchanged {m : ℕ} {a b : Fin m} {x : RawKmVertex m}
    (ha : x.1 ≠ a) (hb : x.1 ≠ b) :
    flipRaw (EdgeMask.single a b) x = x := by
  cases x with
  | mk u z =>
    dsimp only [flipRaw]
    congr 1
    funext w
    simp [EdgeMask.single, ha, hb]

/-- `flipRaw η` preserves raw edge-bit agreement (hence graph adjacency) unconditionally. -/
theorem flipRaw_adj_iff {m : ℕ} (η : EdgeMask m) (x y : RawKmVertex m) (h : (KmGraph m).Adj x.1 y.1) :
    (flipRaw η x).2 ⟨y.1, h⟩ = (flipRaw η y).2 ⟨x.1, h.symm⟩ ↔
      x.2 ⟨y.1, h⟩ = y.2 ⟨x.1, h.symm⟩ := by
  simp only [flipRaw]
  rw [η.symm x.1 y.1]
  exact add_right_cancel_iff

/-- Unconstrained adjacency predicate on `RawKmVertex m`. -/
private def RawKmAdj {m : ℕ} (a b : RawKmVertex m) : Prop :=
  ∃ h : (KmGraph m).Adj a.1 b.1, a.2 ⟨b.1, h⟩ = b.2 ⟨a.1, h.symm⟩

private theorem rawKmAdj_flipRaw {m : ℕ} (η : EdgeMask m) (a b : RawKmVertex m) :
    RawKmAdj (flipRaw η a) (flipRaw η b) ↔ RawKmAdj a b := by
  constructor
  · rintro ⟨h, heq⟩
    exact ⟨h, (flipRaw_adj_iff η a b h).mp heq⟩
  · rintro ⟨h, heq⟩
    exact ⟨h, (flipRaw_adj_iff η a b h).mpr heq⟩

private theorem flipRaw_preserves_liftAdj {m : ℕ} {b₁ b₂ : Fin m → ZMod 2}
    (η : EdgeMask m)
    {x₁ x₂ : ParityLiftVertex (KmGraph m) b₁}
    {y₁ y₂ : ParityLiftVertex (KmGraph m) b₂}
    (h₁ : flipRaw η (toRaw x₁) = toRaw y₁)
    (h₂ : flipRaw η (toRaw x₂) = toRaw y₂) :
    (parityLiftGraph (KmGraph m) b₁).Adj x₁ x₂ ↔
    (parityLiftGraph (KmGraph m) b₂).Adj y₁ y₂ := by
  change RawKmAdj (toRaw x₁) (toRaw x₂) ↔ RawKmAdj (toRaw y₁) (toRaw y₂)
  rw [← h₁, ← h₂, rawKmAdj_flipRaw]

/-- Flipping a `ParityLiftVertex (KmGraph m) b` by `η` at a vertex `u` where
`b u + η.boundary u = b' u` produces a valid `ParityLiftVertex (KmGraph m) b'`. -/
def flipVertex {m : ℕ} {b b' : Fin m → ZMod 2} (η : EdgeMask m)
    (x : ParityLiftVertex (KmGraph m) b)
    (hpar : b x.1 + η.boundary x.1 = b' x.1) :
    ParityLiftVertex (KmGraph m) b' :=
  ⟨x.1, ⟨(flipRaw η (toRaw x)).2, by
    change (∑ w : (KmGraph m).neighborSet x.1, (x.2.1 w + η.bit x.1 w.1)) = b' x.1
    rw [Finset.sum_add_distrib, x.2.2]
    exact hpar⟩⟩

@[simp] theorem toRaw_flipVertex {m : ℕ} {b b' : Fin m → ZMod 2} (η : EdgeMask m)
    (x : ParityLiftVertex (KmGraph m) b)
    (hpar : b x.1 + η.boundary x.1 = b' x.1) :
    toRaw (flipVertex η x hpar) = flipRaw η (toRaw x) := rfl

@[simp] theorem flipVertex_fst {m : ℕ} {b b' : Fin m → ZMod 2} (η : EdgeMask m)
    (x : ParityLiftVertex (KmGraph m) b)
    (hpar : b x.1 + η.boundary x.1 = b' x.1) :
    (flipVertex η x hpar).1 = x.1 := rfl

/-- Explicit vertex bijection `V(X₀(K_m)) ≃ V(X⋆(K_m))` (preserving base fiber `Sigma.fst`)
for `m ≥ 2`, flipping one fixed neighbor bit at base vertex `0`. -/
def kmLiftVertexEquiv {m : ℕ} (hm : 2 ≤ m) :
    ParityLiftVertex (KmGraph m) 0 ≃
      ParityLiftVertex (KmGraph m) (defectZero (by omega)) where
  toFun x :=
    if h0 : x.1 = ⟨0, by omega⟩ then
      flipVertex (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) x (by
        rw [EdgeMask.boundary_single, h0]
        have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        simp [defectZero, hne])
    else
      ⟨x.1, ⟨x.2.1, by simp [defectZero, h0, x.2.2]⟩⟩
  invFun y :=
    if h0 : y.1 = ⟨0, by omega⟩ then
      flipVertex (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) y (by
        rw [EdgeMask.boundary_single, h0]
        have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        simp [defectZero, hne, zmod2_add_self])
    else
      ⟨y.1, ⟨y.2.1, by
        have hy := y.2.2
        simp [defectZero, h0] at hy
        exact hy⟩⟩
  left_inv x := by
    apply toRaw_injective
    dsimp only
    let y : ParityLiftVertex (KmGraph m) (defectZero (by omega)) :=
      if h0 : x.1 = ⟨0, by omega⟩ then
        flipVertex (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) x (by
          rw [EdgeMask.boundary_single, h0]
          have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          simp [defectZero, hne])
      else ⟨x.1, ⟨x.2.1, by simp [defectZero, h0, x.2.2]⟩⟩
    change toRaw (if h0 : y.1 = ⟨0, by omega⟩ then _ else _) = toRaw x
    by_cases h0 : x.1 = ⟨0, by omega⟩
    · have hy : toRaw y = flipRaw (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) (toRaw x) := by
        simp [y, dite_eq_left h0]
      have hy_fst : y.1 = ⟨0, by omega⟩ := by
        have := congrArg Sigma.fst hy; exact this.trans h0
      rw [dite_eq_left hy_fst, toRaw_flipVertex, hy, flipRaw_involutive]
    · have hy : toRaw y = toRaw x := by dsimp only [y]; rw [dite_eq_right h0]; rfl
      have hy_fst : y.1 ≠ ⟨0, by omega⟩ := by
        have hfst : y.1 = x.1 := congrArg Sigma.fst hy
        rwa [hfst]
      rw [dite_eq_right hy_fst]
      exact hy
  right_inv y := by
    apply toRaw_injective
    dsimp only
    let x : ParityLiftVertex (KmGraph m) 0 :=
      if h0 : y.1 = ⟨0, by omega⟩ then
        flipVertex (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) y (by
          rw [EdgeMask.boundary_single, h0]
          have hne : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
          simp [defectZero, hne, zmod2_add_self])
      else ⟨y.1, ⟨y.2.1, by have hy := y.2.2; simp [defectZero, h0] at hy; exact hy⟩⟩
    change toRaw (if h0 : x.1 = ⟨0, by omega⟩ then _ else _) = toRaw y
    by_cases h0 : y.1 = ⟨0, by omega⟩
    · have hx : toRaw x = flipRaw (EdgeMask.single ⟨0, by omega⟩ ⟨1, by omega⟩) (toRaw y) := by
        simp [x, dite_eq_left h0]
      have hx_fst : x.1 = ⟨0, by omega⟩ := by
        have := congrArg Sigma.fst hx; exact this.trans h0
      rw [dite_eq_left hx_fst, toRaw_flipVertex, hx, flipRaw_involutive]
    · have hx : toRaw x = toRaw y := by dsimp only [x]; rw [dite_eq_right h0]; rfl
      have hx_fst : x.1 ≠ ⟨0, by omega⟩ := by
        have hfst : x.1 = y.1 := congrArg Sigma.fst hx
        rwa [hfst]
      rw [dite_eq_right hx_fst]
      exact hx

/-- **The Twisted-Parity Bijection-Game Invariant** between `k`-tuples in `X₀(K_m)`
and `X⋆(K_m)` (`m = k + 2`):
there exist an edge mask `η` and a free base vertex `d ∉ {π(x i)}` such that
`∂η = e₀ + e_d` and `flipRaw η (toRaw (x i)) = toRaw (y i)` for all `i : Fin k`. -/
def CfiTupleRel {k : ℕ}
    (x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0)
    (y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))) : Prop :=
  ∃ (η : EdgeMask (k + 2)) (d : Fin (k + 2)),
    (∀ i : Fin k, (x i).1 ≠ d) ∧
    (∀ u : Fin (k + 2), η.boundary u = defectZero (by omega) u + (if u = d then 1 else 0)) ∧
    (∀ i : Fin k, flipRaw η (toRaw (x i)) = toRaw (y i))

/-- `CfiTupleRel` preserves equalities and adjacencies (round-0 atomic types). -/
theorem cfiTupleRel_preserves_atomic {k : ℕ}
    {x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0}
    {y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))}
    (hrel : CfiTupleRel x y) (i j : Fin k) :
    (x i = x j ↔ y i = y j) ∧
    ((parityLiftGraph (KmGraph (k + 2)) 0).Adj (x i) (x j) ↔
     (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))).Adj (y i) (y j)) := by
  obtain ⟨η, _, _, _, hmap⟩ := hrel
  refine ⟨?_, flipRaw_preserves_liftAdj η (hmap i) (hmap j)⟩
  constructor
  · intro heq
    apply toRaw_injective
    rw [← hmap i, ← hmap j, heq]
  · intro heq
    apply toRaw_injective
    have h := congrArg (flipRaw η)
      (by rw [hmap i, hmap j, heq] : flipRaw η (toRaw (x i)) = flipRaw η (toRaw (x j)))
    simpa [flipRaw_involutive] using h

/-- **The Master Bijection-Game Step Lemma (`m = k + 2`)**:
for any `k`-tuples `x, y` related by `CfiTupleRel x y`, there exists a **single
global vertex bijection** `β : V(X₀(K_{k+2})) ≃ V(X⋆(K_{k+2}))` such that for
every vertex `w : V(X₀(K_{k+2}))`:
1. `β` preserves adjacency from `w` to every entry `x j` (`j : Fin k`);
2. `β` preserves `CfiTupleRel` under replacing ANY coordinate `i : Fin k`:
   `CfiTupleRel (Function.update x i w) (Function.update y i (β w))`. -/
theorem cfiStepBijection {k : ℕ}
    {x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0}
    {y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))}
    (hrel : CfiTupleRel x y) :
    ∃ β : ParityLiftVertex (KmGraph (k + 2)) 0 ≃
          ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega)),
      (∀ (w : ParityLiftVertex (KmGraph (k + 2)) 0) (j : Fin k),
        (parityLiftGraph (KmGraph (k + 2)) 0).Adj (x j) w ↔
        (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))).Adj (y j) (β w)) ∧
      (∀ (w : ParityLiftVertex (KmGraph (k + 2)) 0) (i : Fin k),
        CfiTupleRel (Function.update x i w) (Function.update y i (β w))) := by
  classical
  obtain ⟨η, d, hd_free, hη_bd, hmap⟩ := hrel
  let used : Finset (Fin (k + 2)) := insert d (Finset.univ.image fun j : Fin k => (x j).1)
  have hused_card : used.card < Fintype.card (Fin (k + 2)) := by
    have h1 : used.card ≤ (Finset.univ.image fun j : Fin k => (x j).1).card + 1 :=
      Finset.card_insert_le _ _
    have h2 : (Finset.univ.image fun j : Fin k => (x j).1).card ≤ k := by
      calc (Finset.univ.image fun j : Fin k => (x j).1).card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
    rw [Fintype.card_fin]
    omega
  have hex_d' : ∃ d' : Fin (k + 2), d' ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin (k + 2))) ⊆ used := fun z _ => hall z
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨d', hd'_not⟩ := hex_d'
  have hd'_ne : d' ≠ d := fun h => hd'_not (Finset.mem_insert.mpr (Or.inl h))
  have hd'_free : ∀ j : Fin k, (x j).1 ≠ d' := fun j hj =>
    hd'_not (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj⟩)))
  let η' : EdgeMask (k + 2) := η.add (EdgeMask.single d d')
  have hη'_bd : ∀ u : Fin (k + 2),
      η'.boundary u = defectZero (by omega) u + (if u = d' then 1 else 0) := by
    intro u
    rw [EdgeMask.boundary_add, hη_bd u, EdgeMask.boundary_single d d' u]
    have hadd : (if u = d then (1 : ZMod 2) else 0) + (if u = d then 1 else 0) = 0 :=
      zmod2_add_self _
    calc defectZero (by omega) u + (if u = d then 1 else 0) +
          ((if u = d then 1 else 0) + (if u = d' then 1 else 0))
        = defectZero (by omega) u +
          ((if u = d then 1 else 0) + (if u = d then 1 else 0)) +
          (if u = d' then 1 else 0) := by ring
      _ = defectZero (by omega) u + (if u = d' then 1 else 0) := by rw [hadd, add_zero]
  have hη'_map : ∀ j : Fin k, flipRaw η' (toRaw (x j)) = toRaw (y j) := by
    intro j
    rw [flipRaw_add, flipRaw_single_unchanged (hd_free j) (hd'_free j), hmap j]
  have hpar_ne : ∀ (u : Fin (k + 2)), u ≠ d →
      (0 : Fin (k + 2) → ZMod 2) u + η.boundary u = defectZero (by omega) u := by
    intro u hu; simp [hη_bd u, hu]
  have hpar_eq : ∀ (u : Fin (k + 2)), u = d →
      (0 : Fin (k + 2) → ZMod 2) u + η'.boundary u = defectZero (by omega) u := by
    intro u hu; subst hu; simp [hη'_bd u, hd'_ne.symm]
  have hpar_ne_inv : ∀ (u : Fin (k + 2)), u ≠ d →
      defectZero (by omega) u + η.boundary u = (0 : Fin (k + 2) → ZMod 2) u := by
    intro u hu; simp [hη_bd u, hu, zmod2_add_self]
  have hpar_eq_inv : ∀ (u : Fin (k + 2)), u = d →
      defectZero (by omega) u + η'.boundary u = (0 : Fin (k + 2) → ZMod 2) u := by
    intro u hu; subst hu; simp [hη'_bd u, hd'_ne.symm, zmod2_add_self]
  let β : ParityLiftVertex (KmGraph (k + 2)) 0 ≃
          ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega)) :=
    { toFun := fun w =>
        if h : w.1 = d then flipVertex η' w (hpar_eq w.1 h)
        else flipVertex η w (hpar_ne w.1 h)
      invFun := fun z =>
        if h : z.1 = d then flipVertex η' z (hpar_eq_inv z.1 h)
        else flipVertex η z (hpar_ne_inv z.1 h)
      left_inv := fun w => by
        apply toRaw_injective
        dsimp only
        let u := if h : w.1 = d then flipVertex η' w (hpar_eq w.1 h) else flipVertex η w (hpar_ne w.1 h)
        change toRaw (if h : u.1 = d then _ else _) = toRaw w
        by_cases h : w.1 = d
        · have hu : toRaw u = flipRaw η' (toRaw w) := by simp [u, dite_eq_left h]
          have hu_fst : u.1 = d := (congrArg Sigma.fst hu).trans h
          rw [dite_eq_left hu_fst, toRaw_flipVertex, hu, flipRaw_involutive]
        · have hu : toRaw u = flipRaw η (toRaw w) := by simp [u, dite_eq_right h]
          have hu_fst : u.1 ≠ d := by
            have hfst : u.1 = w.1 := congrArg Sigma.fst hu
            rwa [hfst]
          rw [dite_eq_right hu_fst, toRaw_flipVertex, hu, flipRaw_involutive]
      right_inv := fun z => by
        apply toRaw_injective
        dsimp only
        let u := if h : z.1 = d then flipVertex η' z (hpar_eq_inv z.1 h) else flipVertex η z (hpar_ne_inv z.1 h)
        change toRaw (if h : u.1 = d then _ else _) = toRaw z
        by_cases h : z.1 = d
        · have hu : toRaw u = flipRaw η' (toRaw z) := by simp [u, dite_eq_left h]
          have hu_fst : u.1 = d := (congrArg Sigma.fst hu).trans h
          rw [dite_eq_left hu_fst, toRaw_flipVertex, hu, flipRaw_involutive]
        · have hu : toRaw u = flipRaw η (toRaw z) := by simp [u, dite_eq_right h]
          have hu_fst : u.1 ≠ d := by
            have hfst : u.1 = z.1 := congrArg Sigma.fst hu
            rwa [hfst]
          rw [dite_eq_right hu_fst, toRaw_flipVertex, hu, flipRaw_involutive] }
  refine ⟨β, fun w j => ?_, fun w i => ?_⟩
  · by_cases hw : w.1 = d
    · have hβw : flipRaw η' (toRaw w) = toRaw (β w) := by simp [β, hw]
      exact flipRaw_preserves_liftAdj η' (hη'_map j) hβw
    · have hβw : flipRaw η (toRaw w) = toRaw (β w) := by simp [β, hw]
      exact flipRaw_preserves_liftAdj η (hmap j) hβw
  · by_cases hw : w.1 = d
    · refine ⟨η', d', fun j => ?_, hη'_bd, fun j => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [hw, hd'_ne.symm]
        · simp [Function.update_of_ne hji, hd'_free j]
      · by_cases hji : j = i
        · subst hji; simp [β, hw]
        · simp [Function.update_of_ne hji, hη'_map j]
    · refine ⟨η, d, fun j => ?_, hη_bd, fun j => ?_⟩
      · by_cases hji : j = i
        · subst hji; simp [hw]
        · simp [Function.update_of_ne hji, hd_free j]
      · by_cases hji : j = i
        · subst hji; simp [β, hw]
        · simp [Function.update_of_ne hji, hmap j]

private theorem cfiExistsFree (k : ℕ) (p : Fin k → Fin (k + 2)) :
    ∃ d : Fin (k + 2), ∀ i : Fin k, p i ≠ d := by
  classical
  by_contra hall
  push Not at hall
  have hle : k + 2 ≤ k := by
    calc k + 2 = Fintype.card (Fin (k + 2)) := (Fintype.card_fin _).symm
      _ ≤ (Finset.univ.image p).card := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card fun d _ => by
            obtain ⟨i, hi⟩ := hall d
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  omega

private noncomputable def cfiFree (k : ℕ) (p : Fin k → Fin (k + 2)) : Fin (k + 2) :=
  (cfiExistsFree k p).choose

private theorem cfiFree_spec (k : ℕ) (p : Fin k → Fin (k + 2)) (i : Fin k) :
    p i ≠ cfiFree k p :=
  (cfiExistsFree k p).choose_spec i

private theorem boundary_single_zero (k : ℕ) (d u : Fin (k + 2)) :
    (EdgeMask.single ⟨0, by omega⟩ d).boundary u
      = defectZero (by omega) u + (if u = d then 1 else 0) := by
  rw [EdgeMask.boundary_single]
  congr 1

/-- **Global `k`-Tuple Bijection `Φ : V(X₀)^k ≃ V(X⋆)^k`** satisfying
`∀ x, CfiTupleRel x (Φ x)`: for each base-tuple `p : Fin k → Fin (k + 2)`,
chooses a canonical free vertex `d(p) ∉ im(p)` and applies the self-inverse
mask `EdgeMask.single 0 (d p)`. -/
noncomputable def cfiTupleBijection (k : ℕ) :
    (Fin k → ParityLiftVertex (KmGraph (k + 2)) 0) ≃
      (Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))) where
  toFun x i :=
    flipVertex (EdgeMask.single ⟨0, by omega⟩ (cfiFree k fun j => (x j).1)) (x i) (by
      rw [boundary_single_zero, ite_eq_right (cfiFree_spec k (fun j => (x j).1) i)]
      simp)
  invFun y i :=
    flipVertex (EdgeMask.single ⟨0, by omega⟩ (cfiFree k fun j => (y j).1)) (y i) (by
      rw [boundary_single_zero, ite_eq_right (cfiFree_spec k (fun j => (y j).1) i), add_zero]
      exact zmod2_add_self _)
  left_inv x := by
    funext i
    apply toRaw_injective
    dsimp only
    rw [toRaw_flipVertex, toRaw_flipVertex]
    exact flipRaw_involutive _ _
  right_inv y := by
    funext i
    apply toRaw_injective
    dsimp only
    rw [toRaw_flipVertex, toRaw_flipVertex]
    exact flipRaw_involutive _ _

theorem cfiTupleBijection_rel (k : ℕ)
    (x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0) :
    CfiTupleRel x (cfiTupleBijection k x) :=
  ⟨EdgeMask.single ⟨0, by omega⟩ (cfiFree k fun j => (x j).1),
    cfiFree k (fun j => (x j).1),
    cfiFree_spec k (fun j => (x j).1),
    boundary_single_zero k _,
    fun _ => rfl⟩

/-- Reindexing a `Finset.univ.val.map` along an equivalence `α ≃ β`. -/
theorem multiset_map_univ_equiv {α β γ : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → γ) :
    Finset.univ.val.map (fun a => f (e a)) = Finset.univ.val.map f := by
  have hmap : (Finset.univ : Finset α).map e.toEmbedding = (Finset.univ : Finset β) := by
    ext b
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun _ => trivial, fun _ => ⟨e.symm b, e.apply_symm_apply b⟩⟩
  have hval : Finset.univ.val.map e = (Finset.univ : Finset β).val := by
    rw [← hmap]; rfl
  rw [← hval, Multiset.map_map]
  rfl

/-! ### Transported Pair on a Single Vertex Type `V := ParityLiftVertex (KmGraph (k + 2)) 0` -/

/-- Vertex type for the `k`-WL CFI pair over `K_{k+2}`. -/
abbrev CfiVertex (k : ℕ) := ParityLiftVertex (KmGraph (k + 2)) 0

/-- Homogeneous CFI graph `X₀(K_{k+2})` on `CfiVertex k`. -/
def cfiGraphZero (k : ℕ) : _root_.SimpleGraph (CfiVertex k) :=
  parityLiftGraph (KmGraph (k + 2)) 0

/-- Twisted CFI graph `X⋆(K_{k+2})` transported onto `CfiVertex k` via `kmLiftVertexEquiv`. -/
def cfiGraphStar (k : ℕ) : _root_.SimpleGraph (CfiVertex k) :=
  (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))).comap
    (kmLiftVertexEquiv (by omega))

/-- Canonical graph isomorphism between `cfiGraphStar k` and `parityLiftGraph (KmGraph (k + 2)) e₀`. -/
def cfiGraphStarIso (k : ℕ) :
    cfiGraphStar k ≃g parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega)) where
  toEquiv := kmLiftVertexEquiv (by omega)
  map_rel_iff' := Iff.rfl

/-- **`cfiGraphZero k` and `cfiGraphStar k` are non-isomorphic for every `k ≥ 1`.** -/
theorem cfiGraphZero_not_iso_star {k : ℕ} (hk : 1 ≤ k) :
    ¬ Nonempty (cfiGraphZero k ≃g cfiGraphStar k) := by
  rintro ⟨e⟩
  exact parityLift_Km_not_iso (by omega : 3 ≤ k + 2) ⟨e.trans (cfiGraphStarIso k)⟩

/-- **Separate `k`-WL equivalence (`WL.KWlIndistinguishable k`) for `cfiGraphZero k` vs `cfiGraphStar k`** -/
theorem cfiGraph_kWlSeparate_indistinguishable (k : ℕ) :
    WL.KWlIndistinguishable k (cfiGraphZero k) (cfiGraphStar k) := by
  classical
  let eV := kmLiftVertexEquiv (m := k + 2) (by omega)
  have hinv : ∀ (r : ℕ)
      (x : Fin k → CfiVertex k)
      (y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))),
      CfiTupleRel x y →
      WL.kWlIter k (cfiGraphZero k) r x = WL.kWlIter k (cfiGraphStar k) r (fun i => eV.symm (y i)) := by
    intro r
    induction r with
    | zero =>
      intro x y hrel
      funext i j
      have hat := cfiTupleRel_preserves_atomic hrel i j
      simp only [WL.kWlIter, WL.kWlInit, Prod.mk.injEq, decide_eq_decide]
      refine ⟨?_, ?_⟩
      · rw [hat.1]
        exact ⟨fun h => congrArg eV.symm h, fun h => eV.symm.injective h⟩
      · change (parityLiftGraph (KmGraph (k + 2)) 0).Adj (x i) (x j) ↔
          (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))).Adj
            (eV (eV.symm (y i))) (eV (eV.symm (y j)))
        simp [hat.2]
    | succ m ih =>
      intro x y hrel
      obtain ⟨β, _, hβ_rel⟩ := cfiStepBijection hrel
      dsimp only [WL.kWlIter, WL.kWlStep]
      apply Prod.ext
      · exact ih x y hrel
      · dsimp only
        funext i
        let β' : CfiVertex k ≃ CfiVertex k := β.trans eV.symm
        rw [← multiset_map_univ_equiv β'
          (fun w => WL.kWlIter k (cfiGraphStar k) m (Function.update (fun j => eV.symm (y j)) i w))]
        refine Multiset.map_congr rfl fun w _ => ?_
        have hupd : Function.update (fun j => eV.symm (y j)) i (β' w)
            = fun j => eV.symm (Function.update y i (β w) j) := by
          funext j
          by_cases hji : j = i
          · subst hji; simp [β']
          · simp [Function.update_of_ne hji]
        rw [hupd]
        exact ih (Function.update x i w) (Function.update y i (β w)) (hβ_rel w i)
  intro r
  let Φ' : (Fin k → CfiVertex k) ≃ (Fin k → CfiVertex k) :=
    (cfiTupleBijection k).trans (Equiv.arrowCongr (Equiv.refl (Fin k)) eV.symm)
  rw [← multiset_map_univ_equiv Φ' (WL.kWlIter k (cfiGraphStar k) r)]
  refine Multiset.map_congr rfl fun x _ => ?_
  exact hinv r x (cfiTupleBijection k x) (cfiTupleBijection_rel k x)

/-- **`WL.CfiLowerBound` holds at every `k : ℕ`.**  For `k ≥ 1` the witness is the pair
`cfiGraphZero k`, `cfiGraphStar k`.  At `k = 0` there is a single empty tuple and every
graph has the same histogram, so the witness is `⊤` against `⊥` on `Fin 2`. -/
theorem cfiLowerBound_unconditional : WL.CfiLowerBound := by
  intro k
  by_cases hk : 1 ≤ k
  · exact ⟨CfiVertex k, inferInstance, inferInstance, cfiGraphZero k, cfiGraphStar k,
      inferInstance, inferInstance, cfiGraphZero_not_iso_star hk,
      cfiGraph_kWlSeparate_indistinguishable k⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨Fin 2, inferInstance, inferInstance, ⊤, ⊥, inferInstance, inferInstance, ?_, ?_⟩
    · rintro ⟨e⟩
      exact e.map_adj_iff.mpr (by decide : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1)
    · intro r
      have hiter : ∀ m, WL.kWlIter 0 (⊤ : _root_.SimpleGraph (Fin 2)) m = WL.kWlIter 0 ⊥ m := by
        intro m
        induction m with
        | zero => funext t i; exact Fin.elim0 i
        | succ n ih =>
          show WL.kWlStep 0 ⊤ (WL.kWlIter 0 ⊤ n) = WL.kWlStep 0 ⊥ (WL.kWlIter 0 ⊥ n)
          rw [ih]; rfl
      rw [hiter r]

/-- **Joint `k`-WL Step (`f133` correlated replacement-vector convention)**:
records the old color together with the multiset over `w ∈ V` of the correlated
replacement vector `fun i : Fin k => c (Function.update t i w)`. -/
def kWlJointStep {V : Type*} [Fintype V] [DecidableEq V] {α : Type*} [DecidableEq α]
    (k : ℕ) (c : (Fin k → V) → α) :
    (Fin k → V) → α × Multiset (Fin k → α) :=
  fun t => (c t, Finset.univ.val.map fun w : V => fun i : Fin k => c (Function.update t i w))

/-- Color type of joint `k`-WL at round `r`. -/
def kWlJointType (k : ℕ) : ℕ → Type
  | 0 => WL.kWlType k 0
  | r + 1 => kWlJointType k r × Multiset (Fin k → kWlJointType k r)

instance kWlJointType.instDecidableEq (k : ℕ) : ∀ r, DecidableEq (kWlJointType k r)
  | 0 => WL.kWlType.instDecidableEq k 0
  | r + 1 =>
    letI := kWlJointType.instDecidableEq k r
    inferInstanceAs (DecidableEq (kWlJointType k r × Multiset (Fin k → kWlJointType k r)))

/-- Canonical joint `k`-WL iterate at round `r`. -/
def kWlJointIter {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∀ r : ℕ, (Fin k → V) → kWlJointType k r
  | 0 => WL.kWlInit k G
  | r + 1 => kWlJointStep k (kWlJointIter k G r)

/-- Joint `k`-WL indistinguishability of two graphs (possibly on different vertex types). -/
def KWlJointIndistinguishable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (k : ℕ)
    (G : _root_.SimpleGraph V₁) (H : _root_.SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ,
    Finset.univ.val.map (kWlJointIter k G r) = Finset.univ.val.map (kWlJointIter k H r)

/-- Separate `k`-WL indistinguishability across possibly different vertex types. -/
def KWlSeparateIndistinguishable {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (k : ℕ)
    (G : _root_.SimpleGraph V₁) (H : _root_.SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ,
    Finset.univ.val.map (WL.kWlIter k G r) = Finset.univ.val.map (WL.kWlIter k H r)

/-- **Joint `k`-WL equivalence for `X₀(K_{k+2})` vs `X⋆(K_{k+2})`** (for all `k ≥ 1`,
using the single simultaneous bijection `β` from `cfiStepBijection`). -/
theorem parityLift_Km_kWlJoint_indistinguishable (k : ℕ) :
    KWlJointIndistinguishable k
      (parityLiftGraph (KmGraph (k + 2)) 0)
      (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) := by
  classical
  have hinv : ∀ (r : ℕ)
      (x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0)
      (y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))),
      CfiTupleRel x y →
      kWlJointIter k (parityLiftGraph (KmGraph (k + 2)) 0) r x
        = kWlJointIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) r y := by
    intro r
    induction r with
    | zero =>
      intro x y hrel
      funext i j
      have hat := cfiTupleRel_preserves_atomic hrel i j
      simp [kWlJointIter, WL.kWlInit, hat.1, hat.2]
    | succ m ih =>
      intro x y hrel
      obtain ⟨β, _, hβ_rel⟩ := cfiStepBijection hrel
      dsimp only [kWlJointIter, kWlJointStep]
      apply Prod.ext
      · exact ih x y hrel
      · rw [← multiset_map_univ_equiv β
          (fun w => fun i => kWlJointIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) m
            (Function.update y i w))]
        refine Multiset.map_congr rfl fun w _ => funext fun i => ?_
        exact ih (Function.update x i w) (Function.update y i (β w)) (hβ_rel w i)
  intro r
  rw [← multiset_map_univ_equiv (cfiTupleBijection k)
    (kWlJointIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) r)]
  refine Multiset.map_congr rfl fun x _ => ?_
  exact hinv r x (cfiTupleBijection k x) (cfiTupleBijection_rel k x)

/-- **Separate `k`-WL equivalence for `X₀(K_{k+2})` vs `X⋆(K_{k+2})`** on their own
vertex types, by the same bijection `β` from `cfiStepBijection`. -/
theorem parityLift_Km_kWlSeparate_indistinguishable (k : ℕ) :
    KWlSeparateIndistinguishable k
      (parityLiftGraph (KmGraph (k + 2)) 0)
      (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) := by
  classical
  have hinv : ∀ (r : ℕ)
      (x : Fin k → ParityLiftVertex (KmGraph (k + 2)) 0)
      (y : Fin k → ParityLiftVertex (KmGraph (k + 2)) (defectZero (by omega))),
      CfiTupleRel x y →
      WL.kWlIter k (parityLiftGraph (KmGraph (k + 2)) 0) r x
        = WL.kWlIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) r y := by
    intro r
    induction r with
    | zero =>
      intro x y hrel
      funext i j
      have hat := cfiTupleRel_preserves_atomic hrel i j
      simp [WL.kWlIter, WL.kWlInit, hat.1, hat.2]
    | succ m ih =>
      intro x y hrel
      obtain ⟨β, _, hβ_rel⟩ := cfiStepBijection hrel
      dsimp only [WL.kWlIter, WL.kWlStep]
      apply Prod.ext
      · exact ih x y hrel
      · dsimp only
        funext i
        rw [← multiset_map_univ_equiv β
          (fun w => WL.kWlIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) m
            (Function.update y i w))]
        refine Multiset.map_congr rfl fun w _ => ?_
        exact ih (Function.update x i w) (Function.update y i (β w)) (hβ_rel w i)
  intro r
  rw [← multiset_map_univ_equiv (cfiTupleBijection k)
    (WL.kWlIter k (parityLiftGraph (KmGraph (k + 2)) (defectZero (by omega))) r)]
  refine Multiset.map_congr rfl fun x _ => ?_
  exact hinv r x (cfiTupleBijection k x) (cfiTupleBijection_rel k x)

/-- **Non-isomorphic, `k`-WL-equivalent, and with the same quotient walk (`K_{k+2}`
family)**: for every `k ≥ 1`, `X₀(K_{k+2})` and `X⋆(K_{k+2})` are
1. non-isomorphic;
2. indistinguishable by joint `k`-WL;
3. indistinguishable by separate `k`-WL;
4. indistinguishable by homomorphism counts from every graph of bag size `≤ k + 1`;
5. equitable over `K_{k+2}` with the same quotient, so their cell-uniform propagators
   `Bᴴ * evolve τ * B` coincide at every time `τ`.

Clause 5 is a statement about quotient dynamics, not about the pair: by
`parityLift_cellUniform_evolve_eq` it holds for any two parity vectors on any base of
minimum degree `2`, isomorphic lifts included.  It says that the walk restricted to
fibre-uniform states cannot see the twist that clause 1 detects. -/
theorem cfi_kwl_and_ctqw_indistinguishable {k : ℕ} (hk : 1 ≤ k) :
    let G := KmGraph (k + 2)
    let b₀ : Fin (k + 2) → ZMod 2 := 0
    let b₁ : Fin (k + 2) → ZMod 2 := defectZero (by omega)
    let hdeg : ∀ u : Fin (k + 2), 2 ≤ G.degree u := KmGraph_degree_ge_two (by omega)
    (¬ Nonempty (parityLiftGraph G b₀ ≃g parityLiftGraph G b₁)) ∧
    KWlJointIndistinguishable k (parityLiftGraph G b₀) (parityLiftGraph G b₁) ∧
    KWlSeparateIndistinguishable k (parityLiftGraph G b₀) (parityLiftGraph G b₁) ∧
    (∀ (U : Type) [Fintype U] [DecidableEq U] (F : _root_.SimpleGraph U) [DecidableRel F.Adj],
      TreeDecomposition F (k + 1) →
      homCount F (parityLiftGraph G b₀) = homCount F (parityLiftGraph G b₁)) ∧
    (∀ τ : ℝ,
      let P₀ := parityLiftEquitablePartition G b₀ hdeg
      let P₁ := parityLiftEquitablePartition G b₁ hdeg
      P₀.cellEmbed.conjTranspose * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₀)).evolve τ * P₀.cellEmbed
        = P₁.cellEmbed.conjTranspose * (Graphplay.SimpleGraph.toWeighted (parityLiftGraph G b₁)).evolve τ * P₁.cellEmbed) := by
  refine ⟨parityLift_Km_not_iso (by omega),
    parityLift_Km_kWlJoint_indistinguishable k,
    parityLift_Km_kWlSeparate_indistinguishable k,
    fun U _ _ F _ td => homCount_Km_parityLift_eq_of_td (by omega) F td,
    fun τ => parityLift_cellUniform_evolve_eq (KmGraph (k + 2)) 0
      (defectZero (by omega)) (KmGraph_degree_ge_two (by omega)) τ⟩

end DirectCFI

/-! ## §5. `f133` Homomorphism Interfaces & Theorem 1.2 (Lemmas 2.2, 2.3 & Theorem 1.2) -/

section HomInterfaces

universe u

/-! ### §5A. `f133` Lemma 2.3: Round-1 Separate & Round-2 Joint Detection of `T_t` -/

/-- Ordered helper index `(i, j, ℓ)` of `f133Template t` (`i < j`, `ℓ ≠ i`, `ℓ ≠ j`). -/
abbrev HelperIdx (t : ℕ) : Type :=
  {p : Fin t × Fin t × Fin t // p.1 < p.2.1 ∧ p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1}

/-- Number of common neighbors of three vertices `u, v, w` in `X`. -/
noncomputable def commonNbr3 {V : Type*} [Fintype V]
    (X : _root_.SimpleGraph V) (u v w : V) : ℕ :=
  (Finset.univ.filter fun y : V => X.Adj y u ∧ X.Adj y v ∧ X.Adj y w).card

/-- Number of extensions of a main-vertex tuple `z : Fin t → V` to a homomorphism
`f133Template t →g X` (`f133` Lemma 2.3 quantity `E_X(z)`). -/
noncomputable def extCount {t : ℕ} {V : Type*} [Fintype V]
    (X : _root_.SimpleGraph V) (z : Fin t → V) : ℕ :=
  (if ∀ a b : Fin t, a < b → X.Adj (z a) (z b) then 1 else 0) *
    ∏ p : HelperIdx t, commonNbr3 X (z p.1.1) (z p.1.2.1) (z p.1.2.2)

/-- **Exact Template Homomorphism Formula (`f133` Lemma 2.3)**:
`homCount (f133Template t) X = ∑ z : Fin t → V, extCount X z`. -/
theorem homCount_f133Template_eq_sum {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (X : _root_.SimpleGraph V) :
    homCount (f133Template t) X = ∑ z : Fin t → V, extCount X z := by
  classical
  let : Fintype (f133Template t →g X) := homFintype (f133Template t) X
  let GoodMain := {z : Fin t → V // ∀ a b : Fin t, a < b → X.Adj (z a) (z b)}
  let HelperMap (z : Fin t → V) :=
    ∀ p : HelperIdx t, {y : V // X.Adj y (z p.1.1) ∧ X.Adj y (z p.1.2.1) ∧ X.Adj y (z p.1.2.2)}
  let e : (f133Template t →g X) ≃ ((z : GoodMain) × HelperMap z.1) :=
    { toFun := fun φ =>
        ⟨⟨fun i => φ (.main i), fun a b hab => φ.map_adj (ne_of_lt hab)⟩,
         fun p => ⟨φ (.helper p.1.1 p.1.2.1 p.1.2.2 p.2.1 p.2.2.1 p.2.2.2),
           ⟨φ.map_adj (Or.inl rfl),
            φ.map_adj (Or.inr (Or.inl rfl)),
            φ.map_adj (Or.inr (Or.inr rfl))⟩⟩⟩
      invFun := fun ⟨⟨z, hz⟩, h⟩ =>
        { toFun := fun v => match v with
            | .main i => z i
            | .helper i j ℓ hij hℓi hℓj => (h ⟨(i, j, ℓ), hij, hℓi, hℓj⟩).1
          map_rel' := by
            intro u v hab
            cases u with
            | main i =>
              cases v with
              | main j =>
                dsimp [f133Template] at hab
                rcases lt_or_gt_of_ne hab with hlt | hgt
                · exact hz i j hlt
                · exact (hz j i hgt).symm
              | helper i' j' ℓ' hij' hℓi' hℓj' =>
                dsimp [f133Template] at hab
                rcases hab with hi | hj | hℓ
                · rw [hi]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.1.symm
                · rw [hj]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.2.1.symm
                · rw [hℓ]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.2.2.symm
            | helper i' j' ℓ' hij' hℓi' hℓj' =>
              cases v with
              | main m =>
                dsimp [f133Template] at hab
                rcases hab with hi | hj | hℓ
                · rw [hi]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.1
                · rw [hj]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.2.1
                · rw [hℓ]; exact (h ⟨(i', j', ℓ'), hij', hℓi', hℓj'⟩).2.2.2
              | helper _ _ _ _ _ _ => exact False.elim hab }
      left_inv := fun φ => by
        ext v
        cases v <;> rfl
      right_inv := fun ⟨⟨z, hz⟩, h⟩ => rfl }
  unfold homCount
  rw [Fintype.card_congr e, Fintype.card_sigma]
  have hpi : ∀ z : GoodMain,
      Fintype.card (HelperMap z.1)
        = ∏ p : HelperIdx t, commonNbr3 X (z.1 p.1.1) (z.1 p.1.2.1) (z.1 p.1.2.2) := by
    intro z
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Fintype.card_subtype]
    rfl
  simp_rw [hpi]
  let P : (Fin t → V) → Prop := fun z => ∀ a b : Fin t, a < b → X.Adj (z a) (z b)
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun z => by simp [P])
    (fun z => ∏ p : HelperIdx t, commonNbr3 X (z p.1.1) (z p.1.2.1) (z p.1.2.2))]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold extCount
  by_cases hz : P z
  · rw [ite_eq_left hz, ite_eq_left hz, one_mul]
  · rw [ite_eq_right hz, ite_eq_right hz, zero_mul]

private theorem exists_free_of_3 {k : ℕ} (hk : 4 ≤ k) (i j ℓ : Fin k) :
    ∃ m : Fin k, m ≠ i ∧ m ≠ j ∧ m ≠ ℓ := by
  classical
  let S : Finset (Fin k) := {i, j, ℓ}
  have hcard : S.card < Fintype.card (Fin k) := by
    have h1 : S.card ≤ 3 := by
      calc ({i, j, ℓ} : Finset (Fin k)).card
          ≤ ({j, ℓ} : Finset (Fin k)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({ℓ} : Finset (Fin k)).card + 1 + 1 := by
            have := Finset.card_insert_le j ({ℓ} : Finset (Fin k)); omega
        _ = 3 := by simp
    rw [Fintype.card_fin]
    omega
  by_contra hall
  push Not at hall
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ S := by
    intro m _
    by_cases h1 : m = i
    · simp [S, h1]
    · by_cases h2 : m = j
      · simp [S, h2]
      · simp [S, hall m h1 h2]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_univ] at hle
  omega

private noncomputable def freeOf3 {k : ℕ} (hk : 4 ≤ k) (i j ℓ : Fin k) : Fin k :=
  (exists_free_of_3 hk i j ℓ).choose

private theorem freeOf3_ne₁ {k : ℕ} (hk : 4 ≤ k) (i j ℓ : Fin k) : freeOf3 hk i j ℓ ≠ i :=
  (exists_free_of_3 hk i j ℓ).choose_spec.1

private theorem freeOf3_ne₂ {k : ℕ} (hk : 4 ≤ k) (i j ℓ : Fin k) : freeOf3 hk i j ℓ ≠ j :=
  (exists_free_of_3 hk i j ℓ).choose_spec.2.1

private theorem freeOf3_ne₃ {k : ℕ} (hk : 4 ≤ k) (i j ℓ : Fin k) : freeOf3 hk i j ℓ ≠ ℓ :=
  (exists_free_of_3 hk i j ℓ).choose_spec.2.2

/-- Graph-independent extraction of `extCount X z` from a round-1 separate `k`-WL color (`k ≥ 4`). -/
noncomputable def sepRound1Ext (k : ℕ) (hk : 4 ≤ k) (c₁ : WL.kWlType k 1) : ℕ :=
  (if ∀ a b : Fin k, a < b → (c₁.1 a b).2 = true then 1 else 0) *
    ∏ p : HelperIdx k,
      let m := freeOf3 hk p.1.1 p.1.2.1 p.1.2.2
      ((c₁.2 m).map fun at0 =>
        if (at0 m p.1.1).2 && (at0 m p.1.2.1).2 && (at0 m p.1.2.2).2 then 1 else 0).sum

theorem sepRound1Ext_eq {k : ℕ} (hk : 4 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (X : _root_.SimpleGraph V) [DecidableRel X.Adj] (z : Fin k → V) :
    sepRound1Ext k hk (WL.kWlIter k X 1 z) = extCount X z := by
  classical
  unfold sepRound1Ext extCount
  congr 1
  · congr 1
    apply propext
    refine forall_congr' fun a => forall_congr' fun b => imp_congr_right fun _ => ?_
    simp [WL.kWlIter, WL.kWlStep, WL.kWlInit]
  · refine Finset.prod_congr rfl fun p _ => ?_
    let m := freeOf3 hk p.1.1 p.1.2.1 p.1.2.2
    have hm1 : p.1.1 ≠ m := (freeOf3_ne₁ hk p.1.1 p.1.2.1 p.1.2.2).symm
    have hm2 : p.1.2.1 ≠ m := (freeOf3_ne₂ hk p.1.1 p.1.2.1 p.1.2.2).symm
    have hm3 : p.1.2.2 ≠ m := (freeOf3_ne₃ hk p.1.1 p.1.2.1 p.1.2.2).symm
    dsimp only [WL.kWlIter, WL.kWlStep]
    rw [Multiset.map_map]
    change (∑ w : V,
      if (WL.kWlInit k X (Function.update z m w) m p.1.1).2 &&
         (WL.kWlInit k X (Function.update z m w) m p.1.2.1).2 &&
         (WL.kWlInit k X (Function.update z m w) m p.1.2.2).2 then 1 else 0)
      = commonNbr3 X (z p.1.1) (z p.1.2.1) (z p.1.2.2)
    unfold commonNbr3
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [WL.kWlInit, Function.update_self, Function.update_of_ne hm1,
      Function.update_of_ne hm2, Function.update_of_ne hm3, Bool.and_eq_true, decide_eq_true_eq]
    by_cases h : X.Adj w (z p.1.1) ∧ X.Adj w (z p.1.2.1) ∧ X.Adj w (z p.1.2.2)
    · rw [ite_eq_left (by tauto), ite_eq_left h]
    · rw [ite_eq_right (by tauto), ite_eq_right h]

/-- **`f133` Lemma 2.3 (Separate Round 1)**: for every `k ≥ 4`, identical round-1 separate
`k`-WL color histograms imply identical homomorphism counts from `f133Template k`. -/
theorem homCount_template_eq_of_separate_round1 {k : ℕ} (hk : 4 ≤ k)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) [DecidableRel X₀.Adj]
    (X₁ : _root_.SimpleGraph V₁) [DecidableRel X₁.Adj]
    (h1 : Finset.univ.val.map (WL.kWlIter k X₀ 1) = Finset.univ.val.map (WL.kWlIter k X₁ 1)) :
    homCount (f133Template k) X₀ = homCount (f133Template k) X₁ := by
  have hform : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) [DecidableRel X.Adj],
      homCount (f133Template k) X
        = ((Finset.univ.val.map (WL.kWlIter k X 1)).map (sepRound1Ext k hk)).sum := by
    intro V _ _ X _
    rw [homCount_f133Template_eq_sum X, Multiset.map_map]
    change (∑ z : Fin k → V, extCount X z) = ∑ z : Fin k → V, sepRound1Ext k hk (WL.kWlIter k X 1 z)
    exact Finset.sum_congr rfl fun z _ => (sepRound1Ext_eq hk X z).symm
  rw [hform X₀, hform X₁, h1]

/-- Append one coordinate to a `k`-tuple to form a `(k + 1)`-tuple. -/
private def snocTuple {k : ℕ} {V : Type*} (x : Fin k → V) (y : V) : Fin (k + 1) → V :=
  fun i => if h : i.val < k then x ⟨i.val, h⟩ else y

private def snocEquiv (k : ℕ) (V : Type*) : ((Fin k → V) × V) ≃ (Fin (k + 1) → V) where
  toFun p := snocTuple p.1 p.2
  invFun z := (fun i => z ⟨i.val, by omega⟩, z ⟨k, by omega⟩)
  left_inv p := by
    apply Prod.ext
    · funext i
      simp [snocTuple, i.isLt]
    · simp [snocTuple]
  right_inv z := by
    funext i
    dsimp only [snocTuple]
    by_cases h : i.val < k
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      have hi := i.isLt
      congr 1
      exact Fin.ext (by dsimp; omega)

/-- Extract `commonNbr3 X (x i) (x j) (x ℓ)` from a round-1 joint `k`-WL color (`k ≥ 4`). -/
noncomputable def jointRound1Triple (k : ℕ) (hk : 4 ≤ k) (i j ℓ : Fin k)
    (c₁ : kWlJointType k 1) : ℕ :=
  let m := freeOf3 hk i j ℓ
  (c₁.2.map fun vec =>
    if (vec m m i).2 && (vec m m j).2 && (vec m m ℓ).2 then 1 else 0).sum

theorem jointRound1Triple_eq {k : ℕ} (hk : 4 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (X : _root_.SimpleGraph V) [DecidableRel X.Adj] (x : Fin k → V) (i j ℓ : Fin k) :
    jointRound1Triple k hk i j ℓ (kWlJointIter k X 1 x) = commonNbr3 X (x i) (x j) (x ℓ) := by
  classical
  let m := freeOf3 hk i j ℓ
  have hm1 : i ≠ m := (freeOf3_ne₁ hk i j ℓ).symm
  have hm2 : j ≠ m := (freeOf3_ne₂ hk i j ℓ).symm
  have hm3 : ℓ ≠ m := (freeOf3_ne₃ hk i j ℓ).symm
  change ((Finset.univ.val.map fun w : V => fun r : Fin k => WL.kWlInit k X (Function.update x r w)).map
    fun vec => if (vec m m i).2 && (vec m m j).2 && (vec m m ℓ).2 then 1 else 0).sum
    = commonNbr3 X (x i) (x j) (x ℓ)
  rw [Multiset.map_map]
  change (∑ w : V,
    if (WL.kWlInit k X (Function.update x m w) m i).2 &&
       (WL.kWlInit k X (Function.update x m w) m j).2 &&
       (WL.kWlInit k X (Function.update x m w) m ℓ).2 then 1 else 0)
    = commonNbr3 X (x i) (x j) (x ℓ)
  unfold commonNbr3
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [WL.kWlInit, Function.update_self, Function.update_of_ne hm1,
    Function.update_of_ne hm2, Function.update_of_ne hm3, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : X.Adj w (x i) ∧ X.Adj w (x j) ∧ X.Adj w (x ℓ)
  · rw [ite_eq_left (by tauto), ite_eq_left h]
  · rw [ite_eq_right (by tauto), ite_eq_right h]

/-- Read adjacency of `(a, b)` (`a < b` in `Fin (k + 1)`) from `(c₁(x), fun m => c₁(update x m y))`. -/
noncomputable def jointRound2Adj (k : ℕ) (hk : 4 ≤ k)
    (c₁x : kWlJointType k 1) (vec : Fin k → kWlJointType k 1)
    (a b : Fin (k + 1)) (hab : a < b) : Bool :=
  let a' : Fin k := ⟨a.val, by omega⟩
  if hb : b.val < k then
    (c₁x.1 a' ⟨b.val, hb⟩).2
  else
    let m := freeOf3 hk a' a' a'
    ((vec m).1 a' m).2

/-- Read triple common-neighbor count for `p : HelperIdx (k + 1)` from `(c₁(x), vec)`. -/
noncomputable def jointRound2Triple (k : ℕ) (hk : 4 ≤ k)
    (c₁x : kWlJointType k 1) (vec : Fin k → kWlJointType k 1)
    (p : HelperIdx (k + 1)) : ℕ :=
  let i' : Fin k := ⟨p.1.1.val, by have := p.2.1; omega⟩
  if hj : p.1.2.1.val < k then
    let j' : Fin k := ⟨p.1.2.1.val, hj⟩
    if hℓ : p.1.2.2.val < k then
      jointRound1Triple k hk i' j' ⟨p.1.2.2.val, hℓ⟩ c₁x
    else
      let m := freeOf3 hk i' j' j'
      jointRound1Triple k hk i' j' m (vec m)
  else
    have hℓ : p.1.2.2.val < k := by
      have hne : p.1.2.2 ≠ p.1.2.1 := p.2.2.2
      have hjeq : p.1.2.1.val = k := by omega
      by_contra hge
      exact hne (Fin.ext (by omega))
    let ℓ' : Fin k := ⟨p.1.2.2.val, hℓ⟩
    let m := freeOf3 hk i' ℓ' ℓ'
    jointRound1Triple k hk i' m ℓ' (vec m)

/-- Graph-independent extraction of `extCount X (snocTuple x y)` at joint round 2 (`k ≥ 4`). -/
noncomputable def jointRound2Ext (k : ℕ) (hk : 4 ≤ k)
    (c₁x : kWlJointType k 1) (vec : Fin k → kWlJointType k 1) : ℕ :=
  (if ∀ (a b : Fin (k + 1)) (hab : a < b), jointRound2Adj k hk c₁x vec a b hab = true then 1 else 0) *
    ∏ p : HelperIdx (k + 1), jointRound2Triple k hk c₁x vec p

/-- Sum `jointRound2Ext` over the replacement multiset of a round-2 joint `k`-WL color. -/
noncomputable def jointRound2Sum (k : ℕ) (hk : 4 ≤ k) (c₂ : kWlJointType k 2) : ℕ :=
  (c₂.2.map (jointRound2Ext k hk c₂.1)).sum

theorem jointRound2Ext_eq {k : ℕ} (hk : 4 ≤ k) {V : Type*} [Fintype V] [DecidableEq V]
    (X : _root_.SimpleGraph V) [DecidableRel X.Adj] (x : Fin k → V) (y : V) :
    jointRound2Ext k hk (kWlJointIter k X 1 x) (fun m => kWlJointIter k X 1 (Function.update x m y))
      = extCount X (snocTuple x y) := by
  classical
  unfold jointRound2Ext extCount
  congr 1
  · congr 1
    apply propext
    refine forall_congr' fun a => forall_congr' fun b => forall_congr' fun hab => ?_
    unfold jointRound2Adj
    have ha : a.val < k := by omega
    by_cases hb : b.val < k
    · simp only [dite_eq_left hb, snocTuple, dite_eq_left ha, kWlJointIter, kWlJointStep, WL.kWlInit,
        decide_eq_true_eq]
    · simp only [dite_eq_right hb, snocTuple, dite_eq_left ha]
      let a' : Fin k := ⟨a.val, ha⟩
      let m := freeOf3 hk a' a' a'
      have hma : a' ≠ m := (freeOf3_ne₁ hk a' a' a').symm
      change decide (X.Adj (Function.update x m y a') (Function.update x m y m)) = true ↔ X.Adj (x a') y
      rw [Function.update_self, Function.update_of_ne hma, decide_eq_true_eq]
  · refine Finset.prod_congr rfl fun p _ => ?_
    unfold jointRound2Triple
    have hi : p.1.1.val < k := by have := p.2.1; omega
    let i' : Fin k := ⟨p.1.1.val, hi⟩
    by_cases hj : p.1.2.1.val < k
    · simp only [dite_eq_left hj]
      let j' : Fin k := ⟨p.1.2.1.val, hj⟩
      by_cases hℓ : p.1.2.2.val < k
      · simp only [dite_eq_left hℓ, jointRound1Triple_eq, snocTuple, dite_eq_left hi, dite_eq_left hj]
      · simp only [dite_eq_right hℓ, jointRound1Triple_eq, snocTuple, dite_eq_left hi, dite_eq_left hj]
        let m := freeOf3 hk i' j' j'
        have hmi : i' ≠ m := (freeOf3_ne₁ hk i' j' j').symm
        have hmj : j' ≠ m := (freeOf3_ne₂ hk i' j' j').symm
        change commonNbr3 X (Function.update x m y i') (Function.update x m y j') (Function.update x m y m)
          = commonNbr3 X (x i') (x j') y
        rw [Function.update_self, Function.update_of_ne hmi, Function.update_of_ne hmj]
    · simp only [dite_eq_right hj, jointRound1Triple_eq]
      have hℓ : p.1.2.2.val < k := by
        have hne : p.1.2.2 ≠ p.1.2.1 := p.2.2.2
        by_contra hge; exact hne (Fin.ext (by omega))
      let ℓ' : Fin k := ⟨p.1.2.2.val, hℓ⟩
      let m := freeOf3 hk i' ℓ' ℓ'
      have hmi : i' ≠ m := (freeOf3_ne₁ hk i' ℓ' ℓ').symm
      have hmℓ : ℓ' ≠ m := (freeOf3_ne₂ hk i' ℓ' ℓ').symm
      simp only [snocTuple, dite_eq_left hi, dite_eq_right hj, dite_eq_left hℓ]
      change commonNbr3 X (Function.update x m y i') (Function.update x m y m) (Function.update x m y ℓ')
        = commonNbr3 X (x i') y (x ℓ')
      rw [Function.update_self, Function.update_of_ne hmi, Function.update_of_ne hmℓ]

/-- **`f133` Lemma 2.3 (Joint Round 2)**: for every `k ≥ 4`, identical round-2 joint
`k`-WL color histograms imply identical homomorphism counts from `f133Template (k + 1)`. -/
theorem homCount_template_eq_of_joint_round2 {k : ℕ} (hk : 4 ≤ k)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) [DecidableRel X₀.Adj]
    (X₁ : _root_.SimpleGraph V₁) [DecidableRel X₁.Adj]
    (h2 : Finset.univ.val.map (kWlJointIter k X₀ 2) = Finset.univ.val.map (kWlJointIter k X₁ 2)) :
    homCount (f133Template (k + 1)) X₀ = homCount (f133Template (k + 1)) X₁ := by
  have hform : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) [DecidableRel X.Adj],
      homCount (f133Template (k + 1)) X
        = ((Finset.univ.val.map (kWlJointIter k X 2)).map (jointRound2Sum k hk)).sum := by
    intro V _ _ X _
    rw [homCount_f133Template_eq_sum X, Multiset.map_map]
    change (∑ z : Fin (k + 1) → V, extCount X z)
      = ∑ x : Fin k → V, jointRound2Sum k hk (kWlJointIter k X 2 x)
    rw [← Fintype.sum_equiv (snocEquiv k V) (fun p => extCount X (snocTuple p.1 p.2))
      (fun z => extCount X z) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    change (∑ y : V, extCount X (snocTuple x y))
      = ((Finset.univ.val.map fun y : V => fun m : Fin k => kWlJointIter k X 1 (Function.update x m y)).map
          (jointRound2Ext k hk (kWlJointIter k X 1 x))).sum
    rw [Multiset.map_map]
    change (∑ y : V, extCount X (snocTuple x y))
      = ∑ y : V, jointRound2Ext k hk (kWlJointIter k X 1 x)
          (fun m => kWlJointIter k X 1 (Function.update x m y))
    exact Finset.sum_congr rfl fun y _ => (jointRound2Ext_eq hk X x y).symm
  rw [hform X₀, hform X₁, h2]

/-! ### §5B. `f133` Lemma 2.2: Rooted-Count `ℚ`-Algebra Preservation (`tw ≤ t - 1 ⟹ k`-WL) -/

/-- A `k`-rooted finite simple graph on `Fin n` equipped with a tree decomposition
of bag size at most `t` whose designated bag `rootNode` contains all `k` roots. -/
structure RootedTD (k t : ℕ) where
  n : ℕ
  F : _root_.SimpleGraph (Fin n)
  td : TreeDecomposition F t
  roots : Fin k → Fin n
  rootNode : td.Node
  roots_in_bag : ∀ i : Fin k, roots i ∈ td.bag rootNode

/-- Number of homomorphisms `R.F →g X` mapping `R.roots i ↦ x i` (`ℚ`-valued). -/
noncomputable def rootedHomCount {k t : ℕ} (R : RootedTD k t)
    {V : Type*} (X : _root_.SimpleGraph V) (x : Fin k → V) : ℚ :=
  (Nat.card {φ : R.F →g X // ∀ i : Fin k, φ (R.roots i) = x i} : ℚ)

private theorem nat_card_zero_of_isEmpty {α : Type*} (h : α → False) : Nat.card α = 0 := by
  have : IsEmpty α := ⟨h⟩
  let : Fintype α := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

/-- Summing `rootedHomCount R X x` over all `k`-tuples `x` recovers `homCount R.F X`. -/
theorem sum_rootedHomCount {k t : ℕ} (R : RootedTD k t)
    {V : Type*} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) :
    (∑ x : Fin k → V, rootedHomCount R X x) = (homCount R.F X : ℚ) := by
  classical
  let : Fintype (R.F →g X) := homFintype R.F X
  let : ∀ x : Fin k → V, Fintype {φ : R.F →g X // ∀ i : Fin k, φ (R.roots i) = x i} :=
    fun _ => Subtype.fintype _
  unfold rootedHomCount homCount
  rw [← Nat.cast_sum]
  congr 1
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun p => p.2.1
      invFun := fun φ => ⟨fun i => φ (R.roots i), ⟨φ, fun _ => rfl⟩⟩
      left_inv := fun ⟨x, ⟨φ, hφ⟩⟩ => by
        have hx : (fun i => φ (R.roots i)) = x := funext hφ
        cases hx
        rfl
      right_inv := fun _ => rfl }

/-- Combined tuple space for two fixed finite graphs `X₀` and `X₁`. -/
abbrev PairTuple (k : ℕ) (V₀ V₁ : Type*) : Type _ := (Fin k → V₀) ⊕ (Fin k → V₁)

/-- Simultaneous evaluation of a `RootedTD k t` on `PairTuple k V₀ V₁`. -/
noncomputable def evalRooted {k t : ℕ} {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    (R : RootedTD k t) : PairTuple k V₀ V₁ → ℚ
  | Sum.inl x => rootedHomCount R X₀ x
  | Sum.inr y => rootedHomCount R X₁ y

/-- The `ℚ`-subspace `A_t` spanned by rooted homomorphism counts of bag size `≤ t`. -/
noncomputable def algSubmodule (k t : ℕ) {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁) :
    Submodule ℚ (PairTuple k V₀ V₁ → ℚ) :=
  Submodule.span ℚ (Set.range (evalRooted (k := k) (t := t) X₀ X₁))

/-- Difference of total sums on `X₀` vs `X₁`, as a `ℚ`-linear functional. -/
noncomputable def diffSum (k : ℕ) {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁] :
    (PairTuple k V₀ V₁ → ℚ) →ₗ[ℚ] ℚ where
  toFun f := (∑ x : Fin k → V₀, f (Sum.inl x)) - (∑ y : Fin k → V₁, f (Sum.inr y))
  map_add' f g := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- If `X₀` and `X₁` agree on `homCount F` for all `F` on `Fin n` of bag size `≤ t`,
then every function in `algSubmodule k t X₀ X₁` has equal sum on `X₀` and `X₁`. -/
theorem algSubmodule_sum_eq {k t : ℕ} {V₀ V₁ : Type*}
    [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    {X₀ : _root_.SimpleGraph V₀} {X₁ : _root_.SimpleGraph V₁}
    (hhom : ∀ (n : ℕ) (F : _root_.SimpleGraph (Fin n)),
      Nonempty (TreeDecomposition F t) → homCount F X₀ = homCount F X₁)
    {f : PairTuple k V₀ V₁ → ℚ} (hf : f ∈ algSubmodule k t X₀ X₁) :
    (∑ x : Fin k → V₀, f (Sum.inl x)) = ∑ y : Fin k → V₁, f (Sum.inr y) := by
  have hle : algSubmodule k t X₀ X₁ ≤ LinearMap.ker (diffSum k (V₀ := V₀) (V₁ := V₁)) := by
    rw [algSubmodule, Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (∑ x : Fin k → V₀, rootedHomCount R X₀ x) - (∑ y : Fin k → V₁, rootedHomCount R X₁ y) = 0
    rw [sum_rootedHomCount R X₀, sum_rootedHomCount R X₁, hhom R.n R.F ⟨R.td⟩, sub_self]
  have h0 : diffSum k f = 0 := hle hf
  exact sub_eq_zero.mp h0

/-- Trivial one-bag tree decomposition for any graph on `Fin n` with `n ≤ t`. -/
private def singleBagTD {n t : ℕ} (hnt : n ≤ t) (F : _root_.SimpleGraph (Fin n)) :
    TreeDecomposition F t where
  Node := Unit
  tree := ⊥
  isTree := by
    rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨@_root_.SimpleGraph.Connected.mk _ _
      (fun u v => by cases u; cases v; exact _root_.SimpleGraph.Reachable.refl ()) ⟨()⟩, ?_⟩
    have h0 : (⊥ : _root_.SimpleGraph Unit).edgeSet = ∅ := by ext e; simp
    rw [h0]
    simp
  bag := fun _ => Finset.univ
  bag_card_le := fun _ => by simp [hnt]
  edge_covered := fun _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
  vertex_nonempty := fun _ => ⟨(), Finset.mem_univ _⟩
  vertex_connected := fun _ _ _ _ _ _ _ _ _ => Finset.mem_univ _

/-- Constant `1` belongs to `algSubmodule k t X₀ X₁` whenever `k ≤ t`. -/
theorem const_one_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [Fintype V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁) :
    (fun _ : PairTuple k V₀ V₁ => (1 : ℚ)) ∈ algSubmodule k t X₀ X₁ := by
  let R : RootedTD k t :=
    { n := k, F := ⊥, td := singleBagTD hkt ⊥, roots := id, rootNode := (),
      roots_in_bag := fun _ => Finset.mem_univ _ }
  have heq : evalRooted X₀ X₁ R = fun _ => (1 : ℚ) := by
    have h1 : ∀ {V : Type u} (X : _root_.SimpleGraph V) (x : Fin k → V),
        rootedHomCount R X x = 1 := by
      intro V X x
      unfold rootedHomCount
      have e : {φ : R.F →g X // ∀ i : Fin k, φ (R.roots i) = x i} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨{ toFun := x, map_rel' := fun h => False.elim h }, fun _ => rfl⟩
          left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (by ext i; exact (hφ i).symm)
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_unique]
      norm_num
    funext z
    cases z with
    | inl x => exact h1 X₀ x
    | inr y => exact h1 X₁ y
  rw [← heq]
  exact Submodule.subset_span ⟨R, rfl⟩

/-- Equality indicator `1_{z i = z j}` belongs to `algSubmodule k t X₀ X₁` whenever `k ≤ t`. -/
theorem eqInd_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [Fintype V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    (i j : Fin k) :
    (fun z : PairTuple k V₀ V₁ => match z with
      | Sum.inl x => if x i = x j then (1 : ℚ) else 0
      | Sum.inr y => if y i = y j then (1 : ℚ) else 0) ∈ algSubmodule k t X₀ X₁ := by
  classical
  by_cases hij : i = j
  · subst hij
    have h1eq : (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x => if x i = x i then (1 : ℚ) else 0
        | Sum.inr y => if y i = y i then (1 : ℚ) else 0) = fun _ => 1 := by
      funext z; cases z <;> simp
    rw [h1eq]
    exact const_one_mem_algSubmodule hkt X₀ X₁
  · let S := {a : Fin k // a ≠ j}
    let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    have hcard_le : Fintype.card S ≤ t := by
      calc Fintype.card S ≤ Fintype.card (Fin k) := Fintype.card_subtype_le _
        _ = k := Fintype.card_fin k
        _ ≤ t := hkt
    let rootsS : Fin k → S := fun a => if h : a = j then ⟨i, hij⟩ else ⟨a, h⟩
    let R : RootedTD k t :=
      { n := Fintype.card S
        F := ⊥
        td := singleBagTD hcard_le ⊥
        roots := fun a => eS (rootsS a)
        rootNode := ()
        roots_in_bag := fun _ => Finset.mem_univ _ }
    have hcount : ∀ {V : Type u} (X : _root_.SimpleGraph V) (x : Fin k → V),
        rootedHomCount R X x = if x i = x j then 1 else 0 := by
      intro V X x
      unfold rootedHomCount
      by_cases hxeq : x i = x j
      · rw [ite_eq_left hxeq]
        have e : {φ : R.F →g X // ∀ a : Fin k, φ (R.roots a) = x a} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ =>
              ⟨{ toFun := fun b => x (eS.symm b).1, map_rel' := fun h => False.elim h }, fun a => by
                dsimp only [R, rootsS]
                by_cases ha : a = j
                · subst ha; simp [hxeq]
                · simp [ha]⟩
            left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (by
              ext b
              let s := eS.symm b
              have hs : R.roots s.1 = b := by
                dsimp only [R, rootsS]
                rw [dite_eq_right s.2]
                exact eS.apply_symm_apply b
              change x s.1 = φ b
              rw [← hs]
              exact (hφ s.1).symm)
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_unique]
        norm_num
      · rw [ite_eq_right hxeq]
        rw [nat_card_zero_of_isEmpty (fun ⟨φ, hφ⟩ => hxeq (by
          have hri : R.roots i = R.roots j := by
            dsimp only [R, rootsS]
            rw [dite_eq_right hij, dite_eq_left rfl]
          rw [← hφ i, ← hφ j, hri]))]
        norm_num
    have heq : evalRooted X₀ X₁ R = fun z => match z with
        | Sum.inl x => if x i = x j then 1 else 0
        | Sum.inr y => if y i = y j then 1 else 0 := by
      funext z
      cases z with
      | inl x => exact hcount X₀ x
      | inr y => exact hcount X₁ y
    rw [← heq]
    exact Submodule.subset_span ⟨R, rfl⟩

/-- Adjacency indicator `1_{X.Adj (z i) (z j)}` belongs to `algSubmodule k t X₀ X₁` whenever `k ≤ t`. -/
theorem adjInd_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [Fintype V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    (i j : Fin k) :
    (fun z : PairTuple k V₀ V₁ => match z with
      | Sum.inl x => if X₀.Adj (x i) (x j) then (1 : ℚ) else 0
      | Sum.inr y => if X₁.Adj (y i) (y j) then (1 : ℚ) else 0) ∈ algSubmodule k t X₀ X₁ := by
  classical
  by_cases hij : i = j
  · subst hij
    have hzero : (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x => if X₀.Adj (x i) (x i) then (1 : ℚ) else 0
        | Sum.inr y => if X₁.Adj (y i) (y i) then (1 : ℚ) else 0)
        = (0 : PairTuple k V₀ V₁ → ℚ) := by
      funext z
      cases z with
      | inl x => simp
      | inr y => simp
    rw [hzero]
    exact Submodule.zero_mem _
  · let Fij : _root_.SimpleGraph (Fin k) :=
      { Adj := fun a b => (a = i ∧ b = j) ∨ (a = j ∧ b = i)
        symm := ⟨fun _ _ h => h.symm.imp And.symm And.symm⟩
        loopless := ⟨fun a h => by
          rcases h with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
          · exact hij h2
          · exact hij h2.symm⟩ }
    let R : RootedTD k t :=
      { n := k, F := Fij, td := singleBagTD hkt Fij, roots := id, rootNode := (),
        roots_in_bag := fun _ => Finset.mem_univ _ }
    have hcount : ∀ {V : Type u} (X : _root_.SimpleGraph V) (x : Fin k → V),
        rootedHomCount R X x = if X.Adj (x i) (x j) then 1 else 0 := by
      intro V X x
      unfold rootedHomCount
      by_cases hadj : X.Adj (x i) (x j)
      · rw [ite_eq_left hadj]
        have e : {φ : R.F →g X // ∀ a : Fin k, φ (R.roots a) = x a} ≃ Unit :=
          { toFun := fun _ => ()
            invFun := fun _ =>
              ⟨{ toFun := x
                 map_rel' := by
                   intro a b h
                   rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
                   · rw [ha, hb]; exact hadj
                   · rw [ha, hb]; exact hadj.symm }, fun _ => rfl⟩
            left_inv := fun ⟨φ, hφ⟩ => Subtype.ext (by ext a; exact (hφ a).symm)
            right_inv := fun _ => rfl }
        rw [Nat.card_congr e, Nat.card_unique]
        norm_num
      · rw [ite_eq_right hadj]
        rw [nat_card_zero_of_isEmpty (fun ⟨φ, hφ⟩ => hadj (by
          have h1 : X.Adj (φ i) (φ j) := φ.map_adj (Or.inl ⟨rfl, rfl⟩)
          have hi : φ i = x i := hφ i
          have hj : φ j = x j := hφ j
          rwa [hi, hj] at h1))]
        norm_num
    have heq : evalRooted X₀ X₁ R = fun z => match z with
        | Sum.inl x => if X₀.Adj (x i) (x j) then 1 else 0
        | Sum.inr y => if X₁.Adj (y i) (y j) then 1 else 0 := by
      funext z
      cases z with
      | inl x => exact hcount X₀ x
      | inr y => exact hcount X₁ y
    rw [← heq]
    exact Submodule.subset_span ⟨R, rfl⟩

/-! #### Reusable Hub-Star Tree Construction (shared by Separate Replacement & Star Gluing) -/

/-- Tree obtained by attaching `s` finite trees `T r` at designated root nodes `root r`
to a single central hub node `none`. -/
private def hubTree {s : ℕ} {Node : Fin s → Type}
    (T : ∀ r : Fin s, _root_.SimpleGraph (Node r)) (root : ∀ r : Fin s, Node r) :
    _root_.SimpleGraph (Option ((r : Fin s) × Node r)) where
  Adj u v :=
    match u, v with
    | none, some ⟨r, w⟩ => w = root r
    | some ⟨r, w⟩, none => w = root r
    | some ⟨r₁, w₁⟩, some ⟨r₂, w₂⟩ => ∃ h : r₁ = r₂, (T r₂).Adj (h ▸ w₁) w₂
    | none, none => False
  symm := ⟨by
    intro u v h
    cases u with
    | none =>
      cases v with
      | none => exact h
      | some p => exact h
    | some p =>
      cases v with
      | none => exact h
      | some q =>
        rcases p with ⟨r₁, w₁⟩
        rcases q with ⟨r₂, w₂⟩
        rcases h with ⟨rfl, hadj⟩
        exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u with
    | none => exact h
    | some p =>
      rcases p with ⟨r, w⟩
      rcases h with ⟨_, hadj⟩
      exact (T r).loopless.irrefl w hadj⟩

/-- Lift a walk in tree `T r` into `hubTree T root`. -/
private def hubLiftWalk {s : ℕ} {Node : Fin s → Type}
    (T : ∀ r : Fin s, _root_.SimpleGraph (Node r)) (root : ∀ r : Fin s, Node r)
    (r : Fin s) {w₁ w₂ : Node r} :
    (T r).Walk w₁ w₂ → (hubTree T root).Walk (some ⟨r, w₁⟩) (some ⟨r, w₂⟩)
  | .nil => .nil
  | @SimpleGraph.Walk.cons _ _ _ v _ h q =>
      _root_.SimpleGraph.Walk.cons (v := some ⟨r, v⟩) ⟨rfl, h⟩ (hubLiftWalk T root r q)

private theorem hubLiftWalk_support {s : ℕ} {Node : Fin s → Type}
    (T : ∀ r : Fin s, _root_.SimpleGraph (Node r)) (root : ∀ r : Fin s, Node r)
    (r : Fin s) {w₁ w₂ : Node r} (q : (T r).Walk w₁ w₂) :
    (hubLiftWalk T root r q).support = q.support.map (fun w => some ⟨r, w⟩) := by
  induction q with
  | nil => rfl
  | @cons u v w h q' ih =>
    change some ⟨r, u⟩ :: (hubLiftWalk T root r q').support
      = some ⟨r, u⟩ :: q'.support.map (fun z => some ⟨r, z⟩)
    rw [ih]

/-- Every vertex in `(p.append q).support` lies in `p.support` or `q.support`. -/
private theorem mem_support_append_of_mem {α : Type*} {G : _root_.SimpleGraph α}
    {a b c : α} (p : G.Walk a b) (q : G.Walk b c) {z : α} (hz : z ∈ (p.append q).support) :
    z ∈ p.support ∨ z ∈ q.support := by
  induction p with
  | nil => exact Or.inr hz
  | cons h p' ih =>
    simp only [_root_.SimpleGraph.Walk.cons_append, _root_.SimpleGraph.Walk.support_cons,
      List.mem_cons] at hz ⊢
    rcases hz with rfl | htail
    · exact Or.inl (Or.inl rfl)
    · rcases ih q htail with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2

/-- `hubTree T root` is a finite tree whenever each `T r` is a finite tree. -/
private theorem hubTree_isTree {s : ℕ} {Node : Fin s → Type}
    [∀ r, Fintype (Node r)] [∀ r, DecidableEq (Node r)]
    (T : ∀ r : Fin s, _root_.SimpleGraph (Node r))
    (hT : ∀ r : Fin s, (T r).IsTree) (root : ∀ r : Fin s, Node r) :
    (hubTree T root).IsTree := by
  classical
  have hreach_none : ∀ u : Option ((r : Fin s) × Node r), (hubTree T root).Reachable u none := by
    intro u
    cases u with
    | none => exact _root_.SimpleGraph.Reachable.refl none
    | some p =>
      rcases p with ⟨r, w⟩
      obtain ⟨q⟩ := (hT r).connected.preconnected w (root r)
      have h1 : (hubTree T root).Reachable (some ⟨r, w⟩) (some ⟨r, root r⟩) :=
        ⟨hubLiftWalk T root r q⟩
      have h2 : (hubTree T root).Adj (some ⟨r, root r⟩) none := rfl
      exact h1.trans h2.reachable
  have hconn : (hubTree T root).Connected :=
    @_root_.SimpleGraph.Connected.mk _ _
      (fun u v => (hreach_none u).trans (hreach_none v).symm) ⟨none⟩
  -- Edge count via `Finset.card_bij` from `Fin s ⊕ ((r : Fin s) × (T r).edgeSet)` to `edgeFinset`
  have hedge_card : (hubTree T root).edgeFinset.card
      = s + ∑ r : Fin s, Fintype.card (T r).edgeSet := by
    let Src := Fin s ⊕ ((r : Fin s) × (T r).edgeSet)
    let f : Src → Sym2 (Option ((r : Fin s) × Node r)) := fun x =>
      match x with
      | Sum.inl r => s(none, some ⟨r, root r⟩)
      | Sum.inr ⟨r, ⟨e, _⟩⟩ => e.map (fun w => some ⟨r, w⟩)
    have hbij : (Finset.univ : Finset Src).card = (hubTree T root).edgeFinset.card := by
      refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
      · intro x _
        rw [_root_.SimpleGraph.mem_edgeFinset]
        rcases x with r | ⟨r, ⟨e, he⟩⟩
        · exact rfl
        · dsimp only [f]
          induction e using Sym2.ind with
          | _ a b =>
            rw [Sym2.map_mk]
            exact ⟨rfl, he⟩
      · intro x₁ _ x₂ _ hfx
        rcases x₁ with r₁ | ⟨r₁, ⟨e₁, he₁⟩⟩ <;> rcases x₂ with r₂ | ⟨r₂, ⟨e₂, he₂⟩⟩
        · dsimp only [f] at hfx
          rw [Sym2.eq_iff] at hfx
          rcases hfx with ⟨_, h⟩ | ⟨h, _⟩
          · have hr : r₁ = r₂ := congrArg Sigma.fst (Option.some.inj h)
            rw [hr]
          · cases h
        · dsimp only [f] at hfx
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hfx
            rcases hfx with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · dsimp only [f] at hfx
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            rw [Sym2.map_mk, Sym2.eq_iff] at hfx
            rcases hfx with ⟨h, _⟩ | ⟨_, h⟩ <;> cases h
        · dsimp only [f] at hfx
          induction e₁ using Sym2.ind with
          | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with
            | _ a₂ b₂ =>
              rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at hfx
              rcases hfx with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · have hpa := Option.some.inj ha
                have hpb := Option.some.inj hb
                have hr : r₁ = r₂ := congrArg Sigma.fst hpa
                subst hr
                have ha' : a₁ = a₂ := eq_of_heq (Sigma.mk.inj hpa).2
                have hb' : b₁ = b₂ := eq_of_heq (Sigma.mk.inj hpb).2
                subst ha'; subst hb'; rfl
              · have hpa := Option.some.inj ha
                have hpb := Option.some.inj hb
                have hr : r₁ = r₂ := congrArg Sigma.fst hpa
                subst hr
                have ha' : a₁ = b₂ := eq_of_heq (Sigma.mk.inj hpa).2
                have hb' : b₁ = a₂ := eq_of_heq (Sigma.mk.inj hpb).2
                subst ha'; subst hb'
                congr 1
                apply Sigma.ext
                · rfl
                · apply heq_of_eq; exact Subtype.ext Sym2.eq_swap
      · intro e he
        rw [_root_.SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          cases u with
          | none =>
            cases v with
            | none => exact False.elim he
            | some q =>
              rcases q with ⟨r, w⟩
              have hw : w = root r := he
              subst hw
              exact ⟨Sum.inl r, Finset.mem_univ _, rfl⟩
          | some p =>
            cases v with
            | none =>
              rcases p with ⟨r, w⟩
              have hw : w = root r := he
              subst hw
              exact ⟨Sum.inl r, Finset.mem_univ _, Sym2.eq_swap⟩
            | some q =>
              rcases p with ⟨r₁, w₁⟩
              rcases q with ⟨r₂, w₂⟩
              rcases he with ⟨rfl, hadj⟩
              exact ⟨Sum.inr ⟨r₁, ⟨s(w₁, w₂), hadj⟩⟩, Finset.mem_univ _, rfl⟩
    rw [← hbij, Finset.card_univ]
    simp [Src, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
  have htree_cards : ∀ r : Fin s, Fintype.card (T r).edgeSet + 1 = Fintype.card (Node r) := by
    intro r
    have hc := (_root_.SimpleGraph.isTree_iff_connected_and_card.mp (hT r)).2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact hc
  rw [_root_.SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← _root_.SimpleGraph.edgeFinset_card,
    hedge_card, Fintype.card_option, Fintype.card_sigma]
  have hsum : (∑ r : Fin s, Fintype.card (Node r)) = (∑ r : Fin s, Fintype.card (T r).edgeSet) + s := by
    calc (∑ r : Fin s, Fintype.card (Node r))
        = ∑ r : Fin s, (Fintype.card (T r).edgeSet + 1) :=
            Finset.sum_congr rfl fun r _ => (htree_cards r).symm
      _ = (∑ r : Fin s, Fintype.card (T r).edgeSet) + ∑ _r : Fin s, 1 := Finset.sum_add_distrib
      _ = (∑ r : Fin s, Fintype.card (T r).edgeSet) + s := by simp
  omega

/-- Path support containment in any tree: the unique path between `a` and `b`
uses only vertices appearing on ANY given walk between `a` and `b`. -/
private theorem tree_path_support_subset_walk {Node : Type*} {T : _root_.SimpleGraph Node}
    (hT : T.IsTree) {a b : Node} (w : T.Walk a b) (p : T.Walk a b) (hp : p.IsPath)
    {c : Node} (hc : c ∈ p.support) : c ∈ w.support := by
  have hbp : w.toPath = ⟨p, hp⟩ := (hT.isAcyclic.subsingleton_path a b).elim w.toPath ⟨p, hp⟩
  have hbp' : w.toPath.1 = p := congrArg Subtype.val hbp
  rw [← hbp'] at hc
  exact _root_.SimpleGraph.Walk.support_bypass_subset_support w hc

/-! #### Separate Replacement Closure (`k ≤ t`) -/

/-- Separate replacement operator `(sepSum i₀ f)(X, x) = ∑_w f(X, x[i₀ ← w])`. -/
noncomputable def sepSum {k : ℕ} {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (i₀ : Fin k) : (PairTuple k V₀ V₁ → ℚ) →ₗ[ℚ] (PairTuple k V₀ V₁ → ℚ) where
  toFun f z := match z with
    | Sum.inl x => ∑ w : V₀, f (Sum.inl (Function.update x i₀ w))
    | Sum.inr y => ∑ w : V₁, f (Sum.inr (Function.update y i₀ w))
  map_add' f g := by
    funext z
    cases z <;> simp [Finset.sum_add_distrib]
  map_smul' c f := by
    funext z
    cases z <;> simp [Finset.mul_sum]

/-- Add one fresh isolated vertex `Fin.last R.n` as the new `i₀`-th root and attach
a single leaf bag containing the new roots (size `≤ k ≤ t`). -/
private noncomputable def sepReplaceTD {k t : ℕ} (hkt : k ≤ t)
    (R : RootedTD k t) (i₀ : Fin k) : RootedTD k t := by
  classical
  let F' : _root_.SimpleGraph (Fin (R.n + 1)) :=
    { Adj := fun u v => ∃ (u' v' : Fin R.n), u = u'.castSucc ∧ v = v'.castSucc ∧ R.F.Adj u' v'
      symm := ⟨by
        rintro u v ⟨u', v', rfl, rfl, h⟩
        exact ⟨v', u', rfl, rfl, h.symm⟩⟩
      loopless := ⟨by
        rintro u ⟨u', v', h1, h2, h⟩
        have heq : u' = v' := Fin.castSucc_injective R.n (h1.symm.trans h2)
        subst heq
        exact R.F.loopless.irrefl u' h⟩ }
  let roots' : Fin k → Fin (R.n + 1) :=
    fun j => if j = i₀ then Fin.last R.n else (R.roots j).castSucc
  let NodeFam : Fin 1 → Type := fun _ => R.td.Node
  let TFam : ∀ r : Fin 1, _root_.SimpleGraph (NodeFam r) := fun _ => R.td.tree
  let rootFam : ∀ r : Fin 1, NodeFam r := fun _ => R.rootNode
  let T' := hubTree TFam rootFam
  have hT' : T'.IsTree := hubTree_isTree TFam (fun _ => R.td.isTree) rootFam
  let bag' : Option ((r : Fin 1) × NodeFam r) → Finset (Fin (R.n + 1)) := fun node =>
    match node with
    | none => Finset.univ.image roots'
    | some ⟨_, w⟩ => (R.td.bag w).image Fin.castSucc
  have hbag_le : ∀ node, (bag' node).card ≤ t := by
    intro node
    cases node with
    | none =>
      calc (Finset.univ.image roots').card
          ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
        _ = k := by simp
        _ ≤ t := hkt
    | some p =>
      calc ((R.td.bag p.2).image Fin.castSucc).card
          ≤ (R.td.bag p.2).card := Finset.card_image_le
        _ ≤ t := R.td.bag_card_le p.2
  have hedge_cov : ∀ {u v : Fin (R.n + 1)}, F'.Adj u v →
      ∃ node, u ∈ bag' node ∧ v ∈ bag' node := by
    rintro u v ⟨u', v', rfl, rfl, h⟩
    obtain ⟨w, hu', hv'⟩ := R.td.edge_covered h
    exact ⟨some ⟨0, w⟩, Finset.mem_image_of_mem _ hu', Finset.mem_image_of_mem _ hv'⟩
  have hvert_ne : ∀ u : Fin (R.n + 1), ∃ node, u ∈ bag' node := by
    intro u
    by_cases hlast : u = Fin.last R.n
    · subst hlast
      refine ⟨none, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, by simp [roots']⟩⟩
    · have hu_lt : u.val < R.n := by
        have := u.isLt
        by_contra hge
        exact hlast (Fin.ext (by simp [Fin.val_last]; omega))
      let u' : Fin R.n := ⟨u.val, hu_lt⟩
      have hu_eq : u'.castSucc = u := Fin.ext rfl
      obtain ⟨w, hw⟩ := R.td.vertex_nonempty u'
      exact ⟨some ⟨0, w⟩, by rw [← hu_eq]; exact Finset.mem_image_of_mem _ hw⟩
  have hvert_conn : ∀ (u : Fin (R.n + 1)) (a b : Option ((r : Fin 1) × NodeFam r)),
      u ∈ bag' a → u ∈ bag' b →
      ∀ (p : T'.Walk a b), p.IsPath → ∀ c ∈ p.support, u ∈ bag' c := by
    intro u a b ha hb p hp c hc
    by_cases hlast : u = Fin.last R.n
    · subst hlast
      have ha_none : a = none := by
        cases a with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp ha
          exact Fin.castSucc_ne_last v' hv'
      have hb_none : b = none := by
        cases b with
        | none => rfl
        | some q =>
          exfalso
          obtain ⟨v', _, hv'⟩ := Finset.mem_image.mp hb
          exact Fin.castSucc_ne_last v' hv'
      subst ha_none; subst hb_none
      have hc_eq : c ∈ (_root_.SimpleGraph.Walk.nil : T'.Walk none none).support :=
        tree_path_support_subset_walk hT' .nil p hp hc
      simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hc_eq
      subst hc_eq
      exact ha
    · have hu_lt : u.val < R.n := by
        have := u.isLt
        by_contra hge
        exact hlast (Fin.ext (by simp [Fin.val_last]; omega))
      let u' : Fin R.n := ⟨u.val, hu_lt⟩
      have hu_eq : u'.castSucc = u := Fin.ext rfl
      -- Helper: if `u ∈ bag' none`, then `u' ∈ R.td.bag R.rootNode`
      have hnone_root : u ∈ bag' none → u' ∈ R.td.bag R.rootNode := by
        intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        by_cases hji : j = i₀
        · subst hji; exfalso; simp [roots'] at hj; exact hlast hj.symm
        · simp only [roots', ite_eq_right hji] at hj
          have heq : R.roots j = u' := Fin.castSucc_injective R.n (hj.trans hu_eq.symm)
          rw [← heq]
          exact R.roots_in_bag j
      -- Build a walk `w_ab : T'.Walk a b` whose every vertex bag contains `u`.
      have hwalk_to_some : ∀ (x : Option ((r : Fin 1) × NodeFam r)), u ∈ bag' x →
          ∃ w_x : NodeFam 0, u' ∈ R.td.bag w_x ∧
            ∃ q : T'.Walk x (some ⟨0, w_x⟩), ∀ z ∈ q.support, u ∈ bag' z := by
        intro x hx
        cases x with
        | none =>
          have hrt := hnone_root hx
          have hadj : T'.Adj none (some ⟨0, R.rootNode⟩) := rfl
          refine ⟨R.rootNode, hrt, _root_.SimpleGraph.Walk.cons hadj .nil, fun z hz => ?_⟩
          simp only [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hx
          · rw [← hu_eq]; exact Finset.mem_image_of_mem _ hrt
        | some p' =>
          rcases p' with ⟨r, w⟩
          have hr0 : r = 0 := Subsingleton.elim r 0
          subst hr0
          obtain ⟨v', hv', hveq⟩ := Finset.mem_image.mp hx
          have hvu' : v' = u' := Fin.castSucc_injective R.n (hveq.trans hu_eq.symm)
          subst hvu'
          refine ⟨w, hv', .nil, fun z hz => ?_⟩
          simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
          subst hz; exact hx
      obtain ⟨w_a, hwa_mem, q_a, hqa⟩ := hwalk_to_some a ha
      obtain ⟨w_b, hwb_mem, q_b, hqb⟩ := hwalk_to_some b hb
      obtain ⟨p_mid, hp_mid⟩ := (R.td.isTree.existsUnique_path w_a w_b).exists
      let w_mid : T'.Walk (some ⟨0, w_a⟩) (some ⟨0, w_b⟩) := hubLiftWalk TFam rootFam 0 p_mid
      let w_ab : T'.Walk a b := (q_a.append w_mid).append q_b.reverse
      have hc_w := tree_path_support_subset_walk hT' w_ab p hp hc
      rcases mem_support_append_of_mem (q_a.append w_mid) q_b.reverse hc_w with h12 | h3
      · rcases mem_support_append_of_mem q_a w_mid h12 with h1 | h2
        · exact hqa c h1
        · rw [hubLiftWalk_support] at h2
          obtain ⟨w_c, hwc_supp, rfl⟩ := List.mem_map.mp h2
          have huc : u' ∈ R.td.bag w_c :=
            R.td.vertex_connected u' w_a w_b hwa_mem hwb_mem p_mid hp_mid w_c hwc_supp
          rw [← hu_eq]; exact Finset.mem_image_of_mem _ huc
      · rw [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at h3
        exact hqb c h3
  exact
    { n := R.n + 1
      F := F'
      td :=
        { Node := Option ((r : Fin 1) × NodeFam r)
          tree := T'
          isTree := hT'
          bag := bag'
          bag_card_le := hbag_le
          edge_covered := hedge_cov
          vertex_nonempty := hvert_ne
          vertex_connected := hvert_conn }
      roots := roots'
      rootNode := none
      roots_in_bag := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j) }

private theorem sepReplaceTD_roots {k t : ℕ} (hkt : k ≤ t) (R : RootedTD k t) (i₀ j : Fin k) :
    (sepReplaceTD hkt R i₀).roots j = if j = i₀ then Fin.last R.n else (R.roots j).castSucc := rfl

private theorem sepReplaceTD_count {k t : ℕ} (hkt : k ≤ t) (R : RootedTD k t) (i₀ : Fin k)
    {V : Type*} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) (x : Fin k → V) :
    rootedHomCount (sepReplaceTD hkt R i₀) X x
      = ∑ w : V, rootedHomCount R X (Function.update x i₀ w) := by
  classical
  let R' := sepReplaceTD hkt R i₀
  let : Fintype (R.F →g X) := homFintype R.F X
  let : Fintype (R'.F →g X) := homFintype R'.F X
  let : Fintype {φ : R'.F →g X // ∀ j : Fin k, φ (R'.roots j) = x j} := Subtype.fintype _
  let : ∀ w : V, Fintype {φ : R.F →g X // ∀ j : Fin k, φ (R.roots j) = Function.update x i₀ w j} :=
    fun _ => Subtype.fintype _
  unfold rootedHomCount
  rw [← Nat.cast_sum]
  congr 1
  simp_rw [Nat.card_eq_fintype_card]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨φ', hφ'⟩ =>
        ⟨φ' (R.roots i₀).castSucc,
         ⟨{ toFun := fun u => φ' u.castSucc
            map_rel' := fun {u v} huv => φ'.map_adj ⟨u, v, rfl, rfl, huv⟩ },
          fun j => by
            by_cases hji : j = i₀
            · subst hji; simp
            · rw [Function.update_of_ne hji]
              have hj := hφ' j
              rw [sepReplaceTD_roots, ite_eq_right hji] at hj
              exact hj⟩⟩
      invFun := fun ⟨w, ⟨φ, hφ⟩⟩ =>
        ⟨{ toFun := fun u =>
             if h : u.val < R.n then φ ⟨u.val, h⟩ else x i₀
           map_rel' := by
             rintro u v ⟨u', v', rfl, rfl, huv⟩
             simp only [Fin.val_castSucc, dite_eq_left u'.isLt, dite_eq_left v'.isLt]
             exact φ.map_adj huv },
         fun j => by
           change (if h : (R'.roots j).val < R.n then φ ⟨(R'.roots j).val, h⟩ else x i₀) = x j
           rw [sepReplaceTD_roots]
           by_cases hji : j = i₀
           · subst hji
             simp [Fin.val_last]
           · have hj : φ (R.roots j) = x j := by
               have := hφ j; rwa [Function.update_of_ne hji] at this
             simp only [ite_eq_right hji, Fin.val_castSucc, dite_eq_left (R.roots j).isLt]
             exact hj⟩
      left_inv := fun ⟨φ', hφ'⟩ => by
        apply Subtype.ext
        ext u
        change (if h : u.val < R.n then φ' (⟨u.val, h⟩ : Fin R.n).castSucc else x i₀) = φ' u
        by_cases hu : u.val < R.n
        · rw [dite_eq_left hu]
          congr 1
        · rw [dite_eq_right hu]
          have hult : u.val < R.n + 1 := u.isLt
          have hlast : u = Fin.last R.n := Fin.ext (by dsimp [Fin.last]; omega)
          subst hlast
          have hi := hφ' i₀
          rw [sepReplaceTD_roots, ite_eq_left rfl] at hi
          exact hi.symm
      right_inv := fun ⟨w, ⟨φ, hφ⟩⟩ => by
        have hw : φ (R.roots i₀) = w := by
          have := hφ i₀; simpa using this
        have hw' : (if h : (R.roots i₀).castSucc.val < R.n then φ ⟨(R.roots i₀).castSucc.val, h⟩ else x i₀) = w := by
          simp [(R.roots i₀).isLt, hw]
        refine Sigma.ext hw' ?_
        have h2 : ∀ (w' : V) (he : w' = w)
            (f : {ψ : R.F →g X // ∀ j : Fin k, ψ (R.roots j) = Function.update x i₀ w' j}),
            (∀ u : Fin R.n, f.1 u = φ u) → HEq f (⟨φ, hφ⟩ : {ψ : R.F →g X // ∀ j, ψ (R.roots j) = Function.update x i₀ w j}) := by
          rintro _ rfl ⟨ψ, hψ⟩ h
          exact heq_of_eq (Subtype.ext (by ext u; exact h u))
        exact h2 _ hw' _ (fun u => by
          change (if h : u.castSucc.val < R.n then φ ⟨u.castSucc.val, h⟩ else x i₀) = φ u
          simp [u.isLt]) }

/-- `algSubmodule k t X₀ X₁` is closed under `sepSum i₀` whenever `k ≤ t`. -/
theorem sepSum_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type*} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁) (i₀ : Fin k)
    {f : PairTuple k V₀ V₁ → ℚ} (hf : f ∈ algSubmodule k t X₀ X₁) :
    sepSum i₀ f ∈ algSubmodule k t X₀ X₁ := by
  have hle : algSubmodule k t X₀ X₁
      ≤ (algSubmodule k t X₀ X₁).comap (sepSum i₀ (V₀ := V₀) (V₁ := V₁)) := by
    rw [algSubmodule, Submodule.span_le]
    rintro _ ⟨R, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    have heq : sepSum i₀ (evalRooted X₀ X₁ R) = evalRooted X₀ X₁ (sepReplaceTD hkt R i₀) := by
      funext z
      cases z with
      | inl x => exact (sepReplaceTD_count hkt R i₀ X₀ x).symm
      | inr y => exact (sepReplaceTD_count hkt R i₀ X₁ y).symm
    rw [heq]
    exact Submodule.subset_span ⟨sepReplaceTD hkt R i₀, rfl⟩
  exact hle hf

/-! #### Star-Gluing Construction (`m ≤ t`): Handles both Product & Joint Replacement -/

/-- **General Star-Gluing Theorem (`f133` Lemma 2.2 decomposition invariant)**:
gluing `s` operands `R : Fin s → RootedTD k t` along an interface `Fin m` (`m ≤ t`)
via attachment maps `attach r : Fin k → Fin m` and output roots `out : Fin k → Fin m`
produces a function in `algSubmodule k t X₀ X₁` (either `0` if merging creates a loop,
or `evalRooted R_glue` on the quotient graph). -/
theorem starGlue_mem_algSubmodule {k t m s : ℕ} (hmt : m ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    (out : Fin k → Fin m) (R : Fin s → RootedTD k t) (attach : Fin s → Fin k → Fin m) :
    (fun z : PairTuple k V₀ V₁ => match z with
      | Sum.inl x =>
          ∑ g : {g : Fin m → V₀ // ∀ i : Fin k, g (out i) = x i},
            ∏ r : Fin s, rootedHomCount (R r) X₀ (fun i => g.1 (attach r i))
      | Sum.inr y =>
          ∑ g : {g : Fin m → V₁ // ∀ i : Fin k, g (out i) = y i},
            ∏ r : Fin s, rootedHomCount (R r) X₁ (fun i => g.1 (attach r i)))
      ∈ algSubmodule k t X₀ X₁ := by
  classical
  let Raw := Fin m ⊕ ((r : Fin s) × Fin (R r).n)
  let GlueStep : Raw → Raw → Prop := fun a b =>
    ∃ (r : Fin s) (i : Fin k), a = Sum.inr ⟨r, (R r).roots i⟩ ∧ b = Sum.inl (attach r i)
  let GlueSetoid : Setoid Raw := Relation.EqvGen.setoid GlueStep
  let Q := Quotient GlueSetoid
  let qMk : Raw → Q := Quotient.mk GlueSetoid
  let : Fintype Q := Fintype.ofSurjective qMk Quotient.exists_rep
  let RawEdge : Q → Q → Prop := fun p q =>
    ∃ (r : Fin s) (u v : Fin (R r).n),
      qMk (Sum.inr ⟨r, u⟩) = p ∧ qMk (Sum.inr ⟨r, v⟩) = q ∧ (R r).F.Adj u v
  by_cases hloop : ∃ p : Q, RawEdge p p
  · -- Loop case: NO tuple `(g, ψ)` can exist on any simple graph `X`, so the function is `0`!
    obtain ⟨p, r₀, u₀, v₀, hu₀, hv₀, huv₀⟩ := hloop
    have hzero_on : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) (x : Fin k → V),
        (∑ g : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i},
          ∏ r : Fin s, rootedHomCount (R r) X (fun i => g.1 (attach r i))) = 0 := by
      intro V _ _ X x
      refine Finset.sum_eq_zero fun g _ => ?_
      by_contra hne
      have hne_all : ∀ r : Fin s, rootedHomCount (R r) X (fun i => g.1 (attach r i)) ≠ 0 := by
        intro r hr
        exact hne (Finset.prod_eq_zero (Finset.mem_univ r) hr)
      have hex_ψ : ∀ r : Fin s,
          Nonempty {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g.1 (attach r i)} := by
        intro r
        by_contra hempty
        apply hne_all r
        unfold rootedHomCount
        rw [nat_card_zero_of_isEmpty (fun a => hempty ⟨a⟩)]
        norm_num
      let ψ : ∀ r : Fin s, {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g.1 (attach r i)} :=
        fun r => Classical.choice (hex_ψ r)
      let rawF : Raw → V := Sum.elim g.1 (fun ⟨r, u⟩ => (ψ r).1 u)
      have hresp : ∀ a b : Raw, GlueSetoid.r a b → rawF a = rawF b := by
        intro a b hab
        induction hab with
        | rel x y hxy =>
          rcases hxy with ⟨r, i, rfl, rfl⟩
          exact (ψ r).2 i
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      let Φ : Q → V := Quotient.lift rawF hresp
      have h1 : Φ p = (ψ r₀).1 u₀ := by rw [← hu₀]; rfl
      have h2 : Φ p = (ψ r₀).1 v₀ := by rw [← hv₀]; rfl
      have hadj : X.Adj (Φ p) (Φ p) := by
        rw [h1]
        conv_rhs => rw [← h1, h2]
        exact (ψ r₀).1.map_adj huv₀
      exact X.loopless.irrefl (Φ p) hadj
    have hfn_zero : (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x =>
            ∑ g : {g : Fin m → V₀ // ∀ i : Fin k, g (out i) = x i},
              ∏ r : Fin s, rootedHomCount (R r) X₀ (fun i => g.1 (attach r i))
        | Sum.inr y =>
            ∑ g : {g : Fin m → V₁ // ∀ i : Fin k, g (out i) = y i},
              ∏ r : Fin s, rootedHomCount (R r) X₁ (fun i => g.1 (attach r i)))
        = (0 : PairTuple k V₀ V₁ → ℚ) := by
      funext z
      cases z with
      | inl x => exact hzero_on X₀ x
      | inr y => exact hzero_on X₁ y
    rw [hfn_zero]
    exact Submodule.zero_mem _
  · -- Loopless case: build `G_glue` on `Q`, transport via `eQ : Q ≃ Fin (Fintype.card Q)`,
    -- attach a hub tree decomposition of bag size `≤ t`, and identify `evalRooted R_glue`.
    push Not at hloop
    let Gq : _root_.SimpleGraph Q :=
      { Adj := RawEdge
        symm := ⟨by
          rintro p q ⟨r, u, v, rfl, rfl, huv⟩
          exact ⟨r, v, u, rfl, rfl, huv.symm⟩⟩
        loopless := ⟨hloop⟩ }
    let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
    let Fg : _root_.SimpleGraph (Fin (Fintype.card Q)) := Gq.comap eQ.symm
    -- Structural dichotomy of `Relation.EqvGen GlueStep`
    let IsRoot : Raw → Prop := fun a => match a with
      | Sum.inl _ => True
      | Sum.inr ⟨r, u⟩ => ∃ i : Fin k, (R r).roots i = u
    have hEqv_dichot : ∀ a b : Raw, Relation.EqvGen GlueStep a b → a = b ∨ (IsRoot a ∧ IsRoot b) := by
      intro a b h
      induction h with
      | rel x y hxy =>
        rcases hxy with ⟨r, i, rfl, rfl⟩
        exact Or.inr ⟨⟨i, rfl⟩, trivial⟩
      | refl _ => exact Or.inl rfl
      | symm _ _ _ ih =>
        rcases ih with rfl | ⟨h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h2, h1⟩
      | trans _ _ _ _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, hmid⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨_, h2⟩
          · exact Or.inr ⟨h1, hmid⟩
          · exact Or.inr ⟨h1, h2⟩
    have hqMk_eq : ∀ a b : Raw, qMk a = qMk b → a = b ∨ (IsRoot a ∧ IsRoot b) :=
      fun a b h => hEqv_dichot a b (Quotient.exact (s := GlueSetoid) h)
    -- Build the hub tree decomposition on `Fin (Fintype.card Q)`
    let NodeFam : Fin s → Type := fun r => (R r).td.Node
    let TFam : ∀ r : Fin s, _root_.SimpleGraph (NodeFam r) := fun r => (R r).td.tree
    let rootFam : ∀ r : Fin s, NodeFam r := fun r => (R r).rootNode
    let Tg := hubTree TFam rootFam
    have hTg : Tg.IsTree := hubTree_isTree TFam (fun r => (R r).td.isTree) rootFam
    let bagg : Option ((r : Fin s) × NodeFam r) → Finset (Fin (Fintype.card Q)) := fun node =>
      match node with
      | none => Finset.univ.image (fun a : Fin m => eQ (qMk (Sum.inl a)))
      | some ⟨r, w⟩ => ((R r).td.bag w).image (fun u => eQ (qMk (Sum.inr ⟨r, u⟩)))
    have hbag_le : ∀ node, (bagg node).card ≤ t := by
      intro node
      cases node with
      | none =>
        calc (Finset.univ.image (fun a : Fin m => eQ (qMk (Sum.inl a)))).card
            ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := by simp
          _ ≤ t := hmt
      | some p =>
        calc (((R p.1).td.bag p.2).image (fun u => eQ (qMk (Sum.inr ⟨p.1, u⟩)))).card
            ≤ ((R p.1).td.bag p.2).card := Finset.card_image_le
          _ ≤ t := (R p.1).td.bag_card_le p.2
    have hedge_cov : ∀ {x y : Fin (Fintype.card Q)}, Fg.Adj x y →
        ∃ node, x ∈ bagg node ∧ y ∈ bagg node := by
      rintro x y ⟨r, u, v, hu, hv, huv⟩
      obtain ⟨w, huw, hvw⟩ := (R r).td.edge_covered huv
      refine ⟨some ⟨r, w⟩, ?_, ?_⟩
      · refine Finset.mem_image.mpr ⟨u, huw, ?_⟩
        rw [hu, eQ.apply_symm_apply]
      · refine Finset.mem_image.mpr ⟨v, hvw, ?_⟩
        rw [hv, eQ.apply_symm_apply]
    have hvert_ne : ∀ x : Fin (Fintype.card Q), ∃ node, x ∈ bagg node := by
      intro x
      obtain ⟨raw, hraw⟩ := Quotient.exists_rep (eQ.symm x)
      cases raw with
      | inl a =>
        refine ⟨none, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩⟩
        change eQ (Quotient.mk GlueSetoid (Sum.inl a)) = x
        rw [hraw, eQ.apply_symm_apply]
      | inr p =>
        rcases p with ⟨r, u⟩
        obtain ⟨w, hw⟩ := (R r).td.vertex_nonempty u
        refine ⟨some ⟨r, w⟩, Finset.mem_image.mpr ⟨u, hw, ?_⟩⟩
        change eQ (Quotient.mk GlueSetoid (Sum.inr ⟨r, u⟩)) = x
        rw [hraw, eQ.apply_symm_apply]
    have hvert_conn : ∀ (x : Fin (Fintype.card Q)) (a b : Option ((r : Fin s) × NodeFam r)),
        x ∈ bagg a → x ∈ bagg b →
        ∀ (p : Tg.Walk a b), p.IsPath → ∀ c ∈ p.support, x ∈ bagg c := by
      intro x a b ha hb p hp c hc
      by_cases hnone : x ∈ bagg none
      · obtain ⟨a₀, _, ha₀⟩ := Finset.mem_image.mp hnone
        have hwalk_none : ∀ (node : Option ((r : Fin s) × NodeFam r)), x ∈ bagg node →
            ∃ q : Tg.Walk node none, ∀ z ∈ q.support, x ∈ bagg z := by
          intro node hmem
          cases node with
          | none =>
            refine ⟨.nil, fun z hz => ?_⟩
            simp only [_root_.SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
            subst hz; exact hmem
          | some pr =>
            rcases pr with ⟨r, w⟩
            obtain ⟨u, huw, hux⟩ := Finset.mem_image.mp hmem
            have hqeq : qMk (Sum.inr ⟨r, u⟩) = qMk (Sum.inl a₀) := eQ.injective (hux.trans ha₀.symm)
            have hisRoot : IsRoot (Sum.inr ⟨r, u⟩) := by
              rcases hqMk_eq _ _ hqeq with h | ⟨h1, _⟩
              · cases h
              · exact h1
            obtain ⟨i, hi⟩ := hisRoot
            have hu_root : u ∈ (R r).td.bag (R r).rootNode := by
              rw [← hi]; exact (R r).roots_in_bag i
            obtain ⟨p_r, hp_r⟩ := ((R r).td.isTree.existsUnique_path w (R r).rootNode).exists
            have hadj : Tg.Adj (some ⟨r, (R r).rootNode⟩) none := rfl
            let q : Tg.Walk (some ⟨r, w⟩) none := (hubLiftWalk TFam rootFam r p_r).concat hadj
            refine ⟨q, fun z hz => ?_⟩
            rw [_root_.SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
            rcases hz with h1 | rfl
            · rw [hubLiftWalk_support] at h1
              obtain ⟨w', hw'_supp, rfl⟩ := List.mem_map.mp h1
              have hu' : u ∈ (R r).td.bag w' :=
                (R r).td.vertex_connected u w (R r).rootNode huw hu_root p_r hp_r w' hw'_supp
              exact Finset.mem_image.mpr ⟨u, hu', hux⟩
            · exact hnone
        obtain ⟨q_a, hqa⟩ := hwalk_none a ha
        obtain ⟨q_b, hqb⟩ := hwalk_none b hb
        let w_ab : Tg.Walk a b := q_a.append q_b.reverse
        have hc_w := tree_path_support_subset_walk hTg w_ab p hp hc
        rcases mem_support_append_of_mem q_a q_b.reverse hc_w with h1 | h2
        · exact hqa c h1
        · rw [_root_.SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2
          exact hqb c h2
      · have hnot_root : ∀ (r : Fin s) (u : Fin (R r).n),
            eQ (qMk (Sum.inr ⟨r, u⟩)) = x → ¬ IsRoot (Sum.inr ⟨r, u⟩) := by
          intro r u hux ⟨i, hi⟩
          apply hnone
          refine Finset.mem_image.mpr ⟨attach r i, Finset.mem_univ _, ?_⟩
          rw [← hux]
          congr 1
          have hstep : GlueStep (Sum.inr ⟨r, u⟩) (Sum.inl (attach r i)) :=
            ⟨r, i, by rw [hi], rfl⟩
          exact (Quotient.sound (s := GlueSetoid) (Relation.EqvGen.rel _ _ hstep)).symm
        cases a with
        | none => exact absurd ha hnone
        | some pa =>
          cases b with
          | none => exact absurd hb hnone
          | some pb =>
            rcases pa with ⟨r₁, w₁⟩
            rcases pb with ⟨r₂, w₂⟩
            obtain ⟨u₁, hu₁, hu₁x⟩ := Finset.mem_image.mp ha
            obtain ⟨u₂, hu₂, hu₂x⟩ := Finset.mem_image.mp hb
            have hqeq : qMk (Sum.inr ⟨r₁, u₁⟩) = qMk (Sum.inr ⟨r₂, u₂⟩) :=
              eQ.injective (hu₁x.trans hu₂x.symm)
            have hraw_eq : (Sum.inr ⟨r₁, u₁⟩ : Raw) = Sum.inr ⟨r₂, u₂⟩ := by
              rcases hqMk_eq _ _ hqeq with h | ⟨h1, _⟩
              · exact h
              · exact absurd h1 (hnot_root r₁ u₁ hu₁x)
            have hsig := Sum.inr.inj hraw_eq
            have hr : r₁ = r₂ := congrArg Sigma.fst hsig
            subst hr
            have hu : u₁ = u₂ := eq_of_heq (Sigma.mk.inj hsig).2
            subst hu
            obtain ⟨p_r, hp_r⟩ := ((R r₁).td.isTree.existsUnique_path w₁ w₂).exists
            let w_ab : Tg.Walk (some ⟨r₁, w₁⟩) (some ⟨r₁, w₂⟩) := hubLiftWalk TFam rootFam r₁ p_r
            have hc_w := tree_path_support_subset_walk hTg w_ab p hp hc
            rw [hubLiftWalk_support] at hc_w
            obtain ⟨w', hw'_supp, rfl⟩ := List.mem_map.mp hc_w
            have hu' : u₁ ∈ (R r₁).td.bag w' :=
              (R r₁).td.vertex_connected u₁ w₁ w₂ hu₁ hu₂ p_r hp_r w' hw'_supp
            exact Finset.mem_image.mpr ⟨u₁, hu', hu₁x⟩
    let R_glue : RootedTD k t :=
      { n := Fintype.card Q
        F := Fg
        td :=
          { Node := Option ((r : Fin s) × NodeFam r)
            tree := Tg
            isTree := hTg
            bag := bagg
            bag_card_le := hbag_le
            edge_covered := hedge_cov
            vertex_nonempty := hvert_ne
            vertex_connected := hvert_conn }
        roots := fun i => eQ (qMk (Sum.inl (out i)))
        rootNode := none
        roots_in_bag := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ (out i)) }
    -- Prove exact rooted homomorphism count equality for ANY target simple graph `X`
    have hcount : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) (x : Fin k → V),
        rootedHomCount R_glue X x
          = ∑ g : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i},
              ∏ r : Fin s, rootedHomCount (R r) X (fun i => g.1 (attach r i)) := by
      intro V _ _ X x
      let : Fintype (R_glue.F →g X) := homFintype R_glue.F X
      let : Fintype {Φ : R_glue.F →g X // ∀ i : Fin k, Φ (R_glue.roots i) = x i} := Subtype.fintype _
      let : ∀ r : Fin s, Fintype ((R r).F →g X) := fun r => homFintype (R r).F X
      let : ∀ (g : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i}) (r : Fin s),
          Fintype {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g.1 (attach r i)} :=
        fun _ _ => Subtype.fintype _
      unfold rootedHomCount
      simp_rw [← Nat.cast_prod, ← Nat.cast_sum]
      congr 1
      simp_rw [Nat.card_eq_fintype_card, ← Fintype.card_pi]
      rw [← Fintype.card_sigma]
      let liftMap (g : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i})
          (ψ : ∀ r : Fin s, {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g.1 (attach r i)}) :
          Q → V :=
        Quotient.lift (Sum.elim g.1 (fun ⟨r, u⟩ => (ψ r).1 u)) (by
          intro a b hab
          induction hab with
          | rel a' b' hxy =>
            rcases hxy with ⟨r, i, rfl, rfl⟩
            exact (ψ r).2 i
          | refl _ => rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
      refine Fintype.card_congr
        { toFun := fun ⟨Φ, hΦ⟩ =>
            ⟨⟨fun a => Φ (eQ (qMk (Sum.inl a))), hΦ⟩,
             fun r =>
               ⟨{ toFun := fun u => Φ (eQ (qMk (Sum.inr ⟨r, u⟩)))
                  map_rel' := fun {u v} huv => Φ.map_adj (by
                    change RawEdge (eQ.symm (eQ (qMk (Sum.inr ⟨r, u⟩))))
                      (eQ.symm (eQ (qMk (Sum.inr ⟨r, v⟩))))
                    simp only [Equiv.symm_apply_apply]
                    exact ⟨r, u, v, rfl, rfl, huv⟩) },
                fun i => by
                  change Φ (eQ (qMk (Sum.inr ⟨r, (R r).roots i⟩))) = Φ (eQ (qMk (Sum.inl (attach r i))))
                  congr 2
                  exact Quotient.sound (s := GlueSetoid) (Relation.EqvGen.rel _ _ ⟨r, i, rfl, rfl⟩)⟩⟩
          invFun := fun ⟨g, ψ⟩ =>
            ⟨{ toFun := fun v => liftMap g ψ (eQ.symm v)
               map_rel' := by
                 rintro v₁ v₂ ⟨r, u, v, hu, hv, huv⟩
                 rw [← hu, ← hv]
                 exact (ψ r).1.map_adj huv },
             fun i => by
               change liftMap g ψ (eQ.symm (eQ (qMk (Sum.inl (out i))))) = x i
               rw [eQ.symm_apply_apply]
               exact g.2 i⟩
          left_inv := fun ⟨Φ, hΦ⟩ => by
            apply Subtype.ext
            ext v
            have hrep : ∀ q : Q,
                liftMap ⟨fun a => Φ (eQ (qMk (Sum.inl a))), hΦ⟩
                  (fun r => ⟨{ toFun := fun u => Φ (eQ (qMk (Sum.inr ⟨r, u⟩)))
                               map_rel' := fun {u v'} huv => Φ.map_adj (by
                                 change RawEdge (eQ.symm (eQ (qMk (Sum.inr ⟨r, u⟩))))
                                   (eQ.symm (eQ (qMk (Sum.inr ⟨r, v'⟩))))
                                 simp only [Equiv.symm_apply_apply]
                                 exact ⟨r, u, v', rfl, rfl, huv⟩) },
                             fun i => by
                               change Φ (eQ (qMk (Sum.inr ⟨r, (R r).roots i⟩))) = Φ (eQ (qMk (Sum.inl (attach r i))))
                               congr 2
                               exact Quotient.sound (s := GlueSetoid) (Relation.EqvGen.rel _ _ ⟨r, i, rfl, rfl⟩)⟩)
                  q = Φ (eQ q) := by
              intro q
              induction q using Quotient.ind with
              | _ raw => cases raw <;> rfl
            exact (hrep (eQ.symm v)).trans (by rw [eQ.apply_symm_apply])
          right_inv := fun ⟨g, ψ⟩ => by
            have hpair : ∀ (g' : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i})
                (ψ' : ∀ r : Fin s, {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g'.1 (attach r i)}),
                (∀ a, g'.1 a = g.1 a) → (∀ r u, (ψ' r).1 u = (ψ r).1 u) →
                (⟨g', ψ'⟩ : (g : {g : Fin m → V // ∀ i : Fin k, g (out i) = x i}) ×
                  (∀ r : Fin s, {ψ : (R r).F →g X // ∀ i : Fin k, ψ ((R r).roots i) = g.1 (attach r i)})) = ⟨g, ψ⟩ := by
              intro g' ψ' hg hψ
              have hgeq : g' = g := Subtype.ext (funext hg)
              subst hgeq
              congr 1
              funext r
              exact Subtype.ext (by ext u; exact hψ r u)
            refine hpair _ _ (fun a => ?_) (fun r u => ?_)
            · exact congrArg (liftMap g ψ) (eQ.symm_apply_apply (qMk (Sum.inl a)))
            · exact congrArg (liftMap g ψ) (eQ.symm_apply_apply (qMk (Sum.inr ⟨r, u⟩))) }
    have heq : evalRooted X₀ X₁ R_glue = fun z => match z with
        | Sum.inl x =>
            ∑ g : {g : Fin m → V₀ // ∀ i : Fin k, g (out i) = x i},
              ∏ r : Fin s, rootedHomCount (R r) X₀ (fun i => g.1 (attach r i))
        | Sum.inr y =>
            ∑ g : {g : Fin m → V₁ // ∀ i : Fin k, g (out i) = y i},
              ∏ r : Fin s, rootedHomCount (R r) X₁ (fun i => g.1 (attach r i)) := by
      funext z
      cases z with
      | inl x => exact hcount X₀ x
      | inr y => exact hcount X₁ y
    rw [← heq]
    exact Submodule.subset_span ⟨R_glue, rfl⟩

/-! #### Closure under Multiplication (`k ≤ t`) & Joint Replacement (`k + 1 ≤ t`) -/

/-- Pointwise multiplication by a fixed function `g`, as a `ℚ`-linear map. -/
private def mulRightLinear {α : Type*} (g : α → ℚ) : (α → ℚ) →ₗ[ℚ] (α → ℚ) where
  toFun f a := f a * g a
  map_add' f₁ f₂ := by funext a; simp [add_mul]
  map_smul' c f := by funext a; simp [mul_assoc]

/-- Pointwise multiplication on the left by a fixed function `f`, as a `ℚ`-linear map. -/
private def mulLeftLinear {α : Type*} (f : α → ℚ) : (α → ℚ) →ₗ[ℚ] (α → ℚ) where
  toFun g a := f a * g a
  map_add' g₁ g₂ := by funext a; simp [mul_add]
  map_smul' c g := by funext a; simp [mul_left_comm]

/-- **`algSubmodule k t X₀ X₁` is closed under pointwise multiplication** whenever `k ≤ t`. -/
theorem mul_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    {f g : PairTuple k V₀ V₁ → ℚ}
    (hf : f ∈ algSubmodule k t X₀ X₁) (hg : g ∈ algSubmodule k t X₀ X₁) :
    (fun z => f z * g z) ∈ algSubmodule k t X₀ X₁ := by
  -- First: product of two generators lies in `algSubmodule` via `starGlue` (`m = k, s = 2`)
  have hgen_gen : ∀ R₁ R₂ : RootedTD k t,
      (fun z => evalRooted X₀ X₁ R₁ z * evalRooted X₀ X₁ R₂ z) ∈ algSubmodule k t X₀ X₁ := by
    intro R₁ R₂
    let Rfam : Fin 2 → RootedTD k t := fun r => if r = 0 then R₁ else R₂
    have hstar := starGlue_mem_algSubmodule hkt X₀ X₁ id Rfam (fun _ => id)
    have hsimp : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) (x : Fin k → V),
        (∑ g : {g : Fin k → V // ∀ i : Fin k, g (id i) = x i},
          ∏ r : Fin 2, rootedHomCount (Rfam r) X (fun i => g.1 (id i)))
          = rootedHomCount R₁ X x * rootedHomCount R₂ X x := by
      intro V _ _ X x
      let g₀ : {g : Fin k → V // ∀ i : Fin k, g (id i) = x i} := ⟨x, fun _ => rfl⟩
      rw [Finset.sum_eq_single g₀]
      · rw [Fin.prod_univ_two]
        simp [Rfam, g₀]
      · intro g _ hne
        exfalso
        exact hne (Subtype.ext (funext g.2))
      · intro h; exact absurd (Finset.mem_univ g₀) h
    have heq : (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x =>
            ∑ g : {g : Fin k → V₀ // ∀ i : Fin k, g (id i) = x i},
              ∏ r : Fin 2, rootedHomCount (Rfam r) X₀ (fun i => g.1 (id i))
        | Sum.inr y =>
            ∑ g : {g : Fin k → V₁ // ∀ i : Fin k, g (id i) = y i},
              ∏ r : Fin 2, rootedHomCount (Rfam r) X₁ (fun i => g.1 (id i)))
        = fun z => evalRooted X₀ X₁ R₁ z * evalRooted X₀ X₁ R₂ z := by
      funext z
      cases z with
      | inl x => exact hsimp X₀ x
      | inr y => exact hsimp X₁ y
    rwa [heq] at hstar
  -- Second: fix generator `R₂`, lift first factor from generators to `algSubmodule` via `Submodule.span_le`
  have hmem_gen : ∀ R₂ : RootedTD k t,
      (fun z => f z * evalRooted X₀ X₁ R₂ z) ∈ algSubmodule k t X₀ X₁ := by
    intro R₂
    have hle : algSubmodule k t X₀ X₁
        ≤ (algSubmodule k t X₀ X₁).comap (mulRightLinear (evalRooted X₀ X₁ R₂)) := by
      rw [algSubmodule, Submodule.span_le]
      rintro _ ⟨R₁, rfl⟩
      exact hgen_gen R₁ R₂
    exact hle hf
  -- Third: fix `f ∈ algSubmodule`, lift second factor from generators to `algSubmodule`.
  have hle2 : algSubmodule k t X₀ X₁
      ≤ (algSubmodule k t X₀ X₁).comap (mulLeftLinear f) := by
    rw [algSubmodule, Submodule.span_le]
    rintro _ ⟨R₂, rfl⟩
    exact hmem_gen R₂
  exact hle2 hg

/-- Finite product of elements of `algSubmodule k t X₀ X₁` lies in `algSubmodule k t X₀ X₁`. -/
theorem finset_prod_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    {ι : Type*} (S : Finset ι) (F : ι → PairTuple k V₀ V₁ → ℚ)
    (hF : ∀ i ∈ S, F i ∈ algSubmodule k t X₀ X₁) :
    (fun z => ∏ i ∈ S, F i z) ∈ algSubmodule k t X₀ X₁ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using const_one_mem_algSubmodule hkt X₀ X₁
  | @insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, F i z)
        = fun z => F a z * ∏ i ∈ s, F i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact mul_mem_algSubmodule hkt X₀ X₁
      (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- Joint replacement operator `(jointSum f)(X, x) = ∑_w ∏_r f r (X, x[r ← w])`. -/
noncomputable def jointSum {k : ℕ} {V₀ V₁ : Type*} [Fintype V₀] [Fintype V₁]
    (f : Fin k → PairTuple k V₀ V₁ → ℚ) : PairTuple k V₀ V₁ → ℚ
  | Sum.inl x => ∑ w : V₀, ∏ r : Fin k, f r (Sum.inl (Function.update x r w))
  | Sum.inr y => ∑ w : V₁, ∏ r : Fin k, f r (Sum.inr (Function.update y r w))

/-- **`algSubmodule k t X₀ X₁` is closed under `jointSum`** whenever `k + 1 ≤ t`. -/
theorem jointSum_mem_algSubmodule {k t : ℕ} (hkt : k + 1 ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) (X₁ : _root_.SimpleGraph V₁)
    (f : Fin k → PairTuple k V₀ V₁ → ℚ)
    (hf : ∀ r : Fin k, f r ∈ algSubmodule k t X₀ X₁) :
    jointSum f ∈ algSubmodule k t X₀ X₁ := by
  classical
  -- Step 1: When every `f r` is a generator `evalRooted (R r)`, apply `starGlue` (`m = k + 1, s = k`).
  have hgen : ∀ R : Fin k → RootedTD k t,
      jointSum (fun r => evalRooted X₀ X₁ (R r)) ∈ algSubmodule k t X₀ X₁ := by
    intro R
    let out : Fin k → Fin (k + 1) := fun i => ⟨i.val, by omega⟩
    let attach : Fin k → Fin k → Fin (k + 1) := fun r i =>
      if i = r then ⟨k, by omega⟩ else ⟨i.val, by omega⟩
    have hstar := starGlue_mem_algSubmodule hkt X₀ X₁ out R attach
    have hsimp : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) (x : Fin k → V),
        (∑ g : {g : Fin (k + 1) → V // ∀ i : Fin k, g (out i) = x i},
          ∏ r : Fin k, rootedHomCount (R r) X (fun i => g.1 (attach r i)))
          = ∑ w : V, ∏ r : Fin k, rootedHomCount (R r) X (Function.update x r w) := by
      intro V _ _ X x
      let eG : {g : Fin (k + 1) → V // ∀ i : Fin k, g (out i) = x i} ≃ V :=
        { toFun := fun g => g.1 ⟨k, by omega⟩
          invFun := fun w => ⟨snocTuple x w, fun i => by simp [snocTuple, out, i.isLt]⟩
          left_inv := fun ⟨g, hg⟩ => by
            apply Subtype.ext
            funext a
            dsimp only [snocTuple]
            by_cases ha : a.val < k
            · rw [dite_eq_left ha]
              exact (hg ⟨a.val, ha⟩).symm
            · rw [dite_eq_right ha]
              have halt := a.isLt
              congr 1; exact Fin.ext (by dsimp; omega)
          right_inv := fun w => by simp [snocTuple] }
      refine Fintype.sum_equiv eG _ _ fun g => ?_
      refine Finset.prod_congr rfl fun r _ => ?_
      congr 1
      funext i
      by_cases hir : i = r
      · subst hir; simp [attach, eG]
      · simp only [attach, ite_eq_right hir, Function.update_of_ne hir]
        exact g.2 i
    have heq : (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x =>
            ∑ g : {g : Fin (k + 1) → V₀ // ∀ i : Fin k, g (out i) = x i},
              ∏ r : Fin k, rootedHomCount (R r) X₀ (fun i => g.1 (attach r i))
        | Sum.inr y =>
            ∑ g : {g : Fin (k + 1) → V₁ // ∀ i : Fin k, g (out i) = y i},
              ∏ r : Fin k, rootedHomCount (R r) X₁ (fun i => g.1 (attach r i)))
        = jointSum (fun r => evalRooted X₀ X₁ (R r)) := by
      funext z
      cases z with
      | inl x => exact hsimp X₀ x
      | inr y => exact hsimp X₁ y
    rwa [heq] at hstar
  -- Step 2: Coordinate-by-coordinate multilinearity via `Submodule.span_le`.
  have hmulti : ∀ (m : ℕ), m ≤ k →
      ∀ (g : Fin k → PairTuple k V₀ V₁ → ℚ),
        (∀ r : Fin k, r.val < m → g r ∈ algSubmodule k t X₀ X₁) →
        (∀ r : Fin k, m ≤ r.val → ∃ R : RootedTD k t, g r = evalRooted X₀ X₁ R) →
        jointSum g ∈ algSubmodule k t X₀ X₁ := by
    intro m
    induction m with
    | zero =>
      intro _ g _ hgen_all
      let R : Fin k → RootedTD k t := fun r => (hgen_all r (Nat.zero_le _)).choose
      have hg_eq : g = fun r => evalRooted X₀ X₁ (R r) := funext fun r =>
        (hgen_all r (Nat.zero_le _)).choose_spec
      rw [hg_eq]
      exact hgen R
    | succ m ih =>
      intro hmk g hlt hge
      let r₀ : Fin k := ⟨m, by omega⟩
      let L : (PairTuple k V₀ V₁ → ℚ) →ₗ[ℚ] (PairTuple k V₀ V₁ → ℚ) :=
        { toFun := fun h => jointSum (Function.update g r₀ h)
          map_add' := fun h₁ h₂ => by
            funext z
            cases z with
            | inl x =>
              dsimp only [jointSum, Pi.add_apply]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hrest : ∀ (h : PairTuple k V₀ V₁ → ℚ),
                  (∏ r : Fin k, Function.update g r₀ h r (Sum.inl (Function.update x r w)))
                    = h (Sum.inl (Function.update x r₀ w)) *
                      ∏ r ∈ Finset.univ.erase r₀, g r (Sum.inl (Function.update x r w)) := by
                intro h
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun r hr => ?_
                rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
              rw [hrest (h₁ + h₂), hrest h₁, hrest h₂, Pi.add_apply, add_mul]
            | inr y =>
              dsimp only [jointSum, Pi.add_apply]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ => ?_
              have hrest : ∀ (h : PairTuple k V₀ V₁ → ℚ),
                  (∏ r : Fin k, Function.update g r₀ h r (Sum.inr (Function.update y r w)))
                    = h (Sum.inr (Function.update y r₀ w)) *
                      ∏ r ∈ Finset.univ.erase r₀, g r (Sum.inr (Function.update y r w)) := by
                intro h
                rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), Function.update_self]
                congr 1
                refine Finset.prod_congr rfl fun r hr => ?_
                rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
              rw [hrest (h₁ + h₂), hrest h₁, hrest h₂, Pi.add_apply, add_mul]
          map_smul' := fun c h => by
            funext z
            cases z with
            | inl x =>
              dsimp only [jointSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
              simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
              congr 2
              refine Finset.prod_congr rfl fun r hr => ?_
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              simp [Function.update_of_ne hne]
            | inr y =>
              dsimp only [jointSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
                  ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
              simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
              congr 2
              refine Finset.prod_congr rfl fun r hr => ?_
              have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
              simp [Function.update_of_ne hne] }
      have hle : algSubmodule k t X₀ X₁ ≤ (algSubmodule k t X₀ X₁).comap L := by
        rw [algSubmodule, Submodule.span_le]
        rintro _ ⟨R₀, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        refine ih (by omega) (Function.update g r₀ (evalRooted X₀ X₁ R₀)) ?_ ?_
        · intro r hrm
          have hne : r ≠ r₀ := fun h => by subst h; simp [r₀] at hrm
          rw [Function.update_of_ne hne]
          exact hlt r (by omega)
        · intro r hrm
          by_cases hreq : r = r₀
          · subst hreq; exact ⟨R₀, by simp⟩
          · rw [Function.update_of_ne hreq]
            have hgt : m + 1 ≤ r.val := by
              have : r.val ≠ m := fun h => hreq (Fin.ext h)
              omega
            exact hge r hgt
      have hmem_L := hle (hlt r₀ (by simp [r₀]))
      have hupd_eq : Function.update g r₀ (g r₀) = g := Function.update_eq_self r₀ g
      simpa [L, hupd_eq] using hmem_L
  exact hmulti k le_rfl f (fun r _ => hf r) (fun r hr => absurd hr (not_le_of_gt r.isLt))

/-! #### Lagrange Interpolation & Round-`r` Color Indicator Induction -/

/-- **Lagrange Interpolation in any `ℚ`-subalgebra of `α → ℚ`**:
if `M ∈ A`, then for every target value `q : ℚ`, the indicator `1_{M x = q}` belongs to `A`. -/
theorem indicator_eq_mem_of_mem {α : Type*} [Fintype α]
    {A : Submodule ℚ (α → ℚ)}
    (h1 : (fun _ : α => (1 : ℚ)) ∈ A)
    (hmul : ∀ f g, f ∈ A → g ∈ A → (fun x => f x * g x) ∈ A)
    (M : α → ℚ) (hM : M ∈ A) (q : ℚ) :
    (fun x : α => if M x = q then (1 : ℚ) else 0) ∈ A := by
  classical
  let S : Finset ℚ := (Finset.univ.image M).erase q
  let P : α → ℚ := fun x => ∏ s ∈ S, (q - s)⁻¹ * (M x - s)
  have hP_mem : P ∈ A := by
    have hgen : ∀ T : Finset ℚ, (fun x : α => ∏ s ∈ T, (q - s)⁻¹ * (M x - s)) ∈ A := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using h1
      | @insert a T' ha ih =>
        have heq : (fun x : α => ∏ s ∈ insert a T', (q - s)⁻¹ * (M x - s))
            = fun x => ((q - a)⁻¹ * (M x - a)) * (∏ s ∈ T', (q - s)⁻¹ * (M x - s)) := by
          funext x; exact Finset.prod_insert ha
        rw [heq]
        have hfac : (fun x : α => (q - a)⁻¹ * (M x - a)) ∈ A := by
          have hsub : (fun x : α => M x - a) ∈ A := by
            have : (fun x : α => M x - a) = M - a • (fun _ : α => (1 : ℚ)) := by
              funext x; simp
            rw [this]
            exact A.sub_mem hM (A.smul_mem a h1)
          have : (fun x : α => (q - a)⁻¹ * (M x - a)) = (q - a)⁻¹ • (fun x => M x - a) := by
            funext x; simp
          rw [this]
          exact A.smul_mem _ hsub
        exact hmul _ _ hfac ih
    exact hgen S
  have hP_eq : P = fun x : α => if M x = q then (1 : ℚ) else 0 := by
    funext x
    dsimp only [P]
    by_cases hx : M x = q
    · rw [ite_eq_left hx, hx]
      refine Finset.prod_eq_one fun s hs => ?_
      have hne : s ≠ q := (Finset.mem_erase.mp hs).1
      have hqs : q - s ≠ 0 := sub_ne_zero.mpr hne.symm
      exact inv_mul_cancel₀ hqs
    · rw [ite_eq_right hx]
      have hmem : M x ∈ S := Finset.mem_erase.mpr ⟨hx, Finset.mem_image_of_mem M (Finset.mem_univ x)⟩
      refine Finset.prod_eq_zero hmem ?_
      simp
  rwa [← hP_eq]

/-- Sum of `ℚ`-valued equality indicators equals the `Multiset.count` cast to `ℚ`. -/
private theorem sum_indicator_eq_multiset_count {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : β) :
    (∑ x : α, if f x = c then (1 : ℚ) else 0)
      = (Multiset.count c (Finset.univ.val.map f) : ℚ) := by
  have hnat : (∑ x : α, if f x = c then 1 else 0) = Multiset.count c (Finset.univ.val.map f) := by
    rw [← Finset.card_filter, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    change (Multiset.filter (fun x => f x = c) Finset.univ.val).card = _
    congr 2
    funext x
    exact propext eq_comm
  rw [← hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : f x = c <;> simp [h]

/-- Round-0 atomic-type color indicators lie in `algSubmodule k t X₀ X₁` whenever `k ≤ t`. -/
private theorem atomic_indicator_mem_algSubmodule {k t : ℕ} (hkt : k ≤ t)
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) [DecidableRel X₀.Adj]
    (X₁ : _root_.SimpleGraph V₁) [DecidableRel X₁.Adj]
    (c : WL.kWlType k 0) :
    (fun z : PairTuple k V₀ V₁ => match z with
      | Sum.inl x => if WL.kWlInit k X₀ x = c then (1 : ℚ) else 0
      | Sum.inr y => if WL.kWlInit k X₁ y = c then (1 : ℚ) else 0) ∈ algSubmodule k t X₀ X₁ := by
  classical
  let eqF : Fin k → Fin k → PairTuple k V₀ V₁ → ℚ := fun i j z => match z with
    | Sum.inl x => if x i = x j then 1 else 0
    | Sum.inr y => if y i = y j then 1 else 0
  let adjF : Fin k → Fin k → PairTuple k V₀ V₁ → ℚ := fun i j z => match z with
    | Sum.inl x => if X₀.Adj (x i) (x j) then 1 else 0
    | Sum.inr y => if X₁.Adj (y i) (y j) then 1 else 0
  let bitEq : Fin k → Fin k → PairTuple k V₀ V₁ → ℚ := fun i j z =>
    if (c i j).1 then eqF i j z else 1 - eqF i j z
  let bitAdj : Fin k → Fin k → PairTuple k V₀ V₁ → ℚ := fun i j z =>
    if (c i j).2 then adjF i j z else 1 - adjF i j z
  have hmem_pair : ∀ p : Fin k × Fin k,
      (fun z => bitEq p.1 p.2 z * bitAdj p.1 p.2 z) ∈ algSubmodule k t X₀ X₁ := by
    rintro ⟨i, j⟩
    have h1 := const_one_mem_algSubmodule hkt X₀ X₁
    have heq : eqF i j ∈ algSubmodule k t X₀ X₁ := by
      have hraw := eqInd_mem_algSubmodule hkt X₀ X₁ i j
      convert hraw using 1
      funext z; cases z <;> simp [eqF]
    have hadj : adjF i j ∈ algSubmodule k t X₀ X₁ := by
      have hraw := adjInd_mem_algSubmodule hkt X₀ X₁ i j
      convert hraw using 1
      funext z; cases z <;> simp [adjF]
    refine mul_mem_algSubmodule hkt X₀ X₁ ?_ ?_
    · cases h : (c i j).1
      · have : bitEq i j = (fun _ => (1 : ℚ)) - eqF i j := by funext z; simp [bitEq, h]
        rw [this]; exact (algSubmodule k t X₀ X₁).sub_mem h1 heq
      · have : bitEq i j = eqF i j := by funext z; simp [bitEq, h]
        rw [this]; exact heq
    · cases h : (c i j).2
      · have : bitAdj i j = (fun _ => (1 : ℚ)) - adjF i j := by funext z; simp [bitAdj, h]
        rw [this]; exact (algSubmodule k t X₀ X₁).sub_mem h1 hadj
      · have : bitAdj i j = adjF i j := by funext z; simp [bitAdj, h]
        rw [this]; exact hadj
  have hprod := finset_prod_mem_algSubmodule hkt X₀ X₁
    (Finset.univ : Finset (Fin k × Fin k))
    (fun p z => bitEq p.1 p.2 z * bitAdj p.1 p.2 z)
    (fun p _ => hmem_pair p)
  have heq_fn : (fun z : PairTuple k V₀ V₁ => ∏ p : Fin k × Fin k, bitEq p.1 p.2 z * bitAdj p.1 p.2 z)
      = fun z => match z with
        | Sum.inl x => if WL.kWlInit k X₀ x = c then (1 : ℚ) else 0
        | Sum.inr y => if WL.kWlInit k X₁ y = c then (1 : ℚ) else 0 := by
    have hcheck : ∀ {V : Type u} [Fintype V] [DecidableEq V] (X : _root_.SimpleGraph V) [DecidableRel X.Adj]
        (x : Fin k → V) (evalEq evalAdj : Fin k → Fin k → ℚ)
        (heq' : ∀ i j, evalEq i j = if x i = x j then 1 else 0)
        (hadj' : ∀ i j, evalAdj i j = if X.Adj (x i) (x j) then 1 else 0),
        (∏ p : Fin k × Fin k,
          (if (c p.1 p.2).1 then evalEq p.1 p.2 else 1 - evalEq p.1 p.2) *
          (if (c p.1 p.2).2 then evalAdj p.1 p.2 else 1 - evalAdj p.1 p.2))
          = if WL.kWlInit k X x = c then 1 else 0 := by
      intro V _ _ X _ x evalEq evalAdj heq' hadj'
      by_cases hx : WL.kWlInit k X x = c
      · rw [ite_eq_left hx]
        refine Finset.prod_eq_one fun ⟨i, j⟩ _ => ?_
        have h1 : (c i j).1 = decide (x i = x j) := by rw [← hx]; rfl
        have h2 : (c i j).2 = decide (X.Adj (x i) (x j)) := by rw [← hx]; rfl
        rw [heq' i j, hadj' i j, h1, h2]
        by_cases hij : x i = x j <;> by_cases ha : X.Adj (x i) (x j) <;> simp [hij, ha]
      · rw [ite_eq_right hx]
        have hex : ∃ p : Fin k × Fin k, WL.kWlInit k X x p.1 p.2 ≠ c p.1 p.2 := by
          by_contra hall; push Not at hall
          exact hx (funext fun i => funext fun j => hall (i, j))
        obtain ⟨⟨i, j⟩, hne⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
        rw [heq' i j, hadj' i j]
        by_cases h1 : decide (x i = x j) = (c i j).1
        · have h2 : decide (X.Adj (x i) (x j)) ≠ (c i j).2 := by
            intro h2; exact hne (Prod.ext h1 h2)
          cases hc2 : (c i j).2 <;> rw [hc2] at h2
          · have ha : X.Adj (x i) (x j) := by
              by_contra hna; exact h2 (decide_eq_false hna)
            simp [ha]
          · have hna : ¬ X.Adj (x i) (x j) := by
              intro ha; exact h2 (decide_eq_true ha)
            simp [hna]
        · cases hc1 : (c i j).1 <;> rw [hc1] at h1
          · have heqij : x i = x j := by
              by_contra hnij; exact h1 (decide_eq_false hnij)
            simp [heqij]
          · have hnij : x i ≠ x j := by
              intro heqij; exact h1 (decide_eq_true heqij)
            simp [hnij]
    funext z
    cases z with
    | inl x =>
        exact hcheck X₀ x (fun i j => eqF i j (Sum.inl x)) (fun i j => adjF i j (Sum.inl x))
          (fun _ _ => rfl) (fun _ _ => rfl)
    | inr y =>
        exact hcheck X₁ y (fun i j => eqF i j (Sum.inr y)) (fun i j => adjF i j (Sum.inr y))
          (fun _ _ => rfl) (fun _ _ => rfl)
  rwa [← heq_fn]

/-- **`f133` Lemma 2.2 (Separate `k`-WL)**:
if `homCount F X₀ = homCount F X₁` for every finite graph `F` on `Fin n` admitting a
tree decomposition of bag size at most `k`, then `X₀` and `X₁` are separate `k`-WL
indistinguishable (`KWlSeparateIndistinguishable k X₀ X₁`). -/
theorem kWlSeparate_indistinguishable_of_homCount_eq {k : ℕ}
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) [DecidableRel X₀.Adj]
    (X₁ : _root_.SimpleGraph V₁) [DecidableRel X₁.Adj]
    (hhom : ∀ (n : ℕ) (F : _root_.SimpleGraph (Fin n)),
      Nonempty (TreeDecomposition F k) → homCount F X₀ = homCount F X₁) :
    KWlSeparateIndistinguishable k X₀ X₁ := by
  classical
  have hind : ∀ (r : ℕ) (c : WL.kWlType k r),
      (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x => if WL.kWlIter k X₀ r x = c then (1 : ℚ) else 0
        | Sum.inr y => if WL.kWlIter k X₁ r y = c then (1 : ℚ) else 0)
        ∈ algSubmodule k k X₀ X₁ := by
    intro r
    induction r with
    | zero =>
      intro c
      exact atomic_indicator_mem_algSubmodule le_rfl X₀ X₁ c
    | succ m ih =>
      intro c
      rcases c with ⟨c₀, mults⟩
      let S₀ : Finset (WL.kWlType k m) := Finset.univ.image (WL.kWlIter k X₀ m)
      let S₁ : Finset (WL.kWlType k m) := Finset.univ.image (WL.kWlIter k X₁ m)
      let Sm : Finset (WL.kWlType k m) := Finset.univ.biUnion fun i : Fin k => (mults i).toFinset
      let U : Finset (WL.kWlType k m) := S₀ ∪ S₁ ∪ Sm
      let indM : WL.kWlType k m → PairTuple k V₀ V₁ → ℚ := fun d z => match z with
        | Sum.inl x => if WL.kWlIter k X₀ m x = d then 1 else 0
        | Sum.inr y => if WL.kWlIter k X₁ m y = d then 1 else 0
      let cntInd : Fin k × WL.kWlType k m → PairTuple k V₀ V₁ → ℚ := fun p z =>
        if sepSum p.1 (indM p.2) z = (Multiset.count p.2 (mults p.1) : ℚ) then 1 else 0
      have hcnt_mem : ∀ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ U,
          cntInd p ∈ algSubmodule k k X₀ X₁ := by
        intro p _
        exact indicator_eq_mem_of_mem
          (const_one_mem_algSubmodule le_rfl X₀ X₁)
          (fun f g hf hg => mul_mem_algSubmodule le_rfl X₀ X₁ hf hg)
          (sepSum p.1 (indM p.2))
          (sepSum_mem_algSubmodule le_rfl X₀ X₁ p.1 (ih p.2))
          (Multiset.count p.2 (mults p.1) : ℚ)
      have hprod_mem := finset_prod_mem_algSubmodule le_rfl X₀ X₁
        ((Finset.univ : Finset (Fin k)) ×ˢ U) cntInd hcnt_mem
      have htot_mem := mul_mem_algSubmodule le_rfl X₀ X₁ (ih c₀) hprod_mem
      have hsep_count : ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (X : _root_.SimpleGraph V) [DecidableRel X.Adj] (x : Fin k → V)
          (i : Fin k) (d : WL.kWlType k m),
          (∑ w : V, if WL.kWlIter k X m (Function.update x i w) = d then (1 : ℚ) else 0)
            = (Multiset.count d ((WL.kWlIter k X (m + 1) x).2 i) : ℚ) := by
        intro V _ _ X _ x i d
        exact sum_indicator_eq_multiset_count
          (fun w : V => WL.kWlIter k X m (Function.update x i w)) d
      have hmatch : ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (X : _root_.SimpleGraph V) [DecidableRel X.Adj]
          (hU : ∀ x : Fin k → V, WL.kWlIter k X m x ∈ U)
          (x : Fin k → V),
          (if WL.kWlIter k X m x = c₀ then (1 : ℚ) else 0) *
            (∏ p ∈ (Finset.univ : Finset (Fin k)) ×ˢ U,
              if (∑ w : V, if WL.kWlIter k X m (Function.update x p.1 w) = p.2 then (1 : ℚ) else 0)
                = (Multiset.count p.2 (mults p.1) : ℚ) then 1 else 0)
            = if WL.kWlIter k X (m + 1) x = (c₀, mults) then 1 else 0 := by
        intro V _ _ X _ hU x
        by_cases heq : WL.kWlIter k X (m + 1) x = (c₀, mults)
        · rw [ite_eq_left heq]
          have h1 : WL.kWlIter k X m x = c₀ := congrArg Prod.fst heq
          have h2 : (WL.kWlIter k X (m + 1) x).2 = mults := congrArg Prod.snd heq
          rw [ite_eq_left h1, one_mul]
          refine Finset.prod_eq_one fun p _ => ?_
          rw [hsep_count X x p.1 p.2, h2]
          simp
        · rw [ite_eq_right heq]
          by_cases h1 : WL.kWlIter k X m x = c₀
          · have h2 : (WL.kWlIter k X (m + 1) x).2 ≠ mults := fun h2 =>
              heq (Prod.ext h1 h2)
            have hex_i : ∃ i : Fin k, (WL.kWlIter k X (m + 1) x).2 i ≠ mults i := by
              by_contra hall; push Not at hall; exact h2 (funext hall)
            obtain ⟨i, hi⟩ := hex_i
            have hex_d : ∃ d : WL.kWlType k m,
                Multiset.count d ((WL.kWlIter k X (m + 1) x).2 i) ≠ Multiset.count d (mults i) := by
              by_contra hall; push Not at hall
              exact hi (Multiset.ext.mpr hall)
            obtain ⟨d, hd⟩ := hex_d
            have hd_U : d ∈ U := by
              by_cases hc0 : Multiset.count d ((WL.kWlIter k X (m + 1) x).2 i) = 0
              · have hc1 : Multiset.count d (mults i) ≠ 0 := fun h => hd (hc0.trans h.symm)
                have hmem : d ∈ mults i := Multiset.count_pos.mp (Nat.pos_of_ne_zero hc1)
                exact Finset.mem_union_right _
                  (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Multiset.mem_toFinset.mpr hmem⟩)
              · have hmem : d ∈ (WL.kWlIter k X (m + 1) x).2 i :=
                  Multiset.count_pos.mp (Nat.pos_of_ne_zero hc0)
                obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hmem
                exact hU (Function.update x i w)
            refine mul_eq_zero_of_right _ ?_
            refine Finset.prod_eq_zero (i := (i, d))
              (Finset.mem_product.mpr ⟨Finset.mem_univ i, hd_U⟩) ?_
            rw [hsep_count X x i d]
            have hne_q : (Multiset.count d ((WL.kWlIter k X (m + 1) x).2 i) : ℚ)
                ≠ (Multiset.count d (mults i) : ℚ) := fun h => hd (Nat.cast_injective h)
            simp [hne_q]
          · rw [ite_eq_right h1, zero_mul]
      convert htot_mem using 1
      funext z
      cases z with
      | inl x =>
        dsimp only [cntInd, indM, sepSum]
        have hm := hmatch X₀ (fun t => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t)))) x
        convert hm.symm
        congr 2
      | inr y =>
        dsimp only [cntInd, indM, sepSum]
        have hm := hmatch X₁ (fun t => Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ t)))) y
        convert hm.symm
        congr 2
  intro r
  rw [Multiset.ext]
  intro c
  have hsum := algSubmodule_sum_eq hhom (hind r c)
  dsimp only at hsum
  rw [sum_indicator_eq_multiset_count (WL.kWlIter k X₀ r) c,
      sum_indicator_eq_multiset_count (WL.kWlIter k X₁ r) c] at hsum
  exact Nat.cast_injective hsum

/-- **`f133` Lemma 2.2 (Joint `k`-WL)**:
if `homCount F X₀ = homCount F X₁` for every finite graph `F` on `Fin n` admitting a
tree decomposition of bag size at most `k + 1`, then `X₀` and `X₁` are joint `k`-WL
indistinguishable (`KWlJointIndistinguishable k X₀ X₁`). -/
theorem kWlJoint_indistinguishable_of_homCount_eq {k : ℕ}
    {V₀ V₁ : Type u} [Fintype V₀] [DecidableEq V₀] [Fintype V₁] [DecidableEq V₁]
    (X₀ : _root_.SimpleGraph V₀) [DecidableRel X₀.Adj]
    (X₁ : _root_.SimpleGraph V₁) [DecidableRel X₁.Adj]
    (hhom : ∀ (n : ℕ) (F : _root_.SimpleGraph (Fin n)),
      Nonempty (TreeDecomposition F (k + 1)) → homCount F X₀ = homCount F X₁) :
    KWlJointIndistinguishable k X₀ X₁ := by
  classical
  have hkt : k ≤ k + 1 := Nat.le_succ k
  have hind : ∀ (r : ℕ) (c : kWlJointType k r),
      (fun z : PairTuple k V₀ V₁ => match z with
        | Sum.inl x => if kWlJointIter k X₀ r x = c then (1 : ℚ) else 0
        | Sum.inr y => if kWlJointIter k X₁ r y = c then (1 : ℚ) else 0)
        ∈ algSubmodule k (k + 1) X₀ X₁ := by
    intro r
    induction r with
    | zero =>
      intro c
      exact atomic_indicator_mem_algSubmodule hkt X₀ X₁ c
    | succ m ih =>
      intro c
      rcases c with ⟨c₀, mults⟩
      let S₀ : Finset (Fin k → kWlJointType k m) :=
        Finset.univ.biUnion fun x : Fin k → V₀ =>
          Finset.univ.image fun w : V₀ => fun i : Fin k => kWlJointIter k X₀ m (Function.update x i w)
      let S₁ : Finset (Fin k → kWlJointType k m) :=
        Finset.univ.biUnion fun y : Fin k → V₁ =>
          Finset.univ.image fun w : V₁ => fun i : Fin k => kWlJointIter k X₁ m (Function.update y i w)
      let U : Finset (Fin k → kWlJointType k m) := S₀ ∪ S₁ ∪ mults.toFinset
      let indM : kWlJointType k m → PairTuple k V₀ V₁ → ℚ := fun d z => match z with
        | Sum.inl x => if kWlJointIter k X₀ m x = d then 1 else 0
        | Sum.inr y => if kWlJointIter k X₁ m y = d then 1 else 0
      let cntInd : (Fin k → kWlJointType k m) → PairTuple k V₀ V₁ → ℚ := fun v z =>
        if jointSum (fun i => indM (v i)) z = (Multiset.count v mults : ℚ) then 1 else 0
      have hcnt_mem : ∀ v ∈ U, cntInd v ∈ algSubmodule k (k + 1) X₀ X₁ := by
        intro v _
        exact indicator_eq_mem_of_mem
          (const_one_mem_algSubmodule hkt X₀ X₁)
          (fun f g hf hg => mul_mem_algSubmodule hkt X₀ X₁ hf hg)
          (jointSum (fun i => indM (v i)))
          (jointSum_mem_algSubmodule le_rfl X₀ X₁ (fun i => indM (v i)) (fun i => ih (v i)))
          (Multiset.count v mults : ℚ)
      have hprod_mem := finset_prod_mem_algSubmodule hkt X₀ X₁ U cntInd hcnt_mem
      have htot_mem := mul_mem_algSubmodule hkt X₀ X₁ (ih c₀) hprod_mem
      have hjoint_count : ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (X : _root_.SimpleGraph V) [DecidableRel X.Adj] (x : Fin k → V)
          (v : Fin k → kWlJointType k m),
          (∑ w : V, ∏ i : Fin k, if kWlJointIter k X m (Function.update x i w) = v i then (1 : ℚ) else 0)
            = (Multiset.count v (kWlJointIter k X (m + 1) x).2 : ℚ) := by
        intro V _ _ X _ x v
        have hterm : ∀ w : V,
            (∏ i : Fin k, if kWlJointIter k X m (Function.update x i w) = v i then (1 : ℚ) else 0)
              = if (fun i : Fin k => kWlJointIter k X m (Function.update x i w)) = v then 1 else 0 := by
          intro w
          by_cases hw : (fun i : Fin k => kWlJointIter k X m (Function.update x i w)) = v
          · rw [ite_eq_left hw]
            refine Finset.prod_eq_one fun i _ => ?_
            have hi := congrFun hw i
            simp [hi]
          · rw [ite_eq_right hw]
            have hex : ∃ i : Fin k, kWlJointIter k X m (Function.update x i w) ≠ v i := by
              by_contra hall; push Not at hall; exact hw (funext hall)
            obtain ⟨i, hi⟩ := hex
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp_rw [hterm]
        exact sum_indicator_eq_multiset_count
          (fun w : V => fun i : Fin k => kWlJointIter k X m (Function.update x i w)) v
      have hmatch : ∀ {V : Type u} [Fintype V] [DecidableEq V]
          (X : _root_.SimpleGraph V) [DecidableRel X.Adj]
          (hU : ∀ (x : Fin k → V) (w : V), (fun i => kWlJointIter k X m (Function.update x i w)) ∈ U)
          (x : Fin k → V),
          (if kWlJointIter k X m x = c₀ then (1 : ℚ) else 0) *
            (∏ v ∈ U,
              if (∑ w : V, ∏ i : Fin k, if kWlJointIter k X m (Function.update x i w) = v i then (1 : ℚ) else 0)
                = (Multiset.count v mults : ℚ) then 1 else 0)
            = if kWlJointIter k X (m + 1) x = (c₀, mults) then 1 else 0 := by
        intro V _ _ X _ hU x
        by_cases heq : kWlJointIter k X (m + 1) x = (c₀, mults)
        · rw [ite_eq_left heq]
          have h1 : kWlJointIter k X m x = c₀ := congrArg Prod.fst heq
          have h2 : (kWlJointIter k X (m + 1) x).2 = mults := congrArg Prod.snd heq
          rw [ite_eq_left h1, one_mul]
          refine Finset.prod_eq_one fun v _ => ?_
          rw [hjoint_count X x v, h2]
          simp
        · rw [ite_eq_right heq]
          by_cases h1 : kWlJointIter k X m x = c₀
          · have h2 : (kWlJointIter k X (m + 1) x).2 ≠ mults := fun h2 =>
              heq (Prod.ext h1 h2)
            have hex_v : ∃ v : Fin k → kWlJointType k m,
                Multiset.count v (kWlJointIter k X (m + 1) x).2 ≠ Multiset.count v mults := by
              by_contra hall; push Not at hall
              exact h2 (Multiset.ext.mpr hall)
            obtain ⟨v, hv⟩ := hex_v
            have hv_U : v ∈ U := by
              by_cases hc0 : Multiset.count v (kWlJointIter k X (m + 1) x).2 = 0
              · have hc1 : Multiset.count v mults ≠ 0 := fun h => hv (hc0.trans h.symm)
                exact Finset.mem_union_right _
                  (Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.pos_of_ne_zero hc1)))
              · have hmem : v ∈ (kWlJointIter k X (m + 1) x).2 :=
                  Multiset.count_pos.mp (Nat.pos_of_ne_zero hc0)
                obtain ⟨w, _, rfl⟩ := Multiset.mem_map.mp hmem
                exact hU x w
            refine mul_eq_zero_of_right _ ?_
            refine Finset.prod_eq_zero hv_U ?_
            rw [hjoint_count X x v]
            have hne_q : (Multiset.count v (kWlJointIter k X (m + 1) x).2 : ℚ)
                ≠ (Multiset.count v mults : ℚ) := fun h => hv (Nat.cast_injective h)
            simp [hne_q]
          · rw [ite_eq_right h1, zero_mul]
      convert htot_mem using 1
      funext z
      cases z with
      | inl x =>
        dsimp only [cntInd, indM, jointSum]
        have hm := hmatch X₀ (fun t w => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩))) x
        convert hm.symm
        congr 2
      | inr y =>
        dsimp only [cntInd, indM, jointSum]
        have hm := hmatch X₁ (fun t w => Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_image_of_mem _ (Finset.mem_univ w)⟩))) y
        convert hm.symm
        congr 2
  intro r
  rw [Multiset.ext]
  intro c
  have hsum := algSubmodule_sum_eq hhom (hind r c)
  dsimp only at hsum
  rw [sum_indicator_eq_multiset_count (kWlJointIter k X₀ r) c,
      sum_indicator_eq_multiset_count (kWlJointIter k X₁ r) c] at hsum
  exact Nat.cast_injective hsum

/-! ### §5C. `f133` Theorem 1.2 (common-colour-names implementation) -/

/-- **Parity-lift characterisation of separate `k`-WL (`k ≥ 4`, Lichter–Schweitzer–Torán Theorem 1.2)**:
for every `k ≥ 4` and every finite `ChoiceSystem k`:
1. the parity lifts `X₀(cs)` and `X⋆(cs)` are separate `k`-WL indistinguishable **iff**
   `cs` has no successful choice (`¬ cs.HasChoice`);
2. whenever `cs.HasChoice`, they are distinguished at **round 1** of separate `k`-WL.

Non-isomorphism is not part of the statement: a choice system with an empty domain has
no choice and two empty lifts.  Equal order and the order bound are `card_choiceLift_eq`
and `card_choiceLift_le`. -/
theorem choiceLift_kWlSeparate_iff_not_hasChoice {k : ℕ} (hk : 4 ≤ k) (cs : ChoiceSystem k) :
    (KWlSeparateIndistinguishable k (choiceLiftZero cs) (choiceLiftStar cs (by omega)) ↔
      ¬ cs.HasChoice) ∧
    (cs.HasChoice →
      Finset.univ.val.map (WL.kWlIter k (choiceLiftZero cs) 1) ≠
      Finset.univ.val.map (WL.kWlIter k (choiceLiftStar cs (by omega)) 1)) := by
  have hsep1 : cs.HasChoice →
      Finset.univ.val.map (WL.kWlIter k (choiceLiftZero cs) 1) ≠
      Finset.univ.val.map (WL.kWlIter k (choiceLiftStar cs (by omega)) 1) := by
    intro hch h1
    have hlt := hasChoice_imp_homCount_template_gt (by omega : 0 < k) cs hch
    have heq := homCount_template_eq_of_separate_round1 hk
      (choiceLiftZero cs) (choiceLiftStar cs (by omega)) h1
    omega
  refine ⟨⟨fun hwl hch => hsep1 hch (hwl 1), fun hno => ?_⟩, hsep1⟩
  refine kWlSeparate_indistinguishable_of_homCount_eq
    (choiceLiftZero cs) (choiceLiftStar cs (by omega)) ?_
  rintro n F ⟨td⟩
  exact not_hasChoice_imp_homCount_eq (by omega : 3 ≤ k) cs hno F td

/-- **Parity-lift characterisation of joint `k`-WL (`k ≥ 4`, Lichter–Schweitzer–Torán Theorem 1.2)**:
for every `k ≥ 4` and every finite `ChoiceSystem (k + 1)`:
1. the parity lifts `X₀(cs)` and `X⋆(cs)` are joint `k`-WL indistinguishable **iff**
   `cs` has no successful choice (`¬ cs.HasChoice`);
2. whenever `cs.HasChoice`, they are distinguished at **round 2** of joint `k`-WL. -/
theorem choiceLift_kWlJoint_iff_not_hasChoice {k : ℕ} (hk : 4 ≤ k) (cs : ChoiceSystem (k + 1)) :
    (KWlJointIndistinguishable k (choiceLiftZero cs) (choiceLiftStar cs (by omega)) ↔
      ¬ cs.HasChoice) ∧
    (cs.HasChoice →
      Finset.univ.val.map (kWlJointIter k (choiceLiftZero cs) 2) ≠
      Finset.univ.val.map (kWlJointIter k (choiceLiftStar cs (by omega)) 2)) := by
  have hsep2 : cs.HasChoice →
      Finset.univ.val.map (kWlJointIter k (choiceLiftZero cs) 2) ≠
      Finset.univ.val.map (kWlJointIter k (choiceLiftStar cs (by omega)) 2) := by
    intro hch h2
    have hlt := hasChoice_imp_homCount_template_gt (by omega : 0 < k + 1) cs hch
    have heq := homCount_template_eq_of_joint_round2 hk
      (choiceLiftZero cs) (choiceLiftStar cs (by omega)) h2
    omega
  refine ⟨⟨fun hwl hch => hsep2 hch (hwl 2), fun hno => ?_⟩, hsep2⟩
  refine kWlJoint_indistinguishable_of_homCount_eq
    (choiceLiftZero cs) (choiceLiftStar cs (by omega)) ?_
  rintro n F ⟨td⟩
  exact not_hasChoice_imp_homCount_eq (by omega : 3 ≤ k + 1) cs hno F td

end HomInterfaces

end ParityWL
end Graphplay
