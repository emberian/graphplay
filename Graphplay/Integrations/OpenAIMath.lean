/-
# Graphplay.Integrations.OpenAIMath

**Algebraic and operator-theoretic bridges between 2026 frontier constructions
and continuous-time quantum walks on equitable quotients.**

This module connects four constructions from the 2026 OpenAI mathematical
formalization corpus (`OAI.ParityWL`, `OAI.CirculantHadamard`,
`OAI.DirectCrouzeix`, and `OAI.SidorenkoCounterexample`) directly to the
`Graphplay` infrastructure for `WeightedGraph`, `EquitablePartition`,
`IsUniformMixing`, and L²-operator norm semigroup bounds:

1. **$\mathbb{F}_2$ Parity Lifts as Equitable Fiber Bundles (`OAI.ParityWL`)**:
   For any finite simple graph `G` of minimum degree at least `2` and any vertex
   parity assignment `b : V → ZMod 2`, the $\mathbb{F}_2$ parity lift
   `parityLiftGraph G b` has fiber size `2 ^ (G.degree u - 1)` over every base
   vertex `u` and uniform inter-fiber degree `2 ^ (G.degree v - 2)` across every
   base edge `u ~ v` — **independent of `b`**.  Consequently, the base projection
   `π : ParityLiftVertex G b → V` is an `EquitablePartition` whose `quotient`,
   `symmQuotient`, and cell-uniform quantum walk propagator
   `Bᴴ * evolve τ * B` are **identical for all parity vectors `b`**.  On
   `K₃ = ⊤` (`Fin 3`), `b = 0` (containing triangles) and `b = ![1, 0, 0]`
   (triangle-free) are explicitly non-isomorphic graphs with `6` vertices,
   uniform degree `2`, identical equitable quotient, and identical cell-uniform
   quantum walk at all times.

2. **Real Circulant Hadamard Matrices & Instantaneous Real Uniform Mixing
   (`OAI.CirculantHadamard`)**:
   Real-valued instantaneous uniform mixing on a `ZMod n` circulant
   `WeightedGraph` induces a real circulant Hadamard matrix of order `n`.
   We construct explicit witnesses for `n = 1` and `n = 4`, prove Ryser's
   quadratic obstruction `n > 1 → ∃ m ≥ 1, n = 4 * m ^ 2` unconditionally from
   first principles, obtain the unconditional classification
   `ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4` for all `0 < n < 16` (ruling
   out real instantaneous uniform mixing on circulants of every order
   `n ∈ {2, 3, 5, ..., 15}`), and package the global cyclotomic theorem as the
   typeclass `OAICirculantHadamard`.

3. **Numerical Range & Unconditional Constant-1 Lumer–Phillips Semigroup Bound
   (`OAI.DirectCrouzeix`)**:
   Using the numerical range `numericalRange A = {⟨u, A u⟩ | ‖u‖ = 1}` in the
   L²-operator norm, we prove unconditionally with **sharp constant `1`** that
   `∀ z ∈ numericalRange A, z.re ≤ ω` implies
   `‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)` for all `t ≥ 0` (and
   contraction `‖exp (t • A)‖ ≤ 1` when `ω ≤ 0`), eliminating Jordan-block
   growth for non-Hermitian dissipative generators without requiring normality.
   We also record the complete Crouzeix constant-`2` statement
   `OAICompleteCrouzeix` matching `OAI.DirectCrouzeix`.

4. **The 35-Vertex, 66-Edge Incidence Graph (`OAI.SidorenkoCounterexample`)**:
   We formalize the bipartite point-face incidence graph on `Fin 13 ⊕ Fin 22`
   defined by the 22 triples of the finite Sidorenko counterexample, verify its
   combinatorial invariants (`35` vertices, face-regularity of degree `3`,
   `66` edges, and `2`-colorability), and record
   `OAISidorenkoForcingCounterexample` as the structural boundary to bipartite
   homomorphism-density forcing.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.Mixing

open scoped BigOperators Matrix Kronecker

namespace Graphplay
namespace OpenAIMath

/-! ## §1. $\mathbb{F}_2$ Parity Lifts as Equitable Fiber Bundles (`OAI.ParityWL`) -/

section ParityLifts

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

/-- The $\mathbb{F}_2$ parity lift graph of `G` (`OAI.ParityWL.liftGraph` for the
identity template `G →g G`): two lifted vertices `(u, z)` and `(v, z')` are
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

/-- General template-indexed parity lift matching `OAI.ParityWL.liftGraph` for an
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

/-- **Equitable Bundle Construction (`OAI.ParityWL` → `Graphplay.EquitablePartition`)**:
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

/-! ### Explicit Non-Isomorphic Pair over `K₃` (`Fin 3`) -/

/-- The complete graph `K₃` on `Fin 3`. -/
abbrev K3Graph : _root_.SimpleGraph (Fin 3) := ⊤

theorem K3Graph_degree (u : Fin 3) : 2 ≤ K3Graph.degree u := by
  fin_cases u <;> decide +kernel

/-- Odd parity assignment `![1, 0, 0]` on `Fin 3`. -/
def oddK3Parity : Fin 3 → ZMod 2 := ![1, 0, 0]

/-- Every parity lift of `K₃` has exactly `6` vertices. -/
theorem card_parityLiftVertex_K3 (b : Fin 3 → ZMod 2) :
    Fintype.card (ParityLiftVertex K3Graph b) = 6 := by
  rw [Fintype.card_sigma]
  have hdeg : ∀ u : Fin 3, K3Graph.degree u = 2 := by
    intro u; fin_cases u <;> decide +kernel
  have hfib : ∀ u : Fin 3, Fintype.card (ParityTag K3Graph b u) = 2 := by
    intro u
    have h1 : 1 ≤ K3Graph.degree u := by rw [hdeg u]; omega
    rw [card_parityTag K3Graph b u h1, hdeg u]
    norm_num
  simp [hfib]

/-- Every vertex in `parityLiftGraph K3Graph b` has degree `2`. -/
theorem parityLift_K3_degree (b : Fin 3 → ZMod 2) (x : ParityLiftVertex K3Graph b) :
    (parityLiftGraph K3Graph b).degree x = 2 := by
  rw [← _root_.SimpleGraph.card_neighborFinset_eq_degree]
  have hpart :
      ((parityLiftGraph K3Graph b).neighborFinset x).card
        = ∑ v : Fin 3,
            (Finset.univ.filter
              (fun y : ParityLiftVertex K3Graph b =>
                y.1 = v ∧ (parityLiftGraph K3Graph b).Adj x y)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext y
      simp [_root_.SimpleGraph.mem_neighborFinset]
    · intro u _ v _ huv
      refine Finset.disjoint_left.mpr fun z hzu hzv => ?_
      have h1 : z.1 = u := (Finset.mem_filter.mp hzu).2.1
      have h2 : z.1 = v := (Finset.mem_filter.mp hzv).2.1
      exact huv (h1.symm.trans h2)
  rw [hpart]
  have hdeg2 : ∀ v : Fin 3, K3Graph.degree v = 2 := by
    intro v; fin_cases v <;> decide +kernel
  have hterm : ∀ v : Fin 3,
      (Finset.univ.filter
        (fun y : ParityLiftVertex K3Graph b =>
          y.1 = v ∧ (parityLiftGraph K3Graph b).Adj x y)).card
        = if x.1 ≠ v then 1 else 0 := by
    intro v
    rw [parityLift_fiber_neighbor_card K3Graph b x v (by rw [hdeg2 v]), hdeg2 v]
    simp [K3Graph]
  simp_rw [hterm]
  have hfin : ∀ u : Fin 3, (∑ v : Fin 3, if u ≠ v then 1 else 0) = 2 := by
    intro u
    fin_cases u <;> decide +kernel
  exact hfin x.1

/-- The zero parity lift `parityLiftGraph K3Graph 0` contains an explicit triangle
(formed by the all-zero parity tags over `0, 1, 2`). -/
theorem parityLift_K3_zero_has_triangle :
    ∃ x y z : ParityLiftVertex K3Graph 0,
      (parityLiftGraph K3Graph 0).Adj x y ∧
      (parityLiftGraph K3Graph 0).Adj y z ∧
      (parityLiftGraph K3Graph 0).Adj x z := by
  refine ⟨⟨0, ⟨fun _ => 0, by simp⟩⟩,
          ⟨1, ⟨fun _ => 0, by simp⟩⟩,
          ⟨2, ⟨fun _ => 0, by simp⟩⟩, ?_, ?_, ?_⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩

/-- Any parity lift of `K₃` with `b 0 + b 1 + b 2 = 1` in `ZMod 2` is triangle-free:
the two incident edge labels at each vertex of a triangle sum to `b u`, and each
edge label appears twice in the total sum, forcing `b 0 + b 1 + b 2 = 0`. -/
theorem parityLift_K3_odd_triangle_free (b : Fin 3 → ZMod 2)
    (hodd : b 0 + b 1 + b 2 = 1)
    (x y z : ParityLiftVertex K3Graph b)
    (hxy : (parityLiftGraph K3Graph b).Adj x y)
    (hyz : (parityLiftGraph K3Graph b).Adj y z) :
    ¬ (parityLiftGraph K3Graph b).Adj x z := by
  intro hxz
  rcases hxy with ⟨hxy0, exy⟩
  rcases hyz with ⟨hyz0, eyz⟩
  rcases hxz with ⟨hxz0, exz⟩
  have hsum_pair :
      ∀ (u : Fin 3) (tag : ParityTag K3Graph b u) (v w : Fin 3)
        (huv : K3Graph.Adj u v) (huw : K3Graph.Adj u w) (hvw : v ≠ w),
        tag.1 ⟨v, huv⟩ + tag.1 ⟨w, huw⟩ = b u := by
    intro u tag v w huv huw hvw
    refine Eq.trans ?_ tag.2
    let f : K3Graph.neighborSet u → ZMod 2 := tag.1
    have htwo :
        (Finset.univ : Finset (K3Graph.neighborSet u)) = {⟨v, huv⟩, ⟨w, huw⟩} := by
      ext ⟨q, hq⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
        true_iff]
      revert hq huv huw hvw
      fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases q <;> decide
    have hne_sub : (⟨v, huv⟩ : K3Graph.neighborSet u) ≠ ⟨w, huw⟩ := by
      intro h; apply hvw; exact congrArg Subtype.val h
    change f ⟨v, huv⟩ + f ⟨w, huw⟩ = ∑ q ∈ (Finset.univ : Finset (K3Graph.neighborSet u)), f q
    rw [htwo, Finset.sum_pair hne_sub]
  have hx_eq : x.2.1 ⟨y.1, hxy0⟩ + x.2.1 ⟨z.1, hxz0⟩ = b x.1 :=
    hsum_pair x.1 x.2 y.1 z.1 hxy0 hxz0 hyz0
  have hy_eq : y.2.1 ⟨x.1, hxy0.symm⟩ + y.2.1 ⟨z.1, hyz0⟩ = b y.1 :=
    hsum_pair y.1 y.2 x.1 z.1 hxy0.symm hyz0 hxz0
  have hz_eq : z.2.1 ⟨x.1, hxz0.symm⟩ + z.2.1 ⟨y.1, hyz0.symm⟩ = b z.1 :=
    hsum_pair z.1 z.2 x.1 y.1 hxz0.symm hyz0.symm hxy0
  have hb3 :
      ∀ u₁ u₂ u₃ : Fin 3, u₁ ≠ u₂ → u₂ ≠ u₃ → u₁ ≠ u₃ →
        b u₁ + b u₂ + b u₃ = b 0 + b 1 + b 2 := by
    intro u₁ u₂ u₃ h12 h23 h13
    fin_cases u₁ <;> fin_cases u₂ <;> fin_cases u₃ <;>
      first | contradiction |
        (change _ = b ⟨0, by decide⟩ + b ⟨1, by decide⟩ + b ⟨2, by decide⟩; ring)
  have hb_perm : b x.1 + b y.1 + b z.1 = b 0 + b 1 + b 2 :=
    hb3 x.1 y.1 z.1 hxy0 hyz0 hxz0
  have hzero : b x.1 + b y.1 + b z.1 = 0 := by
    rw [← hx_eq, ← hy_eq, ← hz_eq, ← exy, ← eyz, ← exz]
    have hchar : ∀ a : ZMod 2, a + a = 0 := by intro a; fin_cases a <;> decide
    calc (x.2.1 ⟨y.1, hxy0⟩ + x.2.1 ⟨z.1, hxz0⟩)
            + (x.2.1 ⟨y.1, hxy0⟩ + y.2.1 ⟨z.1, hyz0⟩)
            + (x.2.1 ⟨z.1, hxz0⟩ + y.2.1 ⟨z.1, hyz0⟩)
        = (x.2.1 ⟨y.1, hxy0⟩ + x.2.1 ⟨y.1, hxy0⟩)
            + (x.2.1 ⟨z.1, hxz0⟩ + x.2.1 ⟨z.1, hxz0⟩)
            + (y.2.1 ⟨z.1, hyz0⟩ + y.2.1 ⟨z.1, hyz0⟩) := by ring
      _ = 0 := by
        rw [hchar (x.2.1 ⟨y.1, hxy0⟩), hchar (x.2.1 ⟨z.1, hxz0⟩), hchar (y.2.1 ⟨z.1, hyz0⟩)]
        simp
  rw [hb_perm, hodd] at hzero
  exact one_ne_zero hzero

/-- **Explicit Non-Isomorphism of `K₃` Parity Lifts (`OAI.ParityWL`)**:
`parityLiftGraph K3Graph 0` and `parityLiftGraph K3Graph oddK3Parity` are
non-isomorphic despite having `6` vertices, uniform degree `2`, identical
equitable quotients over `K₃`, and identical cell-uniform quantum walks at all
times `τ : ℝ`. -/
theorem parityLift_K3_zero_not_iso_odd :
    ¬ Nonempty (parityLiftGraph K3Graph 0 ≃g parityLiftGraph K3Graph oddK3Parity) := by
  rintro ⟨iso⟩
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := parityLift_K3_zero_has_triangle
  have hodd : oddK3Parity 0 + oddK3Parity 1 + oddK3Parity 2 = 1 := by decide +kernel
  exact parityLift_K3_odd_triangle_free oddK3Parity hodd (iso x) (iso y) (iso z)
    (iso.map_rel_iff.mpr hxy) (iso.map_rel_iff.mpr hyz) (iso.map_rel_iff.mpr hxz)

end ParityLifts

/-! ## §2. Real Circulant Hadamard Conjecture & Instantaneous Real Uniform Mixing
(`OAI.CirculantHadamard`) -/

section CirculantHadamard

/-- A scalar is a `±1` sign (`OAI.CirculantHadamard.IsSign`). -/
def IsSign {R : Type*} [One R] [Neg R] (x : R) : Prop :=
  x = 1 ∨ x = -1

/-- Real `n × n` matrices (`OAI.CirculantHadamard.RealMatrix`). -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Circulant predicate on `Fin n` (`OAI.CirculantHadamard.IsCirculant`). -/
def IsCirculant {n : ℕ} (H : RealMatrix n) : Prop :=
  ∃ h : Fin n → ℝ, ∀ i j, H i j = h (j - i)

/-- Real `±1` Hadamard predicate (`OAI.CirculantHadamard.IsSignHadamard`). -/
def IsSignHadamard {n : ℕ} (H : RealMatrix n) : Prop :=
  (∀ i j, IsSign (H i j)) ∧ H * H.transpose = (n : ℝ) • (1 : RealMatrix n)

/-- Existence of an order-`n` real circulant Hadamard matrix
(`OAI.CirculantHadamard.ExistsRealCirculantHadamard`). -/
def ExistsRealCirculantHadamard (n : ℕ) : Prop :=
  ∃ H : RealMatrix n, IsCirculant H ∧ IsSignHadamard H

/-- Order `n = 1` admits the trivial `[1]` circulant Hadamard matrix. -/
theorem existsRealCirculantHadamard_one : ExistsRealCirculantHadamard 1 := by
  refine ⟨fun _ _ => 1, ⟨fun _ => 1, fun _ _ => rfl⟩, ⟨fun _ _ => Or.inl rfl, ?_⟩⟩
  ext i j
  fin_cases i
  fin_cases j
  change (∑ _ : Fin 1, (1 : ℝ) * 1) = ((1 : ℝ) • (1 : RealMatrix 1)) 0 0
  simp

/-- Order `n = 4` admits the classical circulant Hadamard matrix
`H i j = if j = i then -1 else 1` (`[-1, 1, 1, 1]`). -/
theorem existsRealCirculantHadamard_four : ExistsRealCirculantHadamard 4 := by
  let H : RealMatrix 4 := fun i j => if j = i then -1 else 1
  refine ⟨H, ⟨fun k => if k = 0 then -1 else 1, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j
    have hsub : (j - i = (0 : Fin 4)) ↔ j = i := sub_eq_zero
    by_cases hij : j = i
    · simp [H, hij]
    · have h0 : j - i ≠ 0 := fun h => hij (hsub.mp h)
      simp [H, hij, h0]
  · intro i j
    by_cases hij : j = i
    · simp [H, hij, IsSign]
    · simp [H, hij, IsSign]
  · ext i k
    change (∑ j : Fin 4, H i j * H k j) = ((4 : ℝ) • (1 : RealMatrix 4)) i k
    fin_cases i <;> fin_cases k <;>
      simp [H, Fin.sum_univ_four] <;> norm_num

/-- **Ryser's `n = 4 * m ^ 2` Obstruction**: every real circulant Hadamard matrix
of order `n > 1` has order `n = 4 * m ^ 2` for some integer `m ≥ 1`. -/
theorem ryser_four_mul_sq_of_existsRealCirculantHadamard {n : ℕ} (hn : 1 < n)
    (hex : ExistsRealCirculantHadamard n) :
    ∃ m : ℕ, 1 ≤ m ∧ n = 4 * m ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨H, ⟨h, hcirc⟩, ⟨hsign, horth⟩⟩
  let z : Fin n → ℤ := fun k => if h k = 1 then 1 else -1
  have hz_sign : ∀ k : Fin n, z k = 1 ∨ z k = -1 := by
    intro k
    by_cases hk : h k = 1 <;> simp [z, hk]
  have hz_cast : ∀ k : Fin n, ((z k : ℤ) : ℝ) = h k := by
    intro k
    have hs : IsSign (h k) := by
      have h0k := hsign 0 k
      rw [hcirc 0 k, sub_zero] at h0k
      exact h0k
    rcases hs with hk1 | hkm1
    · simp [z, hk1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [z, hkm1, hne]
  have hH_int : ∀ i j : Fin n, H i j = ((z (j - i) : ℤ) : ℝ) := by
    intro i j
    rw [hcirc i j, hz_cast]
  let rz : ℤ := ∑ k : Fin n, z k
  have hrow_z : ∀ i : Fin n, (∑ j : Fin n, z (j - i)) = rz := by
    intro i
    exact Equiv.sum_comp (Equiv.subRight i) z
  have hcol_z : ∀ j : Fin n, (∑ i : Fin n, z (j - i)) = rz := by
    intro j
    exact Equiv.sum_comp (Equiv.subLeft j) z
  have hsum_orth_real :
      (∑ i : Fin n, ∑ k : Fin n, (H * H.transpose) i k) = ((n : ℝ) ^ 2) := by
    rw [horth]
    have hinner : ∀ i : Fin n, (∑ k : Fin n, ((n : ℝ) • (1 : RealMatrix n)) i k) = (n : ℝ) := by
      intro i
      simp [Matrix.one_apply]
    simp_rw [hinner]
    simp [Finset.sum_const, sq]
  have hsum_orth_int :
      (∑ i : Fin n, ∑ k : Fin n, (H * H.transpose) i k) = (n : ℝ) * ((rz : ℝ) ^ 2) := by
    have hentry : ∀ i k : Fin n,
        (H * H.transpose) i k = ∑ j : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ) := by
      intro i k
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, hH_int i j, hH_int k j]
    simp_rw [hentry]
    calc (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ))
        = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ) :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, ((z (j - i) : ℤ) : ℝ)) * (∑ k : Fin n, ((z (j - k) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ _j : Fin n, (rz : ℝ) * (rz : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc : (∑ i : Fin n, ((z (j - i) : ℤ) : ℝ)) = (rz : ℝ) := by
            rw [← Int.cast_sum, hcol_z j]
          rw [hc]
      _ = (n : ℝ) * ((rz : ℝ) ^ 2) := by
          simp [Finset.sum_const, sq]
  have hrz_sq_real : (rz : ℝ) ^ 2 = (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hn_ne
    rw [hsum_orth_int.symm, hsum_orth_real, sq]
  have hrz_sq : rz ^ 2 = (n : ℤ) := by
    exact_mod_cast hrz_sq_real
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h01
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  have hdot_zero : (∑ j : Fin n, z (j - i₀) * z (j - i₁)) = 0 := by
    have h0_real : (H * H.transpose) i₀ i₁ = 0 := by
      rw [horth]
      simp [hi01]
    rw [Matrix.mul_apply] at h0_real
    have hcast :
        ((∑ j : Fin n, z (j - i₀) * z (j - i₁) : ℤ) : ℝ)
          = ∑ j : Fin n, H i₀ j * H.transpose j i₁ := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, hH_int i₀ j, hH_int i₁ j]
    rw [h0_real] at hcast
    exact_mod_cast hcast
  have hdvd4 : (4 : ℤ) ∣ ∑ j : Fin n, (z (j - i₀) + 1) * (z (j - i₁) + 1) := by
    refine Finset.dvd_sum fun j _ => ?_
    rcases hz_sign (j - i₀) with ha | ha <;> rcases hz_sign (j - i₁) with hb | hb <;>
      rw [ha, hb] <;> decide
  have hexpand :
      (∑ j : Fin n, (z (j - i₀) + 1) * (z (j - i₁) + 1)) = 2 * rz + rz ^ 2 := by
    have hterm : ∀ j : Fin n,
        (z (j - i₀) + 1) * (z (j - i₁) + 1)
          = z (j - i₀) * z (j - i₁) + z (j - i₀) + z (j - i₁) + 1 := fun _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hdot_zero, hrow_z i₀, hrow_z i₁]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hrz_sq]
    ring
  rw [hexpand] at hdvd4
  rcases hdvd4 with ⟨t, ht⟩
  let q : ℤ := rz / 2
  have hrem : rz % 2 = 0 ∨ rz % 2 = 1 := Int.emod_two_eq_zero_or_one rz
  have heven : rz % 2 = 0 := by
    rcases hrem with h0 | h1
    · exact h0
    · exfalso
      have hq1 : rz = 2 * q + 1 := by omega
      rw [hq1] at ht
      have hring : 2 * (2 * q + 1) + (2 * q + 1) ^ 2 = 4 * (q ^ 2 + 2 * q) + 3 := by ring
      rw [hring] at ht
      set s : ℤ := q ^ 2 + 2 * q
      omega
  have hrz_eq : rz = 2 * q := by omega
  have hn_int : (n : ℤ) = 4 * (q.natAbs : ℤ) ^ 2 := by
    have hqabs : (q.natAbs : ℤ) ^ 2 = q ^ 2 := Int.natAbs_pow_two q
    rw [hqabs, ← hrz_sq, hrz_eq]
    ring
  have hn_nat : n = 4 * q.natAbs ^ 2 := by exact_mod_cast hn_int
  refine ⟨q.natAbs, ?_, hn_nat⟩
  by_contra hm0
  have h0 : q.natAbs = 0 := by omega
  rw [h0] at hn_nat
  omega

/-- **Unconditional Classification of Real Circulant Hadamard Matrices for `0 < n < 16`**:
only `n = 1` and `n = 4` exist below order `16`. -/
theorem existsRealCirculantHadamard_iff_lt_sixteen {n : ℕ} (hn0 : 0 < n) (hn16 : n < 16) :
    ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4 := by
  constructor
  · intro hex
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · have hgt1 : 1 < n := by omega
      obtain ⟨m, hm1, hnm⟩ := ryser_four_mul_sq_of_existsRealCirculantHadamard hgt1 hex
      have hm2 : m < 2 := by nlinarith
      have hm_eq : m = 1 := by omega
      rw [hm_eq] at hnm
      exact Or.inr (by omega)
  · rintro (rfl | rfl)
    · exact existsRealCirculantHadamard_one
    · exact existsRealCirculantHadamard_four

/-! ### Bridge to Continuous-Time Quantum Walk Real Uniform Mixing -/

/-- Group-circulant complex matrix on a finite abelian group `Γ`: entries depend
only on the difference `v - u` (`M u v = M 0 (v - u)`). -/
def IsGroupCirculant {Γ : Type*} [AddCommGroup Γ] (M : Matrix Γ Γ ℂ) : Prop :=
  ∀ u v : Γ, M u v = M 0 (v - u)

theorem isGroupCirculant_iff_exists {Γ : Type*} [AddCommGroup Γ] (M : Matrix Γ Γ ℂ) :
    IsGroupCirculant M ↔ ∃ c : Γ → ℂ, ∀ u v : Γ, M u v = c (v - u) := by
  constructor
  · intro h
    exact ⟨fun x => M 0 x, h⟩
  · rintro ⟨c, hc⟩ u v
    rw [hc u v, hc 0 (v - u), sub_zero]

theorem isGroupCirculant_one {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ] :
    IsGroupCirculant (1 : Matrix Γ Γ ℂ) := by
  intro u v
  simp only [Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · have h0 : (0 : Γ) ≠ v - u := fun h => huv (sub_eq_zero.mp h.symm).symm
    simp [huv, h0]

theorem isGroupCirculant_smul {Γ : Type*} [AddCommGroup Γ] {M : Matrix Γ Γ ℂ}
    (hM : IsGroupCirculant M) (s : ℂ) :
    IsGroupCirculant (s • M) := by
  intro u v
  simp [hM u v]

theorem isGroupCirculant_mul {Γ : Type*} [Fintype Γ] [AddCommGroup Γ]
    {M N : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) (hN : IsGroupCirculant N) :
    IsGroupCirculant (M * N) := by
  intro u v
  simp only [Matrix.mul_apply]
  calc (∑ w : Γ, M u w * N w v)
      = ∑ w : Γ, M 0 (w - u) * N 0 (v - w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hM u w, hN w v]
    _ = ∑ w : Γ, M 0 (w - u) * N 0 ((v - u) - (w - u)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sub_sub_sub_cancel_right v w u]
    _ = ∑ x : Γ, M 0 x * N 0 ((v - u) - x) :=
        Equiv.sum_comp (Equiv.subRight u) (fun x => M 0 x * N 0 ((v - u) - x))
    _ = ∑ x : Γ, M 0 (x - 0) * N 0 (v - u - x) := by
        refine Finset.sum_congr rfl fun x _ => by simp
    _ = (M * N) 0 (v - u) := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hM 0 x, ← hN x (v - u)]

theorem isGroupCirculant_pow {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    {M : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) (k : ℕ) :
    IsGroupCirculant (M ^ k) := by
  induction k with
  | zero => simpa using isGroupCirculant_one (Γ := Γ)
  | succ k ih =>
    rw [pow_succ]
    exact isGroupCirculant_mul ih hM

section CirculantExp

open NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Matrix exponentiation preserves group-circulant structure. -/
theorem isGroupCirculant_exp {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    {M : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) :
    IsGroupCirculant (NormedSpace.exp M) := by
  intro u v
  let φ : Matrix Γ Γ ℂ →+ ℂ :=
    { toFun := fun X => X u v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : Matrix Γ Γ ℂ →+ ℂ :=
    { toFun := fun X => X 0 (v - u)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφc : Continuous φ := (continuous_apply v).comp (continuous_apply u)
  have hψc : Continuous ψ := (continuous_apply (v - u)).comp (continuous_apply 0)
  have hexp : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) :=
    exp_series_hasSum_exp' M
  have h1 := hexp.map φ hφc
  have h2 := hexp.map ψ hψc
  have hterm :
      (φ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k)
        = (ψ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) := by
    funext k
    exact isGroupCirculant_smul (isGroupCirculant_pow hM k) (Nat.factorial k : ℂ)⁻¹ u v
  rw [hterm] at h1
  exact h1.unique h2

end CirculantExp

/-- On a `ZMod n` circulant `WeightedGraph`, the CTQW propagator `G.evolve τ` is
also circulant for every time `τ : ℝ`. -/
theorem isGroupCirculant_evolve {n : ℕ} [NeZero n]
    (G : WeightedGraph (ZMod n))
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u)) (τ : ℝ) :
    IsGroupCirculant (G.evolve τ) := by
  have hadj : IsGroupCirculant G.adj := (isGroupCirculant_iff_exists G.adj).mpr hcirc
  exact isGroupCirculant_exp (isGroupCirculant_smul hadj (-(Complex.I * (τ : ℂ))))

/-- **CTQW Real Uniform Mixing Bridge**: on a `ZMod n` circulant `WeightedGraph`
(`1 ≤ n`), real-valued instantaneous uniform mixing at time `τ` constructs an
explicit real circulant Hadamard matrix `H i j = √n * (G.evolve τ (e i) (e j)).re`
of order `n`. -/
theorem existsRealCirculantHadamard_of_real_uniformMixing {n : ℕ} [NeZero n]
    (G : WeightedGraph (ZMod n)) (τ : ℝ)
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u))
    (hum : IsUniformMixing G τ)
    (hreal : ∀ u v : ZMod n, (G.evolve τ u v).im = 0) :
    ExistsRealCirculantHadamard n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let e : Fin n ≃+* ZMod n := ZMod.finEquiv n
  let H : RealMatrix n := fun i j => Real.sqrt (n : ℝ) * (G.evolve τ (e i) (e j)).re
  have hev_circ : IsGroupCirculant (G.evolve τ) := isGroupCirculant_evolve G hcirc τ
  have hev_re_eq : ∀ u v : ZMod n, G.evolve τ u v = ((G.evolve τ u v).re : ℂ) := by
    intro u v
    exact Complex.ext rfl (by simp [hreal u v])
  have hre_sq : ∀ u v : ZMod n, ((G.evolve τ u v).re) ^ 2 = 1 / (n : ℝ) := by
    intro u v
    have hm := hum u v
    unfold WeightedGraph.mixing at hm
    rw [WeightedGraph.evolve'_eq, ZMod.card n] at hm
    have hnorm : ‖G.evolve τ u v‖ ^ 2 = ((G.evolve τ u v).re) ^ 2 := by
      conv_lhs => rw [hev_re_eq u v]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, hm]
  refine ⟨H, ⟨fun k => Real.sqrt (n : ℝ) * (G.evolve τ 0 (e k)).re, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j
    dsimp [H]
    rw [hev_circ (e i) (e j), ← map_sub e j i]
  · intro i j
    have hsq1 : (H i j) ^ 2 = 1 := by
      dsimp [H]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [mul_pow, Real.sq_sqrt hn_pos.le, hre_sq (e i) (e j), mul_one_div_cancel hn_pos.ne']
    exact sq_eq_one_iff.mp hsq1
  · ext i k
    rw [Matrix.mul_apply]
    have hU := congrFun (congrFun (G.evolve_unitary' τ) (e i)) (e k)
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    have hU_re :
        (∑ x : ZMod n, (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re)
          = if i = k then (1 : ℝ) else 0 := by
      have hcast :
          ((∑ x : ZMod n, (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re : ℝ) : ℂ)
            = ∑ x : ZMod n, G.evolve τ (e i) x * (G.evolve τ)ᴴ x (e k) := by
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.conjTranspose_apply]
        conv_rhs => rw [hev_re_eq (e i) x, hev_re_eq (e k) x]
        rw [Complex.star_def, Complex.conj_ofReal]
      have hinj : (e i = e k) ↔ i = k := e.injective.eq_iff
      rw [hU] at hcast
      by_cases hik : i = k
      · have heik : e i = e k := hinj.mpr hik
        simp only [heik, ite_true] at hcast
        simp only [hik, ite_true]
        exact_mod_cast hcast
      · have heik : e i ≠ e k := fun h => hik (hinj.mp h)
        simp only [heik, ite_false] at hcast
        simp only [hik, ite_false]
        exact_mod_cast hcast
    have hsum_fin :
        (∑ j : Fin n, (G.evolve τ (e i) (e j)).re * (G.evolve τ (e k) (e j)).re)
          = if i = k then (1 : ℝ) else 0 := by
      rw [← hU_re]
      exact Equiv.sum_comp e.toEquiv
        (fun x => (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re)
    calc (∑ j : Fin n, H i j * H.transpose j k)
        = (Real.sqrt (n : ℝ)) ^ 2 *
            ∑ j : Fin n, (G.evolve τ (e i) (e j)).re * (G.evolve τ (e k) (e j)).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.transpose_apply]
          dsimp [H]
          ring
      _ = (n : ℝ) * (if i = k then (1 : ℝ) else 0) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n), hsum_fin]
      _ = ((n : ℝ) • (1 : RealMatrix n)) i k := by
          simp [Matrix.one_apply]

/-- **Unconditional CTQW Impossibility below `16`**: for every `1 < n < 16` with
`n ≠ 4`, no circulant `WeightedGraph (ZMod n)` admits real-valued instantaneous
uniform mixing. -/
theorem not_real_uniformMixing_of_lt_sixteen {n : ℕ} [NeZero n]
    (hn1 : 1 < n) (hn16 : n < 16) (hn4 : n ≠ 4)
    (G : WeightedGraph (ZMod n)) (τ : ℝ)
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u))
    (hreal : ∀ u v : ZMod n, (G.evolve τ u v).im = 0) :
    ¬ IsUniformMixing G τ := by
  intro hum
  have hex := existsRealCirculantHadamard_of_real_uniformMixing G τ hcirc hum hreal
  have h14 := (existsRealCirculantHadamard_iff_lt_sixteen (by omega) hn16).mp hex
  omega

/-- Global cyclotomic classification of real circulant Hadamard matrices
(`OAI.CirculantHadamard.exists_iff_order_one_or_four`). -/
class OAICirculantHadamard : Prop where
  exists_iff : ∀ n : ℕ, 0 < n → (ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4)

/-- Given `OAICirculantHadamard`, **no** circulant `WeightedGraph (ZMod n)`
of order `n > 4` admits real-valued instantaneous uniform mixing at any time `τ`. -/
theorem not_real_uniformMixing_of_gt_four (hOAI : OAICirculantHadamard) {n : ℕ} [NeZero n]
    (hn4 : 4 < n) (G : WeightedGraph (ZMod n)) (τ : ℝ)
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u))
    (hreal : ∀ u v : ZMod n, (G.evolve τ u v).im = 0) :
    ¬ IsUniformMixing G τ := by
  intro hum
  have hex := existsRealCirculantHadamard_of_real_uniformMixing G τ hcirc hum hreal
  have h14 := (hOAI.exists_iff n (by omega)).mp hex
  omega

end CirculantHadamard

/-! ## §3. Numerical Range & Unconditional Constant-1 Lumer–Phillips Contraction
(`OAI.DirectCrouzeix`) -/

section NumericalRangeLumerPhillips

open scoped Matrix.Norms.L2Operator

noncomputable local instance {V : Type*} [Fintype V] [DecidableEq V] :
    NormedSpace ℝ (Matrix V V ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ _

/-- The **numerical range** (field of values) of `A : Matrix V V ℂ` in the
Euclidean L² inner product (`OAI.DirectCrouzeix.numericalRange` when `V = Fin n`). -/
def numericalRange {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℂ) : Set ℂ :=
  {z | ∃ u : EuclideanSpace ℂ V, ‖u‖ = 1 ∧
    inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u) = z}

/-- Upper bound `Re z ≤ ω` on `numericalRange A` is equivalent to the homogeneous
quadratic-form bound `Re ⟨v, A v⟩ ≤ ω ‖v‖²` for all `v : EuclideanSpace ℂ V`. -/
theorem re_inner_le_of_numericalRange_re_le {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {ω : ℝ} (hω : ∀ z ∈ numericalRange A, z.re ≤ ω)
    (v : EuclideanSpace ℂ V) :
    (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re ≤ ω * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℂ := (‖v‖ : ℂ)⁻¹
    let u : EuclideanSpace ℂ V := c • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u, c]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hnv_pos.le,
        inv_mul_cancel₀ hnv_pos.ne']
    have hz_mem : inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u) ∈ numericalRange A :=
      ⟨u, hu_norm, rfl⟩
    have hre := hω _ hz_mem
    have hscale :
        inner ℂ u (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A u)
          = (((‖v‖⁻¹) ^ 2 : ℝ) : ℂ) * inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v) := by
      dsimp [u, c]
      rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal]
      push_cast
      ring
    rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    have hpos_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hnv_pos
    have hmul := mul_le_mul_of_nonneg_right hre hpos_sq.le
    have hcancel : (‖v‖⁻¹) ^ 2 * (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re * ‖v‖ ^ 2
        = (inner ℂ v (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A v)).re := by
      rw [inv_pow]
      field_simp [hpos_sq.ne']
    linarith

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hasDerivAt_exp_real_smul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => NormedSpace.exp ((r : ℂ) • A))
      (A * NormedSpace.exp ((s : ℂ) • A)) s := by
  have hc : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := by
    simpa using (hasDerivAt_id s).ofReal_comp
  simpa only [Function.comp_def, one_smul] using
    HasDerivAt.scomp (𝕜 := ℝ) s (hasDerivAt_exp_smul_const' A (s : ℂ)) hc

/-- Continuous ℝ-linear evaluation of a matrix on a fixed Euclidean vector `u` and
coordinate `i : V`. -/
private noncomputable def evalMatrixVecCoordCLM {V : Type*} [Fintype V] [DecidableEq V]
    (u : EuclideanSpace ℂ V) (i : V) : Matrix V V ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M => (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u).ofLp i
      map_add' := fun M N => by simp [map_add]
      map_smul' := fun r M => by
        change (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) ((r : ℂ) • M) u).ofLp i
          = r • (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u).ofLp i
        rw [map_smul]
        simp [Complex.real_smul] }
    ‖u‖
    (fun M => by
      calc ‖(Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u).ofLp i‖
          ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u‖ :=
            PiLp.norm_apply_le (Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M u) i
        _ ≤ ‖Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) M‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ u
        _ = ‖M‖ * ‖u‖ := by rw [← Matrix.cstar_norm_def]
        _ = ‖u‖ * ‖M‖ := mul_comm _ _)

/-- **Unconditional Constant-1 Lumer–Phillips Semigroup Bound**:
in the L²-operator norm (`Matrix.Norms.L2Operator`), if every `z ∈ numericalRange A`
satisfies `z.re ≤ ω`, then for all `t ≥ 0`,

  `‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω)`

with multiplicative constant **equal to `1`** (no Jordan-block polynomial prefactor,
no normality assumption). -/
theorem norm_exp_le_of_numericalRange_re_le {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (ω t : ℝ) (ht : 0 ≤ t)
    (hω : ∀ z ∈ numericalRange A, z.re ≤ ω) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * ω) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos (t * ω)).le fun u => ?_
  let E : ℝ → Matrix V V ℂ := fun s => NormedSpace.exp ((s : ℂ) • A)
  let y : ℝ → EuclideanSpace ℂ V :=
    fun s => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (E s) u
  let y' : ℝ → EuclideanSpace ℂ V :=
    fun s => Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) A (y s)
  have hy_eq : ∀ s : ℝ, y' s = Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A * E s) u := by
    intro s
    dsimp [y', y]
    rw [map_mul]
    rfl
  have hy_coord_deriv : ∀ (i : V) (s : ℝ),
      HasDerivAt (fun r => (y r).ofLp i) ((y' s).ofLp i) s := by
    intro i s
    have h := (evalMatrixVecCoordCLM u i).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_exp_real_smul A s)
    change HasDerivAt (fun r => (y r).ofLp i)
      ((Matrix.toEuclideanCLM (n := V) (𝕜 := ℂ) (A * E s) u).ofLp i) s at h
    rw [← hy_eq s] at h
    exact h
  have hnorm_sq_eq : ∀ s : ℝ, ‖y s‖ ^ 2 = ∑ i : V, (star ((y s).ofLp i) * (y s).ofLp i).re := by
    intro s
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  have hinner_re_eq : ∀ s : ℝ,
      (inner ℂ (y s) (y' s)).re = ∑ i : V, (star ((y s).ofLp i) * (y' s).ofLp i).re := by
    intro s
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Complex.re_sum, Pi.star_apply, mul_comm (star _) _]
  have hderiv_norm_sq : ∀ s : ℝ,
      HasDerivAt (fun r => ‖y r‖ ^ 2) (2 * (inner ℂ (y s) (y' s)).re) s := by
    intro s
    have hsum : HasDerivAt (fun r => ∑ i : V, (star ((y r).ofLp i) * (y r).ofLp i).re)
        (∑ i : V, 2 * (star ((y s).ofLp i) * (y' s).ofLp i).re) s := by
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hd := hy_coord_deriv i s
      have hconj : HasDerivAt (fun r => star ((y r).ofLp i)) (star ((y' s).ofLp i)) s :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s hd
      have hprod := hconj.mul hd
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hprod
      have htwo :
          Complex.reCLM (star ((y' s).ofLp i) * (y s).ofLp i + star ((y s).ofLp i) * (y' s).ofLp i)
            = 2 * (star ((y s).ofLp i) * (y' s).ofLp i).re := by
        change (star ((y' s).ofLp i) * (y s).ofLp i + star ((y s).ofLp i) * (y' s).ofLp i).re = _
        simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
          Complex.conj_im]
        ring
      rw [htwo] at hre
      exact hre
    rw [← Finset.mul_sum, ← hinner_re_eq s] at hsum
    simpa only [← funext hnorm_sq_eq] using hsum
  let φ : ℝ → ℝ := fun s => Real.exp ((-(2 * ω)) * s) * ‖y s‖ ^ 2
  let φ' : ℝ → ℝ := fun s =>
    Real.exp ((-(2 * ω)) * s) * (2 * ((inner ℂ (y s) (y' s)).re - ω * ‖y s‖ ^ 2))
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := by
    intro s
    have hexp_d : HasDerivAt (fun r => Real.exp ((-(2 * ω)) * r))
        ((-(2 * ω)) * Real.exp ((-(2 * ω)) * s)) s := by
      have hlin : HasDerivAt (fun r : ℝ => (-(2 * ω)) * r) (-(2 * ω)) s := by
        simpa using (hasDerivAt_id' s).const_mul (-(2 * ω))
      simpa only [mul_comm] using hlin.exp
    have hmul := hexp_d.mul (hderiv_norm_sq s)
    convert hmul using 1
    dsimp [φ']
    ring
  have hφ'_cont : Continuous φ' := by
    have hE_cont : Continuous E :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_exp_real_smul A s).continuousAt
    have hy_coord_cont : ∀ i : V, Continuous (fun s => (y s).ofLp i) :=
      fun i => (evalMatrixVecCoordCLM u i).continuous.comp hE_cont
    have hy'_coord_cont : ∀ i : V, Continuous (fun s => (y' s).ofLp i) := by
      intro i
      have heq : (fun s => (y' s).ofLp i) = fun s => (evalMatrixVecCoordCLM u i) (A * E s) := by
        funext s
        exact congrArg (fun v : EuclideanSpace ℂ V => v.ofLp i) (hy_eq s)
      rw [heq]
      exact (evalMatrixVecCoordCLM u i).continuous.comp (continuous_const.mul hE_cont)
    have hnorm_cont : Continuous (fun s => ‖y s‖ ^ 2) :=
      continuous_iff_continuousAt.mpr fun s => (hderiv_norm_sq s).continuousAt
    have hinner_cont : Continuous (fun s => (inner ℂ (y s) (y' s)).re) := by
      simp_rw [hinner_re_eq]
      have hsum_cont : ∀ S : Finset V,
          Continuous (fun s => ∑ i ∈ S, (star ((y s).ofLp i) * (y' s).ofLp i).re) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert i S hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact (Complex.continuous_re.comp
            ((continuous_star.comp (hy_coord_cont i)).mul (hy'_coord_cont i))).add ih
      exact hsum_cont Finset.univ
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.mul (hinner_cont.sub (continuous_const.mul hnorm_cont)))
  have hφ'_nonpos : ∀ s : ℝ, φ' s ≤ 0 := by
    intro s
    dsimp [φ']
    have hle : (inner ℂ (y s) (y' s)).re ≤ ω * ‖y s‖ ^ 2 :=
      re_inner_le_of_numericalRange_re_le hω (y s)
    have hexp_nonneg : 0 ≤ Real.exp ((-(2 * ω)) * s) := (Real.exp_pos _).le
    nlinarith
  have hftc : (∫ s in (0 : ℝ)..t, φ' s) = φ t - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hφ_deriv s)
      (hφ'_cont.intervalIntegrable 0 t)
  have hint_nonpos : (∫ s in (0 : ℝ)..t, φ' s) ≤ 0 := by
    have h0_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) MeasureTheory.volume 0 t :=
      intervalIntegrable_const
    have hmono := intervalIntegral.integral_mono_on ht
      (hφ'_cont.intervalIntegrable 0 t) h0_int (fun s _ => hφ'_nonpos s)
    simpa using hmono
  have hφ_le : φ t ≤ φ 0 := by linarith
  have hφ0 : φ 0 = ‖u‖ ^ 2 := by
    dsimp [φ, y, E]
    simp [NormedSpace.exp_zero]
  rw [hφ0] at hφ_le
  have hyt_sq : ‖y t‖ ^ 2 ≤ (Real.exp (t * ω) * ‖u‖) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hφ_le (Real.exp_pos (2 * ω * t)).le
    have hcancel : Real.exp (2 * ω * t) * φ t = ‖y t‖ ^ 2 := by
      dsimp [φ]
      rw [← mul_assoc, ← Real.exp_add]
      have : 2 * ω * t + (-(2 * ω)) * t = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have hrhs : Real.exp (2 * ω * t) * ‖u‖ ^ 2 = (Real.exp (t * ω) * ‖u‖) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf
    linarith
  have hyt_le : ‖y t‖ ≤ Real.exp (t * ω) * ‖u‖ := by
    by_contra hlt
    push Not at hlt
    have hpos_rhs : 0 ≤ Real.exp (t * ω) * ‖u‖ :=
      mul_nonneg (Real.exp_pos (t * ω)).le (norm_nonneg u)
    nlinarith
  exact hyt_le

/-- **Dissipative Contraction Corollary**: when `numericalRange A` lies in the
closed left half-plane (`∀ z ∈ numericalRange A, z.re ≤ 0`), `exp ((t : ℂ) • A)`
is an L²-operator contraction (`‖exp ((t : ℂ) • A)‖ ≤ 1`) for all `t ≥ 0`. -/
theorem norm_exp_le_one_of_numericalRange_re_nonpos {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (t : ℝ) (ht : 0 ≤ t)
    (h0 : ∀ z ∈ numericalRange A, z.re ≤ 0) :
    ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ 1 := by
  simpa using norm_exp_le_of_numericalRange_re_le A 0 t ht h0

/-! ### Complete Crouzeix Constant-`2` Definitions (`OAI.DirectCrouzeix`) -/

/-- Matrix-valued polynomial evaluated at a complex scalar `z`
(`OAI.DirectCrouzeix.polynomialValue`). -/
noncomputable def polynomialValue {m d : ℕ}
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  ∑ k : Fin (d + 1), z ^ (k : ℕ) • B k

/-- Kronecker tensor evaluation `∑ k, A ^ k ⊗ₖ B k`
(`OAI.DirectCrouzeix.tensorEvaluation`). -/
noncomputable def tensorEvaluation {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  ∑ k : Fin (d + 1), (A ^ (k : ℕ)) ⊗ₖ (B k)

/-- Supremum of `‖polynomialValue B z‖` over `z ∈ numericalRange A`
(`OAI.DirectCrouzeix.rangeMaximum`). -/
noncomputable def rangeMaximum {n m d : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  sSup ((fun z => ‖polynomialValue B z‖) '' numericalRange A)

/-- Complete Crouzeix universal bound predicate with constant `c`
(`OAI.DirectCrouzeix.UniversalBound`). -/
def UniversalBound (c : ℝ) : Prop :=
  ∀ (n m d : ℕ), 0 < n → 0 < m →
    ∀ (A : Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ),
      ‖tensorEvaluation A B‖ ≤ c * rangeMaximum A B

/-- Complete Crouzeix Theorem (`OAI.DirectCrouzeix` / `OAI.CompleteCrouzeix`):
`UniversalBound 2` holds for all matrix dimensions and `2` is the sharp universal
constant. -/
class OAICompleteCrouzeix : Prop where
  complete_crouzeix : UniversalBound 2
  uniform_sharpness : ∀ c : ℝ, UniversalBound c → 2 ≤ c

theorem norm_tensorEvaluation_le_two_mul_rangeMaximum (hOAI : OAICompleteCrouzeix)
    {n m d : ℕ} (hn : 0 < n) (hm : 0 < m)
    (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ‖tensorEvaluation A B‖ ≤ 2 * rangeMaximum A B :=
  hOAI.complete_crouzeix n m d hn hm A B

end NumericalRangeLumerPhillips

/-! ## §4. The 35-Vertex, 66-Edge Incidence Graph (`OAI.SidorenkoCounterexample`) -/

section SidorenkoCounterexample

/-- The 22 triples on `Fin 13` defining the finite Sidorenko counterexample
(`OAI.SidorenkoCounterexample.faces`). -/
def sidorenkoFaces : Fin 22 → Finset (Fin 13) := ![
  {0, 1, 3}, {0, 1, 9}, {0, 2, 3}, {0, 2, 9}, {1, 3, 10}, {1, 7, 10},
  {1, 7, 12}, {1, 9, 12}, {2, 3, 4}, {2, 4, 9}, {3, 4, 11}, {3, 10, 11},
  {4, 8, 9}, {4, 8, 11}, {5, 6, 7}, {5, 6, 11}, {5, 7, 10}, {5, 10, 11},
  {6, 7, 12}, {6, 8, 11}, {6, 8, 12}, {8, 9, 12}]

/-- Vertex set `Fin 13 ⊕ Fin 22` of the bipartite point-face incidence pattern. -/
abbrev SidorenkoVertex := Fin 13 ⊕ Fin 22

/-- Point-face incidence relation (`OAI.SidorenkoCounterexample.incidence`). -/
def sidorenkoIncidence : SidorenkoVertex → SidorenkoVertex → Prop
  | .inl point, .inr face => point ∈ sidorenkoFaces face
  | .inr face, .inl point => point ∈ sidorenkoFaces face
  | _, _ => False

instance instDecidableRelSidorenkoIncidence : DecidableRel sidorenkoIncidence
  | .inl point, .inr face => inferInstanceAs (Decidable (point ∈ sidorenkoFaces face))
  | .inr face, .inl point => inferInstanceAs (Decidable (point ∈ sidorenkoFaces face))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The 35-vertex, 66-edge bipartite incidence graph
(`OAI.SidorenkoCounterexample.H`). -/
def sidorenkoGraph : _root_.SimpleGraph SidorenkoVertex where
  Adj := sidorenkoIncidence
  symm := ⟨fun left right => by cases left <;> cases right <;> simp [sidorenkoIncidence]⟩
  loopless := ⟨fun vertex => by cases vertex <;> simp [sidorenkoIncidence]⟩

instance instDecidableRelSidorenkoGraphAdj : DecidableRel sidorenkoGraph.Adj :=
  instDecidableRelSidorenkoIncidence

/-- `sidorenkoGraph` has `13 + 22 = 35` vertices. -/
theorem card_sidorenkoVertex : Fintype.card SidorenkoVertex = 35 := by
  decide +kernel

/-- Every face triple in `sidorenkoFaces` has cardinality `3`. -/
theorem card_sidorenkoFaces (f : Fin 22) : (sidorenkoFaces f).card = 3 := by
  fin_cases f <;> decide +kernel

/-- `sidorenkoGraph` is right-regular of degree `3`: every face vertex `.inr f`
has degree `3`. -/
theorem sidorenkoGraph_face_degree (f : Fin 22) :
    sidorenkoGraph.degree (.inr f) = 3 := by
  fin_cases f <;> decide +kernel

/-- `sidorenkoGraph` has `22 × 3 = 66` edges. -/
theorem sidorenkoGraph_edgeFinset_card : sidorenkoGraph.edgeFinset.card = 66 := by
  decide +kernel

/-- Explicit `2`-coloring witnessing that `sidorenkoGraph` is bipartite. -/
def sidorenkoBipartition : sidorenkoGraph.Coloring (Fin 2) :=
  _root_.SimpleGraph.Coloring.mk
    (fun v => Sum.elim (fun _ => (0 : Fin 2)) (fun _ => (1 : Fin 2)) v)
    (fun {u v} hadj => by
      cases u <;> cases v <;> simp [sidorenkoGraph, sidorenkoIncidence] at hadj ⊢)

theorem sidorenkoGraph_colorable_two : sidorenkoGraph.Colorable 2 :=
  ⟨sidorenkoBipartition⟩

theorem sidorenkoGraph_isBipartite : sidorenkoGraph.IsBipartite :=
  sidorenkoGraph_colorable_two

/-- Graph homomorphism count (`OAI.SidorenkoCounterexample.homCount`). -/
noncomputable def homCount {V W : Type*}
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph W) : ℕ :=
  Nat.card {hom : V → W // ∀ left right, F.Adj left right → G.Adj (hom left) (hom right)}

/-- Graph homomorphism density (`OAI.SidorenkoCounterexample.homDensity`). -/
noncomputable def homDensity {V W : Type*}
    (F : _root_.SimpleGraph V) (G : _root_.SimpleGraph W) : ℝ :=
  (homCount F G : ℝ) / (Nat.card W : ℝ) ^ Nat.card V

/-- Edge density `2 |E(G)| / |V(G)|²` (`OAI.SidorenkoCounterexample.edgeDensity`). -/
noncomputable def edgeDensity {W : Type*} (G : _root_.SimpleGraph W) : ℝ :=
  2 * (Nat.card G.edgeSet : ℝ) / (Nat.card W : ℝ) ^ 2

/-- Finite counterexample to Sidorenko's conjecture on `sidorenkoGraph`
(`OAI.SidorenkoCounterexample.main`): there exists a nonempty finite host graph
with positive edge density for which `homDensity sidorenkoGraph host < edgeDensity host ^ 66`,
marking the exact structural boundary to bipartite homomorphism-density forcing. -/
class OAISidorenkoForcingCounterexample : Prop where
  exists_counterexample :
    ∃ size : ℕ, 0 < size ∧ ∃ host : _root_.SimpleGraph (Fin size),
      (∃ left right, host.Adj left right) ∧
      homDensity sidorenkoGraph host < (edgeDensity host) ^ 66

end SidorenkoCounterexample

end OpenAIMath
end Graphplay
