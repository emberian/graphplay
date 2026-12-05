/-
# Quantum walks on hypergraphs

Two `WeightedGraph`s attached to an enumerated `k`-uniform hypergraph
`edge : E → (Fin k → V)`:

* the **clique expansion** `cliqueLaplacian`: the weight between distinct
  vertices is the number of hyperedges containing both;
* the **tensor walk** `tensorWalk` on ordered `k`-tuples inside a hyperedge,
  adjacent when they differ by a transposition.

A relational equitable partition of a hypergraph without repeated vertices is
an equitable partition of its clique expansion (`relEquitable_clique`), and the
position-wise cell-types are equitable for the tensor walk (`tensorEquitable`);
PST and optimal search lift through them (`pst_lift_clique`, `pst_lift_tensor`,
`search_lift_clique`).

The clique expansion of a Steiner triple system is the complete graph
(`steinerTriple_cliqueLaplacian_adj`), so it has no PST between distinct
vertices (`steinerTriple_not_isPST`, by `not_isPST_of_adj_eq_smul_complete`).

References:

* Banerjee, *On the spectrum of hypergraphs*, Linear Algebra Appl. 614 (2021).
* Bachman–Tamon, arXiv:1108.0339.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.QuotientIff
import Graphplay.Search
import Graphplay.Relational
import Graphplay.Graphon.PST

open scoped Matrix
open NormedSpace

universe u v w

namespace Graphplay
namespace Hypergraph

/-! ## 1. Combinatorial CTQW Hamiltonians on a hypergraph -/

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {E : Type v} [Fintype E] [DecidableEq E]

/-! ### 1a. Clique-expansion walk.

Each `k`-hyperedge `e` contributes weight `1` between every pair of distinct
vertices in `e`. -/

/-- The clique-expansion adjacency: for `u ≠ v`, the number of hyperedges
containing both `u` and `v` at distinct positions.  For `u = v`, zero. -/
def cliqueAdjEntry
    (edge : E → (Fin k → V)) (u v : V) : ℂ :=
  if u = v then 0
  else
    ((Finset.univ.filter
      (fun e : E => ∃ i j : Fin k, edge e i = u ∧ edge e j = v ∧ i ≠ j)).card : ℂ)

omit [Fintype V] [DecidableEq E] in
/-- `cliqueAdjEntry` is symmetric in its two vertex arguments. -/
theorem cliqueAdjEntry_symm
    (edge : E → (Fin k → V)) (u v : V) :
    cliqueAdjEntry (E := E) edge u v = cliqueAdjEntry (E := E) edge v u := by
  unfold cliqueAdjEntry
  by_cases huv : u = v
  · subst huv; simp
  · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
    congr 1
    apply Finset.card_bij (fun e _ => e)
    · rintro e he
      rw [Finset.mem_filter] at he ⊢
      obtain ⟨hmem, i, j, hi, hj, hij⟩ := he
      exact ⟨hmem, j, i, hj, hi, Ne.symm hij⟩
    · intro a _ b _ hab; exact hab
    · rintro e he
      rw [Finset.mem_filter] at he
      obtain ⟨hmem, i, j, hi, hj, hij⟩ := he
      refine ⟨e, ?_, rfl⟩
      rw [Finset.mem_filter]
      exact ⟨hmem, j, i, hj, hi, Ne.symm hij⟩

/-- The clique-expansion CTQW Hamiltonian as a `WeightedGraph V`. -/
def cliqueLaplacian
    (edge : E → (Fin k → V)) : WeightedGraph V where
  adj := fun u v => cliqueAdjEntry (E := E) edge u v
  herm := by
    have hstar : ∀ a b : V, star (cliqueAdjEntry (E := E) edge a b)
        = cliqueAdjEntry (E := E) edge a b := by
      intro a b
      unfold cliqueAdjEntry
      by_cases hab : a = b
      · rw [ite_eq_left hab, star_zero]
      · rw [ite_eq_right hab, Complex.star_def, Complex.conj_natCast]
    ext u v
    dsimp only [Matrix.conjTranspose, Matrix.transpose, Matrix.map, Matrix.of_apply]
    rw [hstar v u, cliqueAdjEntry_symm (E := E) edge v u]
  loopless := by
    intro v
    simp [cliqueAdjEntry]

/-! ### 1b. Tensor / higher-order line walk.

The **higher-order line graph** `L_k(H)` has as vertex set the ordered
`k`-tuples inside hyperedges of `H`, adjacent when they share the same
originating hyperedge and differ by a transposition. -/

/-- Vertices of the higher-order line graph: an enumerated `k`-tuple
inside one of the hyperedges. -/
structure TensorVertex
    (edge : E → (Fin k → V)) where
  /-- The originating hyperedge. -/
  edgeIdx : E
  /-- A permutation of the positions within `edge edgeIdx`. -/
  perm : Fin k → Fin k
  /-- We only keep permutations (bijections of `Fin k`). -/
  perm_inj : Function.Injective perm

/-- The bijection between `TensorVertex edge` and the subtype of
`E × (Fin k → Fin k)` cut out by the injectivity predicate. -/
def TensorVertex.equivSubtype
    (edge : E → (Fin k → V)) :
    TensorVertex (E := E) edge ≃
      {p : E × (Fin k → Fin k) // Function.Injective p.2} where
  toFun t := ⟨(t.edgeIdx, t.perm), t.perm_inj⟩
  invFun p := { edgeIdx := p.1.1, perm := p.1.2, perm_inj := p.2 }
  left_inv := by intro t; cases t; rfl
  right_inv := by intro p; rcases p with ⟨⟨e, π⟩, h⟩; rfl

instance tensorVertex_fintype
    (edge : E → (Fin k → V)) : Fintype (TensorVertex (E := E) edge) := by
  classical
  exact Fintype.ofEquiv _ (TensorVertex.equivSubtype (E := E) edge).symm

instance tensorVertex_decEq
    (edge : E → (Fin k → V)) : DecidableEq (TensorVertex (E := E) edge) := by
  classical
  exact (TensorVertex.equivSubtype (E := E) edge).decidableEq

/-- The tensor-walk adjacency: two `k`-tuples are adjacent iff they lie in the
same hyperedge and differ in exactly `2` positions (a transposition). -/
def tensorWalk
    (edge : E → (Fin k → V)) :
    WeightedGraph (TensorVertex (E := E) edge) where
  adj := fun u v =>
    if u = v then 0
    else
      if u.edgeIdx = v.edgeIdx ∧
         (Finset.univ.filter (fun i : Fin k => u.perm i ≠ v.perm i)).card = 2
      then 1 else 0
  herm := by
    have hsymm : ∀ a b : TensorVertex (E := E) edge,
        (if a = b then (0 : ℂ)
          else if a.edgeIdx = b.edgeIdx ∧
            (Finset.univ.filter (fun i : Fin k => a.perm i ≠ b.perm i)).card = 2
          then 1 else 0)
        = (if b = a then (0 : ℂ)
          else if b.edgeIdx = a.edgeIdx ∧
            (Finset.univ.filter (fun i : Fin k => b.perm i ≠ a.perm i)).card = 2
          then 1 else 0) := by
      intro a b
      have hcard :
          (Finset.univ.filter (fun i : Fin k => a.perm i ≠ b.perm i)).card
            = (Finset.univ.filter (fun i : Fin k => b.perm i ≠ a.perm i)).card := by
        apply Finset.card_bij (fun i _ => i)
        · intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, Ne.symm hi.2⟩
        · intro i _ j _ hij; exact hij
        · intro i hi; rw [Finset.mem_filter] at hi
          exact ⟨i, by rw [Finset.mem_filter]; exact ⟨hi.1, Ne.symm hi.2⟩, rfl⟩
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
        by_cases h : a.edgeIdx = b.edgeIdx ∧
            (Finset.univ.filter (fun i : Fin k => a.perm i ≠ b.perm i)).card = 2
        · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, hcard.symm.trans h.2⟩]
        · rw [ite_eq_right h, ite_eq_right ?_]
          rintro ⟨he, hc⟩
          exact h ⟨he.symm, hcard.trans hc⟩
    ext u v
    dsimp only [Matrix.conjTranspose, Matrix.transpose, Matrix.map, Matrix.of_apply]
    show star _ = _
    rw [hsymm v u]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv]
      by_cases h : u.edgeIdx = v.edgeIdx ∧
          (Finset.univ.filter (fun i : Fin k => u.perm i ≠ v.perm i)).card = 2
      · rw [ite_eq_left h, star_one]
      · rw [ite_eq_right h, star_zero]
  loopless := by
    intro v
    simp

/-! ## 2. PST in the clique and tensor models -/

/-- PST between `u v : V` at time `τ` in the **clique-expansion** model. -/
def IsHypergraphPST_clique
    (edge : E → (Fin k → V)) (u v : V) (τ : ℝ) : Prop :=
  IsPST (cliqueLaplacian (E := E) edge) u v τ

/-- PST between tensor-walk vertices `u v` at time `τ` in the **tensor** model. -/
def IsHypergraphPST_tensor
    (edge : E → (Fin k → V))
    (u v : TensorVertex (E := E) edge) (τ : ℝ) : Prop :=
  IsPST (tensorWalk (E := E) edge) u v τ

/-! ## 3. Equitable-partition lifting in the clique and tensor models -/

variable {I : Type w} [Fintype I] [DecidableEq I]

omit [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- In a hyperedge without repeated vertices, the pair `(x, z)` occupies at most
one ordered pair of distinct positions. -/
theorem exists_pair_ite_eq_sum [DecidableEq V]
    (edge : E → (Fin k → V)) (hsimple : ∀ e, Function.Injective (edge e))
    (e : E) (x z : V) :
    (if ∃ i j : Fin k, edge e i = x ∧ edge e j = z ∧ i ≠ j then (1 : ℂ) else 0)
      = ∑ p : Fin k, ∑ q : Fin k,
          if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0 := by
  by_cases h : ∃ i j : Fin k, edge e i = x ∧ edge e j = z ∧ i ≠ j
  · rw [ite_eq_left h]
    obtain ⟨i₀, j₀, hi, hj, hij⟩ := h
    have hin : ∀ q : Fin k,
        (if edge e i₀ = x ∧ edge e q = z ∧ i₀ ≠ q then (1 : ℂ) else 0)
          = if q = j₀ then 1 else 0 := by
      intro q
      by_cases hq : q = j₀
      · rw [ite_eq_left hq, hq, ite_eq_left ⟨hi, hj, hij⟩]
      · rw [ite_eq_right hq]
        exact ite_eq_right fun hc => hq (hsimple e (hc.2.1.trans hj.symm))
    have hout : ∀ p : Fin k,
        (∑ q : Fin k, if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0)
          = if p = i₀ then 1 else 0 := by
      intro p
      by_cases hp : p = i₀
      · rw [ite_eq_left hp, hp, Finset.sum_congr rfl (fun q _ => hin q)]
        simp
      · rw [ite_eq_right hp]
        exact Finset.sum_eq_zero fun q _ =>
          ite_eq_right fun hc => hp (hsimple e (hc.1.trans hi.symm))
    rw [Finset.sum_congr rfl (fun p _ => hout p)]
    simp
  · rw [ite_eq_right h]
    symm
    exact Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ =>
      ite_eq_right fun hc => h ⟨p, q, hc⟩

omit [Fintype V] [DecidableEq E] in
/-- For hyperedges without repeated vertices, the clique-expansion entry counts
the triples (hyperedge, position of `x`, position of `z`). -/
theorem cliqueAdjEntry_eq_sum
    (edge : E → (Fin k → V)) (hsimple : ∀ e, Function.Injective (edge e)) (x z : V) :
    cliqueAdjEntry (E := E) edge x z
      = ∑ e, ∑ p : Fin k, ∑ q : Fin k,
          if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0 := by
  refine Eq.trans ?_
    (Finset.sum_congr rfl fun e _ => exists_pair_ite_eq_sum edge hsimple e x z)
  unfold cliqueAdjEntry
  by_cases hxz : x = z
  · rw [ite_eq_left hxz]
    symm
    refine Finset.sum_eq_zero fun e _ => ite_eq_right ?_
    rintro ⟨i, j, hi, hj, hij⟩
    exact hij (hsimple e (hi.trans (hxz.trans hj.symm)))
  · rw [ite_eq_right hxz, Finset.natCast_card_filter]

omit [DecidableEq E] [Fintype I] in
/-- The clique-expansion row sum from `x` into the cell `j`: over the hyperedges
through `x`, the number of other positions landing in `j`. -/
theorem sum_cell_cliqueAdj
    (edge : E → (Fin k → V)) (hsimple : ∀ e, Function.Injective (edge e))
    (cells : V → I) (j : I) (x : V) :
    (∑ z, if cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0)
      = ∑ p : Fin k, ∑ e, if edge e p = x then
          (((Finset.univ.filter
            (fun q : Fin k => p ≠ q ∧ cells (edge e q) = j)).card : ℕ) : ℂ) else 0 := by
  have hz : ∀ (e : E) (p q : Fin k),
      (∑ z, if cells z = j then
          (if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0) else 0)
        = if edge e p = x ∧ p ≠ q ∧ cells (edge e q) = j then 1 else 0 := by
    intro e p q
    rw [Finset.sum_eq_single (edge e q)]
    · by_cases h1 : edge e p = x <;> by_cases h2 : p = q <;>
        by_cases h3 : cells (edge e q) = j <;> simp [h1, h2, h3]
    · intro z _ hz
      have hc : ¬ (edge e p = x ∧ edge e q = z ∧ p ≠ q) := fun hc => hz hc.2.1.symm
      simp [hc]
    · intro h
      exact absurd (Finset.mem_univ _) h
  calc (∑ z, if cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0)
      = ∑ z, ∑ e, ∑ p : Fin k, ∑ q : Fin k, if cells z = j then
          (if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        show (if cells z = j then cliqueAdjEntry (E := E) edge x z else 0) = _
        rw [cliqueAdjEntry_eq_sum edge hsimple x z]
        by_cases hc : cells z = j
        · simp only [ite_eq_left hc]
        · simp only [ite_eq_right hc, Finset.sum_const_zero]
    _ = ∑ e, ∑ p : Fin k, ∑ q : Fin k, ∑ z, if cells z = j then
          (if edge e p = x ∧ edge e q = z ∧ p ≠ q then (1 : ℂ) else 0) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ e, ∑ p : Fin k, ∑ q : Fin k,
          if edge e p = x ∧ p ≠ q ∧ cells (edge e q) = j then (1 : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
          Finset.sum_congr rfl fun q _ => hz e p q
    _ = ∑ e, ∑ p : Fin k, if edge e p = x then
          (((Finset.univ.filter
            (fun q : Fin k => p ≠ q ∧ cells (edge e q) = j)).card : ℕ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.natCast_card_filter]
        by_cases h1 : edge e p = x
        · simp [h1]
        · simp [h1]
    _ = _ := Finset.sum_comm

omit [DecidableEq E] in
/-- **Clique-model equitable lifting.**  If `edge` enumerates the hyperedges of a
hypergraph `H` without repeated vertices, every relational equitable partition
of `H` is an `EquitablePartition` of `cliqueLaplacian`. -/
def relEquitable_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (henum : IsEdgeEnumeration k V H edge)
    (hsimple : ∀ e, Function.Injective (edge e))
    (π : RelEquitablePartition H I) :
    EquitablePartition (cliqueLaplacian (E := E) edge) I where
  cells := π.cells
  uniform := by
    intro i j x y hx hy
    rw [sum_cell_cliqueAdj edge hsimple, sum_cell_cliqueAdj edge hsimple]
    exact Finset.sum_congr rfl fun p _ =>
      sum_edge_pos_eq edge henum π
        (fun c => (((Finset.univ.filter (fun q : Fin k => p ≠ q ∧ c q = j)).card : ℕ) : ℂ))
        p (hx.trans hy.symm)

/-- The cell-type of a tensor-walk vertex: the cell of the vertex at each
position, `p ↦ cells (edge u.edgeIdx (u.perm p))`. -/
def tensorCells
    (edge : E → (Fin k → V))
    (cells : V → I)
    (u : TensorVertex (E := E) edge) : Fin k → I :=
  fun p => cells (edge u.edgeIdx (u.perm p))

omit [Fintype V] [DecidableEq V] in
/-- The tensor-walk adjacency without the diagonal guard. -/
theorem tensorWalk_adj_eq
    (edge : E → (Fin k → V)) (x z : TensorVertex (E := E) edge) :
    (tensorWalk (E := E) edge).adj x z
      = if x.edgeIdx = z.edgeIdx ∧
          (Finset.univ.filter (fun i : Fin k => x.perm i ≠ z.perm i)).card = 2
        then 1 else 0 := by
  show (if x = z then (0 : ℂ)
      else if x.edgeIdx = z.edgeIdx ∧
          (Finset.univ.filter (fun i : Fin k => x.perm i ≠ z.perm i)).card = 2
        then 1 else 0) = _
  by_cases hxz : x = z
  · subst hxz
    simp
  · rw [ite_eq_right hxz]

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- Transporting the neighbours of `x` of a given cell-type to neighbours of `y`
of the same cell-type, when `x` and `y` have the same cell-type. -/
theorem tensorNbr_card_le
    (edge : E → (Fin k → V)) (cells : V → I) (j : Fin k → I)
    (x y : TensorVertex (E := E) edge)
    (hxy : tensorCells (E := E) edge cells x = tensorCells (E := E) edge cells y) :
    (Finset.univ.filter (fun z : TensorVertex (E := E) edge =>
        tensorCells (E := E) edge cells z = j ∧ x.edgeIdx = z.edgeIdx ∧
          (Finset.univ.filter (fun i : Fin k => x.perm i ≠ z.perm i)).card = 2)).card
      ≤ (Finset.univ.filter (fun z : TensorVertex (E := E) edge =>
        tensorCells (E := E) edge cells z = j ∧ y.edgeIdx = z.edgeIdx ∧
          (Finset.univ.filter (fun i : Fin k => y.perm i ≠ z.perm i)).card = 2)).card := by
  let σ : Fin k ≃ Fin k :=
    Equiv.ofBijective x.perm (Finite.injective_iff_bijective.mp x.perm_inj)
  let Φ : TensorVertex (E := E) edge → TensorVertex (E := E) edge := fun z =>
    { edgeIdx := y.edgeIdx
      perm := fun i => y.perm (σ.symm (z.perm i))
      perm_inj := fun a b hab => z.perm_inj (σ.symm.injective (y.perm_inj hab)) }
  apply Finset.card_le_card_of_injOn Φ
  · intro z hz
    obtain ⟨-, hc, he, hd⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, rfl, ?_⟩
    · rw [← hc]
      funext p
      show cells (edge y.edgeIdx (y.perm (σ.symm (z.perm p))))
        = cells (edge z.edgeIdx (z.perm p))
      have h1 : cells (edge x.edgeIdx (x.perm (σ.symm (z.perm p))))
          = cells (edge y.edgeIdx (y.perm (σ.symm (z.perm p)))) := congrFun hxy _
      have h2 : x.perm (σ.symm (z.perm p)) = z.perm p := σ.apply_symm_apply _
      rw [h2] at h1
      rw [← he]
      exact h1.symm
    · have hset : (Finset.univ.filter
            (fun i : Fin k => y.perm i ≠ y.perm (σ.symm (z.perm i))))
          = Finset.univ.filter (fun i : Fin k => x.perm i ≠ z.perm i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h hc
          apply h
          rw [← hc]
          show y.perm i = y.perm (σ.symm (σ i))
          rw [σ.symm_apply_apply]
        · intro h hc
          apply h
          have h3 : σ i = σ (σ.symm (z.perm i)) := congrArg σ (y.perm_inj hc)
          rw [σ.apply_symm_apply] at h3
          exact h3
      show (Finset.univ.filter
        (fun i : Fin k => y.perm i ≠ y.perm (σ.symm (z.perm i)))).card = 2
      rw [hset]
      exact hd
  · intro a ha b hb hab
    have hea := (Finset.mem_filter.mp ha).2.2.1
    have heb := (Finset.mem_filter.mp hb).2.2.1
    have hperm : ∀ i, a.perm i = b.perm i := by
      intro i
      have h : y.perm (σ.symm (a.perm i)) = y.perm (σ.symm (b.perm i)) :=
        congrFun (congrArg TensorVertex.perm hab) i
      exact σ.symm.injective (y.perm_inj h)
    have hedge : a.edgeIdx = b.edgeIdx := hea.symm.trans heb
    cases a
    cases b
    simp only [TensorVertex.mk.injEq]
    exact ⟨hedge, funext hperm⟩

/-- **Tensor-model equitable partition.**  For any cell map on the vertices, the
position-wise cell-types form an equitable partition of the tensor walk: the
neighbours of a tuple are its transposition images, and their cell-types are
the transposition images of its own. -/
def tensorEquitable
    (edge : E → (Fin k → V)) (cells : V → I) :
    EquitablePartition (tensorWalk (E := E) edge) (Fin k → I) where
  cells := tensorCells (E := E) edge cells
  uniform := by
    intro i j x y hx hy
    have hsum : ∀ w : TensorVertex (E := E) edge,
        (∑ z, if tensorCells (E := E) edge cells z = j then
            (tensorWalk (E := E) edge).adj w z else 0)
          = (((Finset.univ.filter (fun z : TensorVertex (E := E) edge =>
              tensorCells (E := E) edge cells z = j ∧ w.edgeIdx = z.edgeIdx ∧
                (Finset.univ.filter (fun i : Fin k => w.perm i ≠ z.perm i)).card = 2)).card
              : ℕ) : ℂ) := by
      intro w
      rw [Finset.natCast_card_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [tensorWalk_adj_eq]
      by_cases h1 : tensorCells (E := E) edge cells z = j
      · simp [h1]
      · simp [h1]
    rw [hsum x, hsum y]
    exact congrArg (Nat.cast : ℕ → ℂ)
      (le_antisymm (tensorNbr_card_le edge cells j x y (hx.trans hy.symm))
        (tensorNbr_card_le edge cells j y x (hy.trans hx.symm)))

omit [DecidableEq E] in
/-- **PST lift, clique model.**  PST on the `symmQuotient` of the clique
equitable partition lifts to cell-uniform PST on `cliqueLaplacian`. -/
theorem pst_lift_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (henum : IsEdgeEnumeration k V H edge)
    (hsimple : ∀ e, Function.Injective (edge e))
    (π : RelEquitablePartition H I)
    (hne : ∀ c, (relEquitable_clique (E := E) H edge henum hsimple π).cellCard c ≠ 0)
    (i j : I) (τ : ℝ)
    (hq : Graphon.IsPST_finite
      (relEquitable_clique (E := E) H edge henum hsimple π).symmQuotient i j τ) :
    IsCellUniformPST
      (cliqueLaplacian (E := E) edge)
      (relEquitable_clique (E := E) H edge henum hsimple π) i j τ :=
  ((relEquitable_clique (E := E) H edge henum hsimple π).cellUniformPST_iff_quotientPST
    hne i j τ).mpr hq

omit [Fintype V] [DecidableEq V] in
/-- **PST lift, tensor model.**  Indexed by the cell-type `Fin k → I`. -/
theorem pst_lift_tensor
    (edge : E → (Fin k → V))
    (cells : V → I)
    (hne : ∀ c, (tensorEquitable (E := E) edge cells).cellCard c ≠ 0)
    (i j : Fin k → I) (τ : ℝ)
    (hq : Graphon.IsPST_finite
      (tensorEquitable (E := E) edge cells).symmQuotient i j τ) :
    IsCellUniformPST
      (tensorWalk (E := E) edge)
      (tensorEquitable (E := E) edge cells) i j τ :=
  ((tensorEquitable (E := E) edge cells).cellUniformPST_iff_quotientPST
    hne i j τ).mpr hq

omit [DecidableEq E] in
/-- **Search lift, clique model.**  Optimal search on the
quotient of the clique-expansion equitable partition lifts to optimal search on
`cliqueLaplacian`. -/
theorem search_lift_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (henum : IsEdgeEnumeration k V H edge)
    (hsimple : ∀ e, Function.Injective (edge e))
    (π : RelEquitablePartition H I)
    (M : Finset V) (γ τ : ℝ)
    (hM : ∀ x y : V,
        (relEquitable_clique (E := E) H edge henum hsimple π).cells x
          = (relEquitable_clique (E := E) H edge henum hsimple π).cells y →
        (x ∈ M ↔ y ∈ M))
    (hquot : IsQuotientOptimalSearch
        (relEquitable_clique (E := E) H edge henum hsimple π) M γ τ) :
    IsOptimalSearch (cliqueLaplacian (E := E) edge) M γ τ :=
  optimal_search_lift (relEquitable_clique (E := E) H edge henum hsimple π) M hM γ τ hquot

/-! ## 4. Concrete families -//-! ## 5. Concrete families -/

/-! ### 5a. Steiner triple systems -/

/-- The point-block incidence data of a Steiner triple system `STS(n)` on `V`:
every pair of distinct vertices lies in a unique triple. -/
structure SteinerTripleSystem (V : Type u) where
  blocks : Type v
  blocksFin : Fintype blocks
  blocksDec : DecidableEq blocks
  edge : blocks → (Fin 3 → V)
  inj : ∀ b, Function.Injective (edge b)
  axiom_pair : ∀ x y : V, x ≠ y → ∃! b, ∃ i j : Fin 3, i ≠ j ∧ edge b i = x ∧ edge b j = y

/-- **Exact clique-expansion of a Steiner triple system.**  Because every pair
of distinct vertices `u ≠ v` lies in a unique triple (`axiom_pair`), the
clique-expansion adjacency of any `SteinerTripleSystem V` equals the adjacency
of the complete graph `K_V`. -/
theorem steinerTriple_cliqueLaplacian_adj
    {V : Type u} [Fintype V] [DecidableEq V] (S : SteinerTripleSystem V) (u v : V) :
    (letI : Fintype S.blocks := S.blocksFin
     letI : DecidableEq S.blocks := S.blocksDec
     (cliqueLaplacian (E := S.blocks) S.edge).adj u v)
      = (SimpleGraph.toWeighted (V := V) (⊤ : _root_.SimpleGraph V)).adj u v := by
  let : Fintype S.blocks := S.blocksFin
  let : DecidableEq S.blocks := S.blocksDec
  show cliqueAdjEntry (E := S.blocks) S.edge u v
    = (SimpleGraph.toWeighted (V := V) (⊤ : _root_.SimpleGraph V)).adj u v
  unfold cliqueAdjEntry
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.toWeighted]
  · rw [ite_eq_right huv]
    obtain ⟨b₀, hb₀, huniq⟩ := S.axiom_pair u v huv
    have hset : (Finset.univ.filter
        (fun e : S.blocks => ∃ i j : Fin 3, S.edge e i = u ∧ S.edge e j = v ∧ i ≠ j))
          = {b₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, j, hi, hj, hij⟩
        exact huniq e ⟨i, j, hij, hi, hj⟩
      · rintro rfl
        obtain ⟨i, j, hij, hi, hj⟩ := hb₀
        exact ⟨i, j, hi, hj, hij⟩
    rw [hset, Finset.card_singleton]
    simp [SimpleGraph.toWeighted, huv]

/-- The hyperedges of the complete `k`-uniform hypergraph `K_n^{(k)}`: the
injective `k`-tuples of `Fin n`. -/
abbrev CompleteEdge (n k : ℕ) : Type := {f : Fin k → Fin n // Function.Injective f}

/-- **No PST on real multiples of a complete graph with at least three vertices**
(Coutinho / Godsil obstruction).  Writing `A_{K_n} = -I + n P` with `P = (1/n) J`
idempotent, every off-diagonal amplitude of `exp(-i τ c A_{K_n})` equals
`e^{i c τ} (e^{-i n c τ} - 1) / n`, whose modulus is at most `2/n ≤ 2/3 < 1`. -/
theorem not_isPST_of_adj_eq_smul_complete
    {V : Type u} [Fintype V] [DecidableEq V] (hcard : 3 ≤ Fintype.card V)
    (G : WeightedGraph V) (c : ℝ)
    (hG : G.adj = (c : ℂ) •
      (SimpleGraph.toWeighted (V := V) (⊤ : _root_.SimpleGraph V)).adj)
    {u v : V} (huv : u ≠ v) (τ : ℝ) : ¬ IsPST G u v τ := by
  intro hpst
  set n : ℕ := Fintype.card V with hn
  have hnR : (3 : ℝ) ≤ n := by exact_mod_cast hcard
  have hnC : (n : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero]; omega
  set K := SimpleGraph.toWeighted (V := V) (⊤ : _root_.SimpleGraph V)
  set P : Matrix V V ℂ := Matrix.of (fun _ _ => (n : ℂ)⁻¹)
  have hP_idem : P * P = P := by
    ext i j
    simp only [P, Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← hn]
    field_simp
  have hK_adj : K.adj = (-1 : ℂ) • (1 : Matrix V V ℂ) + (n : ℂ) • P := by
    ext i j
    show (⊤ : _root_.SimpleGraph V).adjMatrix ℂ i j = _
    by_cases hij : i = j
    · subst hij; simp [P, hnC]
    · simp [P, hij, hnC]
  set z : ℂ := -(Complex.I * (τ : ℂ)) with hz
  have hsplit : z • G.adj
      = (-(z * c)) • (1 : Matrix V V ℂ) + (n * z * c) • P := by
    rw [hG, hK_adj, smul_smul, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hcomm : Commute ((-(z * c)) • (1 : Matrix V V ℂ)) ((n * z * c) • P) :=
    (Commute.one_left P).smul_left _ |>.smul_right _
  have hev : G.evolve τ =
      (Complex.exp (-(z * c)) • (1 : Matrix V V ℂ)) *
        (1 + (Complex.exp (n * z * c) - 1) • P) := by
    unfold WeightedGraph.evolve
    rw [show -(Complex.I * (τ : ℂ)) • G.adj = z • G.adj from rfl,
      hsplit, Matrix.exp_add_of_commute _ _ hcomm,
      chiralExpSmulOne (-(z * c)), chiralExpSmulIdem (n * z * c) P hP_idem]
  have hentry : G.evolve τ u v =
      Complex.exp (-(z * c)) * ((Complex.exp (n * z * c) - 1) * (n : ℂ)⁻¹) := by
    rw [hev, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_ne huv, zero_add, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    simp [P]
  have hunit : ∀ r : ℝ, ‖Complex.exp ((r : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I
  have hnorm1 : ‖Complex.exp (-(z * c))‖ = 1 := by
    have h1 : -(z * (c : ℂ)) = ((τ * c : ℝ) : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [h1, hunit]
  have hnormn : ‖Complex.exp (n * z * c)‖ = 1 := by
    have h3 : (n : ℂ) * z * (c : ℂ) = ((-(n * τ * c) : ℝ) : ℂ) * Complex.I := by
      rw [hz]; push_cast; ring
    rw [h3, hunit]
  have hinv : ‖(n : ℂ)⁻¹‖ = (n : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hle : ‖G.evolve τ u v‖ ≤ 2 * (n : ℝ)⁻¹ := by
    rw [hentry, norm_mul, norm_mul, hnorm1, one_mul, hinv]
    have htri : ‖Complex.exp (n * z * c) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (n * z * c) - 1‖
          ≤ ‖Complex.exp (n * z * c)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [hnormn, norm_one]; norm_num
    exact mul_le_mul_of_nonneg_right htri (by positivity)
  have hsmall : 2 * (n : ℝ)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
  unfold IsPST at hpst
  linarith

/-- In `K_3^{(2)}` every ordered pair of distinct vertices lies in exactly two
hyperedges (the two orderings of the pair). -/
theorem completeEdge_three_two_card :
    ∀ u v : Fin 3, u ≠ v →
      (Finset.univ.filter (fun e : CompleteEdge 3 2 =>
        ∃ i j : Fin 2, e.1 i = u ∧ e.1 j = v ∧ i ≠ j)).card = 2 := by
  decide

/-- The clique expansion of `K_3^{(2)}` is `2 · K₃`. -/
theorem cliqueLaplacian_complete_three_two :
    (cliqueLaplacian (E := CompleteEdge 3 2) (fun e => e.1)).adj
      = ((2 : ℝ) : ℂ) •
        (SimpleGraph.toWeighted (V := Fin 3) (⊤ : _root_.SimpleGraph (Fin 3))).adj := by
  ext u v
  show cliqueAdjEntry (E := CompleteEdge 3 2) (fun e => e.1) u v = _
  unfold cliqueAdjEntry
  by_cases huv : u = v
  · subst huv
    simp [SimpleGraph.toWeighted]
  · rw [ite_eq_right huv, completeEdge_three_two_card u v huv]
    simp [SimpleGraph.toWeighted, huv]

/-- The clique expansion of `K_3^{(2)}` is `2 · K₃`, which has no perfect state
transfer between distinct vertices. -/
theorem completeThreeTwo_not_isPST {u v : Fin 3} (huv : u ≠ v) (τ : ℝ) :
    ¬ IsHypergraphPST_clique (E := CompleteEdge 3 2) (fun e => e.1) u v τ :=
  not_isPST_of_adj_eq_smul_complete (by simp) _ 2 cliqueLaplacian_complete_three_two
    huv τ

/-- **No Steiner triple system admits clique-walk PST.**  The clique expansion of
any `STS(n)` is the complete graph `K_n` (`steinerTriple_cliqueLaplacian_adj`), and
`K_n` with `n ≥ 3` has no perfect state transfer between distinct vertices. -/
theorem steinerTriple_not_isPST
    {V : Type u} [Fintype V] [DecidableEq V] (hcard : 3 ≤ Fintype.card V)
    (S : SteinerTripleSystem V) {u v : V} (huv : u ≠ v) (τ : ℝ) :
    letI : Fintype S.blocks := S.blocksFin
    letI : DecidableEq S.blocks := S.blocksDec
    ¬ IsHypergraphPST_clique (E := S.blocks) S.edge u v τ := by
  let : Fintype S.blocks := S.blocksFin
  let : DecidableEq S.blocks := S.blocksDec
  refine not_isPST_of_adj_eq_smul_complete hcard _ 1 ?_ huv τ
  ext x y
  rw [Complex.ofReal_one, one_smul]
  exact steinerTriple_cliqueLaplacian_adj S x y

end Hypergraph
end Graphplay
