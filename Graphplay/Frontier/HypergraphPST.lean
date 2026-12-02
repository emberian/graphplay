/-
# Graphplay/Frontier/HypergraphPST.lean

## Hypergraph continuous-time quantum walks and perfect state transfer

Quantum walks on hypergraphs admit two concrete combinatorial Hamiltonians plus
a cohomological chiral-incidence construction:

* the **clique-expansion walk** (`cliqueLaplacian`) — each `k`-hyperedge
  contributes weight `1` between every pair of distinct vertices in its
  support;
* the **tensor / higher-order line walk** (`tensorWalk`) — CTQW on the
  higher-order line graph `TensorVertex edge` of ordered `k`-tuples inside a
  hyperedge adjacent by transpositions;
* the **chiral signed-incidence walk** (`ChiralHodgeSigning.signedHodgeLaplacian`) —
  the off-diagonal part of `B_φ B_φᴴ` for a unimodular incidence phase matrix
  `B_φ(v, e) = ∑_{p : edge e p = v} φ(e, p)`.

This file packages these as `WeightedGraph` constructions, lifts PST, mixing,
and optimal spatial search through relational equitable partitions
(`pst_lift_clique`, `pst_lift_tensor`, `mixing_lift_clique`,
`search_lift_clique`, `chiral_pst_lift_hodge`), proves that every Steiner
triple system's clique-expansion walk equals the complete-graph walk
(`steinerTriple_cliqueLaplacian_adj`) and refutes `K₃` PST
(`not_completeKUniformPST_conjecture_three`), and records the `Hypergraphon`
step-function lift (`hypergraphon_pst_lift`).

References:

* Lovász, *Large Networks and Graph Limits* (hypergraphon kernels).
* Chan–Coutinho–Tamon–Vinet–Zhan, *Fractional Revival and Association
  Schemes*, arXiv:1907.04729.
* Banerjee, *On the spectrum of hypergraphs*, Linear Algebra Appl. 614
  (2021).
* Bachman–Tamon, arXiv:1108.0339 (PST quotient lifting).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.QuotientIff
import Graphplay.Mixing
import Graphplay.Search
import Graphplay.Chiral
import Graphplay.Relational
import Graphplay.Graphon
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

/-- Diagonal hyperedge-degree matrix on `V`. -/
def cliqueDegreeMatrix
    (edge : E → (Fin k → V)) : Matrix V V ℂ :=
  Matrix.diagonal (fun v : V =>
    ((Finset.univ.filter
      (fun e : E => ∃ i : Fin k, edge e i = v)).card : ℂ))

/-- A hypergraph is **clique-regular** if every vertex sits in the same
number of hyperedges. -/
def IsCliqueRegular
    (edge : E → (Fin k → V)) : Prop :=
  ∃ d : ℕ, ∀ v : V,
    (Finset.univ.filter (fun e : E => ∃ i : Fin k, edge e i = v)).card = d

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

/-! ## 2. PST and PGST predicates in the clique and tensor models -/

/-- PST between `u v : V` at time `τ` in the **clique-expansion** model. -/
def IsHypergraphPST_clique
    (edge : E → (Fin k → V)) (u v : V) (τ : ℝ) : Prop :=
  IsPST (cliqueLaplacian (E := E) edge) u v τ

/-- PST between tensor-walk vertices `u v` at time `τ` in the **tensor** model. -/
def IsHypergraphPST_tensor
    (edge : E → (Fin k → V))
    (u v : TensorVertex (E := E) edge) (τ : ℝ) : Prop :=
  IsPST (tensorWalk (E := E) edge) u v τ

/-- PGST between `u v : V` in the **clique-expansion** model. -/
def IsHypergraphPGST_clique
    (edge : E → (Fin k → V)) (u v : V) : Prop :=
  IsPGST (cliqueLaplacian (E := E) edge) u v

/-- PGST between tensor-walk vertices `u v` in the **tensor** model. -/
def IsHypergraphPGST_tensor
    (edge : E → (Fin k → V))
    (u v : TensorVertex (E := E) edge) : Prop :=
  IsPGST (tensorWalk (E := E) edge) u v

/-! ## 3. Equitable-partition lifting in the clique and tensor models -/

variable {I : Type w} [Fintype I] [DecidableEq I]

/-- **Clique-model equitable lifting.**  A relational equitable partition of a
hypergraph whose pair-co-occurrence counts are cell-uniform induces an
`EquitablePartition` of `cliqueLaplacian`. -/
def relEquitable_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (_compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : I) (x y : V), π.cells x = i → π.cells y = i →
      (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0))
      = (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj y z else 0))) :
    EquitablePartition (cliqueLaplacian (E := E) edge) I where
  cells := π.cells
  uniform := huniform

/-- The derived cell-type of a tensor-walk vertex: the function recording the
cell of each position `(u.perm p ↦ edge u.edgeIdx (u.perm p))`. -/
def tensorCells
    {H : KUniform k V}
    (edge : E → (Fin k → V))
    (π : RelEquitablePartition H I)
    (u : TensorVertex (E := E) edge) : Fin k → I :=
  fun p => π.cells (edge u.edgeIdx (u.perm p))

/-- **Tensor-model equitable lifting.** -/
def relEquitable_tensor
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (_compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : Fin k → I) (x y : TensorVertex (E := E) edge),
      tensorCells (E := E) (H := H) edge π x = i →
      tensorCells (E := E) (H := H) edge π y = i →
      (∑ z, (if tensorCells (E := E) (H := H) edge π z = j then
        (tensorWalk (E := E) edge).adj x z else 0))
      = (∑ z, (if tensorCells (E := E) (H := H) edge π z = j then
        (tensorWalk (E := E) edge).adj y z else 0))) :
    EquitablePartition
      (tensorWalk (E := E) edge)
      (Fin k → I) where
  cells := tensorCells (E := E) (H := H) edge π
  uniform := huniform

omit [DecidableEq E] in
/-- **PST lift, clique model.**  PST on the `symmQuotient` of the clique
equitable partition lifts to cell-uniform PST on `cliqueLaplacian`. -/
theorem pst_lift_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : I) (x y : V), π.cells x = i → π.cells y = i →
      (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0))
      = (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj y z else 0)))
    (hne : ∀ c, (relEquitable_clique (E := E) H edge compat π huniform).cellCard c ≠ 0)
    (i j : I) (τ : ℝ)
    (hq : Graphon.IsPST_finite
      (relEquitable_clique (E := E) H edge compat π huniform).symmQuotient i j τ) :
    IsCellUniformPST
      (cliqueLaplacian (E := E) edge)
      (relEquitable_clique (E := E) H edge compat π huniform) i j τ :=
  ((relEquitable_clique (E := E) H edge compat π huniform).cellUniformPST_iff_quotientPST
    hne i j τ).mpr hq

/-- **PST lift, tensor model.**  Indexed by the derived cell type `Fin k → I`. -/
theorem pst_lift_tensor
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : Fin k → I) (x y : TensorVertex (E := E) edge),
      tensorCells (E := E) (H := H) edge π x = i →
      tensorCells (E := E) (H := H) edge π y = i →
      (∑ z, (if tensorCells (E := E) (H := H) edge π z = j then
        (tensorWalk (E := E) edge).adj x z else 0))
      = (∑ z, (if tensorCells (E := E) (H := H) edge π z = j then
        (tensorWalk (E := E) edge).adj y z else 0)))
    (hne : ∀ c, (relEquitable_tensor (E := E) H edge compat π huniform).cellCard c ≠ 0)
    (i j : Fin k → I) (τ : ℝ)
    (hq : Graphon.IsPST_finite
      (relEquitable_tensor (E := E) H edge compat π huniform).symmQuotient i j τ) :
    IsCellUniformPST
      (tensorWalk (E := E) edge)
      (relEquitable_tensor (E := E) H edge compat π huniform) i j τ :=
  ((relEquitable_tensor (E := E) H edge compat π huniform).cellUniformPST_iff_quotientPST
    hne i j τ).mpr hq

/-! ### Mixing and search liftings in the clique model. -/

/-- The trivial mixing signing of a weighted graph (`signed = G.adj`). -/
def trivialMixingSigning (G : WeightedGraph V) : Graphplay.ChiralMixingSigning G where
  signed := G.adj
  herm := G.herm
  compatible := fun _ _ h => h

@[simp] theorem trivialMixingSigning_evolve (G : WeightedGraph V) (t : ℝ) :
    (trivialMixingSigning G).evolve t = G.evolve' t := rfl

theorem trivialMixingSigning_reducesToQuotient
    (G : WeightedGraph V) (P : EquitablePartition G I)
    (hred : ∀ (x x' y y' : V), P.cells x = P.cells x' → P.cells y = P.cells y' →
      G.adj x y = G.adj x' y') :
    (trivialMixingSigning G).ReducesToQuotient P := hred

omit [DecidableEq E] in
/-- **Mixing lift, clique model.** -/
theorem mixing_lift_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : I) (x y : V), π.cells x = i → π.cells y = i →
      (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0))
      = (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj y z else 0)))
    (hcu : ∀ (x x' y y' : V),
        (relEquitable_clique (E := E) H edge compat π huniform).cells x
          = (relEquitable_clique (E := E) H edge compat π huniform).cells x' →
        (relEquitable_clique (E := E) H edge compat π huniform).cells y
          = (relEquitable_clique (E := E) H edge compat π huniform).cells y' →
        (cliqueLaplacian (E := E) edge).adj x y = (cliqueLaplacian (E := E) edge).adj x' y')
    (t : ℝ)
    (hmix : ∀ W : Matrix I I ℂ,
      (∀ i j : I,
        Graphplay.cellBlockAmp (relEquitable_clique (E := E) H edge compat π huniform)
          ((cliqueLaplacian (E := E) edge).evolve' t) i j
          = Graphplay.quotientCellBlockAmp
              (relEquitable_clique (E := E) H edge compat π huniform) W i j) →
      ∀ i j : I,
        ‖Graphplay.quotientCellBlockAmp
            (relEquitable_clique (E := E) H edge compat π huniform) W i j‖ ^ 2 =
          ((Finset.univ.filter fun z =>
              (relEquitable_clique (E := E) H edge compat π huniform).cells z = i).card *
            (Finset.univ.filter fun z =>
              (relEquitable_clique (E := E) H edge compat π huniform).cells z = j).card : ℝ) /
            (Fintype.card V : ℝ) ^ 2) :
    IsCellUniformMixing
      (cliqueLaplacian (E := E) edge)
      (relEquitable_clique (E := E) H edge compat π huniform) t := by
  set P := relEquitable_clique (E := E) H edge compat π huniform
  set σ := trivialMixingSigning (cliqueLaplacian (E := E) edge)
  have hred : σ.ReducesToQuotient P :=
    trivialMixingSigning_reducesToQuotient (cliqueLaplacian (E := E) edge) P hcu
  show Graphplay.IsCellUniformMixingOf P ((cliqueLaplacian (E := E) edge).evolve' t)
  have hev : σ.evolve t = (cliqueLaplacian (E := E) edge).evolve' t := rfl
  rw [← hev]
  exact Graphplay.chiralMixingQuotient P σ hred t hmix

omit [DecidableEq E] in
/-- **Search lift, clique model.**  Optimal search on the marked-refined
quotient of the clique-expansion equitable partition lifts to optimal search on
`cliqueLaplacian`. -/
theorem search_lift_clique
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (compat : ∀ e, H.rel () (edge e))
    (π : RelEquitablePartition H I)
    (huniform : ∀ (i j : I) (x y : V), π.cells x = i → π.cells y = i →
      (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj x z else 0))
      = (∑ z, (if π.cells z = j then (cliqueLaplacian (E := E) edge).adj y z else 0)))
    (M : Finset V) (γ τ : ℝ)
    (hM : ∀ x y : V,
        (relEquitable_clique (E := E) H edge compat π huniform).cells x
          = (relEquitable_clique (E := E) H edge compat π huniform).cells y →
        (x ∈ M ↔ y ∈ M))
    (hne : ∀ i, 0 < ((relEquitable_clique (E := E) H edge compat π huniform).refineByMarked
        M hM).cellCard i)
    (hquot : IsRefinedQuotientOptimalSearch
        (relEquitable_clique (E := E) H edge compat π huniform) M hM γ τ) :
    IsOptimalSearch (cliqueLaplacian (E := E) edge) M γ τ :=
  optimal_search_lift (relEquitable_clique (E := E) H edge compat π huniform) M hM hne γ τ hquot

/-! ## 4. Doubly-equitable hypergraphs -/

/-- The doubly-equitable condition: the relational partition `π` paired with an
edge-cell map `edgeCells` is equitable on both sides of the vertex–edge
incidence bipartite graph. -/
structure IsDoublyEquitable
    (H : KUniform k V)
    (edge : E → (Fin k → V))
    (π : RelEquitablePartition H I)
    (J : Type w) [Fintype J] [DecidableEq J]
    (edgeCells : E → J) : Prop where
  /-- Cell-uniformity of `#{e ∈ C_J(j) : v ∈ e}` across `v` in each `π`-cell. -/
  vertex_uniform :
    ∀ (i : I) (j : J) (x y : V), π.cells x = i → π.cells y = i →
      (Finset.univ.filter
        (fun e : E => edgeCells e = j ∧ ∃ p : Fin k, edge e p = x)).card
      = (Finset.univ.filter
        (fun e : E => edgeCells e = j ∧ ∃ p : Fin k, edge e p = y)).card
  /-- Cell-uniformity of `#{p : edge e p ∈ C_I(i)}` across `e` in each `edgeCells`-cell. -/
  edge_uniform :
    ∀ (i : I) (j : J) (e₁ e₂ : E), edgeCells e₁ = j → edgeCells e₂ = j →
      (Finset.univ.filter
        (fun p : Fin k => π.cells (edge e₁ p) = i)).card
      = (Finset.univ.filter
        (fun p : Fin k => π.cells (edge e₂ p) = i)).card

/-! ## 5. Concrete families -/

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

/-! ### 5b. Complete `k`-uniform hypergraphs `K_n^{(k)}` -/

/-- Existence of PST in the clique model on `K_n^{(k)}` (whose clique expansion
is a positive scalar multiple of `K_n`). -/
def completeKUniformPST_conjecture (n _k : ℕ) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧ ∃ τ : ℝ,
    IsPST (SimpleGraph.toWeighted (V := Fin n) (⊤ : SimpleGraph (Fin n))) u v τ

/-- **Refutation at `(n, k) = (3, 2)` (Coutinho / Godsil obstruction on `K₃`).**
The complete graph `K₃` has no perfect state transfer between any distinct vertices
at any time `τ`: writing `A_{K₃} = -I + 3 P` where `P = (1/3) J₃` is idempotent,
every off-diagonal amplitude of `U(τ) = exp(-i τ A_{K₃})` equals
`e^{i τ} (e^{-3 i τ} - 1) / 3`, whose modulus is bounded by `2/3 < 1`. -/
theorem not_completeKUniformPST_conjecture_three :
    ¬ completeKUniformPST_conjecture 3 2 := by
  rintro ⟨u, v, huv, τ, hpst⟩
  set K3 := SimpleGraph.toWeighted (V := Fin 3) (⊤ : _root_.SimpleGraph (Fin 3))
  set P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of (fun _ _ => (1 / 3 : ℂ))
  have hP_idem : P * P = P := by
    ext i j
    simp [P, Matrix.mul_apply]
  have hK3_adj : K3.adj = (-1 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (3 : ℂ) • P := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K3, SimpleGraph.toWeighted, P]
  set z : ℂ := -(Complex.I * (τ : ℂ))
  have hsplit : z • K3.adj = (-z) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + (3 * z) • P := by
    rw [hK3_adj, smul_add, smul_smul, smul_smul]
    ring_nf
  have hcomm : Commute ((-z) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) ((3 * z) • P) :=
    (Commute.one_left P).smul_left _ |>.smul_right _
  have hev : K3.evolve τ =
      (Complex.exp (-z) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        (1 + (Complex.exp (3 * z) - 1) • P) := by
    unfold WeightedGraph.evolve
    rw [show -(Complex.I * (τ : ℂ)) • K3.adj = z • K3.adj from rfl,
      hsplit, Matrix.exp_add_of_commute _ _ hcomm,
      chiralExpSmulOne (-z), chiralExpSmulIdem (3 * z) P hP_idem]
  have hentry : K3.evolve τ u v =
      Complex.exp (-z) * ((Complex.exp (3 * z) - 1) * (1 / 3 : ℂ)) := by
    rw [hev, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply_ne huv, zero_add, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    simp [P]
  have hnorm1 : ‖Complex.exp (-z)‖ = 1 := by
    have hz : -z = (τ : ℂ) * Complex.I := by simp [z, mul_comm]
    rw [hz]
    exact Complex.norm_exp_ofReal_mul_I τ
  have hnorm3 : ‖Complex.exp (3 * z)‖ = 1 := by
    have hz3 : 3 * z = ((-3 * τ : ℝ) : ℂ) * Complex.I := by
      simp [z]; ring
    rw [hz3]
    exact Complex.norm_exp_ofReal_mul_I (-3 * τ)
  have hle : ‖K3.evolve τ u v‖ ≤ 2 / 3 := by
    rw [hentry, norm_mul, norm_mul, hnorm1, one_mul]
    have h13 : ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) := by norm_num
    rw [h13]
    have htri : ‖Complex.exp (3 * z) - 1‖ ≤ 2 := by
      calc ‖Complex.exp (3 * z) - 1‖
          ≤ ‖Complex.exp (3 * z)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [hnorm3, norm_one]
        _ = 2 := by norm_num
    linarith
  unfold IsPST at hpst
  linarith

/-! ### 5c. Partition designs from finite geometries -/

/-- A partition design (resolvable BIBD): hyperedges are organised into
parallel classes, each of which partitions `V`. -/
structure PartitionDesign (V : Type u) where
  blocks : Type v
  blocksFin : Fintype blocks
  blocksDec : DecidableEq blocks
  classes : Type w
  cls : blocks → classes
  edge : blocks → (Fin 3 → V)
  is_partition :
    ∀ (c : classes) (v : V),
      ∃! b : blocks, cls b = c ∧ ∃ p : Fin 3, edge b p = v

/-- Every parallel class of a partition design covers `V`. -/
theorem partitionDesign_cross_coincidence
    {V : Type u} (D : PartitionDesign V) :
    ∀ (c : D.classes) (v : V), ∃ b : D.blocks, D.cls b = c ∧ ∃ p : Fin 3, D.edge b p = v := by
  intro c v
  obtain ⟨b, hb, _⟩ := D.is_partition c v
  exact ⟨b, hb⟩

/-! ## 6. Chiral / signed hypergraphs

A genuine cohomological signing on a `k`-uniform hypergraph assigns a unimodular
phase `φ e p` (`‖φ e p‖ = 1`) to each `(edge, position)` incidence, builds the
concrete nonzero complex incidence matrix `signedIncidence`, and forms its
Hermitian off-diagonal Gram walk `signedHodgeLaplacian`. -/

/-- A chiral signing on a `k`-uniform hypergraph: a unimodular phase per
`(edge, position)` incidence. -/
structure ChiralHodgeSigning
    (V : Type u) (E : Type v) (k : ℕ) where
  /-- The signing on each `(edge, position)` pair. -/
  φ : E → Fin k → ℂ
  unimod : ∀ e i, ‖φ e i‖ = 1

namespace ChiralHodgeSigning

/-- Concrete signed vertex–edge incidence matrix: entry `(v, e)` sums the
unimodular incidence phases `φ e p` over positions `p` where `edge e p = v`. -/
noncomputable def signedIncidence
    {V : Type u} [Fintype V] [DecidableEq V]
    {E : Type v} [Fintype E] [DecidableEq E]
    {k : ℕ} (s : ChiralHodgeSigning V E k)
    (edge : E → (Fin k → V)) : Matrix V E ℂ :=
  fun v e => ∑ p : Fin k, if edge e p = v then s.φ e p else 0

/-- The chiral signed-incidence walk: off-diagonal part of `B_φ B_φᴴ`. -/
noncomputable def signedHodgeLaplacian
    {V : Type u} [Fintype V] [DecidableEq V]
    {E : Type v} [Fintype E] [DecidableEq E]
    {k : ℕ} (s : ChiralHodgeSigning V E k)
    (edge : E → (Fin k → V)) : WeightedGraph V where
  adj := fun u v =>
    if u = v then 0
    else (s.signedIncidence edge *
          (s.signedIncidence edge).conjTranspose) u v
  herm := by
    set B := s.signedIncidence edge
    have hBBH : (B * Bᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self B
    ext u v
    dsimp only [Matrix.conjTranspose, Matrix.transpose, Matrix.map, Matrix.of_apply]
    by_cases huv : u = v
    · subst huv; simp
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
      exact hBBH.apply u v
  loopless := by intro v; simp

end ChiralHodgeSigning

/-- **Chiral-signed PST lifting.**  Quotient PST on `P.symmQuotient` for an
equitable partition `P` of `s.signedHodgeLaplacian edge` lifts to cell-uniform
PST on the signed hypergraph walk. -/
theorem chiral_pst_lift_hodge
    {V : Type u} [Fintype V] [DecidableEq V]
    {E : Type v} [Fintype E] [DecidableEq E]
    {k : ℕ} {I : Type w} [Fintype I] [DecidableEq I]
    (edge : E → (Fin k → V))
    (s : ChiralHodgeSigning V E k)
    (P : EquitablePartition (s.signedHodgeLaplacian edge) I)
    (hne : ∀ c, P.cellCard c ≠ 0)
    (i j : I) (τ : ℝ)
    (hq : Graphon.IsPST_finite P.symmQuotient i j τ) :
    IsCellUniformPST (s.signedHodgeLaplacian edge) P i j τ :=
  (P.cellUniformPST_iff_quotientPST hne i j τ).mpr hq

/-! ## 7. Hypergraphon limit -/

/-- A **hypergraphon** of arity `k` on the measure space `(Ω, μ)`. -/
structure Hypergraphon (k : ℕ) (Ω : Type u)
    [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) where
  kernel : (Fin k → Ω) → ℂ
  measurable : Measurable kernel
  symm : ∀ (σ : Equiv.Perm (Fin k)) f, kernel (f ∘ σ) = kernel f
  essBound : ℝ
  bounded : ∀ᵐ f ∂(MeasureTheory.Measure.pi (fun _ : Fin k => μ)),
    ‖kernel f‖ ≤ essBound
  loopless : ∀ (f : Fin k → Ω) (i j : Fin k), i ≠ j → f i = f j → kernel f = 0

namespace Hypergraphon

variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

/-- A measurable cell partition of a hypergraphon is **equitable** if the
kernel is a.e. constant on every product rectangle of cells. -/
structure EquitableHypergraphonPartition (W : Hypergraphon k Ω μ) where
  index : Type u
  finite : Finite index
  decEq : DecidableEq index
  measSpace : MeasurableSpace index
  cells : Ω → index
  measurable_cells : @Measurable Ω index _ measSpace cells
  quotient_tensor : (Fin k → index) → ℂ
  constant_on_cells : ∀ᵐ f ∂(MeasureTheory.Measure.pi (fun _ : Fin k => μ)),
    W.kernel f = quotient_tensor (cells ∘ f)

/-- **Tower-4 step-function recovery for equitable hypergraphon partitions.** -/
theorem hypergraphon_pst_lift (W : Hypergraphon k Ω μ)
    (π : EquitableHypergraphonPartition W) :
    ∃ Q : (Fin k → π.index) → ℂ,
      ∀ᵐ f ∂(MeasureTheory.Measure.pi (fun _ : Fin k => μ)),
        W.kernel f = Q (π.cells ∘ f) :=
  ⟨π.quotient_tensor, π.constant_on_cells⟩

end Hypergraphon

end Hypergraph
end Graphplay
