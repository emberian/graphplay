/-
# Graphplay.CombinatorialMap

Combinatorial maps (rotation systems) for graph embeddings on orientable
surfaces, in the half-edge formulation of Heffter and Edmonds.  An edge is a
pair of *darts*; a fixed-point-free involution `σ` pairs the two darts of each
edge, and a permutation `ρ` whose cycles are the vertex rotations gives the
cyclic order of the darts around each vertex.  The faces are the orbits of
`ρ ∘ σ`, and `V - E + F = 2 - 2g` defines the genus.

* `CombinatorialMap` — the half-edge model `(V, E, σ, ρ, vert)`; the darts at a
  vertex form exactly one `ρ`-cycle (`vert_rot`, `vert_cycle`).
* `faceCycles`, `numFaces`, `eulerChar`, `genus`.
* `toSimpleGraph`, `toWeightedGraph` — the underlying graph.
* `card_E_eq_two_mul_numEdges`, `darts_partition_by_faces`, `numFaces_pos`.

References: Mohar–Thomassen *Graphs on Surfaces* §3.2; Gross–Tucker
*Topological Graph Theory* §3.2; White *Graphs, Groups and Surfaces* §6.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Graphplay.Weighted

universe u v

namespace Graphplay

/-! ## Combinatorial maps (half-edge model) -/

/-- A **combinatorial map** (oriented embedding) on dart set `E` with vertex
set `V`:

* `σ : Equiv.Perm E` is the edge involution — `σ² = 1` with no fixed points,
  pairing the two darts of each edge.
* `ρ : Equiv.Perm E` is the global rotation — its cycles are the
  *vertex rotations*: two darts lie in the same cycle iff they have the same
  vertex under `vert`.

The faces are then the cycles of `ρ ∘ σ`, and the Euler-genus formula

  `V - E/2 + F = 2 - 2g`

determines the orientable genus. -/
structure CombinatorialMap (V : Type u) [Fintype V] [DecidableEq V]
    (E : Type v) [Fintype E] [DecidableEq E] where
  /-- Edge involution: pairs the two darts of each edge. -/
  σ : Equiv.Perm E
  /-- Global rotation: the cycle through `e` is the cyclic order at the vertex
  incident to `e`. -/
  ρ : Equiv.Perm E
  /-- `σ` is an involution. -/
  σ_involutive : σ * σ = 1
  /-- `σ` has no fixed points (every dart has a distinct partner). -/
  σ_no_fixed : ∀ e : E, σ e ≠ e
  /-- The vertex incident to a dart. -/
  vert : E → V
  /-- `vert` is constant along ρ-cycles. -/
  vert_rot : ∀ e : E, vert (ρ e) = vert e
  /-- The darts at a vertex form a single ρ-cycle. -/
  vert_cycle : ∀ e e' : E, vert e = vert e' → ρ.SameCycle e e'

namespace CombinatorialMap

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {E : Type v} [Fintype E] [DecidableEq E]

/-- The face permutation `φ := ρ ∘ σ`. Its cycles are the *faces*. -/
def facePerm (M : CombinatorialMap V E) : Equiv.Perm E :=
  M.ρ * M.σ

/-- The cycles of `ρ ∘ σ` are the **faces** of the embedding.  Note that fixed
points of `facePerm` are *not* in `cycleFactorsFinset`; they are 1-cycles
(monogons) and are counted separately by `numFaces`. -/
def faceCycles (M : CombinatorialMap V E) : Finset (Equiv.Perm E) :=
  M.facePerm.cycleFactorsFinset

/-- Darts that are fixed by `facePerm`; each such dart bounds a *monogon* face
on its own. -/
def faceFixedPoints (M : CombinatorialMap V E) : Finset E :=
  (Finset.univ : Finset E).filter (fun e => M.facePerm e = e)

/-- Number of faces of the embedding: non-trivial face cycles plus monogons. -/
def numFaces (M : CombinatorialMap V E) : ℕ :=
  M.faceCycles.card + M.faceFixedPoints.card

/-- Number of (undirected) edges: each edge contributes two darts. -/
def numEdges (_ : CombinatorialMap V E) : ℕ :=
  Fintype.card E / 2

/-- Number of vertices. -/
def numVertices (_ : CombinatorialMap V E) : ℕ :=
  Fintype.card V

/-- **Euler characteristic** `V - E + F`. -/
def eulerChar (M : CombinatorialMap V E) : ℤ :=
  (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)

/-- **Orientable genus**: `g = (2 - χ) / 2`.  For a *valid* (i.e. connected,
cellular) embedding, `eulerChar` is even and `≤ 2`. -/
def genus (M : CombinatorialMap V E) : ℤ :=
  (2 - M.eulerChar) / 2

/-! ### Underlying graph extraction -/

/-- Two vertices are adjacent in the underlying simple graph iff there is a
dart `e` at `u` whose σ-partner is at `v`, and `u ≠ v` (we discard loops). -/
def Adj (M : CombinatorialMap V E) (u v : V) : Prop :=
  u ≠ v ∧ ∃ e : E, M.vert e = u ∧ M.vert (M.σ e) = v

instance (M : CombinatorialMap V E) : DecidableRel M.Adj := by
  intro u v
  unfold Adj
  classical
  exact inferInstance

/-- Underlying simple graph: adjacent vertices share an edge (`σ`-paired
darts on different vertices). -/
def toSimpleGraph (M : CombinatorialMap V E) : SimpleGraph V where
  Adj := M.Adj
  symm := ⟨by
    classical
    intro u v ⟨hne, e, hu, hv⟩
    refine ⟨hne.symm, M.σ e, hv, ?_⟩
    have : M.σ (M.σ e) = e := by
      have h := congrArg (fun (g : Equiv.Perm E) => g e) M.σ_involutive
      simpa [Equiv.Perm.mul_apply] using h
    simp [this, hu]⟩
  loopless := ⟨fun _ hv => hv.1 rfl⟩

instance (M : CombinatorialMap V E) : DecidableRel M.toSimpleGraph.Adj :=
  fun u v => (inferInstance : Decidable (M.Adj u v))

/-- Underlying weighted graph (0/1 adjacency). -/
noncomputable def toWeightedGraph (M : CombinatorialMap V E) : WeightedGraph V :=
  Graphplay.SimpleGraph.toWeighted (toSimpleGraph M)

/-! ## Basic properties -/

/-- Every edge is shared by exactly two darts. -/
theorem σ_pairs_two_darts (M : CombinatorialMap V E) :
    ∀ e : E, M.σ (M.σ e) = e := by
  intro e
  have h := congrArg (fun (g : Equiv.Perm E) => g e) M.σ_involutive
  simpa [Equiv.Perm.mul_apply] using h

/-- The number of darts equals twice the number of edges (assuming `E` has
even cardinality, which follows from `σ` being a fixed-point-free involution
on a finite set). -/
theorem card_E_eq_two_mul_numEdges (M : CombinatorialMap V E) :
    Fintype.card E = 2 * M.numEdges := by
  -- `σ` is a fixed-point-free involution, so its support is all of `E` and its
  -- cycle type consists entirely of 2-cycles; hence `Fintype.card E` is even.
  classical
  -- `σ` has no fixed points, so its support is the whole dart set.
  have hsupp : M.σ.supportFinset = (Finset.univ : Finset E) := by
    rw [Finset.eq_univ_iff_forall]
    intro e
    exact Equiv.Perm.mem_support.mpr (M.σ_no_fixed e)
  -- `σ ^ 2 = σ * σ = 1`.
  have hsq : M.σ ^ 2 = 1 := by
    rw [pow_two]; exact M.σ_involutive
  -- Therefore `2 ∣ #support = card E`.
  have hdvd : 2 ∣ Fintype.card E := by
    have h := Equiv.Perm.two_dvd_card_support hsq
    rwa [hsupp, Finset.card_univ] at h
  -- `card E = 2 * (card E / 2) = 2 * numEdges`.
  unfold numEdges
  exact (Nat.mul_div_cancel' hdvd).symm

/-- The face cycles partition the dart set together with the fixed-point set
of `ρ ∘ σ`. -/
theorem darts_partition_by_faces (M : CombinatorialMap V E) :
    (M.faceCycles.sum (fun c => c.support.card)) + M.faceFixedPoints.card
      = Fintype.card E := by
  classical
  -- The cycle-factor supports are pairwise disjoint and biUnion to `φ.support`.
  have hdisj : (M.faceCycles : Set (Equiv.Perm E)).PairwiseDisjoint
      (fun c => c.support) := by
    intro a ha b hb hab
    exact Equiv.Perm.disjoint_iff_disjoint_support.mp
      (M.facePerm.cycleFactorsFinset_pairwise_disjoint ha hb hab)
  have hbiUnion : M.faceCycles.biUnion (fun c => c.support) = M.facePerm.supportFinset := by
    ext x
    simp only [Finset.mem_biUnion]
    exact (Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset).symm
  -- Hence the sum of support cards equals `card φ.support`.
  have hsum : M.faceCycles.sum (fun c => c.support.card) = M.facePerm.supportFinset.card := by
    rw [← Finset.card_biUnion hdisj, hbiUnion]
  -- The fixed-point set is the complement of the support.
  have hfix : M.faceFixedPoints = M.facePerm.supportFinsetᶜ := by
    unfold faceFixedPoints
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      Equiv.Perm.mem_support, not_not]
  rw [hsum, hfix, Finset.card_compl]
  have hle : M.facePerm.supportFinset.card ≤ Fintype.card E := Finset.card_le_univ _
  omega

/-- Each face cycle is in fact a cycle (non-trivial cyclic permutation). -/
theorem faceCycles_isCycle (M : CombinatorialMap V E) :
    ∀ c ∈ M.faceCycles, c.IsCycle := by
  intro c hc
  exact (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1

/-- `numFaces` is the total number of `(ρ ∘ σ)`-orbits, including monogons. -/
theorem numFaces_pos (M : CombinatorialMap V E) [Nonempty E] :
    1 ≤ M.numFaces := by
  classical
  -- `E` is nonempty, so there is at least one dart, hence at least one orbit.
  have hcardE : 1 ≤ Fintype.card E := Fintype.card_pos
  have hpart : (M.faceCycles.sum (fun c => c.support.card)) + M.faceFixedPoints.card
      = Fintype.card E := M.darts_partition_by_faces
  unfold numFaces
  by_contra h
  rw [Nat.not_le, Nat.lt_one_iff] at h
  -- `numFaces = 0` forces both summands to be `0`.
  have hc0 : M.faceCycles.card = 0 := by omega
  have hf0 : M.faceFixedPoints.card = 0 := by omega
  -- empty `faceCycles` ⟹ the support-card sum is `0` ⟹ `card E = 0`, contradiction.
  have hsum0 : M.faceCycles.sum (fun c => c.support.card) = 0 := by
    rw [Finset.card_eq_zero] at hc0
    rw [hc0]; rfl
  omega

/-! ## A small example

The single-edge map: `V = Fin 2`, `E = Fin 2`, `σ = swap`, `ρ = id`.
This is `K_2` embedded on the sphere: V=2, E=1, F=1, χ=2, g=0. -/

/-- Single-edge sphere embedding `K_2 ↪ S²`. -/
def K2OnSphere : CombinatorialMap (Fin 2) (Fin 2) where
  σ := Equiv.swap 0 1
  ρ := 1
  σ_involutive := by
    ext x; fin_cases x <;> simp
  σ_no_fixed := by
    intro e; fin_cases e <;> decide
  vert := id
  vert_rot := by intro e; rfl
  vert_cycle := by
    intro e e' h
    have h' : e = e' := h
    subst h'
    exact Equiv.Perm.SameCycle.refl _ _

example : K2OnSphere.numVertices = 2 := by decide

example : K2OnSphere.numEdges = 1 := by decide

end CombinatorialMap

end Graphplay
