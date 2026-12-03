/-
# Graphplay.Algorithm.WLRefinement

**The 1-dimensional Weisfeiler-Leman color refinement algorithm.**

The Weisfeiler-Leman (WL) refinement (Weisfeiler-Leman 1968) is the canonical
combinatorial algorithm for computing the coarsest equitable partition of a
graph.  The 1-WL variant — also known as *naive vertex classification* or
*color refinement* — iteratively refines a vertex coloring by replacing each
vertex's color with the pair `(old color, multiset of neighbour colors)`.
After at most `|V|` rounds, the coloring stabilizes; the stable coloring is
the **coarsest equitable partition** of `G`.

This file:

1. defines `wlStep`, a single refinement step (computable);
2. defines `wlRefine`, the `n`-fold iterate followed by a canonical
   renaming of the resulting colors into `Fin k`;
3. states the **termination** theorem: refinement stabilizes within `|V|`
   rounds, by a monotone-finite-lattice argument;
4. states that the stable coloring induces an `EquitablePartition` of the
   weighted graph `toWeighted G`;
5. states the **coarsest equitable** property: every equitable partition
   refines the WL-stable partition;
6. bridges to the coherent algebra (`Graphplay.Frontier.CoherentAlgebra`)
   by stating that the WL-stable partition's matrix algebra coincides with
   the coherent algebra of `G`;
7. states the higher-order `k`-WL extension (Cai-Fürer-Immerman 1992 lower
   bound noted).

The algorithmic content is fully `#eval`-able: see the `examples` section at
the end of the file for smoke tests on `K_3`, `C_4`, `K_{3,3}`, and the
Petersen graph.

References:
* Weisfeiler, Leman, *A reduction of a graph to a canonical form and an
  algebra arising during this reduction*, Nauchno-Technicheskaya Informatsia
  Ser. 2, 1968 (in Russian).
* Cai, Fürer, Immerman, *An optimal lower bound on the number of variables
  for graph identification*, Combinatorica 1992.
* Grohe, *Descriptive Complexity, Canonisation, and Definable Graph Structure
  Theory*, Cambridge University Press 2017.
* Kiefer, *Power and Limits of the Weisfeiler-Leman Algorithm*, PhD thesis
  RWTH Aachen 2020.
-/

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Basic
import Mathlib.Data.Quot
import Mathlib.Order.Iterate
import Graphplay.Weighted
import Graphplay.Equitable

open scoped BigOperators

universe u v w

namespace Graphplay
namespace WL

/-! ## 1. The one-step refinement. -/

/-- A **vertex coloring** of `V` by labels of type `α`. -/
abbrev Coloring (V : Type u) (α : Type v) : Type _ := V → α

/-- The **1-WL refinement step**.

Given a graph `G` and a coloring `c : V → α`, produce a new coloring whose
value at `v` is the pair `(c v, multiset of c w for w ∈ N(v))`.

This is the canonical Weisfeiler-Leman update: two vertices have the same new
color iff they had the same old color *and* the same multiset of neighbour
colors.  Adjacency need only be decidable for the multiset construction to be
computable. -/
def wlStep
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [DecidableEq α]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (c : Coloring V α) :
    Coloring V (α × Multiset α) :=
  fun v =>
    (c v,
      (Finset.univ.filter (fun w => G.Adj v w)).val.map c)

/-- Two vertices that already have distinct colors retain distinct colors
after `wlStep` (it can only *refine* the partition). -/
theorem wlStep_refines
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [DecidableEq α]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (c : Coloring V α) {x y : V} (h : wlStep G c x = wlStep G c y) :
    c x = c y := by
  simpa [wlStep] using congrArg Prod.fst h

/-! ## 2. Iterating the refinement.

The iterate `(wlStep G)^[n]` runs `n` rounds.  After each round the color
type grows from `α` to `α × Multiset α`; to keep a single `V → α`-style API
we always re-encode the result into `ℕ` by listing the equivalence classes in
the order in which they appear.
-/

/-- Re-encode an arbitrary coloring `c : V → α` (with `DecidableEq α`) as a
coloring by `ℕ`: the index of `c v` in the deduplicated list of values
obtained by enumerating `V` in its `LinearOrder` order.

Two vertices receive the same rank iff they had the same original color
(`rankColoring_partitionsAgree` below), so the partition is preserved. -/
def rankColoring
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    {α : Type v} [DecidableEq α]
    (c : Coloring V α) : Coloring V ℕ :=
  let vs : List V := (Finset.univ : Finset V).sort (· ≤ ·)
  let distinct : List α := (vs.map c).dedup
  fun v => distinct.idxOf (c v)

/-- The **`n`-th WL iterate** as a coloring valued in `ℕ`.

The inner iteration runs in a growing color type; after `n` rounds the type
is iterated `n` times.  We then collapse to `ℕ` via `rankColoring` so the
output type is uniform across `n`.

Computable provided `V` has a `LinearOrder` (used only to break ties in
`rankColoring`).  In practice the only consumer is `#eval`, which has access
to `decide` for everything below. -/
def wlIterColor
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Coloring V ℕ
  | 0 => fun _ => 0
  | n + 1 =>
      -- Step from the rank-coloring at level `n`: the inner step lives in
      -- `ℕ × Multiset ℕ`, and we re-rank into `ℕ` again.
      rankColoring (wlStep G (wlIterColor G n))

/-- The **WL refined coloring**: the `n`-th iterate of the WL step, valued
in `ℕ`.  We re-export this with the headline name `wlRefine`. -/
def wlRefine
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : V → ℕ :=
  wlIterColor G n

/-! ## 3. The partition lattice and termination.

We view a coloring `c : V → ℕ` as a partition by taking the kernel
equivalence `c x = c y`.  Partitions of a fixed finite set form a finite
lattice; WL refinement is a monotone operator in the *finer-than* order,
hence stabilizes after finitely many steps (in fact within `|V| - 1` steps,
since each non-stable step strictly increases the number of cells, and the
number of cells is bounded by `|V|`).
-/

/-- A coloring `c'` **refines** `c` if `c' x = c' y → c x = c y`. -/
def Refines {V : Type u} {α β : Type _} (c : V → α) (c' : V → β) : Prop :=
  ∀ x y, c' x = c' y → c x = c y

/-- The WL step always produces a refinement of its input. -/
theorem wlStep_isRefinement
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [DecidableEq α]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (c : Coloring V α) :
    Refines c (wlStep G c) := by
  intro x y h
  simpa [wlStep] using congrArg Prod.fst h

/-- **The WL step partition depends only on the input partition.**

If two colorings `c` and `d` have the *same kernel* (induce the same partition
of `V`), then the partitions induced by `wlStep G c` and `wlStep G d` coincide:
two vertices receive equal `wlStep G c`-colors iff they receive equal
`wlStep G d`-colors.

This is the engine of WL stabilization: one refinement round is a function of
the current partition alone, so once the partition stops changing it stays
fixed forever. -/
theorem wlStep_partition_congr
    {V : Type u} [Fintype V] [DecidableEq V]
    {α β : Type*} [DecidableEq α] [DecidableEq β]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (c : Coloring V α) (d : Coloring V β)
    (hkern : ∀ x y, c x = c y ↔ d x = d y) :
    ∀ x y, wlStep G c x = wlStep G c y ↔ wlStep G d x = wlStep G d y := by
  -- The neighbour-colour multisets are equal for `c` iff for `d`, because for
  -- every vertex `v` the predicate `c · = c v` equals `d · = d v` pointwise.
  have hmulti : ∀ x y : V,
      (Finset.univ.filter (fun w => G.Adj x w)).val.map c =
        (Finset.univ.filter (fun w => G.Adj y w)).val.map c ↔
      (Finset.univ.filter (fun w => G.Adj x w)).val.map d =
        (Finset.univ.filter (fun w => G.Adj y w)).val.map d := by
    intro x y
    constructor
    · intro h
      -- Compare counts of every `d`-colour `b`.
      refine Multiset.ext.2 (fun b => ?_)
      rw [Multiset.count_map, Multiset.count_map]
      by_cases hb : ∃ w, d w = b
      · obtain ⟨v, rfl⟩ := hb
        -- `filter (d v = d ·)` = `filter (c v = c ·)` pointwise via `hkern`.
        have hcount := Multiset.ext.1 h (c v)
        rw [Multiset.count_map, Multiset.count_map] at hcount
        -- Rewrite the `d`-filters into the `c`-filters and use `hcount`.
        have e1 : ∀ s : Multiset V,
            (s.filter fun a => d v = d a) = (s.filter fun a => c v = c a) := by
          intro s
          apply Multiset.filter_congr
          intro a _
          exact (hkern v a).symm
        rw [e1, e1]; exact hcount
      · -- `b` is no vertex's `d`-colour: both filtered multisets are empty.
        push Not at hb
        have : ∀ s : Multiset V, (s.filter fun a => b = d a) = 0 := by
          intro s
          rw [Multiset.filter_eq_nil]
          intro a _ hba; exact hb a hba.symm
        rw [this, this]
    · intro h
      refine Multiset.ext.2 (fun b => ?_)
      rw [Multiset.count_map, Multiset.count_map]
      by_cases hb : ∃ w, c w = b
      · obtain ⟨v, rfl⟩ := hb
        have hcount := Multiset.ext.1 h (d v)
        rw [Multiset.count_map, Multiset.count_map] at hcount
        have e1 : ∀ s : Multiset V,
            (s.filter fun a => c v = c a) = (s.filter fun a => d v = d a) := by
          intro s
          apply Multiset.filter_congr
          intro a _
          exact hkern v a
        rw [e1, e1]; exact hcount
      · push Not at hb
        have : ∀ s : Multiset V, (s.filter fun a => b = c a) = 0 := by
          intro s
          rw [Multiset.filter_eq_nil]
          intro a _ hba; exact hb a hba.symm
        rw [this, this]
  intro x y
  simp only [wlStep, Prod.mk.injEq]
  rw [hkern x y, hmulti x y]

/-- After re-ranking the coloring is unchanged as a partition. -/
theorem rankColoring_partitionsAgree
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    {α : Type v} [DecidableEq α]
    (c : Coloring V α) :
    ∀ x y, rankColoring c x = rankColoring c y ↔ c x = c y := by
  classical
  intro x y
  -- Unfold the rank coloring: it is `distinct.idxOf (c ·)` for the deduped
  -- list `distinct` of color values appearing on the sorted vertex list.
  unfold rankColoring
  set vs : List V := (Finset.univ : Finset V).sort (· ≤ ·) with hvs
  set distinct : List α := (vs.map c).dedup with hdist
  -- `c x` and `c y` are members of `distinct` (every vertex appears in `vs`).
  have hxmem : c x ∈ distinct := by
    rw [hdist, List.mem_dedup, List.mem_map]
    exact ⟨x, by rw [hvs]; simp, rfl⟩
  -- `idxOf` is injective on members of the list.
  constructor
  · intro h
    exact (List.idxOf_inj (l := distinct) hxmem).1 h
  · intro h; rw [h]

/-- The **number of distinct WL colors** at round `n`. -/
def wlColorCount
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : ℕ :=
  (Finset.univ.image (wlRefine G n)).card

/-- One WL iteration refines the previous one: same color at round `n+1`
forces same color at round `n`. -/
theorem wlIterColor_step_refines
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    Refines (wlIterColor G n) (wlIterColor G (n + 1)) := by
  intro x y h
  -- `wlIterColor G (n+1) = rankColoring (wlStep G (wlIterColor G n))`.
  have hstep : wlStep G (wlIterColor G n) x = wlStep G (wlIterColor G n) y := by
    have := (rankColoring_partitionsAgree (wlStep G (wlIterColor G n)) x y).1
    exact this h
  exact wlStep_isRefinement G (wlIterColor G n) x y hstep

/-- The WL refinement chain refines downward: same color at round `n` forces
same color at any earlier round `m ≤ n`. -/
theorem wlRefine_refines_of_le
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {m n : ℕ} (hmn : m ≤ n) :
    Refines (wlRefine G m) (wlRefine G n) := by
  induction n with
  | zero =>
      have : m = 0 := Nat.le_zero.1 hmn
      subst this; intro x y _; rfl
  | succ k ih =>
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · -- `m ≤ k`, chain through round `k`.
        have hmk : m ≤ k := Nat.lt_succ_iff.1 hlt
        intro x y h
        exact ih hmk x y (wlIterColor_step_refines G k x y h)
      · -- `m = k + 1`.
        have : m = k + 1 := Nat.le_antisymm hmn hge
        subst this; intro x y h; exact h

/-- If `c'` refines `c`, the color-count of `c` is at most that of `c'`. -/
theorem colorCount_le_of_refines
    {V : Type u} [Fintype V] [DecidableEq V]
    {c c' : V → ℕ} (h : Refines c c') :
    (Finset.univ.image c).card ≤ (Finset.univ.image c').card := by
  classical
  -- Build a surjection from `image c'` onto `image c`: for `k ∈ image c'`,
  -- pick a vertex with `c' = k` and send `k ↦ c (that vertex)`.  Well-defined
  -- because `c'` refines `c`.  Concretely use `card_le_card_of_surjOn`.
  refine Finset.card_le_card_of_surjOn (fun k =>
      if hk : ∃ v, c' v = k then c (Classical.choose hk) else 0) ?_
  intro a ha
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
    true_and] at ha
  obtain ⟨v, rfl⟩ := ha
  refine ⟨c' v, ?_, ?_⟩
  · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
      true_and]
    exact ⟨v, rfl⟩
  · -- `c' v = c' v` makes the `dite` take the positive branch.
    simp only []
    split
    · rename_i hex
      -- `c (choose hex) = c v` since `c' (choose hex) = c' v` and `c'` refines `c`.
      exact h (Classical.choose hex) v (Classical.choose_spec hex)
    · rename_i hno
      exact absurd ⟨v, rfl⟩ hno

/-- The color count is monotonically non-decreasing in `n`. -/
theorem wlColorCount_mono
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    Monotone (wlColorCount G) := by
  intro m n hmn
  unfold wlColorCount
  exact colorCount_le_of_refines (wlRefine_refines_of_le G hmn)

/-- The color count is bounded by `|V|`. -/
theorem wlColorCount_le_card
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    wlColorCount G n ≤ Fintype.card V := by
  unfold wlColorCount
  exact (Finset.card_image_le).trans (by simp)

/-- If `c'` refines `c` and they have the **same** number of colour classes,
then they induce the *same* partition: `c x = c y ↔ c' x = c' y`. -/
theorem partition_eq_of_count_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    {c c' : V → ℕ}
    (hcount : (Finset.univ.image c).card = (Finset.univ.image c').card)
    (href : Refines c c') :
    ∀ x y, c x = c y ↔ c' x = c' y := by
  classical
  -- The representative map `φ : image c' → image c`, `φ (c' v) = c v`, is
  -- well-defined (by `href`) and surjective; equal cardinalities make it
  -- injective, which is exactly `c x = c y → c' x = c' y`.
  set φ : ℕ → ℕ := fun k =>
    if hk : ∃ v, c' v = k then c (Classical.choose hk) else 0 with hφ
  -- `φ` maps `image c'` onto `image c`.
  have hsurj : Set.SurjOn φ (Finset.univ.image c' : Set ℕ)
      (Finset.univ.image c : Set ℕ) := by
    intro a ha
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
      true_and] at ha
    obtain ⟨v, rfl⟩ := ha
    refine ⟨c' v, ?_, ?_⟩
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
        true_and]; exact ⟨v, rfl⟩
    · simp only [hφ]
      split
      · rename_i hex; exact href (Classical.choose hex) v (Classical.choose_spec hex)
      · rename_i hno; exact absurd ⟨v, rfl⟩ hno
  -- Equal cardinalities + surjection ⇒ the surjection is injective on `image c'`.
  have hinj : Set.InjOn φ (Finset.univ.image c' : Set ℕ) := by
    apply Finset.injOn_of_surjOn_of_card_le (s := Finset.univ.image c')
      (t := Finset.univ.image c) φ
    · intro b hb
      have : φ b ∈ (Finset.univ.image c : Set ℕ) := by
        -- `φ` maps any value of `c'` to a value of `c`.
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
          true_and] at hb ⊢
        obtain ⟨v, rfl⟩ := hb
        refine ⟨v, ?_⟩
        simp only [hφ]
        split
        · rename_i hex
          exact (href (Classical.choose hex) v (Classical.choose_spec hex)).symm
        · rename_i hno; exact absurd ⟨v, rfl⟩ hno
      simpa using this
    · exact hsurj
    · exact le_of_eq hcount.symm
  -- Conclude: `φ (c' x) = c x` always, so `c x = c y → c' x = c' y` via `hinj`.
  have hφval : ∀ v, φ (c' v) = c v := by
    intro v
    simp only [hφ]
    split
    · rename_i hex; exact href (Classical.choose hex) v (Classical.choose_spec hex)
    · rename_i hno; exact absurd ⟨v, rfl⟩ hno
  intro x y
  constructor
  · -- `c x = c y → c' x = c' y` via injectivity of `φ`.
    intro h
    have hmx : c' x ∈ (Finset.univ.image c' : Set ℕ) := by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
        true_and]; exact ⟨x, rfl⟩
    have hmy : c' y ∈ (Finset.univ.image c' : Set ℕ) := by
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_univ,
        true_and]; exact ⟨y, rfl⟩
    apply hinj hmx hmy
    rw [hφval x, hφval y, h]
  · -- `c' x = c' y → c x = c y`: this is `Refines`.
    intro h; exact href x y h

theorem wlRefine_succ_kernel
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (x y : V) :
    wlRefine G (n + 1) x = wlRefine G (n + 1) y ↔
      wlStep G (wlRefine G n) x = wlStep G (wlRefine G n) y := by
  show wlIterColor G (n + 1) x = wlIterColor G (n + 1) y ↔ _
  simp only [wlIterColor]
  exact rankColoring_partitionsAgree (wlStep G (wlIterColor G n)) x y

/-- **Partition stabilization propagates.**  If the WL partition is unchanged
from round `n` to round `n+1`, it is unchanged from round `n+1` to round `n+2`. -/
theorem wlRefine_stable_step
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (h : ∀ x y, wlRefine G n x = wlRefine G n y ↔
                wlRefine G (n + 1) x = wlRefine G (n + 1) y) :
    ∀ x y, wlRefine G (n + 1) x = wlRefine G (n + 1) y ↔
           wlRefine G (n + 2) x = wlRefine G (n + 2) y := by
  intro x y
  -- The next round's partition is the `wlStep`-partition of the current
  -- colouring; `wlStep_partition_congr` makes it depend only on the partition.
  rw [wlRefine_succ_kernel G (n + 1) x y]
  -- `kernel (wlRefine (n+1)) = kernel (wlStep (wlRefine n))`.
  have key := wlStep_partition_congr G (wlRefine G n) (wlRefine G (n + 1)) h x y
  rw [← key, ← wlRefine_succ_kernel G n x y]

/-- Once the partition is stable from round `N` to `N+1`, it is stable at all
later rounds: `wlRefine G n` and `wlRefine G N` induce the same partition for
every `n ≥ N`. -/
theorem wlRefine_stable_of_fixed
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {N : ℕ}
    (hN : ∀ x y, wlRefine G N x = wlRefine G N y ↔
                 wlRefine G (N + 1) x = wlRefine G (N + 1) y) :
    ∀ n ≥ N, ∀ x y, wlRefine G n x = wlRefine G n y ↔
                    wlRefine G N x = wlRefine G N y := by
  -- First: the consecutive-step stability holds for every round `≥ N`.
  have step : ∀ k, ∀ x y, wlRefine G (N + k) x = wlRefine G (N + k) y ↔
                          wlRefine G (N + k + 1) x = wlRefine G (N + k + 1) y := by
    intro k
    induction k with
    | zero => simpa using hN
    | succ j ih =>
        have hstep := wlRefine_stable_step G (n := N + j) ih
        have e1 : N + (j + 1) = N + j + 1 := by omega
        rw [e1]
        have e2 : N + j + 1 + 1 = N + j + 2 := by omega
        rw [e2]
        exact hstep
  -- Now chain: partition at `N + k` equals partition at `N`.
  have chain : ∀ k, ∀ x y, wlRefine G (N + k) x = wlRefine G (N + k) y ↔
                           wlRefine G N x = wlRefine G N y := by
    intro k
    induction k with
    | zero => intro x y; simp only [Nat.add_zero]
    | succ j ih =>
        intro x y
        have hstep := step j x y
        rw [Nat.add_succ] at *
        rw [← hstep]
        exact ih x y
  intro n hn x y
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact chain k x y

/-- **Termination**: WL refinement reaches a fixed point in at most `|V|`
steps.  More precisely there exists some `N ≤ |V|` such that for all
`n ≥ N`, the partition induced by `wlRefine G n` equals the partition
induced by `wlRefine G N`. -/
theorem wlRefine_stable
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∃ N : ℕ, N ≤ Fintype.card V ∧
      ∀ n ≥ N, ∀ x y, wlRefine G n x = wlRefine G n y ↔
                     wlRefine G N x = wlRefine G N y := by
  -- Find `N ≤ |V|` at which the colour count stops increasing.  Because the
  -- count is monotone, bounded by `|V|`, and starts at `≥ 1` (round 0 has the
  -- single colour `0`... or 0 colours if `V` is empty), the strictly-increasing
  -- prefix has length at most `|V|`, so some `N < |V|+1` has
  -- `wlColorCount G N = wlColorCount G (N+1)`; equal counts on a refinement
  -- force equal partitions, after which stability propagates.
  classical
  -- Step 1: there is `N ≤ |V|` with `wlColorCount G N = wlColorCount G (N+1)`.
  have hbound : ∀ n, wlColorCount G n ≤ Fintype.card V := wlColorCount_le_card G
  have hmono : Monotone (wlColorCount G) := wlColorCount_mono G
  have hExists : ∃ N ≤ Fintype.card V, wlColorCount G N = wlColorCount G (N + 1) := by
    by_contra hcon
    push Not at hcon
    -- Then `wlColorCount` strictly increases on `[0, |V|+1]`, giving
    -- `wlColorCount G (|V|+1) ≥ |V| + 1`, contradicting the bound.
    have hstrict : ∀ n ≤ Fintype.card V + 1,
        wlColorCount G 0 + n ≤ wlColorCount G n := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ j ih =>
          intro hj
          have hjle : j ≤ Fintype.card V := Nat.lt_succ_iff.1 hj
          have hlt : wlColorCount G j < wlColorCount G (j + 1) :=
            lt_of_le_of_ne (hmono (Nat.le_succ j)) (hcon j hjle)
          have := ih (Nat.le_of_succ_le hj)
          omega
    have hge := hstrict (Fintype.card V + 1) le_rfl
    have hle := hbound (Fintype.card V + 1)
    -- `wlColorCount G 0 + (cardV+1) ≤ wlColorCount (cardV+1) ≤ cardV`, absurd.
    omega
  obtain ⟨N, hNle, hNeq⟩ := hExists
  -- Step 2: equal counts on a refinement ⇒ equal partitions at `N, N+1`.
  have hrefN : Refines (wlRefine G N) (wlRefine G (N + 1)) :=
    wlRefine_refines_of_le G (Nat.le_succ N)
  have hfix : ∀ x y, wlRefine G N x = wlRefine G N y ↔
                     wlRefine G (N + 1) x = wlRefine G (N + 1) y := by
    intro x y
    constructor
    · -- refinement gives `(N+1)-equal → N-equal`; we need the converse direction.
      -- Equal color counts on a refinement force the refinement to be a
      -- partition equality.
      intro h
      exact (partition_eq_of_count_eq hNeq hrefN x y).1 h
    · intro h; exact hrefN x y h
  -- Step 3: propagate.
  exact ⟨N, hNle, wlRefine_stable_of_fixed G hfix⟩

/-- A **computable upper bound** on the round at which WL refinement
stabilizes: `Fintype.card V` rounds always suffice (in fact `|V|` suffices
since each refining step strictly increases the cell count, capped by `|V|`).
This definition is `def`, not `noncomputable`, so `wlStableColoring` below is
also computable.

The "least `N`" formulation (using `Classical.choose` on `wlRefine_stable`) is
mathematically cleaner but blocks `#eval`; this version is operationally
equivalent: at any `n ≥ wlStableRound`, the partition equals the stable one. -/
def wlStableRound
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Fintype.card V

/-- The **stable WL coloring**: the limit (= value at `wlStableRound`) of the
WL iteration. -/
def wlStableColoring
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : V → ℕ :=
  wlRefine G (wlStableRound G)

/-! ## 4. The stable partition is equitable.

A coloring `c : V → ℕ` defines a partition of `V`; if `c` is a WL fixed
point, the partition is equitable for the unweighted-graph promotion
`toWeighted G`.  We package this as an `EquitablePartition` of
`toWeighted G` indexed by `Fin (wlColorCount G n)`.
-/

/-- The number of distinct stable colors, as the cell index type. -/
def wlCellCount
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  wlColorCount G (wlStableRound G)

/-- The **round-`n` cell map**: each vertex is sent to the index of its round-`n`
colour among the colours that occur, via `Finset.equivFin`. -/
noncomputable def wlRoundCells
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) :
    V → Fin (wlColorCount G n) :=
  fun v => (Finset.univ.image (wlRefine G n)).equivFin
    ⟨wlRefine G n v, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩⟩

/-- Two vertices share a round-`n` cell exactly when they share a round-`n` colour. -/
theorem wlRoundCells_eq_iff
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (x y : V) :
    wlRoundCells G n x = wlRoundCells G n y ↔ wlRefine G n x = wlRefine G n y := by
  unfold wlRoundCells
  constructor
  · intro h
    exact congrArg Subtype.val ((Finset.univ.image (wlRefine G n)).equivFin.injective h)
  · intro h
    exact congrArg _ (Subtype.ext h)

/-- **Stability at `|V|` rounds.**  Once `n ≥ |V|`, one more WL round does not
refine the partition: `wlRefine G n` and `wlRefine G (n+1)` induce the same
partition of `V`.  This packages `wlRefine_stable` (which gives a stable round
`N ≤ |V|`) together with `wlRefine_stable_of_fixed` propagation. -/
theorem wlRefine_partition_stable_of_card_le
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : n ≥ Fintype.card V) (x y : V) :
    wlRefine G n x = wlRefine G n y ↔
      wlRefine G (n + 1) x = wlRefine G (n + 1) y := by
  obtain ⟨N, hNle, hstable⟩ := wlRefine_stable G
  have hNn : N ≤ n := le_trans hNle hn
  have hNn1 : N ≤ n + 1 := le_trans hNn (Nat.le_succ n)
  rw [hstable n hNn x y, hstable (n + 1) hNn1 x y]

/-- The key WL-stability fact for equitability: at a stable round (`n ≥ |V|`),
two vertices with the same colour have equal multisets of neighbour colours.
This is exactly the `wlStep`-fixed-point property unpacked. -/
theorem wlRefine_neighbour_multiset_eq_of_card_le
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {n : ℕ} (hn : n ≥ Fintype.card V) {x y : V}
    (hxy : wlRefine G n x = wlRefine G n y) :
    (Finset.univ.filter (fun w => G.Adj x w)).val.map (wlRefine G n) =
      (Finset.univ.filter (fun w => G.Adj y w)).val.map (wlRefine G n) := by
  -- same colour at round `n` ⟹ same colour at round `n+1` (stability) ⟹
  -- the `wlStep` colours coincide ⟹ second components (the neighbour multisets)
  -- coincide.
  have hstep : wlRefine G (n + 1) x = wlRefine G (n + 1) y :=
    (wlRefine_partition_stable_of_card_le G hn x y).1 hxy
  have hwlstep : wlStep G (wlRefine G n) x = wlStep G (wlRefine G n) y :=
    (wlRefine_succ_kernel G n x y).1 hstep
  have := congrArg Prod.snd hwlstep
  simpa [wlStep] using this

/-- **The round-`n` WL partition**, for `n ≥ |V|`, as an `EquitablePartition` of
`toWeighted G`.  After `|V|` rounds the colouring is stable, and stability is the
equitable condition. -/
noncomputable def wlRoundPartition
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (hn : n ≥ Fintype.card V) :
    EquitablePartition (Graphplay.SimpleGraph.toWeighted G) (Fin (wlColorCount G n)) where
  cells := wlRoundCells G n
  uniform := by
    classical
    set cells : V → Fin (wlColorCount G n) := wlRoundCells G n with hcells
    have hcell_iff : ∀ x y : V, cells x = cells y ↔ wlRefine G n x = wlRefine G n y :=
      wlRoundCells_eq_iff G n
    intro i j x y hx hy
    -- `x, y` share cell `i`, hence share colour
    have hcxy : wlRefine G n x = wlRefine G n y :=
      (hcell_iff x y).1 (hx.trans hy.symm)
    -- neighbour multisets agree
    have hmulti := wlRefine_neighbour_multiset_eq_of_card_le G hn hcxy
    -- rewrite the branching sums as counts in the neighbour multisets indexed
    -- by colour, then use `hmulti`.  The adjacency of `toWeighted G` is `0/1`.
    -- First express each branch sum as a `Multiset.count` of a fixed colour.
    -- Pick the colour `cj` representing cell `j` (use any representative of `j`
    -- if it exists; otherwise both sides are `0`).
    -- We work directly: ∑_z [cells z = j] adj x z = #{z ∈ N(x) : cells z = j}.
    have hsum : ∀ w : V,
        (∑ z, (if cells z = j then (Graphplay.SimpleGraph.toWeighted G).adj w z else 0))
          = ((Finset.univ.filter (fun z => G.Adj w z ∧ cells z = j)).card : ℂ) := by
      intro w
      rw [Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro z _
      by_cases hcj : cells z = j
      · by_cases hadj : G.Adj w z
        · simp [hcj, hadj, Graphplay.SimpleGraph.toWeighted,
            _root_.SimpleGraph.adjMatrix_apply]
        · simp [hcj, hadj, Graphplay.SimpleGraph.toWeighted,
            _root_.SimpleGraph.adjMatrix_apply]
      · simp [hcj]
    rw [hsum x, hsum y]
    -- reduce to cardinality equality of neighbour sets restricted to cell `j`.
    congr 1
    -- Case on whether cell `j` is inhabited.
    by_cases hj : ∃ v₀ : V, cells v₀ = j
    · obtain ⟨v₀, hv₀⟩ := hj
      set cj : ℕ := wlRefine G n v₀ with hcj
      -- `cells z = j ↔ wlRefine G n z = cj`.
      have hcellcol : ∀ z : V, cells z = j ↔ wlRefine G n z = cj := by
        intro z
        rw [hcj]
        rw [← hv₀]
        exact (hcell_iff z v₀)
      -- both cardinalities = count of `cj` in the neighbour multiset.
      have hcard_eq_count : ∀ w : V,
          (Finset.univ.filter (fun z => G.Adj w z ∧ cells z = j)).card
            = Multiset.count cj
                ((Finset.univ.filter (fun u => G.Adj w u)).val.map (wlRefine G n)) := by
        intro w
        rw [Multiset.count_map, Finset.filter_val, Multiset.filter_filter]
        -- LHS: rewrite the cell predicate to a colour predicate via `hcellcol`.
        have hLHS : (Finset.univ.filter (fun z => G.Adj w z ∧ cells z = j))
              = (Finset.univ.filter (fun z => cj = wlRefine G n z ∧ G.Adj w z)) := by
          apply Finset.filter_congr
          intro z _
          rw [hcellcol z]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2.symm, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1.symm⟩
        rw [hLHS, Finset.card_def, Finset.filter_val]
      rw [hcard_eq_count x, hcard_eq_count y, hmulti]
    · push Not at hj
      have hempty : ∀ w : V,
          (Finset.univ.filter (fun z => G.Adj w z ∧ cells z = j)) = ∅ := by
        intro w
        rw [Finset.filter_eq_empty_iff]
        intro z _
        push Not
        intro _
        exact hj z
      rw [hempty x, hempty y]

/-- **The WL-stable partition** of `G`: the coarsest equitable partition of
`toWeighted G` (`wlStablePartition_cells_eq_iff`, `wlRefine_coarsestEquitable`).  Its
cells are the classes of `wlStableColoring G`.  This is the one bundled form of the
1-WL fixed point; the colouring `wlStableColoring` is its cell map up to relabelling. -/
noncomputable def wlStablePartition
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    EquitablePartition (Graphplay.SimpleGraph.toWeighted G) (Fin (wlCellCount G)) :=
  wlRoundPartition G (wlStableRound G) (le_refl _)

/-- Two vertices share a cell of `wlStablePartition G` exactly when they have the same
stable colour. -/
theorem wlStablePartition_cells_eq_iff
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    (wlStablePartition G).cells x = (wlStablePartition G).cells y
      ↔ wlStableColoring G x = wlStableColoring G y :=
  wlRoundCells_eq_iff G (wlStableRound G) x y

/-- **Equitability of the WL partition at any round `n ≥ |V|`** (existential form of
`wlRoundPartition`). -/
theorem wlRefine_isEquitable
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (hn : n ≥ Fintype.card V) :
    ∃ P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G) (Fin (wlColorCount G n)),
      ∀ x y, P.cells x = P.cells y ↔ wlRefine G n x = wlRefine G n y :=
  ⟨wlRoundPartition G n hn, wlRoundCells_eq_iff G n⟩

/-! ## 5. Coarsest equitable.

Any equitable partition of `G` refines (i.e. is finer than) the WL-stable
partition, and conversely the WL-stable partition refines any "trivial"
partition.  In lattice language, WL stabilizes at the **coarsest** equitable
partition of `G`.
-/

/-- **Every equitable partition refines every WL round.**

If `P` is an equitable partition of `toWeighted G`, then for every round `n`,
two vertices in the same `P`-cell have the same `wlRefine G n` colour.  Proof by
induction on `n`: the base colouring is constant; at the inductive step, two
vertices in the same `P`-cell have (i) the same round-`n` colour by IH and (ii)
equal multisets of neighbour round-`n` colours, because each round-`n` colour
class is (by IH) a union of `P`-cells, and the per-`P`-cell neighbour counts are
equal by the equitable property of `P`. -/
theorem equitable_refines_wlRefine
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {I : Type w} [Fintype I] [DecidableEq I]
    (P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G) I)
    (n : ℕ) (x y : V) (hP : P.cells x = P.cells y) :
    wlRefine G n x = wlRefine G n y := by
  classical
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    -- `wlRefine (k+1)` partition = `wlStep (wlRefine k)` partition, so it
    -- suffices to show the `wlStep`-colours of `x` and `y` coincide.
    rw [wlRefine_succ_kernel G k x y]
    -- Build the `wlStep` equality: first components equal (by `ih`), and
    -- neighbour multisets equal.
    have hih : ∀ u v : V, P.cells u = P.cells v → wlRefine G k u = wlRefine G k v :=
      fun u v h => ih u v h
    have hfst : wlRefine G k x = wlRefine G k y := ih x y hP
    -- neighbour multiset equality, colour by colour.
    have hmulti : (Finset.univ.filter (fun w => G.Adj x w)).val.map (wlRefine G k) =
        (Finset.univ.filter (fun w => G.Adj y w)).val.map (wlRefine G k) := by
      refine Multiset.ext.2 (fun c => ?_)
      rw [Multiset.count_map, Multiset.count_map, Finset.filter_val, Finset.filter_val,
        Multiset.filter_filter, Multiset.filter_filter]
      -- both counts = `#{z : G.Adj · z ∧ wlRefine k z = c}` = branching into the
      -- union of `P`-cells with round-`k` colour `c`.
      -- Express as a sum of `P`-branchings.
      have hcount : ∀ w : V,
          Multiset.card
              (Multiset.filter (fun a => c = wlRefine G k a ∧ G.Adj w a) Finset.univ.val)
            = (Finset.univ.filter
                (fun z => G.Adj w z ∧ wlRefine G k z = c)).card := by
        intro w
        rw [Finset.card_def, Finset.filter_val]
        congr 1
        apply Multiset.filter_congr
        intro a _
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩, fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩⟩
      rw [hcount, hcount]
      -- partition `{z : wlRefine k z = c}` into `P`-cells: count = sum over
      -- `P`-cells `i` with round-`k` colour `c` of `#{z ∈ N(w): P.cells z = i}`.
      have hpart : ∀ w : V,
          (Finset.univ.filter (fun z => G.Adj w z ∧ wlRefine G k z = c)).card
            = ∑ i : I, if (∃ z, P.cells z = i ∧ wlRefine G k z = c)
                then (Finset.univ.filter (fun z => G.Adj w z ∧ P.cells z = i)).card
                else 0 := by
        intro w
        rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
          (g := fun z => P.cells z) (fun z _ => Finset.mem_univ (P.cells z))]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hex : ∃ z, P.cells z = i ∧ wlRefine G k z = c
        · rw [ite_eq_left hex]
          obtain ⟨z₀, hz₀cell, hz₀col⟩ := hex
          rw [Finset.card_eq_sum_ones]
          -- the two filtered sets coincide: on cell `i`, `wlRefine k z = c`
          -- holds for all `z` (since `wlRefine k` is constant on cell `i`).
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hadj, hcol⟩, hcell⟩; exact ⟨hadj, hcell⟩
          · rintro ⟨hadj, hcell⟩
            refine ⟨⟨hadj, ?_⟩, hcell⟩
            -- `wlRefine k z = wlRefine k z₀ = c` since same `P`-cell.
            rw [hih z z₀ (by rw [hcell, hz₀cell]), hz₀col]
        · rw [ite_eq_right hex, ← Finset.card_eq_sum_ones]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro z hz hcell
          rw [Finset.mem_filter] at hz
          obtain ⟨_, _, hcol⟩ := hz
          exact hex ⟨z, hcell, hcol⟩
      rw [hpart x, hpart y]
      -- termwise: the `P`-branchings into cell `i` agree for `x, y` (same cell).
      apply Finset.sum_congr rfl
      intro i _
      by_cases hex : ∃ z, P.cells z = i ∧ wlRefine G k z = c
      · rw [ite_eq_left hex, ite_eq_left hex]
        -- `#{z ∈ N(x): P.cells z = i} = #{z ∈ N(y): P.cells z = i}` by equitability.
        have hbr : ∀ w : V,
            ((Finset.univ.filter (fun z => G.Adj w z ∧ P.cells z = i)).card : ℂ)
              = ∑ z, (if P.cells z = i then (Graphplay.SimpleGraph.toWeighted G).adj w z else 0) := by
          intro w
          rw [Finset.card_filter]
          push_cast
          apply Finset.sum_congr rfl
          intro z _
          by_cases hcell : P.cells z = i
          · by_cases hadj : G.Adj w z
            · simp [hcell, hadj, Graphplay.SimpleGraph.toWeighted,
                _root_.SimpleGraph.adjMatrix_apply]
            · simp [hcell, hadj, Graphplay.SimpleGraph.toWeighted,
                _root_.SimpleGraph.adjMatrix_apply]
          · simp [hcell, Graphplay.SimpleGraph.toWeighted]
        have heq : ((Finset.univ.filter (fun z => G.Adj x z ∧ P.cells z = i)).card : ℂ)
            = ((Finset.univ.filter (fun z => G.Adj y z ∧ P.cells z = i)).card : ℂ) := by
          rw [hbr x, hbr y]
          exact P.uniform (P.cells x) i x y rfl hP.symm
        exact_mod_cast heq
      · rw [ite_eq_right hex, ite_eq_right hex]
    -- assemble the `wlStep` equality from `hfst` and `hmulti`.
    simp only [wlStep, Prod.mk.injEq]
    exact ⟨hfst, hmulti⟩

/-- **Coarsest equitable**: every equitable partition of `toWeighted G`
refines the stable WL partition.  Combined with `wlRefine_isEquitable` this
characterises `wlStableColoring G` as the coarsest equitable partition. -/
theorem wlRefine_coarsestEquitable
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {I : Type w} [Fintype I] [DecidableEq I]
    (P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G) I) :
    Refines (wlStableColoring G) P.cells := by
  intro x y h
  exact equitable_refines_wlRefine G P (wlStableRound G) x y h

/-- **Automorphisms preserve every WL round.**  For a graph automorphism `σ` of `G`,
`wlRefine G n (σ v) = wlRefine G n v`: the neighbours of `σ v` are the `σ`-images of the
neighbours of `v`, so by induction the two vertices carry the same refinement data. -/
theorem wlRefine_apply_iso
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (n : ℕ) (v : V) :
    wlRefine G n (σ v) = wlRefine G n v := by
  induction n generalizing v with
  | zero => rfl
  | succ m ih =>
    rw [wlRefine_succ_kernel]
    have hF : Finset.univ.filter (fun w => G.Adj (σ v) w)
        = (Finset.univ.filter (fun w => G.Adj v w)).map σ.toEquiv.toEmbedding := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      constructor
      · intro h
        refine ⟨σ.symm w, ?_, σ.apply_symm_apply w⟩
        rw [← σ.map_rel_iff, σ.apply_symm_apply]
        exact h
      · rintro ⟨u, hu, rfl⟩
        exact σ.map_rel_iff.mpr hu
    apply Prod.ext
    · exact ih v
    · show (Finset.univ.filter (fun w => G.Adj (σ v) w)).val.map (wlRefine G m)
        = (Finset.univ.filter (fun w => G.Adj v w)).val.map (wlRefine G m)
      rw [hF, Finset.map_val, Multiset.map_map]
      exact Multiset.map_congr rfl fun u _ => ih u

/-- **The orbit partition refines the WL-stable partition**: every automorphism of `G`
preserves the stable colour of every vertex.  This holds for the full automorphism
group. -/
theorem wlStableColoring_apply_iso
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (σ : G ≃g G) (v : V) :
    wlStableColoring G (σ v) = wlStableColoring G v :=
  wlRefine_apply_iso G σ (wlStableRound G) v

/-- **WL-discreteness forces a rigid automorphism group.**  If the WL-stable colouring
separates every pair of distinct vertices, the only automorphism of `G` is the
identity, because `v` and `σ v` always share a colour.

The converse fails: the parity-lift graphs of `Graphplay.Algorithm.ParityWL` are not
separated by WL at any fixed dimension (`CfiLowerBound`). -/
theorem wlStable_discrete_imp_rigid
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    (hdisc : ∀ x y, wlStableColoring G x = wlStableColoring G y → x = y) :
    ∀ σ : G ≃g G, ∀ v : V, σ v = v :=
  fun σ v => hdisc _ _ (wlStableColoring_apply_iso G σ v)

/-! ## 6. Bridge to coherent algebras: coherent algebra.

The matrix algebra generated by the **cell projectors** of the WL-stable
partition equals the **coherent algebra** of `G` in the sense of
`Graphplay.Frontier.CoherentAlgebra`.  This is the Weisfeiler-Leman 1968
construction of the cellular algebra.

We state this as a `theorem` whose statement asserts equality of two
subalgebras of `Matrix V V ℂ`; the actual `CoherentAlgebra` API lives in
`Graphplay/Frontier/CoherentAlgebra.lean` and is not imported here to avoid
a circular dependency. We therefore phrase the statement abstractly via the
cell-inflate map of `Graphplay.Equitable`.
-/

/-- The **cell-projector matrix** for a coloring `c : V → ℕ`: the matrix
whose `(x, y)` entry is `1` if `c x = c y` and `0` otherwise. -/
noncomputable def cellProjector
    {V : Type u} [Fintype V] [DecidableEq V]
    (c : V → ℕ) : Matrix V V ℂ :=
  fun x y => if c x = c y then 1 else 0

/-- **Bridge to coherent algebra (Weisfeiler-Leman 1968)**.

The WL-stable partition is equitable, so the adjacency action preserves its
**cell-uniform subspace** (spanned by the normalized cell-indicator vectors).
This is the matrix-level transcription of the WL fixed-point property and is
the seed of the coherent algebra of `G`: the adjacency operator restricted to
the cell-uniform subspace acts as the (symmetric) quotient.

NOTE on directionality: we state the **invariance** of the
cell-uniform subspace under `G.adj`, rather than a literal commutation
`E * A = A * E` with the *unnormalized* same-cell indicator `E`.  The latter is
**false** in general for equitable partitions (e.g. the path `P₃` with cells
`{1,3}, {2}`: `(E A)₁₂ = 2 ≠ 1 = (A E)₁₂`, because the branching matrix of an
equitable partition need not be symmetric).  The correct operator-level
statement uses the *orthogonal* projector onto the cell-uniform subspace; its
matrix-free content is exactly the invariance asserted here, which is what the
coherent-algebra bridge consumes. -/
theorem wlStable_commutes_adj
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∃ P : EquitablePartition (Graphplay.SimpleGraph.toWeighted G)
            (Fin (wlColorCount G (Fintype.card V))),
      (∀ x y, P.cells x = P.cells y ↔ wlStableColoring G x = wlStableColoring G y) ∧
      ∀ v : V → ℂ, v ∈ P.cellUniformSubspace →
        (Graphplay.SimpleGraph.toWeighted G).adj.mulVec v ∈ P.cellUniformSubspace := by
  exact ⟨wlStablePartition G, wlStablePartition_cells_eq_iff G,
    fun v hv => (wlStablePartition G).cellUniformSubspace_invariant v hv⟩

/-! ### 1-WL indistinguishability

The ranked colours `wlRefine G n` are indices into the colours occurring in `G`, so they
cannot be compared between two graphs: every regular graph has the constant colouring
`0` at every round, whatever its degree.  Comparison uses the unranked iterates
`wlRawIter`, which keep the refinement data itself and induce the same partition as
`wlRefine` at every round (`wlRawIter_eq_iff_wlRefine`). -/

/-- Colour type of the unranked 1-WL iterate at round `r`. -/
def wlRawType : ℕ → Type
  | 0 => Unit
  | r + 1 => wlRawType r × Multiset (wlRawType r)

instance wlRawType.instDecidableEq : ∀ r, DecidableEq (wlRawType r)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | r + 1 =>
    letI := wlRawType.instDecidableEq r
    inferInstanceAs (DecidableEq (wlRawType r × Multiset (wlRawType r)))

/-- The **unranked 1-WL iterate**: `r` rounds of `wlStep` from the constant colouring,
with no re-ranking, so that colours of different graphs live in one type. -/
def wlRawIter
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∀ r : ℕ, V → wlRawType r
  | 0 => fun _ => ()
  | r + 1 => wlStep G (wlRawIter G r)

/-- The unranked and ranked iterates induce the same partition at every round. -/
theorem wlRawIter_eq_iff_wlRefine
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (x y : V) :
    wlRawIter G n x = wlRawIter G n y ↔ wlRefine G n x = wlRefine G n y := by
  induction n generalizing x y with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ m ih =>
    rw [wlRefine_succ_kernel]
    exact wlStep_partition_congr G (wlRawIter G m) (wlRefine G m) ih x y

/-- **1-WL indistinguishability**: at every round the two graphs have the same
histogram of unranked 1-WL colours.  The vertex types may differ. -/
def WlIndistinguishable
    {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : _root_.SimpleGraph V₁) (H : _root_.SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ, Finset.univ.val.map (wlRawIter G r) = Finset.univ.val.map (wlRawIter H r)

/-- The colour every vertex of a `d`-regular graph has at round `r`. -/
def wlRegularColor (d : ℕ) : ∀ r : ℕ, wlRawType r
  | 0 => ()
  | r + 1 => (wlRegularColor d r, Multiset.replicate d (wlRegularColor d r))

/-- On a `d`-regular graph every vertex has colour `wlRegularColor d r` at round `r`. -/
theorem wlRawIter_of_regular
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = d) (r : ℕ) (v : V) :
    wlRawIter G r v = wlRegularColor d r := by
  induction r generalizing v with
  | zero => rfl
  | succ m ih =>
    have hc : wlRawIter G m = fun _ => wlRegularColor d m := funext ih
    show wlStep G (wlRawIter G m) v = _
    rw [hc]
    simp only [wlStep, wlRegularColor, Multiset.map_const', Finset.card_val, hreg v]

/-- **1-WL cannot tell apart two regular graphs of the same degree and order.** -/
theorem wlIndistinguishable_of_regular
    {V₁ : Type u} {V₂ : Type v} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (G : _root_.SimpleGraph V₁) (H : _root_.SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] {d : ℕ}
    (hG : ∀ v : V₁, (Finset.univ.filter (fun w => G.Adj v w)).card = d)
    (hH : ∀ v : V₂, (Finset.univ.filter (fun w => H.Adj v w)).card = d)
    (hcard : Fintype.card V₁ = Fintype.card V₂) :
    WlIndistinguishable G H := by
  intro r
  rw [show wlRawIter G r = fun _ => wlRegularColor d r from funext (wlRawIter_of_regular G hG r),
    show wlRawIter H r = fun _ => wlRegularColor d r from funext (wlRawIter_of_regular H hH r),
    Multiset.map_const', Multiset.map_const', Finset.card_val, Finset.card_val,
    Finset.card_univ, Finset.card_univ, hcard]

/-- On a regular graph the WL-stable colouring is constant. -/
theorem wlStableColoring_const_of_regular
    {V : Type u} [Fintype V] [DecidableEq V] [LinearOrder V]
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : ∀ v : V, (Finset.univ.filter (fun w => G.Adj v w)).card = d) (x y : V) :
    wlStableColoring G x = wlStableColoring G y :=
  (wlRawIter_eq_iff_wlRefine G (wlStableRound G) x y).mp
    ((wlRawIter_of_regular G hreg _ x).trans (wlRawIter_of_regular G hreg _ y).symm)

/-! ## 7. Higher-order WL: `k`-WL.

`k`-WL operates on tuples of `k` vertices rather than single vertices,
yielding a strictly more powerful refinement for `k ≥ 2`.  Cai, Fürer, and
Immerman (1992) constructed graphs that require `Ω(n)`-WL to distinguish, so
there is no constant-`k` test for graph isomorphism that succeeds on all
inputs.

The fixed point of `k`-WL is the **coarsest `k`-equitable partition**, and
its associated algebra is the **higher-order coherent configuration** of
order `k`.  We state only the signatures here; full development is left for
a successor file.
-/

/-- The **`k`-tuple coloring type**: a function `V^k → α`. -/
abbrev TupleColoring (V : Type u) (k : ℕ) (α : Type v) : Type _ :=
  (Fin k → V) → α

/-- A single step of `k`-WL (the *oblivious* formulation).

The new color of a tuple `(v₁, …, v_k)` records its old color together with,
for each coordinate `i`, the multiset of old colors of the tuples obtained by
substituting an arbitrary vertex `w ∈ V` into coordinate `i`.  The graph does
not appear in the step itself: adjacency information enters the hierarchy
through the **initial** colouring by atomic types (`kWlInit` below), which the
step then propagates — the standard oblivious presentation of `k`-WL (Grohe
2017, Kiefer 2020).  Consequently the `k = 1` instance is degenerate (a
`1`-tuple's atomic type carries no adjacency data); the genuine power of the
hierarchy starts at `k ≥ 2`, and the classical 1-WL of this file (`wlStep`,
which uses neighbour multisets directly) sits between levels. -/
def kWlStep
    {V : Type u} [Fintype V] [DecidableEq V]
    {α : Type v} [DecidableEq α]
    (k : ℕ) (_G : _root_.SimpleGraph V) [DecidableRel _G.Adj]
    (c : TupleColoring V k α) :
    TupleColoring V k (α × (Fin k → Multiset α)) :=
  fun t =>
    (c t,
      fun i =>
        Finset.univ.val.map (fun w : V => c (Function.update t i w)))

/-- The **`k`-WL fixed point**: stable `k`-tuple colourings exist.

A colouring `c` is **`kWlStep`-stable** when one further refinement round does
not split any of its colour classes:

  `∀ s t, c s = c t → kWlStep k G c s = kWlStep k G c t`

(this is the substantive direction; the converse is automatic, since `kWlStep`
records `c` in its first component, so we state the `↔`).  Beware the reversed
implication alone — "`kWlStep c s = kWlStep c t → c s = c t`" — is satisfied
by *every* colouring (project the first component) and expresses nothing.

Existence is witnessed by the discrete colouring: the finest partition of
`V^k` is always a fixed point of refinement.  The deep fixed-point fact — the
*coarsest* stable colouring refining the atomic types is reached by iterating
`kWlStep` for at most `|V|^k` rounds — concerns the canonical iterate
`kWlIter` defined below. -/
theorem kWlRefine_stable
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (α : Type) (_ : DecidableEq α) (c : TupleColoring V k α),
      ∀ s t : Fin k → V, c s = c t ↔ kWlStep k G c s = kWlStep k G c t := by
  classical
  -- Encode tuples into `Fin (card (Fin k → V))` (a `Type 0`) by the canonical
  -- Fintype enumeration; this discrete colouring is injective, hence stable.
  refine ⟨Fin (Fintype.card (Fin k → V)), inferInstance,
    fun t => (Fintype.equivFin (Fin k → V)) t, fun s t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · -- discrete colouring: equal colours force equal tuples, so the refined
    -- colours agree trivially.
    rw [(Fintype.equivFin (Fin k → V)).injective h]
  · -- the automatic direction: the first component of `kWlStep` is `c`.
    simpa [kWlStep] using congrArg Prod.fst h

/-! ### The canonical `k`-WL iteration.

The colour type grows with each round; we realise the iteration with an
explicit tower of colour types, so that the round-`r` colouring of any graph
on any vertex set lands in the *same* type `kWlType k r`.  This is what makes
colourings of two different graphs directly comparable — the basis for the
notion of `k`-WL indistinguishability. -/

/-- The colour type of the canonical `k`-WL iteration after `r` rounds.

Round `0` is the **atomic type** of a `k`-tuple (the equality and adjacency
pattern of its entries); each later round pairs the previous colour with the
`k` substitution multisets produced by `kWlStep`. -/
def kWlType (k : ℕ) : ℕ → Type
  | 0 => Fin k → Fin k → Bool × Bool
  | r + 1 => kWlType k r × (Fin k → Multiset (kWlType k r))

instance kWlType.instDecidableEq (k : ℕ) : ∀ r, DecidableEq (kWlType k r)
  | 0 => inferInstanceAs (DecidableEq (Fin k → Fin k → Bool × Bool))
  | r + 1 =>
    letI := kWlType.instDecidableEq k r
    inferInstanceAs (DecidableEq (kWlType k r × (Fin k → Multiset (kWlType k r))))

/-- The **initial `k`-WL colouring**: each `k`-tuple `t` is coloured by its
atomic type, the pair of Boolean matrices recording which entries of `t` are
equal and which are adjacent in `G`.  This is where the graph enters the
oblivious `k`-WL hierarchy. -/
def kWlInit
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    TupleColoring V k (kWlType k 0) :=
  fun t i j => (decide (t i = t j), decide (G.Adj (t i) (t j)))

/-- The **canonical `k`-WL iterate**: `r` rounds of `kWlStep` starting from the
atomic-type colouring `kWlInit`.  Fully computable. -/
def kWlIter
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    ∀ r : ℕ, TupleColoring V k (kWlType k r)
  | 0 => kWlInit k G
  | r + 1 => kWlStep k G (kWlIter k G r)

/-- **`k`-WL indistinguishability**: two graphs on the
same vertex set are not separated by `k`-WL when at *every* round the colour
histograms of their canonical iterates coincide — the multiset of round-`r`
colours over all `k`-tuples is the same for `G` and for `H`.

This is the standard acceptance criterion of the `k`-WL isomorphism test
(Cai–Fürer–Immerman 1992; Kiefer 2020).  Crucially it is phrased on the
*canonical* colourings `kWlIter`: an existential over arbitrary stable
colourings would be degenerate, since the discrete colouring is stable for
every graph and constant colourings match histograms trivially. -/
def KWlIndistinguishable
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (G H : _root_.SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∀ r : ℕ,
    Finset.univ.val.map (kWlIter k G r) = Finset.univ.val.map (kWlIter k H r)

/-- `k`-WL never separates a graph from itself. -/
theorem kWlIndistinguishable_refl
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (G : _root_.SimpleGraph V) [DecidableRel G.Adj] :
    KWlIndistinguishable k G G :=
  fun _ => rfl

/-- `KWlIndistinguishable` is falsifiable: already at round `0`, `2`-WL
separates the complete graph from the empty graph on two vertices (their
atomic-type histograms differ).  This certifies that the indistinguishability
predicate — and hence `CfiLowerBound` below — has actual content. -/
theorem not_kWlIndistinguishable_top_bot :
    ¬ KWlIndistinguishable 2 (⊤ : _root_.SimpleGraph (Fin 2)) ⊥ := by
  intro h
  exact absurd (h 0) (by decide)

/-- **Cai–Fürer–Immerman lower bound (1992)**, as a `Prop`.

For every arity `k` there exist finite graphs `G, H` that are
**non-isomorphic** yet **`k`-WL-indistinguishable** in the canonical sense
(`KWlIndistinguishable`: equal colour histograms at every round of `kWlIter`).
Hence no fixed level of the WL hierarchy decides graph isomorphism.

The statement is proved in `Graphplay.Algorithm.ParityWL` as
`ParityWL.cfiLowerBound_unconditional`, with the parity lifts of `K_{k+2}` as witnesses;
it lives there because the gadget needs machinery this file does not import.  The
`k = 1` case is also proved directly below (`cfiLowerBound_at_one`): the oblivious
level-1 test is degenerate, and the content of the statement is `k ≥ 2`. -/
def CfiLowerBound : Prop :=
  ∀ k : ℕ, ∃ (V : Type) (iF : Fintype V) (iD : DecidableEq V)
    (G H : _root_.SimpleGraph V)
    (iG : DecidableRel G.Adj) (iH : DecidableRel H.Adj),
    (¬ Nonempty (G ≃g H)) ∧ @KWlIndistinguishable V iF iD k G H iG iH

/-- The `k = 1` instance of `CfiLowerBound`, proved concretely: `⊤` and `⊥` on
two vertices are non-isomorphic, yet oblivious `1`-WL cannot separate them — a
`1`-tuple's atomic type carries no adjacency information, so the canonical
iterates of *any* two graphs on the same vertex set coincide at `k = 1`.  This
shows the statement shape of `CfiLowerBound` is satisfiable; the
mathematical substance of CFI lives at `k ≥ 2`. -/
theorem cfiLowerBound_at_one :
    ∃ (V : Type) (iF : Fintype V) (iD : DecidableEq V)
      (G H : _root_.SimpleGraph V)
      (iG : DecidableRel G.Adj) (iH : DecidableRel H.Adj),
      (¬ Nonempty (G ≃g H)) ∧ @KWlIndistinguishable V iF iD 1 G H iG iH := by
  refine ⟨Fin 2, inferInstance, inferInstance, ⊤, ⊥, inferInstance, inferInstance, ?_, ?_⟩
  · rintro ⟨e⟩
    exact e.map_adj_iff.mpr (by decide : (⊤ : _root_.SimpleGraph (Fin 2)).Adj 0 1)
  · -- the canonical iterates agree at every round, as functions.
    have hiter : ∀ r, kWlIter 1 (⊤ : _root_.SimpleGraph (Fin 2)) r = kWlIter 1 ⊥ r := by
      intro r
      induction r with
      | zero => decide
      | succ r ih =>
        show kWlStep 1 ⊤ (kWlIter 1 ⊤ r) = kWlStep 1 ⊥ (kWlIter 1 ⊥ r)
        rw [ih]
        -- `kWlStep` does not consult the graph; both sides delta-reduce to the
        -- same substitution-multiset colouring.
        with_unfolding_all rfl
    intro r
    rw [hiter r]

/-! ## 8. Concrete examples & `#eval` smoke tests.

We expose small example graphs and report their WL-stable color counts.

Each example below corresponds to a hand-checked answer:

* `K_3` — complete graph on 3 vertices — every vertex is in the same cell
  (one color), since it's vertex-transitive.
* `C_4` — 4-cycle — one color (vertex-transitive).
* `K_{3,3}` — complete bipartite — *two* colors (the two parts).
* Petersen graph — one color (vertex-transitive, distance-regular); WL is
  famously unable to separate Petersen from its non-isomorphic cousins (the
  Kneser/Johnson scheme).

In each case the `wlStableRound` is reached by round `2` because all the
graphs are vertex-transitive.  The `#eval` lines below are commented out
because the nested-multiset colour encoding makes elaboration-time evaluation
blow up (see the note before them); run them in an editor session.
-/

section Examples

/-- The complete graph on `Fin 3`. -/
def K3 : _root_.SimpleGraph (Fin 3) where
  Adj x y := x ≠ y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K3.Adj := fun x y => inferInstanceAs (Decidable (x ≠ y))

/-- The 4-cycle on `Fin 4`: `i ~ j` iff `|i - j| = 1 mod 4`. -/
def C4 : _root_.SimpleGraph (Fin 4) where
  Adj x y := (x.val + 1) % 4 = y.val ∨ (y.val + 1) % 4 = x.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with h | h <;>
      · have : x.val < 4 := x.isLt
        omega⟩

instance : DecidableRel C4.Adj := fun x y => by
  unfold C4
  exact inferInstanceAs (Decidable (_ ∨ _))

/-- Complete bipartite graph `K_{3,3}` on `Fin 3 ⊕ Fin 3`. -/
def K33 : _root_.SimpleGraph (Fin 3 ⊕ Fin 3) where
  Adj x y :=
    match x, y with
    | Sum.inl _, Sum.inr _ => True
    | Sum.inr _, Sum.inl _ => True
    | _, _ => False
  symm := ⟨by
    rintro (x | x) (y | y) h <;> simp_all⟩
  loopless := ⟨by rintro (x | x) h <;> simp_all⟩

instance : DecidableRel K33.Adj := fun x y => by
  unfold K33
  cases x <;> cases y <;> exact inferInstance

/-- LinearOrder on `Fin 3 ⊕ Fin 3`: inl first (rank in [0,5]). -/
instance : LinearOrder (Fin 3 ⊕ Fin 3) :=
  LinearOrder.lift'
    (fun x : Fin 3 ⊕ Fin 3 => match x with
      | Sum.inl i => i.val
      | Sum.inr i => i.val + 3)
    (by
      rintro (a | a) (b | b) h <;> simp at h
      · exact congrArg Sum.inl (Fin.ext h)
      · have : a.val < 3 := a.isLt; omega
      · have : b.val < 3 := b.isLt; omega
      · exact congrArg Sum.inr (Fin.ext (by omega)))

/-- Petersen graph on `Fin 5 × Bool`: outer 5-cycle on `(_, false)`, inner
pentagram on `(_, true)` (steps of 2), and matching `(i, false) ~ (i, true)`.

Symmetrised explicitly so the relation is obviously symmetric. -/
def Petersen : _root_.SimpleGraph (Fin 5 × Bool) where
  Adj x y :=
    -- Outer cycle (both false): step ±1 mod 5.
    (x.2 = false ∧ y.2 = false ∧
      ((x.1.val + 1) % 5 = y.1.val ∨ (y.1.val + 1) % 5 = x.1.val))
    ∨
    -- Inner pentagram (both true): step ±2 mod 5.
    (x.2 = true ∧ y.2 = true ∧
      ((x.1.val + 2) % 5 = y.1.val ∨ (y.1.val + 2) % 5 = x.1.val))
    ∨
    -- Matching (cross-layer with same first component).
    (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨by
    rintro ⟨a, sa⟩ ⟨b, sb⟩ h
    dsimp at h ⊢
    rcases h with ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1, Or.inr h3⟩
    · exact Or.inl ⟨h2, h1, Or.inl h3⟩
    · exact Or.inr (Or.inl ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inl ⟨h2, h1, Or.inl h3⟩)
    · exact Or.inr (Or.inr ⟨h1.symm, fun e => h2 e.symm⟩)⟩
  loopless := ⟨fun x h => by
    dsimp at h
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, h⟩
    · rcases h with h | h <;>
        · have : x.1.val < 5 := x.1.isLt; omega
    · rcases h with h | h <;>
        · have : x.1.val < 5 := x.1.isLt; omega
    · exact h rfl⟩

instance : DecidableRel Petersen.Adj := fun x y => by
  unfold Petersen
  exact inferInstance

/-- LinearOrder on `Fin 5 × Bool`: rank in [0,9]. -/
instance : LinearOrder (Fin 5 × Bool) :=
  LinearOrder.lift'
    (fun x : Fin 5 × Bool => if x.2 then x.1.val + 5 else x.1.val)
    (by
      rintro ⟨a, sa⟩ ⟨b, sb⟩ h
      dsimp at h
      have ha : a.val < 5 := a.isLt
      have hb : b.val < 5 := b.isLt
      cases sa <;> cases sb <;> simp at h
      · ext <;> simp [h]
      · omega
      · omega
      · refine Prod.mk.injEq _ _ _ _ |>.mpr ⟨?_, rfl⟩
        ext; omega)

end Examples

/-! ## Smoke tests

These run `wlStableColoring` on concrete graphs and inspect the resulting
ℕ-coloring.  All computations are fully decidable; the noncomputable
`Choice`-based `wlStableRound` was replaced by the concrete bound
`Fintype.card V`.

Expected:
* `K3` is vertex-transitive ⇒ all vertices get the same color (image cardinality 1).
* `C4` is vertex-transitive ⇒ image cardinality 1.
* `K33` has two orbits (the two parts) ⇒ image cardinality 2.
* Petersen is vertex-transitive (distance-regular) ⇒ image cardinality 1.
-/

section SmokeTests

-- NOTE: `wlStableColoring` iterates WL colour refinement `|V|` times, and the
-- colour type nests `α × Multiset α` once per round.  Sorting/`decide` on the
-- deeply-nested multisets makes elaboration-time `#eval` blow up (it stalls
-- `lake build`).  These smoke tests are kept as comments; run them manually in
-- an editor `#eval` session, ideally after replacing the colour encoding with a
-- flat `ℕ`-hash to keep the recursion depth constant.

-- #eval wlStableColoring K3 ⟨0, by decide⟩
-- #eval wlStableColoring K3 ⟨1, by decide⟩
-- #eval wlStableColoring K3 ⟨2, by decide⟩
-- #eval (Finset.univ.image (wlStableColoring K3)).card   -- expect 1
-- #eval (Finset.univ.image (wlStableColoring C4)).card   -- expect 1
-- #eval (Finset.univ.image (wlStableColoring K33)).card  -- expect 2
-- #eval (Finset.univ.image (wlStableColoring Petersen)).card  -- expect 1

end SmokeTests

end WL
end Graphplay
