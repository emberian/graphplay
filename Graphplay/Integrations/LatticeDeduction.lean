/-
# Graphplay.Integrations.LatticeDeduction

Soundness of lattice deduction (Davis–Haller–Alfarano–Santolucito, *Lattice
Deduction Transformers*, arXiv:2605.08605, Appendix A).

The concrete domain is the powerset of solution strings `Str = Fin k → V`; the
abstract domain is the grid powerset lattice `Abs = Fin k → Set V` of per-cell
candidate sets.  Solving is Kleene descent from `⊤` of the reductive deduction
operator `dedP cons a = α (γ a ∩ cons)`.

* §1–§3: concretisation `γ a = {s | ∀ i, s i ∈ a i}`, abstraction
  `α S i = (· i) '' S`, and the Galois connection `alpha_gc_gamma`.  It is not a
  Galois insertion: `γ (α S) = S` exactly when `S` is a product set
  (`gamma_alpha_eq_iff_isProductSet`).
* §4: `dedP` is reductive (`dedP_reductive`), monotone, idempotent, and keeps
  every solution consistent with the current state (`dedP_sound`).
* §5: a run is any sequence of sound narrowing operators (`SoundStep cons`)
  applied from `⊤`.  Every reachable state still contains every solution
  (`dedRun_preserves_solutions`); hence if a reachable state is a singleton in
  every cell and the puzzle is satisfiable, the pinned string is its unique
  solution (`solved_state_is_correct`).

References: Cousot–Cousot, POPL 1977; D'Silva–Haller–Kroening, *Abstract Conflict
Driven Learning*, POPL 2013.
-/

import Graphplay.Bisimulation
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic

namespace Graphplay
namespace Integrations
namespace LatticeDeduction

open Set

/-! ## 1.  Carriers: solution strings and the grid-powerset abstract domain.

We fix a finite vocabulary `V` and a number of cells `k`.  A **solution string**
is a `Str := Fin k → V` (one symbol per cell); the **concrete domain** is
`Set Str` ordered by `⊆`.  The **abstract domain** is the grid-powerset lattice
`Abs := Fin k → Set V` (a per-cell candidate set), ordered by pointwise
inclusion.  Both are off-the-shelf complete lattices. -/

-- `V` is a concrete finite vocabulary; we keep everything in universe `0` so the
-- abstract carrier `Abs V k`, the input alphabet `SoundStep cons`, and the
-- observation `Unit` all live in the single universe `Bisimulation.TransitionCoalg`
-- quantifies over.  (LDT's `V` is always a small finite alphabet, e.g. `Fin 9`.)
variable {V : Type} {k : ℕ}

/-- A **solution string**: one symbol per cell.  The concrete domain `C = ℘(Str)`
is `Set Str`.  (Sudoku: `V = Fin 9`, `k = 81`.) -/
abbrev Str (V : Type) (k : ℕ) : Type := Fin k → V

/-- The **grid-powerset abstract domain** `A = ∏ᵢ ℘(V)`: a candidate set per
cell, ordered by **pointwise inclusion** (`a ⊑ b ↔ ∀ i, a i ⊆ b i`).  This is the
paper's grid powerset lattice; the `CompleteLattice` instance is the standard
`Pi`-of-`Set` one (meet/join pointwise `∩`/`∪`, `⊤ = fun _ => univ`,
`⊥ = fun _ => ∅`). -/
abbrev Abs (V : Type) (k : ℕ) : Type := Fin k → Set V

-- The abstract domain is a complete lattice off the shelf (Pi ∘ Set).
example : CompleteLattice (Abs V k) := inferInstance

/-- The bottom abstract state is the **everywhere-empty grid** (some cell — here
every cell — empty): the lattice `⊥`, identified by the paper with a *conflict*
(an unsatisfiable state). -/
example : (⊥ : Abs V k) = fun _ => (∅ : Set V) := rfl

/-- The top abstract state is the **all-candidates grid** (every cell holds the
full vocabulary): the lattice `⊤`, the starting point of gfp descent. -/
example : (⊤ : Abs V k) = fun _ => (univ : Set V) := rfl

/-! ## 2.  The abstraction `α` and concretisation `γ` (paper, App. A.1).

```
            α
      ℘(Str) ⇄ Abs        α S' i = { s i : s ∈ S' }   (per-cell projection)
            γ              γ a    = { s : ∀ i, s i ∈ a i }
```
-/

/-- **Concretisation** `γ : Abs → ℘(Str)`: the strings that pick, in every cell,
a currently-live candidate.  `γ a = { s | ∀ i, s i ∈ a i }` — the paper's upper
adjoint, verbatim. -/
def gamma (a : Abs V k) : Set (Str V k) := {s | ∀ i, s i ∈ a i}

/-- **Abstraction** `α : ℘(Str) → Abs`: the per-cell projection of a set of
strings.  `α S' i = { s i | s ∈ S' } = (· i) '' S'` — the paper's lower adjoint,
verbatim. -/
def alpha (S' : Set (Str V k)) : Abs V k := fun i => (fun s => s i) '' S'

@[simp] theorem mem_gamma {a : Abs V k} {s : Str V k} :
    s ∈ gamma a ↔ ∀ i, s i ∈ a i := Iff.rfl

@[simp] theorem mem_alpha {S' : Set (Str V k)} {i : Fin k} {v : V} :
    v ∈ alpha S' i ↔ ∃ s ∈ S', s i = v := by
  simp only [alpha, Set.mem_image]

/-! ## 3.  The Galois connection `α ⊣ γ`

`GaloisConnection α γ` is, by definition,
`∀ S' a, α S' ≤ a ↔ S' ≤ γ a`; both sides unfold to *"every string in `S'` picks
a live candidate in every cell"*, so the proof is a short bi-unfolding. -/

/-- **The Galois connection `α ⊣ γ`** between the concrete domain `℘(Str)` and the
grid-powerset abstract domain `Abs` (paper App. A.1).  `α` is the lower adjoint,
`γ` the upper.  Both `α S' ≤ a` (pointwise: `∀ i, (· i)''S' ⊆ a i`) and
`S' ⊆ γ a` (`∀ s ∈ S', ∀ i, s i ∈ a i`) say the same thing, so the bi-implication
is immediate. -/
theorem alpha_gc_gamma : GaloisConnection (alpha (V := V) (k := k)) gamma := by
  intro S' a
  constructor
  · -- α S' ≤ a  ⟹  S' ⊆ γ a
    intro h s hs i
    exact h i ⟨s, hs, rfl⟩
  · -- S' ⊆ γ a  ⟹  α S' ≤ a
    intro h i
    rintro v ⟨s, hs, rfl⟩
    exact h hs i

/-- The **unit / soundness** round-trip law (paper: `S ⊆ γ(α S)` — "abstraction
is sound; the round trip over-approximates").  Direct from the connection. -/
theorem subset_gamma_alpha (S' : Set (Str V k)) : S' ⊆ gamma (alpha S') :=
  alpha_gc_gamma.le_u_l S'

/-- The **counit / reductive-re-abstraction** law (paper: `α(γ a) ⊑ a` —
"re-abstraction strips unwitnessed structure").  Direct from the connection.
Note this is `≤`, NOT `=`: the connection is **not** a Galois insertion
(`α ∘ γ ≠ id`; the abstraction loses inter-cell correlation — the paper's
Fig. 5), and we do not claim it is. -/
theorem alpha_gamma_le (a : Abs V k) : alpha (gamma a) ≤ a :=
  alpha_gc_gamma.l_u_le a

/-- `γ` is monotone (upper adjoints are; paper: `a ⊑ b ⟹ γ a ⊆ γ b`). -/
theorem gamma_mono : Monotone (gamma (V := V) (k := k)) :=
  alpha_gc_gamma.monotone_u

/-- `α` is monotone (lower adjoints are). -/
theorem alpha_mono : Monotone (alpha (V := V) (k := k)) :=
  alpha_gc_gamma.monotone_l

/-- `γ ⊤ = univ`: the all-candidates grid concretises to every string. -/
@[simp] theorem gamma_top : gamma (⊤ : Abs V k) = (univ : Set (Str V k)) := by
  ext s; simp [gamma]

/-! ## 4.  The deduction step `dedₚ` is a sound reductive closure.

The best abstract transformer for an instance with solution/constraint set
`cons = ‖p‖ ⊆ Str` (paper, App. A.2, §4):
```
dedₚ a = α (γ a ∩ ‖p‖)        -- "keep only candidates surviving in some valid solution"
```
We prove its two defining properties.  Each is one Galois round-trip law. -/

/-- **The deduction step** `dedₚ a = α (γ a ∩ ‖p‖)` (paper App. A.2).  `cons` is
the puzzle's constraint/solution set `‖p‖`.  At inference LDT's looped
transformer *learns* this map; here we reason about the exact best transformer it
targets. -/
def dedP (cons : Set (Str V k)) (a : Abs V k) : Abs V k := alpha (gamma a ∩ cons)

/-- **Reductive**: `dedₚ a ⊑ a` — deduction only ever *removes* candidates, never
adds (paper: `dedₚ` is a lower/reductive operator).  Proof: `α (γ a ∩ cons) ≤
α (γ a) ≤ a` by monotonicity then the counit `α (γ a) ⊑ a`. -/
theorem dedP_reductive (cons : Set (Str V k)) (a : Abs V k) :
    dedP cons a ≤ a :=
  le_trans (alpha_mono (inter_subset_left)) (alpha_gamma_le a)

/-- **Sound (never drops a real solution)**: every concrete string that is
consistent with both the current abstract state `a` *and* the constraints `cons`
survives the abstract deduction step:
`cons ∩ γ a ⊆ γ (dedₚ a)`.

The abstract step over-approximates the concrete narrowing, so no solution is
lost.  Proof: it is the
unit law `S' ⊆ γ (α S')` at `S' = γ a ∩ cons`, up to commuting the intersection. -/
theorem dedP_sound (cons : Set (Str V k)) (a : Abs V k) :
    cons ∩ gamma a ⊆ gamma (dedP cons a) := by
  -- `γ a ∩ cons ⊆ γ (α (γ a ∩ cons)) = γ (dedP cons a)` is the unit law;
  -- rewrite `cons ∩ γ a` to `γ a ∩ cons`.
  rw [inter_comm]
  exact subset_gamma_alpha (gamma a ∩ cons)

/-- `dedₚ` is monotone (it is `α ∘ (· ∩ cons) ∘ γ`, a composite of monotone
maps).  Recorded for completeness — gfp Kleene iteration needs monotonicity. -/
theorem dedP_mono (cons : Set (Str V k)) : Monotone (dedP cons) := by
  intro a b hab
  refine alpha_mono ?_
  exact inter_subset_inter_left cons (gamma_mono hab)

/-- **`dedₚ` fixes the constrained concretisation**: `γ (dedₚ a) ∩ cons = γ a ∩ cons`.
One step discards exactly non-solutions. -/
theorem gamma_dedP_inter (cons : Set (Str V k)) (a : Abs V k) :
    gamma (dedP cons a) ∩ cons = gamma a ∩ cons :=
  Subset.antisymm
    (fun _ hs => ⟨gamma_mono (dedP_reductive cons a) hs.1, hs.2⟩)
    (fun _ hs => ⟨dedP_sound cons a ⟨hs.2, hs.1⟩, hs.2⟩)

/-- **Idempotent**: `dedₚ (dedₚ a) = dedₚ a`.  Together with `dedP_reductive` and
`dedP_mono` this makes `dedₚ` an interior (lower closure) operator on the grid lattice:
the best abstract transformer reaches its fixed point in one step. -/
theorem dedP_idempotent (cons : Set (Str V k)) (a : Abs V k) :
    dedP cons (dedP cons a) = dedP cons a := by
  unfold dedP
  rw [show gamma (alpha (gamma a ∩ cons)) ∩ cons = gamma a ∩ cons from gamma_dedP_inter cons a]

/-! ### The exactness locus of `α ⊣ γ`: product sets -/

/-- A set of strings is a **product set** (rectangular) when it contains every string
whose cells are each realised by some member: `S = ∏ᵢ πᵢ S`. -/
def IsProductSet (S : Set (Str V k)) : Prop :=
  ∀ s : Str V k, (∀ i, ∃ t ∈ S, t i = s i) → s ∈ S

/-- **Exactness locus.**  The round trip `γ ∘ α` returns `S` exactly when `S` is a
product set.  The grid abstraction is lossless on rectangular sets and on nothing else. -/
theorem gamma_alpha_eq_iff_isProductSet (S : Set (Str V k)) :
    gamma (alpha S) = S ↔ IsProductSet S := by
  constructor
  · intro h s hs
    rw [← h]
    exact fun i => mem_alpha.mpr (hs i)
  · intro h
    exact Subset.antisymm (fun s hs => h s fun i => mem_alpha.mp (hs i)) (subset_gamma_alpha S)

/-- The product sets are exactly the concretisations of grids. -/
theorem isProductSet_iff_exists_gamma (S : Set (Str V k)) :
    IsProductSet S ↔ ∃ a : Abs V k, S = gamma a := by
  constructor
  · intro h
    exact ⟨alpha S, ((gamma_alpha_eq_iff_isProductSet S).mpr h).symm⟩
  · rintro ⟨a, rfl⟩
    exact (gamma_alpha_eq_iff_isProductSet _).mp (alpha_gc_gamma.u_l_u_eq_u a)

/-! ## 5.  Run-level soundness

A run applies sound narrowing operators one after another.  Bundling "sound
narrowing operator" as a subtype and using it as the input alphabet of a
transition coalgebra makes every transition sound, so the run invariant
`TransitionCoalg.stepInv_preserved` applies. -/

open Graphplay.Bisimulation Graphplay.Bisimulation.TransitionCoalg

/-- A **sound narrowing operator** for constraint set `cons`: a map on abstract
states that is reductive (`f a ⊑ a`) and never drops a real solution
(`cons ∩ γ a ⊆ γ (f a)`).  These are exactly the operators LDT's learned `dedₚ`
is *supposed* to be; `dedP cons` itself is one (`dedStep`). -/
def SoundStep (cons : Set (Str V k)) : Type _ :=
  {f : Abs V k → Abs V k // ∀ a, f a ≤ a ∧ cons ∩ gamma a ⊆ gamma (f a)}

/-- The best transformer `dedₚ` is a sound narrowing operator. -/
def dedStep (cons : Set (Str V k)) : SoundStep cons :=
  ⟨dedP cons, fun a => ⟨dedP_reductive cons a, dedP_sound cons a⟩⟩

/-- **The deduction-run coalgebra.**  Carrier = the abstract domain `Abs`; the
input alphabet (admissible "turns") = sound narrowing operators `SoundStep cons`;
a turn `f` transitions `a ↦ f.1 a`.  The observation plays no role in the
invariant, so `Obs = Unit`. -/
def dedRun (cons : Set (Str V k)) : TransitionCoalg Unit (SoundStep cons) where
  Carrier := Abs V k
  step a := ((), fun f => f.1 a)

@[simp] theorem dedRun_next (cons : Set (Str V k)) (a : Abs V k)
    (f : SoundStep cons) : (dedRun cons).next a f = f.1 a := rfl

/-- The **safety invariant**: the abstract state still admits *every* true
solution, `cons ⊆ γ a`. -/
def Good (cons : Set (Str V k)) (a : Abs V k) : Prop := cons ⊆ gamma a

/-- `Good` holds at the descent's starting point `⊤`: `cons ⊆ γ ⊤ = univ`. -/
theorem good_top (cons : Set (Str V k)) : Good cons (⊤ : Abs V k) := by
  simp [Good, gamma_top]

/-- **Every sound narrowing preserves `Good`.**  If the state still admits all
true solutions (`cons ⊆ γ a`) and `f` is a sound narrowing, then `f a` still
admits all true solutions.  Proof: `cons = cons ∩ γ a ⊆ γ (f a)` using
`cons ⊆ γ a` and `f`'s soundness clause.  This is the per-step content the
run-invariant integrates. -/
theorem good_preserved_step (cons : Set (Str V k)) (a : Abs V k)
    (f : SoundStep cons) (hgood : Good cons a) : Good cons (f.1 a) := by
  have hsound := (f.2 a).2          -- cons ∩ γ a ⊆ γ (f a)
  intro s hs
  exact hsound ⟨hs, hgood hs⟩       -- s ∈ cons and s ∈ γ a, so s ∈ γ (f a)

/-- **Run-level soundness.**

Along **any** reachable Solve-run from the all-candidates start `⊤`, every
reachable abstract state still admits every true solution: `cons ⊆ γ a`.  No
sound deduction step — and hence no length of run of them — ever excludes a real
solution.

This is `Bisimulation.TransitionCoalg.stepInv_preserved` at the deduction-run
coalgebra with the invariant `Good`. -/
theorem dedRun_preserves_solutions (cons : Set (Str V k)) {a : Abs V k}
    (hreach : (dedRun cons).Reachable (⊤ : Abs V k) a) :
    cons ⊆ gamma a :=
  stepInv_preserved (dedRun cons) (Good cons)
    (fun x f hx => good_preserved_step cons x f hx)
    hreach (good_top cons)

/-! ### The headline corollary: a *solved* reachable state is correct.

LDT terminates a chain "solved" when every cell is a singleton (one candidate
left).  Such a state `a` concretises to a single string `s` (`γ a = {s}`).  By
run-soundness `cons ⊆ γ a = {s}`, so a satisfiable puzzle (`cons` nonempty) has
`cons = {s}`: **the solved answer is exactly the solution set** — correct. -/

/-- A **solved** abstract state: every cell has been narrowed to a single
candidate, `∀ i, a i = {s i}`, pinning the string `s`.  (This is LDT's
termination condition "every cell determined".) -/
def Solved (a : Abs V k) (s : Str V k) : Prop := ∀ i, a i = {s i}

/-- A solved state concretises to the single string it pins: `γ a = {s}`.  Both
inclusions are pointwise: `t ∈ γ a ↔ ∀ i, t i ∈ {s i} ↔ ∀ i, t i = s i ↔ t = s`. -/
theorem gamma_solved {a : Abs V k} {s : Str V k} (h : Solved a s) :
    gamma a = {s} := by
  ext t
  simp only [mem_gamma, mem_singleton_iff]
  constructor
  · intro ht
    funext i
    have : t i ∈ a i := ht i
    rw [h i, mem_singleton_iff] at this
    exact this
  · rintro rfl i
    rw [h i]; exact rfl

/-- **A solved reachable state is the unique solution.**

If a reachable Solve-state is *solved* — every cell determined, pinning string
`s` — and the puzzle is **satisfiable** (`cons.Nonempty`), then the solved answer
is exactly the puzzle's solution set: `cons = {s}`.  In particular the returned
`s` is a solution (`s ∈ cons`) and the unique one. -/
theorem solved_state_is_correct (cons : Set (Str V k)) {a : Abs V k}
    {s : Str V k} (hreach : (dedRun cons).Reachable (⊤ : Abs V k) a)
    (hsolved : Solved a s) (hsat : cons.Nonempty) :
    cons = {s} := by
  have hsub : cons ⊆ gamma a := dedRun_preserves_solutions cons hreach
  rw [gamma_solved hsolved] at hsub          -- cons ⊆ {s}
  -- cons ⊆ {s} and cons nonempty ⟹ cons = {s}
  apply Set.Subset.antisymm hsub
  obtain ⟨c, hc⟩ := hsat
  have : c = s := hsub hc
  rw [← this]
  exact Set.singleton_subset_iff.mpr hc

/-- The solved answer `s` is a solution of a satisfiable instance. -/
theorem solved_answer_mem (cons : Set (Str V k)) {a : Abs V k}
    {s : Str V k} (hreach : (dedRun cons).Reachable (⊤ : Abs V k) a)
    (hsolved : Solved a s) (hsat : cons.Nonempty) :
    s ∈ cons := by
  rw [solved_state_is_correct cons hreach hsolved hsat]
  exact mem_singleton s

end LatticeDeduction
end Integrations
end Graphplay
