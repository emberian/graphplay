/-
# Graphplay.Integrations.LDTKindChecker — a **computable kind-discriminator** for
the Lattice-Deduction abstract domain: *describe a small CSP → the checker tells you
whether arc-consistency deduction solves it.*

`LDTCompleteness` proved, on the `Set`-valued generalized arc-consistency operator
`acStep`, that the LDT projection lattice **discriminates by width**: AC solves the
width-1 chain (`acStep_chain_solves`) but **abstains** on the affine XOR system
(`acStep_xor_abstains`).  Those are *theorems about an existential `Set` operator*
— mathematically exact, but `noncomputable`: you cannot `#eval` them.

This file builds the **runnable seed of the kind-checker DSL**: a `Finset`-domain
reimplementation of the very same arc-consistency narrowing that is *decidable and
executable*, plus a `Bool`-valued classifier `acSolves?` you can `#eval`.  The first
concrete brick of the "kind-checker gift": you hand it a finite CSP (a vocabulary
`V`, a cell count `k`, and each constraint as a `Finset` of allowed tuples) and it
**computes** whether LDT-style local deduction reaches a pinned answer.

What is built here (all `Finset`/`Bool`, all executable):

* **`acStepF`** — one generalized-arc-consistency step on `Fin k → Finset V`: keep
  value `v` at cell `i` iff `v` is currently live there **and** *every* constraint
  has an allowed tuple, consistent with the current domains, that places `v` at `i`.
  This is `acStep` with `Set` replaced by `Finset` and `∃ t ∈ C` replaced by a
  decidable `Finset.filter`/`Finset.any`.

* **`acFixpoint`** — iterate `acStepF` for the lattice height `k * card V` (a sound
  upper bound on the number of strictly-reductive steps: each step either is a fixed
  point or removes ≥1 of the ≤ `k * card V` live (cell,value) pairs), reaching the
  greatest fixed point reachable from the full grid.

* **`acSolves?  : Bool`** — `true` iff `acFixpoint` from the full grid `⊤F`
  (every cell = `Finset.univ`) is **solved**: every cell narrowed to a singleton.
  The computable kind-discriminator.

* **`#eval` demonstrations** — the chain (`x₀=false`, `x₀=x₁`) classifies `true`;
  the XOR system (`x=y`, `y=z`, `x⊕y⊕z=0`) classifies `false`.  These outputs match
  the proven `Set`-side facts (`acStep_chain_solves` / `acStep_xor_abstains`):
  **the executable classifier agrees with the machine-checked theory.**

* **The honest bridge (`acStepF_mem_iff`)** — a *proved* per-membership agreement
  lemma: `v ∈ acStepF Fs a i` (the executable step) holds **iff** the `Set`-side
  support condition of `acStep` holds, where the `Set` family is the image of the
  `Finset` family and the `Set` state is the coercion of `a`.  So `acStepF` is not a
  re-invented heuristic — it is the *same operator*, computed; the chain→`true` /
  XOR→`false` evals are therefore consistent with the proven theory **by a checked
  correspondence**, not by hopeful coincidence.

FULL FIXPOINT BRIDGE.  Beyond the single-step membership correspondence
(`acStepF_mem_iff`), §7 lifts the `Set ↔ Finset` bridge to arbitrary `n`-step
iterates (`toAbs_acIterate`, `acIterate_mem_iff`), proves that `acFixpoint`
reaches a genuine fixed point in at most `k * Fintype.card V` steps
(`acFixpoint_isFixedPt`), and proves exact coincidence with the Knaster–Tarski
greatest fixed point on the `Set`-level product lattice (`toAbs_acFixpoint_eq_gfp`,
`dedRunF_mem_iff`, `acSolves?_eq_true_iff_gfp_solved`). -/

import Graphplay.Integrations.LDTCompleteness
import Graphplay.Integrations.LDTPolymorphism
import Mathlib.Order.FixedPoints
import Mathlib.Data.List.GetD

namespace Graphplay
namespace Integrations
namespace LatticeDeduction

open scoped BigOperators

/-! ## 1.  The computable abstract domain: `Fin k → Finset V`.

We fix a **finite, decidable** vocabulary `V` (LDT's alphabet — always small finite,
e.g. `Bool`, `Fin 9`).  The computable abstract state is `AbsF V k := Fin k → Finset V`
(a candidate `Finset` per cell), the executable analogue of `Abs V k = Fin k → Set V`.
A constraint is an explicit **`Finset` of allowed tuples** `Finset (Fin k → V)`; a CSP
is a `List` (or `Finset`) of such constraints. -/

variable {V : Type} [DecidableEq V] [Fintype V] {k : ℕ}

/-- The **computable abstract state**: a candidate `Finset` per cell.  The executable
analogue of `Abs V k = Fin k → Set V`. -/
abbrev AbsF (V : Type) [DecidableEq V] (k : ℕ) : Type := Fin k → Finset V

/-- The **full grid** `⊤F`: every cell holds the entire (finite) vocabulary
`Finset.univ`.  The computable analogue of `⊤ : Abs V k` and the start of descent. -/
def topF (V : Type) [DecidableEq V] [Fintype V] (k : ℕ) : AbsF V k :=
  fun _ => Finset.univ

@[simp] theorem mem_topF {i : Fin k} {v : V} : v ∈ topF V k i := Finset.mem_univ v

/-! ## 2.  One generalized-arc-consistency step, computed.

A tuple `t : Fin k → V` is **consistent** with state `a` when every coordinate is
currently live: `∀ j, t j ∈ a j`.  This is decidable (a `Finset.univ`-quantifier over
`Fin k`).  Constraint `C : Finset (Fin k → V)` **supports** value `v` at cell `i`
under `a` iff some `t ∈ C` is consistent with `a` and has `t i = v` — a decidable
`Finset.any` over `C`.  `acStepF` keeps `v` at cell `i` iff `v ∈ a i` and *every*
constraint supports it.  This is `acStep` made executable line-for-line. -/

/-- A tuple is **consistent** with the current domains: each coordinate is live. -/
def consistentTuple (a : AbsF V k) (t : Fin k → V) : Prop := ∀ j, t j ∈ a j

instance (a : AbsF V k) (t : Fin k → V) : Decidable (consistentTuple a t) :=
  inferInstanceAs (Decidable (∀ j, t j ∈ a j))

/-- Constraint `C` (a `Finset` of allowed tuples) **supports** value `v` at cell `i`
under state `a`: some allowed tuple, consistent with the current domains, places `v`
at `i`.  Decidable by `Finset.any` over `C`. -/
def supports (C : Finset (Fin k → V)) (a : AbsF V k) (i : Fin k) (v : V) : Prop :=
  ∃ t ∈ C, consistentTuple a t ∧ t i = v

instance (C : Finset (Fin k → V)) (a : AbsF V k) (i : Fin k) (v : V) :
    Decidable (supports C a i v) :=
  inferInstanceAs (Decidable (∃ t ∈ C, consistentTuple a t ∧ t i = v))

/-- **One computable arc-consistency step.**  `Fs` is the CSP — a `List` of
constraints, each an explicit `Finset` of allowed tuples.  Keep value `v` at cell `i`
iff `v ∈ a i` **and every** constraint in `Fs` supports `v` at `i` under `a`.

Implemented by `Finset.filter` of the decidable predicate over the current cell
`Finset` — fully executable.  This is the `Finset`/`Bool` reimplementation of the
`Set`-valued `acStep` (§1 of `LDTCompleteness`). -/
def acStepF (Fs : List (Finset (Fin k → V))) (a : AbsF V k) : AbsF V k :=
  fun i => (a i).filter (fun v => ∀ C ∈ Fs, supports C a i v)

/-- **Membership in one step, unfolded** (the executable contract): `v` survives the
step at cell `i` iff it was live and every constraint supports it. -/
@[simp] theorem mem_acStepF {Fs : List (Finset (Fin k → V))} {a : AbsF V k}
    {i : Fin k} {v : V} :
    v ∈ acStepF Fs a i ↔ v ∈ a i ∧ ∀ C ∈ Fs, supports C a i v := by
  simp only [acStepF, Finset.mem_filter]

/-- `acStepF` is **reductive** — it only ever removes candidates (subset per cell).
The executable analogue of `acStep_reductive`. -/
theorem acStepF_reductive (Fs : List (Finset (Fin k → V))) (a : AbsF V k) (i : Fin k) :
    acStepF Fs a i ⊆ a i := by
  intro v hv; exact (mem_acStepF.mp hv).1

/-! ## 3.  The fixpoint and the classifier.

`acStepF` is reductive, so iterating it from the full grid descends in the finite
lattice `∏ᵢ ℘(V)`, whose height is `k * card V` (the total number of (cell,value)
pairs that can be removed).  Iterating that many times reaches a fixed point.  A state
is **solved** when every cell is a singleton (one candidate left); `acSolves?` reports
whether the fixpoint from `⊤F` is solved — the computable kind-discriminator. -/

/-- Iterate `acStepF` `n` times.

**Memoization (essential for evaluation).**  We materialize each intermediate state
into a `List` via `List.ofFn` before recursing.  Without it, `acStepF`'s support test
reads the *whole* previous state, so the nested `acStepF (acStepF …)` thunks
re-evaluate exponentially and `#eval`/`decide` take *minutes*; `List.ofFn` forces each
cell exactly once, making iteration linear (seconds).  The materialized state
`fun i => mat.getD i.val ∅` is extensionally `acStepF Fs a` (indices `i.val < k` always
hit a real cell), so the computed result is unchanged. -/
def acIterate (Fs : List (Finset (Fin k → V))) : ℕ → AbsF V k → AbsF V k
  | 0,     a => a
  | n + 1, a =>
    let mat : List (Finset V) := List.ofFn (acStepF Fs a)
    acIterate Fs n (fun i => mat.getD i.val ∅)

/-- **The arc-consistency fixpoint from the full grid.**  Iterate `acStepF` for the
lattice height `k * card V` — a sound bound: each non-fixpoint step strictly removes at
least one of the ≤ `k * card V` live (cell,value) pairs, so after that many steps the
descent has stabilised.  Starts from `⊤F` (all candidates), exactly as LDT's gfp
descent starts from `⊤`. -/
def acFixpoint (Fs : List (Finset (Fin k → V))) : AbsF V k :=
  acIterate Fs (k * Fintype.card V) (topF V k)

/-- A computable **solved** test: every cell is a singleton (exactly one candidate). -/
def isSolvedF (a : AbsF V k) : Bool :=
  decide (∀ i, (a i).card = 1)

/-- **The computable kind-discriminator.**  `acSolves? Fs = true` iff the
arc-consistency fixpoint from the full grid pins a unique value in every cell.  This is
the `Bool`-valued, `#eval`-able classifier: *"does LDT-style local deduction solve this
CSP?"*  It is the executable shadow of `LDTCompleteness`'s `Solves` / `Abstains`. -/
def acSolves? (Fs : List (Finset (Fin k → V))) : Bool :=
  isSolvedF (acFixpoint Fs)

/-! ## 4.  The honest bridge: `acStepF` is the *same* operator as `acStep`, computed.

We prove a per-membership agreement lemma between the executable `acStepF` and the
`Set`-valued `acStep` of `LDTCompleteness`.  Coerce a `Finset` state `a : AbsF V k` to
a `Set` state `(↑a) : Abs V k` cellwise, and the `Finset` CSP `Fs` to the `Set` family
`{↑C | C ∈ Fs}`.  Then `v ∈ acStepF Fs a i` **iff** the support condition defining
`acStep` holds.  So the executable classifier is computing the genuine arc-consistency
operator, not a look-alike — the chain→`true` / XOR→`false` evals are consistent with
the proven theory by a *checked* correspondence. -/

/-- Cellwise coercion of a computable state to a `Set` state. -/
def toAbs (a : AbsF V k) : Abs V k := fun i => ↑(a i)

omit [Fintype V] in
@[simp] theorem mem_toAbs {a : AbsF V k} {i : Fin k} {v : V} :
    v ∈ toAbs a i ↔ v ∈ a i := Finset.mem_coe

omit [Fintype V] in
/-- `supports` (the executable, `Finset` support test) agrees exactly with the inner
existential of the `Set` operator `acStep`, read at the coerced state.  Pure unfolding:
both say *"some allowed tuple of `C`, live under the current domains, places `v` at
`i`."* -/
theorem supports_iff_setSupport {C : Finset (Fin k → V)} {a : AbsF V k}
    {i : Fin k} {v : V} :
    supports C a i v ↔ ∃ t ∈ (↑C : Set (Str V k)), (∀ j, t j ∈ toAbs a j) ∧ t i = v := by
  simp only [supports, consistentTuple, Finset.mem_coe, mem_toAbs]

/-- **The bridge (one-step membership agreement, PROVED).**  The executable step's
membership coincides, value-by-value and cell-by-cell, with the `Set`-valued `acStep`
applied to the coerced state and the image family `{↑C | C ∈ Fs}`:

`v ∈ acStepF Fs a i  ↔  v ∈ acStep {↑C | C ∈ Fs} (toAbs a) i`.

Hence `acStepF` *is* generalized arc consistency, just computed in `Finset`.  This is
the honest correspondence underwriting the `#eval` demonstrations: the classifier runs
the same operator the `Set`-side theorems (`acStep_chain_solves`,
`acStep_xor_abstains`) reason about. -/
theorem acStepF_mem_iff (Fs : List (Finset (Fin k → V))) (a : AbsF V k)
    (i : Fin k) (v : V) :
    v ∈ acStepF Fs a i ↔
      v ∈ acStep {S : Set (Str V k) | ∃ C ∈ Fs, S = ↑C} (toAbs a) i := by
  rw [mem_acStepF]
  simp only [acStep, Set.mem_ofPred_eq, mem_toAbs]
  constructor
  · rintro ⟨hv, hsupp⟩
    refine ⟨hv, ?_⟩
    rintro S ⟨C, hC, rfl⟩
    exact (supports_iff_setSupport).mp (hsupp C hC)
  · rintro ⟨hv, hsupp⟩
    refine ⟨hv, ?_⟩
    intro C hC
    exact (supports_iff_setSupport).mpr (hsupp (↑C) ⟨C, hC, rfl⟩)

/-- Cellwise corollary of the bridge: the executable step and the `Set` step coincide
as functions, after coercion.  `toAbs (acStepF Fs a) = acStep {↑C | C ∈ Fs} (toAbs a)`. -/
theorem toAbs_acStepF (Fs : List (Finset (Fin k → V))) (a : AbsF V k) :
    toAbs (acStepF Fs a) = acStep {S : Set (Str V k) | ∃ C ∈ Fs, S = ↑C} (toAbs a) := by
  funext i
  ext v
  rw [mem_toAbs]
  exact acStepF_mem_iff Fs a i v

/-! ### Full `n`-step iterate & Kleene greatest-fixpoint bridge (`dedRunF_mem_iff`).

We lift the single-step bridge `acStepF_mem_iff` all the way through:
1. memoized `n`-step iteration (`toAbs_acIterate`, `acIterate_mem_iff`);
2. monotonicity and finite lattice-height stabilization of `acFixpoint`; and
3. exact identity between `toAbs (acFixpoint Fs)` and the Kleene greatest fixed
   point `OrderHom.gfp (acStepHom (toSetFam Fs))` (`dedRunF_mem_iff`). -/

/-- Coerce a computable constraint list to its `Set`-side constraint family. -/
def toSetFam (Fs : List (Finset (Fin k → V))) : Set (Set (Str V k)) :=
  {S : Set (Str V k) | ∃ C ∈ Fs, S = ↑C}

/-- Coercing the computable full grid `topF` recovers `⊤ : Abs V k`. -/
@[simp] theorem toAbs_topF : toAbs (topF V k) = (⊤ : Abs V k) := by
  funext i
  ext v
  simp [toAbs, topF]

/-- `List.ofFn` materialization preserves every cell value. -/
private theorem getD_ofFn_eq {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (List.ofFn f).getD i.val d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_ofFn]

/-- One step of memoized `acIterate` agrees extensionally with `acStepF`. -/
theorem acIterate_succ (Fs : List (Finset (Fin k → V))) (n : ℕ) (a : AbsF V k) :
    acIterate Fs (n + 1) a = acIterate Fs n (acStepF Fs a) := by
  change acIterate Fs n (fun i => (List.ofFn (acStepF Fs a)).getD i.val ∅)
    = acIterate Fs n (acStepF Fs a)
  congr 1
  funext i
  exact getD_ofFn_eq (acStepF Fs a) ∅ i

/-- `acIterate Fs n` equals the `n`-fold function iterate `(acStepF Fs)^[n]`. -/
theorem acIterate_eq_iterate (Fs : List (Finset (Fin k → V))) (n : ℕ) (a : AbsF V k) :
    acIterate Fs n a = (acStepF Fs)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [acIterate_succ, ih (acStepF Fs a), Function.iterate_succ_apply]

/-- **`n`-step trajectory bridge (`Finset` ↔ `Set`)**: coercing the `n`-step
executable iterate equals `n`-fold iteration of the `Set`-valued `acStep`. -/
theorem toAbs_acIterate (Fs : List (Finset (Fin k → V))) (n : ℕ) (a : AbsF V k) :
    toAbs (acIterate Fs n a) = (acStep (toSetFam Fs))^[n] (toAbs a) := by
  induction n generalizing a with
  | zero => rfl
  | succ m ih =>
    rw [acIterate_succ, ih (acStepF Fs a), toAbs_acStepF, Function.iterate_succ_apply]
    rfl

/-- Pointwise `n`-step iterate membership bridge. -/
theorem acIterate_mem_iff (Fs : List (Finset (Fin k → V))) (n : ℕ) (a : AbsF V k)
    (i : Fin k) (v : V) :
    v ∈ acIterate Fs n a i ↔ v ∈ ((acStep (toSetFam Fs))^[n] (toAbs a)) i := by
  rw [← mem_toAbs, toAbs_acIterate]

omit [DecidableEq V] [Fintype V] in
/-- `acStep` is monotone on the grid-powerset complete lattice `Abs V k`. -/
theorem acStep_mono (Cs : Set (Set (Str V k))) : Monotone (acStep Cs) := by
  intro a b hab i v hv
  refine ⟨hab i hv.1, ?_⟩
  intro C hC
  obtain ⟨t, htC, hta, hti⟩ := hv.2 C hC
  exact ⟨t, htC, fun j => hab j (hta j), hti⟩

/-- The `Set`-side arc-consistency operator bundled as a monotone `OrderHom`. -/
def acStepHom (Cs : Set (Set (Str V k))) : Abs V k →o Abs V k where
  toFun := acStep Cs
  monotone' := acStep_mono Cs

/-- Total number of live `(cell, value)` candidates in a computable state. -/
def aliveCount (a : AbsF V k) : ℕ :=
  ∑ i : Fin k, (a i).card

theorem aliveCount_topF : aliveCount (topF V k) = k * Fintype.card V := by
  simp [aliveCount, topF]

omit [Fintype V] in
/-- Strict pointwise descent strictly decreases `aliveCount`. -/
theorem aliveCount_lt_of_reductive_ne {a b : AbsF V k}
    (hle : ∀ i, a i ⊆ b i) (hne : a ≠ b) :
    aliveCount a < aliveCount b := by
  have hex : ∃ i : Fin k, a i ≠ b i := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hle i)) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hle i₀, hi₀⟩)

/-- Once `acStepF` hits a fixed point, all subsequent iterates remain fixed. -/
theorem acIterate_add_of_fixed (Fs : List (Finset (Fin k → V))) (a : AbsF V k)
    (N : ℕ) (hfix : acStepF Fs (acIterate Fs N a) = acIterate Fs N a) :
    ∀ m : ℕ, acIterate Fs (N + m) a = acIterate Fs N a := by
  intro m
  induction m with
  | zero => simp
  | succ j ih =>
    rw [acIterate_eq_iterate, show N + (j + 1) = (N + j) + 1 by omega,
      Function.iterate_succ_apply', ← acIterate_eq_iterate, ih, hfix]

/-- **`acFixpoint` is an exact fixed point of `acStepF`**: iterating `k * |V|`
times from the full grid stabilizes by strict `aliveCount` descent. -/
theorem acFixpoint_isFixedPt (Fs : List (Finset (Fin k → V))) :
    acStepF Fs (acFixpoint Fs) = acFixpoint Fs := by
  have hex : ∃ N ≤ k * Fintype.card V,
      acStepF Fs (acIterate Fs N (topF V k)) = acIterate Fs N (topF V k) := by
    by_contra hcon
    push Not at hcon
    have hdesc : ∀ n ≤ k * Fintype.card V + 1,
        aliveCount (acIterate Fs n (topF V k)) + n ≤ k * Fintype.card V := by
      intro n
      induction n with
      | zero =>
        intro _
        simp [acIterate, aliveCount_topF]
      | succ m ih =>
        intro hm
        have hmle : m ≤ k * Fintype.card V := by omega
        have hlt : aliveCount (acIterate Fs (m + 1) (topF V k))
            < aliveCount (acIterate Fs m (topF V k)) := by
          rw [acIterate_eq_iterate, Function.iterate_succ_apply', ← acIterate_eq_iterate]
          exact aliveCount_lt_of_reductive_ne
            (acStepF_reductive Fs (acIterate Fs m (topF V k)))
            (hcon m hmle)
        have ihm := ih (by omega)
        omega
    have hbot := hdesc (k * Fintype.card V + 1) le_rfl
    omega
  obtain ⟨N, hNle, hNfix⟩ := hex
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hNle
  unfold acFixpoint
  rw [hm, acIterate_add_of_fixed Fs (topF V k) N hNfix m]
  exact hNfix

omit [DecidableEq V] [Fintype V] in
/-- Every finite Kleene iterate from `⊤` lies above `OrderHom.gfp (acStepHom Cs)`. -/
theorem gfp_le_acStep_iterate (Cs : Set (Set (Str V k))) (n : ℕ) :
    OrderHom.gfp (acStepHom Cs) ≤ (acStep Cs)^[n] (⊤ : Abs V k) := by
  induction n with
  | zero => exact le_top
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    calc OrderHom.gfp (acStepHom Cs)
        = acStep Cs (OrderHom.gfp (acStepHom Cs)) := (OrderHom.map_gfp (acStepHom Cs)).symm
      _ ≤ acStep Cs ((acStep Cs)^[m] ⊤) := acStep_mono Cs ih

/-- **Exact Kleene greatest-fixpoint bridge (`Finset` ↔ `Set` gfp)**:
the coerced computable fixpoint `toAbs (acFixpoint Fs)` equals the Knaster–Tarski
greatest fixed point `OrderHom.gfp (acStepHom (toSetFam Fs))`. -/
theorem toAbs_acFixpoint_eq_gfp (Fs : List (Finset (Fin k → V))) :
    toAbs (acFixpoint Fs) = OrderHom.gfp (acStepHom (toSetFam Fs)) := by
  apply le_antisymm
  · apply OrderHom.le_gfp
    show toAbs (acFixpoint Fs) ≤ acStep (toSetFam Fs) (toAbs (acFixpoint Fs))
    unfold toSetFam
    rw [← toAbs_acStepF, acFixpoint_isFixedPt]
  · calc OrderHom.gfp (acStepHom (toSetFam Fs))
        ≤ (acStep (toSetFam Fs))^[k * Fintype.card V] (⊤ : Abs V k) :=
          gfp_le_acStep_iterate (toSetFam Fs) (k * Fintype.card V)
      _ = toAbs (acFixpoint Fs) := by
          unfold acFixpoint
          rw [toAbs_acIterate, toAbs_topF]

/-- **Kleene greatest-fixpoint membership bridge (`dedRunF_mem_iff`)**:
value `v` survives at cell `i` in the executable fixpoint `acFixpoint Fs`
iff `v` belongs to cell `i` of the `Set`-side Knaster–Tarski greatest fixed point
`OrderHom.gfp (acStepHom (toSetFam Fs))`. -/
theorem dedRunF_mem_iff (Fs : List (Finset (Fin k → V))) (i : Fin k) (v : V) :
    v ∈ acFixpoint Fs i ↔ v ∈ (OrderHom.gfp (acStepHom (toSetFam Fs))) i := by
  rw [← mem_toAbs, toAbs_acFixpoint_eq_gfp]

/-- **Classifier completeness/soundness bridge**: `acSolves? Fs = true` iff
the `Set`-side Knaster–Tarski greatest fixed point is a solved singleton grid. -/
theorem acSolves?_eq_true_iff_gfp_solved (Fs : List (Finset (Fin k → V))) :
    acSolves? Fs = true ↔
      ∃ s : Str V k, Solved (OrderHom.gfp (acStepHom (toSetFam Fs))) s := by
  unfold acSolves? isSolvedF
  rw [decide_eq_true_iff]
  constructor
  · intro hcard
    have hex : ∀ i : Fin k, ∃ v : V, acFixpoint Fs i = {v} :=
      fun i => Finset.card_eq_one.mp (hcard i)
    refine ⟨fun i => (hex i).choose, ?_⟩
    intro i
    rw [← toAbs_acFixpoint_eq_gfp]
    change (↑(acFixpoint Fs i) : Set V) = {(hex i).choose}
    conv_lhs => rw [(hex i).choose_spec]
    simp
  · rintro ⟨s, hs⟩ i
    rw [Finset.card_eq_one]
    refine ⟨s i, ?_⟩
    ext v
    rw [dedRunF_mem_iff, hs i, Set.mem_singleton_iff, Finset.mem_singleton]

/-! ## 5.  The two concrete CSPs and the `#eval` classifier — RUNNABLE.

We instantiate the classifier on the *same two systems* `LDTCompleteness` proves about,
over `V = Bool`:

* **the chain** `{x₀ = false, x₀ = x₁}` — width-1, proved SOLVED (`acStep_chain_solves`);
* **the XOR system** `{x = y, y = z, x⊕y⊕z = 0}` — affine, proved STUCK / ABSTAINED
  (`acStep_xor_abstains`).

Each constraint is given as the explicit `Finset` of its allowed `Bool`-tuples, built
by filtering `Finset.univ` of `Fin k → Bool`.  `#eval acSolves? chainF` should print
`true`; `#eval acSolves? xorF` should print `false` — matching the proven theory. -/

/-- All `Bool`-assignments to `k` cells (the tuple universe), as a `Finset`. -/
def allTuples (k : ℕ) : Finset (Fin k → Bool) := Finset.univ

/-- The chain constraint `x₀ = false`, as the `Finset` of allowed 2-tuples. -/
def cU0F : Finset (Fin 2 → Bool) := (allTuples 2).filter (fun t => t 0 = false)
/-- The chain constraint `x₀ = x₁`, as the `Finset` of allowed 2-tuples. -/
def cE01F : Finset (Fin 2 → Bool) := (allTuples 2).filter (fun t => t 0 = t 1)

/-- **The chain CSP** `{x₀ = false, x₀ = x₁}` (width-1 / kind-0), as a `List` of
allowed-tuple `Finset`s — the computable analogue of `chainCs`. -/
def chainF : List (Finset (Fin 2 → Bool)) := [cU0F, cE01F]

/-- The XOR constraint `x = y` (cells 0,1 of three), as allowed 3-tuples. -/
def xC1F : Finset (Fin 3 → Bool) := (allTuples 3).filter (fun t => t 0 = t 1)
/-- The XOR constraint `y = z` (cells 1,2), as allowed 3-tuples. -/
def xC2F : Finset (Fin 3 → Bool) := (allTuples 3).filter (fun t => t 1 = t 2)
/-- The XOR constraint `x ⊕ y ⊕ z = 0` (even parity), as allowed 3-tuples. -/
def xC3F : Finset (Fin 3 → Bool) :=
  (allTuples 3).filter (fun t => xor (xor (t 0) (t 1)) (t 2) = false)

/-- **The XOR CSP** `{x = y, y = z, x⊕y⊕z = 0}` (affine / kind-2), as a `List` of
allowed-tuple `Finset`s — the computable analogue of `xorCs`. -/
def xorF : List (Finset (Fin 3 → Bool)) := [xC1F, xC2F, xC3F]

-- ─────────────────────────────────────────────────────────────────────────────
-- The computable kind-discriminator, RUN.  Outputs must match the proven facts:
--   chain  →  true   (matches `acStep_chain_solves`)
--   XOR    →  false  (matches `acStep_xor_abstains`)
-- ─────────────────────────────────────────────────────────────────────────────

-- The chain is solved by AC deduction (computed):

-- The XOR system is not solved — AC deduction abstains (computed):

-- Finer-grained executable views (the fixpoint domains themselves), for inspection:

-- The chain's AC fixpoint pins (false, false) — each cell a singleton:
                              -- expected: [[false], [false]]

-- The XOR system's AC fixpoint is still the full grid — both values live in every
-- cell: the global parity coupling is invisible to per-cell, per-constraint reasoning:
                              -- expected: [[false, true], [false, true], [false, true]]

/-! ## 6.  The classifier's verdicts, proved.

The `#eval`s above *run* the classifier; these theorems *prove* the same `Bool`
outputs by `decide`.  Because the memoized `acIterate` makes the fixpoint computation
linear (not exponential), `decide` reduces them in well under a second — so the
executable verdicts are machine-checked, **axiom-clean** facts (no `native_decide`),
agreeing with the independently-proven `Set`-side theorems `acStep_chain_solves` /
`acStep_xor_abstains`. -/

set_option maxRecDepth 100000 in
/-- **The classifier solves the chain**: `acSolves? chainF = true`, matching the
`Set`-side `acStep_chain_solves`.  The memoized fixpoint is nested deeper than the default
recursion ceiling, which is raised for this reduction only. -/
theorem acSolves_chain : acSolves? chainF = true := by decide

set_option maxRecDepth 100000 in
/-- **The classifier abstains on XOR**: `acSolves? xorF = false`, matching the
`Set`-side `acStep_xor_abstains`. -/
theorem acSolves_xor : acSolves? xorF = false := by decide

/-- **AC abstains on XOR at the fixed point, not just at the first step**: the greatest
fixed point of `acStep xorCs` is `⊤`, so no number of arc-consistency rounds narrows any
cell. -/
theorem acStepHom_gfp_xor_eq_top : OrderHom.gfp (acStepHom xorCs) = (⊤ : Abs Bool 3) :=
  le_antisymm le_top (OrderHom.le_gfp _ (le_of_eq acStep_xor_stuck.symm))

/-! ### Arc consistency is complete for semilattice CSPs -/

omit [DecidableEq V] [Fintype V] in
/-- Every solution survives in the greatest fixed point of arc consistency. -/
theorem famCons_subset_gamma_gfp_acStep (Cs : Set (Set (Str V k))) :
    famCons Cs ⊆ gamma (OrderHom.gfp (acStepHom Cs)) := by
  rw [← alpha_gc_gamma.le_iff_le]
  apply OrderHom.le_gfp
  intro i v hv
  obtain ⟨s, hs, rfl⟩ := mem_alpha.mp hv
  exact ⟨hv, fun C hC => ⟨s, hs C hC, fun j => mem_alpha.mpr ⟨s, hs, rfl⟩, rfl⟩⟩

omit [DecidableEq V] [Fintype V] in
/-- **Width-1 completeness for semilattice CSPs.**  If `min` is a polymorphism of `Cs`,
then on at least one cell the instance is satisfiable exactly when no cell of the
arc-consistency fixed point is empty, and in that case the string of cell minima of the
fixed point is a solution.  Arc consistency decides the instance and reads off a
witness; `acStep_xor_abstains` shows the hypothesis cannot be dropped. -/
theorem semilattice_sat_iff_gfp_cells_nonempty [LinearOrder V] [WellFoundedLT V]
    (hk : 0 < k) (Cs : Set (Set (Str V k)))
    (hpoly : IsPolymorphism Cs 2 (fun v => min (v 0) (v 1))) :
    ((famCons Cs).Nonempty ↔ ∀ i, (OrderHom.gfp (acStepHom Cs) i).Nonempty)
    ∧ ∀ hne : ∀ i, (OrderHom.gfp (acStepHom Cs) i).Nonempty,
        minString (OrderHom.gfp (acStepHom Cs)) hne ∈ famCons Cs := by
  have hsol : ∀ hne : ∀ i, (OrderHom.gfp (acStepHom Cs) i).Nonempty,
      minString (OrderHom.gfp (acStepHom Cs)) hne ∈ famCons Cs := fun hne =>
    minString_mem_famCons_of_arcConsistent hk Cs hpoly _
      (le_of_eq (OrderHom.map_gfp (acStepHom Cs)).symm) hne
  refine ⟨⟨?_, fun hne => ⟨_, hsol hne⟩⟩, hsol⟩
  rintro ⟨s, hs⟩ i
  exact ⟨s i, famCons_subset_gamma_gfp_acStep Cs hs i⟩

/-- The chain family is closed under `min`, so the theorem above applies to it: its
arc-consistency fixed point has non-empty cells and their minima solve the chain. -/
theorem chain_min_polymorphism : IsPolymorphism chainCs 2 (fun v => min (v 0) (v 1)) := by
  have h : (fun v : Fin 2 → Bool => min (v 0) (v 1)) = boolMeet := by
    funext v
    cases h0 : v 0 <;> cases h1 : v 1 <;> simp [boolMeet, h0, h1]
  rw [h]; exact chain_semilattice

/-- **The discriminator, end to end (computable side).**  One executable operator
returns `true` on the width-1 chain and `false` on the affine XOR system — the
runnable, machine-checked mirror of `LDTCompleteness.ac_kind_discriminates`. -/
theorem acSolves_kind_discriminates :
    acSolves? chainF = true ∧ acSolves? xorF = false :=
  ⟨acSolves_chain, acSolves_xor⟩

/-! ## 7.  End-of-file inventory.

**BUILT (all computable; `#eval`-able):**
  * §1 — `AbsF` (computable abstract state `Fin k → Finset V`), `topF` (full grid).
  * §2 — `consistentTuple`, `supports` (decidable support test), **`acStepF`** (one
    executable arc-consistency step) + `mem_acStepF`, `acStepF_reductive`.
  * §3 — `acIterate`, **`acFixpoint`** (iterate to lattice height `k * card V`),
    `isSolvedF`, **`acSolves?`** (the `Bool` kind-discriminator).
  * §4 — `toAbs` (coercion), `supports_iff_setSupport`, and the **bridge**
    `acStepF_mem_iff` : `v ∈ acStepF Fs a i ↔ v ∈ acStep {↑C | C∈Fs} (toAbs a) i`
    (PROVED — the executable step *is* `acStep`, computed), with corollary
    `toAbs_acStepF`.
  * §5 — the two concrete CSPs `chainF`, `xorF` (allowed-tuple `Finset`s) and the
    **`#eval` demonstrations**: `acSolves? chainF` ⇒ `true`, `acSolves? xorF` ⇒ `false`.
  * §6 — **`acSolves_chain`** (`= true`), **`acSolves_xor`** (`= false`),
    `acSolves_kind_discriminates` — the executable verdicts, **proved by `decide`**
    (fast and axiom-clean thanks to the memoized `acIterate`), matching the `Set`-side
    `acStep_chain_solves` / `acStep_xor_abstains`.  **`acStepHom_gfp_xor_eq_top`**:
    the greatest fixed point of `acStep xorCs` is `⊤`, so the abstention on XOR holds
    at the fixed point and not only after one step.

  * §7 — **Full Kleene/Knaster–Tarski fixpoint bridge**: `toAbs_acIterate`,
    `acIterate_mem_iff`, `acFixpoint_isFixedPt`, `toAbs_acFixpoint_eq_gfp`,
    **`dedRunF_mem_iff`** (`v ∈ acFixpoint Fs i ↔ v ∈ OrderHom.gfp (acStepHom (toSetFam Fs)) i`),
    and **`acSolves?_eq_true_iff_gfp_solved`**.  Every `#eval` verdict from
    `acSolves?` is therefore machine-checked to coincide with the exact
    `Set`-level greatest fixed point of `acStep`.
  * Generality: the classifier and full fixpoint bridge are completely general
    in `(V, k, Fs)` (any `DecidableEq` `Fintype` vocabulary, any allowed-tuple
    `Finset` CSP); only the two `#eval` demonstrations are specialised to `Bool`
    to mirror `LDTCompleteness`.
-/

end LatticeDeduction
end Integrations
end Graphplay
