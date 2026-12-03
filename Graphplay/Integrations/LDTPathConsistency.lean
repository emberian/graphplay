/-
# Graphplay.Integrations.LDTPathConsistency — the pair-network domain: relational
composition and pairwise generalized arc consistency

`LDTCompleteness` proved that generalized arc consistency (`acStep`) on the per-cell
projection lattice `Abs = Fin k → Set V` is sound yet abstains on the 3-cell XOR
system `xorCs` (`acStep_xor_sound_but_abstains`).  `LDTHierarchy` isolated the
expressiveness obstruction on the 2-cell equality atom (`pair_strictly_richer_than_cell`).
This module develops the next abstract domain, one binary relation per pair of cells,
and separates two propagators on it.

1. **The pair-network abstract domain (`PairNet V k`)**:
   `PairNet V k := Fin k → Fin k → Set (V × V)` with pointwise inclusion, concretisation
   `gammaNet`, abstraction `alphaNet`, and the Galois connection
   `pairNet_gc : GaloisConnection alphaNet gammaNet`.
2. **Two propagators**:
   - `pairCompStep R i j := R i j ∩ ⋂ m, relComp (R i m) (R m j)` is **path consistency**
     in the sense of Montanari and Mackworth: pure relational composition of binary
     relations.  It is reductive, monotone, and exact on concretisations
     (`gammaNet (pairCompStep R) = gammaNet R`).  It sees a constraint system only through
     its binary projections `projNet Cs i j = ⋂ C ∈ Cs, alphaNet C i j`.
   - `pairGACStep Cs R` is **pairwise generalized arc consistency (GAC on the pair
     domain)**: a pair `p` survives at `(i, j)` only if every constraint `C ∈ Cs` has a
     supporting tuple `t ∈ C ∩ gammaNet R` with `(t i, t j) = p`, together with the
     composition test.  The support test consults each constraint at its full arity, so
     it is strictly stronger than path consistency and is a local test only when
     constraint arity is small relative to `k`.  It is reductive, monotone,
     certificate-sound, and gfp-sound (`pairGACStep_gfp_sound`).
3. **The 3-cell XOR system `xorCs = {x₀ = x₁, x₁ = x₂, x₀ ⊕ x₁ ⊕ x₂ = 0}`**:
   - `binaryPC_abstains_on_xor_where_pairGAC_solves`: every binary projection of the
     ternary parity constraint is `univ` (`alphaNet_xC3_eq_univ`), so path consistency
     on the binary projections stabilises after one step at the equality network
     `eqNet` and never leaves it (`pairCompStep_iterate_projNet_xorCs`).  `eqNet` still
     admits the non-solution `(true, true, true)` and no window is a singleton: path
     consistency abstains.
   - `pairGAC_solves_xor_where_ac_abstains`: two steps of `pairGACStep` from `⊤` reach
     the unique solution `(false, false, false)`.  Here the arity of the parity
     constraint equals the number of cells, so the second-step support test for `xC3`
     is a query against the whole system; the theorem separates the two propagators on
     this instance and makes no bounded-width claim for parity systems.
4. **Binary XOR systems**:
   - `pairCompStep_xorBinInit_solves`, `pairGACStep_xorBinCs_solves`: on the anchored
     system `{x₀ ⊕ x₁ = 1, x₁ ⊕ x₂ = 1, x₀ ⊕ x₂ = 0, x₀ = 0}`, path consistency solves
     the binary network `xorBinInit` in 2 steps (step 1 pins the pairs through the
     anchor, step 2 composes them), and `pairGACStep` solves the system from `⊤` in 2
     steps, both reaching `![false, true, false]`.
   - `pairComp_refutes_unsat_xor3_where_ac_stuck`: on the odd cycle
     `{x₀ ⊕ x₁ = 1, x₁ ⊕ x₂ = 1, x₀ ⊕ x₂ = 1}`, `acStep` is stuck at `⊤`, while
     `pairGACStep` empties the `(0, 2)` window in 2 steps from `⊤` and `pairCompStep`
     empties it in 1 step on the binary network `xorUnsatInit ⊇ famCons xorUnsatCs`.
     Unsatisfiability `famCons xorUnsatCs = ∅` is derived from the empty window through
     `netConflict_unsat` and iterate soundness.
-/

import Graphplay.Integrations.LDTHierarchy
import Mathlib.Order.FixedPoints

namespace Graphplay
namespace Integrations
namespace LatticeDeduction

open Set

variable {V : Type} {k : ℕ}

/-! ## 1. The Relational Pair-Network Abstract Domain `PairNet V k` -/

/-- The **pair-network abstract domain** on `k` cells over vocabulary `V`:
for every ordered pair of cells `(i, j)`, a candidate binary relation `R i j ⊆ V × V`.
Ordered pointwise (`CompleteLattice` via `Pi ∘ Pi ∘ Set`). -/
abbrev PairNet (V : Type) (k : ℕ) : Type := Fin k → Fin k → Set (V × V)

/-- **Pair-network concretisation**: strings whose every cell pair `(s i, s j)`
lies in the live binary relation `R i j`. -/
def gammaNet (R : PairNet V k) : Set (Str V k) :=
  {s | ∀ i j : Fin k, (s i, s j) ∈ R i j}

/-- **Pair-network abstraction**: for every pair of cells `(i, j)`, the set of
value pairs realised by some string in `S`. -/
def alphaNet (S : Set (Str V k)) : PairNet V k :=
  fun i j => (fun s => (s i, s j)) '' S

@[simp] theorem mem_gammaNet {R : PairNet V k} {s : Str V k} :
    s ∈ gammaNet R ↔ ∀ i j : Fin k, (s i, s j) ∈ R i j := Iff.rfl

@[simp] theorem mem_alphaNet {S : Set (Str V k)} {i j : Fin k} {p : V × V} :
    p ∈ alphaNet S i j ↔ ∃ s ∈ S, (s i, s j) = p := by
  simp only [alphaNet, Set.mem_image]

/-- **The pair-network Galois connection `α_net ⊣ γ_net`**. -/
theorem pairNet_gc : GaloisConnection (alphaNet (V := V) (k := k)) gammaNet := by
  intro S R
  constructor
  · intro h s hs i j
    exact h i j ⟨s, hs, rfl⟩
  · intro h i j
    rintro p ⟨s, hs, rfl⟩
    exact h hs i j

theorem gammaNet_mono : Monotone (gammaNet (V := V) (k := k)) := pairNet_gc.monotone_u
theorem alphaNet_mono : Monotone (alphaNet (V := V) (k := k)) := pairNet_gc.monotone_l

theorem subset_gammaNet_alphaNet (S : Set (Str V k)) : S ⊆ gammaNet (alphaNet S) :=
  pairNet_gc.le_u_l S

theorem alphaNet_gammaNet_le (R : PairNet V k) : alphaNet (gammaNet R) ≤ R :=
  pairNet_gc.l_u_le R

@[simp] theorem gammaNet_top : gammaNet (⊤ : PairNet V k) = (univ : Set (Str V k)) := by
  ext s; simp [gammaNet]

/-- A pair-network state is **solved** at string `s` when every cell pair `(i, j)`
is narrowed to the singleton `{(s i, s j)}`. -/
def NetSolved (R : PairNet V k) (s : Str V k) : Prop :=
  ∀ i j : Fin k, R i j = {(s i, s j)}

/-- A solved pair-network concretises to the unique string it pins (for `0 < k`). -/
theorem gammaNet_solved (hk : 0 < k) {R : PairNet V k} {s : Str V k}
    (h : NetSolved R s) : gammaNet R = {s} := by
  ext t
  simp only [mem_gammaNet, Set.mem_singleton_iff]
  constructor
  · intro ht
    funext i
    have hi := ht i ⟨0, hk⟩
    rw [h i ⟨0, hk⟩, Set.mem_singleton_iff, Prod.ext_iff] at hi
    exact hi.1
  · rintro rfl i j
    rw [h i j]
    exact Set.mem_singleton _

/-- Any empty binary relation `R i j = ∅` collapses `gammaNet R` to `∅`. -/
theorem gammaNet_eq_empty_of_pair_empty {R : PairNet V k} {i j : Fin k}
    (h : R i j = ∅) : gammaNet R = (∅ : Set (Str V k)) := by
  ext s
  simp only [mem_gammaNet, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨i, j, by rw [h]; exact Set.notMem_empty _⟩

/-- **Sound refutation on `PairNet`**: under solution preservation `cons ⊆ γ_net R`,
an empty binary window certifies `cons = ∅`. -/
theorem netConflict_unsat (cons : Set (Str V k)) {R : PairNet V k}
    (hgood : cons ⊆ gammaNet R) (hconf : ∃ i j, R i j = ∅) :
    cons = (∅ : Set (Str V k)) := by
  obtain ⟨i, j, hij⟩ := hconf
  rw [gammaNet_eq_empty_of_pair_empty hij] at hgood
  exact Set.subset_empty_iff.mp hgood

/-- **Solved correctness on `PairNet`**: under `cons ⊆ γ_net R`, a solved state on a
satisfiable instance pins the exact unique solution `cons = {s}`. -/
theorem netSolved_correct (hk : 0 < k) (cons : Set (Str V k)) {R : PairNet V k}
    {s : Str V k} (hgood : cons ⊆ gammaNet R) (hsolved : NetSolved R s)
    (hsat : cons.Nonempty) : cons = {s} := by
  rw [gammaNet_solved hk hsolved] at hgood
  apply Set.Subset.antisymm hgood
  obtain ⟨c, hc⟩ := hsat
  have hcs : c = s := hgood hc
  exact hcs ▸ Set.singleton_subset_iff.mpr hc

/-! ## 2. Path Consistency (`pairCompStep`) and Pairwise GAC (`pairGACStep`) -/

/-- **Relational composition** `A ∘ B` on `Set (V × V)`:
`(u, v) ∈ relComp A B ↔ ∃ w, (u, w) ∈ A ∧ (w, v) ∈ B`. -/
def relComp (A B : Set (V × V)) : Set (V × V) :=
  {p | ∃ w : V, (p.1, w) ∈ A ∧ (w, p.2) ∈ B}

@[simp] theorem mem_relComp {A B : Set (V × V)} {p : V × V} :
    p ∈ relComp A B ↔ ∃ w : V, (p.1, w) ∈ A ∧ (w, p.2) ∈ B := Iff.rfl

theorem relComp_mono {A₁ A₂ B₁ B₂ : Set (V × V)} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    relComp A₁ B₁ ⊆ relComp A₂ B₂ := by
  rintro p ⟨w, h1, h2⟩
  exact ⟨w, hA h1, hB h2⟩

/-- **Pure relational path-consistency step** (Montanari / Mackworth triangle composition):
`R_{ij} ← R_{ij} ∩ ⋂_m (R_{im} ∘ R_{mj})`. -/
def pairCompStep (R : PairNet V k) : PairNet V k :=
  fun i j => R i j ∩ ⋂ m : Fin k, relComp (R i m) (R m j)

@[simp] theorem mem_pairCompStep {R : PairNet V k} {i j : Fin k} {p : V × V} :
    p ∈ pairCompStep R i j ↔
      p ∈ R i j ∧ ∀ m : Fin k, ∃ w : V, (p.1, w) ∈ R i m ∧ (w, p.2) ∈ R m j := by
  simp [pairCompStep, relComp]

/-- `pairCompStep` is reductive (`pairCompStep R ≤ R`). -/
theorem pairCompStep_reductive (R : PairNet V k) : pairCompStep R ≤ R := by
  intro i j p hp
  exact hp.1

/-- `pairCompStep` is monotone. -/
theorem pairCompStep_mono : Monotone (pairCompStep (V := V) (k := k)) := by
  intro R₁ R₂ hle i j p hp
  rw [mem_pairCompStep] at hp ⊢
  refine ⟨hle i j hp.1, fun m => ?_⟩
  obtain ⟨w, h1, h2⟩ := hp.2 m
  exact ⟨w, hle i m h1, hle m j h2⟩

/-- **Soundness of pure relational composition**: `pairCompStep` preserves every
concrete string in `gammaNet R` (witnessed at triangle midpoint `w := s m`). -/
theorem pairCompStep_sound (R : PairNet V k) : gammaNet R ⊆ gammaNet (pairCompStep R) := by
  intro s hs i j
  rw [mem_pairCompStep]
  exact ⟨hs i j, fun m => ⟨s m, hs i m, hs m j⟩⟩

/-- Pure relational path consistency leaves the concrete solution set invariant. -/
theorem gammaNet_pairCompStep (R : PairNet V k) :
    gammaNet (pairCompStep R) = gammaNet R :=
  Set.Subset.antisymm (gammaNet_mono (pairCompStep_reductive R)) (pairCompStep_sound R)

/-- **Pairwise generalized arc consistency** (GAC on the pair domain): `p` survives at
`(i, j)` when every constraint `C ∈ Cs` has a supporting tuple `t ∈ C ∩ gammaNet R` with
`(t i, t j) = p`, and `p` passes the composition test of `pairCompStep`.  The support
clause reads each constraint at its full arity; this is what distinguishes the step from
path consistency, which only composes binary relations. -/
def pairGACStep (Cs : Set (Set (Str V k))) (R : PairNet V k) : PairNet V k :=
  fun i j =>
    {p | p ∈ R i j
      ∧ (∀ C ∈ Cs, ∃ t ∈ C, t ∈ gammaNet R ∧ (t i, t j) = p)
      ∧ (∀ m : Fin k, p ∈ relComp (R i m) (R m j))}

@[simp] theorem mem_pairGACStep {Cs : Set (Set (Str V k))} {R : PairNet V k}
    {i j : Fin k} {p : V × V} :
    p ∈ pairGACStep Cs R i j ↔
      p ∈ R i j
      ∧ (∀ C ∈ Cs, ∃ t ∈ C, t ∈ gammaNet R ∧ (t i, t j) = p)
      ∧ (∀ m : Fin k, ∃ w : V, (p.1, w) ∈ R i m ∧ (w, p.2) ∈ R m j) := Iff.rfl

/-- `pairGACStep` is reductive. -/
theorem pairGACStep_reductive (Cs : Set (Set (Str V k))) (R : PairNet V k) :
    pairGACStep Cs R ≤ R := by
  intro i j p hp
  exact hp.1

/-- `pairGACStep` is monotone on `PairNet V k`. -/
theorem pairGACStep_mono (Cs : Set (Set (Str V k))) : Monotone (pairGACStep Cs) := by
  intro R₁ R₂ hle i j p hp
  refine ⟨hle i j hp.1, ?_, ?_⟩
  · intro C hC
    obtain ⟨t, htC, htR₁, htp⟩ := hp.2.1 C hC
    exact ⟨t, htC, gammaNet_mono hle htR₁, htp⟩
  · intro m
    obtain ⟨w, h1, h2⟩ := hp.2.2 m
    exact ⟨w, hle i m h1, hle m j h2⟩

/-- Bundled monotone `OrderHom` for Knaster–Tarski greatest-fixpoint reasoning. -/
def pairGACStepHom (Cs : Set (Set (Str V k))) : PairNet V k →o PairNet V k where
  toFun := pairGACStep Cs
  monotone' := pairGACStep_mono Cs

/-- **`pairGACStep` is certificate-sound**: every pair removed from `R i j` is
impossible for every solution in `famCons Cs ∩ gammaNet R`. -/
theorem pairGACStep_sound (Cs : Set (Set (Str V k))) (R : PairNet V k) :
    famCons Cs ∩ gammaNet R ⊆ gammaNet (pairGACStep Cs R) := by
  rintro s ⟨hcons, hR⟩ i j
  exact ⟨hR i j, fun C hC => ⟨s, hcons C hC, hR, rfl⟩, fun m => ⟨s m, hR i m, hR m j⟩⟩

/-- **Iterate soundness**: every finite Kleene iterate from `⊤` admits all solutions. -/
theorem pairGACStep_iterate_sound (Cs : Set (Set (Str V k))) (n : ℕ) :
    famCons Cs ⊆ gammaNet ((pairGACStep Cs)^[n] (⊤ : PairNet V k)) := by
  induction n with
  | zero => simp [gammaNet_top]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro s hs
    exact pairGACStep_sound Cs _ ⟨hs, ih hs⟩

/-- **Knaster–Tarski gfp soundness**: the greatest fixed point of `pairGACStepHom Cs`
admits every true solution of `Cs`. -/
theorem pairGACStep_gfp_sound (Cs : Set (Set (Str V k))) :
    famCons Cs ⊆ gammaNet (OrderHom.gfp (pairGACStepHom Cs)) := by
  rw [← pairNet_gc.le_iff_le]
  apply OrderHom.le_gfp
  show alphaNet (famCons Cs) ≤ pairGACStep Cs (alphaNet (famCons Cs))
  intro i j p hp
  rw [mem_alphaNet] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  have hsγ : s ∈ gammaNet (alphaNet (famCons Cs)) := subset_gammaNet_alphaNet _ hs
  exact pairGACStep_sound Cs (alphaNet (famCons Cs)) ⟨hs, hsγ⟩ i j

/-- Iterates of `pairCompStep` are reductive. -/
theorem pairCompStep_iterate_le (R : PairNet V k) (n : ℕ) : (pairCompStep)^[n] R ≤ R := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (pairCompStep_reductive _).trans ih

/-- The **binary-projection network** of a constraint system: at `(i, j)`, the pairs
realised at those two cells by every constraint separately.  This is all that path
consistency can read from constraints of higher arity. -/
def projNet (Cs : Set (Set (Str V k))) : PairNet V k :=
  fun i j => ⋂ C ∈ Cs, alphaNet C i j

theorem mem_projNet {Cs : Set (Set (Str V k))} {i j : Fin k} {p : V × V} :
    p ∈ projNet Cs i j ↔ ∀ C ∈ Cs, ∃ t ∈ C, (t i, t j) = p := by
  simp only [projNet, Set.mem_iInter, mem_alphaNet]

/-- Every solution lies in the concretisation of the binary-projection network. -/
theorem projNet_sound (Cs : Set (Set (Str V k))) : famCons Cs ⊆ gammaNet (projNet Cs) := by
  intro s hs i j
  rw [mem_projNet]
  exact fun C hC => ⟨s, hs C hC, rfl⟩

/-- The first pairwise-GAC step from `⊤` already refines the binary-projection network. -/
theorem pairGACStep_top_le_projNet (Cs : Set (Set (Str V k))) :
    pairGACStep Cs (⊤ : PairNet V k) ≤ projNet Cs := by
  intro i j p hp
  rw [mem_projNet]
  intro C hC
  obtain ⟨t, htC, _, htp⟩ := hp.2.1 C hC
  exact ⟨t, htC, htp⟩

/-! ## 3. The 3-cell XOR system `xorCs`: pairwise GAC solves, path consistency abstains -/

/-- Step 1 of `pairGACStep` on `LDTCompleteness.xorCs` captures both equality
constraints `x₀ = x₁` and `x₁ = x₂` in the pair network. -/
theorem pairGACStep_xor_step1_edges :
    (∀ p : Bool × Bool, p ∈ pairGACStep xorCs (⊤ : PairNet Bool 3) 0 1 → p.1 = p.2)
    ∧ (∀ p : Bool × Bool, p ∈ pairGACStep xorCs (⊤ : PairNet Bool 3) 1 2 → p.1 = p.2) := by
  constructor
  · intro p hp
    obtain ⟨t, htC1, _, htp⟩ := hp.2.1 xC1 (by simp [xorCs])
    have ht01 : t 0 = t 1 := htC1
    have hp0 : t 0 = p.1 := congrArg Prod.fst htp
    have hp1 : t 1 = p.2 := congrArg Prod.snd htp
    rw [← hp0, ← hp1, ht01]
  · intro p hp
    obtain ⟨t, htC2, _, htp⟩ := hp.2.1 xC2 (by simp [xorCs])
    have ht12 : t 1 = t 2 := htC2
    have hp1 : t 1 = p.1 := congrArg Prod.fst htp
    have hp2 : t 2 = p.2 := congrArg Prod.snd htp
    rw [← hp1, ← hp2, ht12]

/-- **Step 2 of `pairGACStep` solves `LDTCompleteness.xorCs` completely**:
starting from `⊤`, two rounds narrow every pair `(i, j)` to `{(false, false)}`,
pinning the exact unique concrete solution `(false, false, false)`. -/
theorem pairGACStep_xor_step2 :
    (pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3) = fun _ _ => {(false, false)} := by
  have hsol : (fun _ : Fin 3 => false) ∈ famCons xorCs := by
    rw [xor_unique]; rfl
  have hgood2 : (fun _ : Fin 3 => false) ∈ gammaNet ((pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3)) :=
    pairGACStep_iterate_sound xorCs 2 hsol
  funext i j
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    change p ∈ pairGACStep xorCs (pairGACStep xorCs (⊤ : PairNet Bool 3)) i j at hp
    obtain ⟨t, htC3, htR1, htp⟩ := hp.2.1 xC3 (by simp [xorCs])
    have h01 : t 0 = t 1 := pairGACStep_xor_step1_edges.1 (t 0, t 1) (htR1 0 1)
    have h12 : t 1 = t 2 := pairGACStep_xor_step1_edges.2 (t 1, t 2) (htR1 1 2)
    have ht_mem : t ∈ famCons xorCs := by
      intro C hC
      simp only [xorCs, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
      rcases hC with rfl | rfl | rfl
      · exact h01
      · exact h12
      · exact htC3
    rw [xor_unique, Set.mem_singleton_iff] at ht_mem
    subst ht_mem
    exact htp.symm
  · rintro rfl
    exact hgood2 i j

/-- **Pairwise GAC solves the 3-cell XOR system on which single-cell AC abstains**:
1. single-cell arc consistency is sound yet abstains at `⊤` (`acStep_xor_sound_but_abstains`);
2. pairwise GAC reaches the unique solution `(false, false, false)` in 2 steps from `⊤`. -/
theorem pairGAC_solves_xor_where_ac_abstains :
    Abstains (famCons xorCs) (acStep xorCs)
    ∧ NetSolved ((pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3)) (fun _ => false)
    ∧ gammaNet ((pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3)) = {fun _ => false}
    ∧ famCons xorCs = {fun _ => false} := by
  have hsol : NetSolved ((pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3)) (fun _ => false) := by
    intro i j
    rw [pairGACStep_xor_step2]
  exact ⟨acStep_xor_abstains, hsol, gammaNet_solved (by decide) hsol, xor_unique⟩

/-! ### Path consistency on the binary projections of `xorCs` abstains -/

/-- Every binary projection of the ternary parity constraint `x₀ ⊕ x₁ ⊕ x₂ = 0` onto two
distinct cells is the full relation: the third cell absorbs the parity. -/
theorem alphaNet_xC3_eq_univ {i j : Fin 3} (hij : i ≠ j) :
    alphaNet xC3 i j = (Set.univ : Set (Bool × Bool)) := by
  ext ⟨u, v⟩
  simp only [mem_alphaNet, Set.mem_univ, iff_true]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact ⟨![u, v, xor u v], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact ⟨![u, xor u v, v], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact ⟨![v, u, xor u v], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact absurd rfl hij
  · exact ⟨![xor u v, u, v], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact ⟨![v, xor u v, u], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact ⟨![xor u v, v, u], by cases u <;> cases v <;> simp [xC3], rfl⟩
  · exact absurd rfl hij

/-- The **equality network** on three Boolean cells: every window is `{(f, f), (t, t)}`. -/
def eqNet : PairNet Bool 3 := fun _ _ => {p | p.1 = p.2}

/-- The equality network is a fixed point of path consistency. -/
theorem pairCompStep_eqNet : pairCompStep eqNet = eqNet := by
  funext i j
  ext ⟨u, v⟩
  rw [mem_pairCompStep]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ => ⟨u, rfl, h⟩⟩⟩

/-- Both diagonal pairs survive in every binary projection of `xorCs`. -/
theorem eqNet_le_projNet_xorCs : eqNet ≤ projNet xorCs := by
  rintro i j ⟨u, v⟩ (huv : u = v)
  subst huv
  rw [mem_projNet]
  intro C hC
  simp only [xorCs, Set.mem_insert_iff, Set.mem_singleton_iff] at hC
  rcases hC with rfl | rfl | rfl
  · exact ⟨fun _ => u, by simp [xC1], rfl⟩
  · exact ⟨fun _ => u, by simp [xC2], rfl⟩
  · by_cases hij : i = j
    · subst hij
      fin_cases i
      · exact ⟨![u, u, false], by cases u <;> simp [xC3], rfl⟩
      · exact ⟨![u, u, false], by cases u <;> simp [xC3], rfl⟩
      · exact ⟨![u, false, u], by cases u <;> simp [xC3], rfl⟩
    · have h : (u, u) ∈ alphaNet xC3 i j := by
        rw [alphaNet_xC3_eq_univ hij]; exact Set.mem_univ _
      exact mem_alphaNet.mp h

/-- One step of path consistency on the binary projections of `xorCs` lands inside the
equality network: `x₀ = x₁` and `x₁ = x₂` compose to `x₀ = x₂`. -/
theorem pairCompStep_projNet_xorCs_le : pairCompStep (projNet xorCs) ≤ eqNet := by
  have hC1 : xC1 ∈ xorCs := by simp [xorCs]
  have hC2 : xC2 ∈ xorCs := by simp [xorCs]
  have hdiag : ∀ (i : Fin 3) (p : Bool × Bool), p ∈ projNet xorCs i i → p.1 = p.2 := by
    intro i p hp
    obtain ⟨t, _, htp⟩ := mem_projNet.mp hp xC1 hC1
    rw [← htp]
  have h01 : ∀ p : Bool × Bool, p ∈ projNet xorCs 0 1 → p.1 = p.2 := by
    intro p hp
    obtain ⟨t, ht, htp⟩ := mem_projNet.mp hp xC1 hC1
    have h : t 0 = t 1 := ht
    rw [← htp]; exact h
  have h10 : ∀ p : Bool × Bool, p ∈ projNet xorCs 1 0 → p.1 = p.2 := by
    intro p hp
    obtain ⟨t, ht, htp⟩ := mem_projNet.mp hp xC1 hC1
    have h : t 0 = t 1 := ht
    rw [← htp]; exact h.symm
  have h12 : ∀ p : Bool × Bool, p ∈ projNet xorCs 1 2 → p.1 = p.2 := by
    intro p hp
    obtain ⟨t, ht, htp⟩ := mem_projNet.mp hp xC2 hC2
    have h : t 1 = t 2 := ht
    rw [← htp]; exact h
  have h21 : ∀ p : Bool × Bool, p ∈ projNet xorCs 2 1 → p.1 = p.2 := by
    intro p hp
    obtain ⟨t, ht, htp⟩ := mem_projNet.mp hp xC2 hC2
    have h : t 1 = t 2 := ht
    rw [← htp]; exact h.symm
  intro i j p hp
  rw [mem_pairCompStep] at hp
  show p.1 = p.2
  fin_cases i <;> fin_cases j
  · exact hdiag _ p hp.1
  · exact h01 p hp.1
  · obtain ⟨w, h1, h2⟩ := hp.2 1
    exact (h01 _ h1).trans (h12 _ h2)
  · exact h10 p hp.1
  · exact hdiag _ p hp.1
  · exact h12 p hp.1
  · obtain ⟨w, h1, h2⟩ := hp.2 1
    exact (h21 _ h1).trans (h10 _ h2)
  · exact h21 p hp.1
  · exact hdiag _ p hp.1

/-- **Path consistency on the binary projections of `xorCs` stabilises at the equality
network** after one step and stays there at every later step. -/
theorem pairCompStep_iterate_projNet_xorCs (n : ℕ) :
    (pairCompStep)^[n + 1] (projNet xorCs) = eqNet := by
  apply le_antisymm
  · rw [Function.iterate_succ_apply]
    exact (pairCompStep_iterate_le _ n).trans pairCompStep_projNet_xorCs_le
  · have h := (pairCompStep_mono (V := Bool) (k := 3)).iterate (n + 1) eqNet_le_projNet_xorCs
    rwa [Function.iterate_fixed pairCompStep_eqNet] at h

/-- The equality network pins no cell: no string solves it. -/
theorem eqNet_not_solved : ¬ ∃ s : Str Bool 3, NetSolved eqNet s := by
  rintro ⟨s, hs⟩
  have h1 : ((true, true) : Bool × Bool) ∈ eqNet 0 0 := by simp [eqNet]
  have h2 : ((false, false) : Bool × Bool) ∈ eqNet 0 0 := by simp [eqNet]
  rw [hs 0 0, Set.mem_singleton_iff, Prod.ext_iff] at h1 h2
  exact Bool.noConfusion (h1.1.trans h2.1.symm)

/-- **Path consistency abstains on the 3-cell XOR system; pairwise GAC solves it.**
Every binary projection of the ternary parity constraint is `univ`, so path consistency
on the binary projections of `xorCs` reaches the equality network and stops.  That
network still admits `(true, true, true)`, which is not a solution, and has no singleton
window.  Pairwise GAC, which reads the parity constraint at full arity, reaches the
unique solution in 2 steps. -/
theorem binaryPC_abstains_on_xor_where_pairGAC_solves :
    (∀ i j : Fin 3, i ≠ j → alphaNet xC3 i j = (Set.univ : Set (Bool × Bool)))
    ∧ (∀ n : ℕ, (pairCompStep)^[n + 1] (projNet xorCs) = eqNet)
    ∧ (fun _ => true) ∈ gammaNet eqNet
    ∧ (fun _ => true) ∉ famCons xorCs
    ∧ (¬ ∃ s : Str Bool 3, NetSolved eqNet s)
    ∧ NetSolved ((pairGACStep xorCs)^[2] (⊤ : PairNet Bool 3)) (fun _ => false) := by
  refine ⟨fun i j hij => alphaNet_xC3_eq_univ hij, pairCompStep_iterate_projNet_xorCs,
    fun _ _ => rfl, ?_, eqNet_not_solved, pairGAC_solves_xor_where_ac_abstains.2.1⟩
  intro h
  rw [xor_unique, Set.mem_singleton_iff] at h
  exact Bool.noConfusion (congrFun h 0)

/-! ## 4. Binary 3-cell XOR systems: anchored solution and odd-cycle refutation -/

/-- `x₀ ⊕ x₁ = true` (cells 0 and 1 differ). -/
def xorB01 : Set (Str Bool 3) := {t | xor (t 0) (t 1) = true}
/-- `x₁ ⊕ x₂ = true` (cells 1 and 2 differ). -/
def xorB12 : Set (Str Bool 3) := {t | xor (t 1) (t 2) = true}
/-- `x₀ ⊕ x₂ = false` (cells 0 and 2 agree). -/
def xorB02_even : Set (Str Bool 3) := {t | xor (t 0) (t 2) = false}
/-- `x₀ ⊕ x₂ = true` (cells 0 and 2 differ — completes an unsatisfiable odd cycle). -/
def xorB02_odd : Set (Str Bool 3) := {t | xor (t 0) (t 2) = true}
/-- Pinned anchor `x₀ = false`. -/
def xorAnchor0 : Set (Str Bool 3) := {t | t 0 = false}

/-- The consistent anchored binary 3-XOR system
`{x₀ ⊕ x₁ = 1, x₁ ⊕ x₂ = 1, x₀ ⊕ x₂ = 0, x₀ = 0}`. -/
def xorBinCs : Set (Set (Str Bool 3)) := {xorB01, xorB12, xorB02_even, xorAnchor0}

/-- The target unique concrete solution `![false, true, false]`. -/
def xorBinSol : Str Bool 3 := ![false, true, false]

/-- The anchored binary 3-XOR system has the exact unique solution `![false, true, false]`. -/
theorem xorBin_unique : famCons xorBinCs = {xorBinSol} := by
  ext t
  simp only [famCons, xorBinCs, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, xorB01, xorB12, xorB02_even, xorAnchor0,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h01, h12, h02, h0⟩
    funext i
    have h0' : t 0 = false := h0
    have h1' : t 1 = true := by
      cases ht1 : t 1 <;> simp [h0', ht1] at h01 ⊢
    have h2' : t 2 = false := by
      cases ht2 : t 2 <;> simp [h1', ht2] at h12 ⊢
    fin_cases i
    · exact h0'
    · exact h1'
    · exact h2'
  · rintro rfl
    refine ⟨by decide, by decide, by decide, by decide⟩

/-- The pair network encoding the binary relations of `xorBinCs` directly:
`R 0 1 = ≠`, `R 1 2 = ≠`, `R 0 2 = =`, and `R 0 0 = {(false, false)}`. -/
def xorBinInit : PairNet Bool 3 := fun i j =>
  match i.val, j.val with
  | 0, 0 => {(false, false)}
  | 0, 1 => {p | xor p.1 p.2 = true}
  | 1, 0 => {p | xor p.1 p.2 = true}
  | 1, 2 => {p | xor p.1 p.2 = true}
  | 2, 1 => {p | xor p.1 p.2 = true}
  | 0, 2 => {p | xor p.1 p.2 = false}
  | 2, 0 => {p | xor p.1 p.2 = false}
  | 1, 1 => {p | p.1 = p.2}
  | 2, 2 => {p | p.1 = p.2}
  | _, _ => Set.univ

theorem xorBinInit_exact : gammaNet xorBinInit = {xorBinSol} := by
  rw [← xorBin_unique]
  ext s
  simp only [mem_gammaNet, famCons, xorBinCs, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, xorB01, xorB12, xorB02_even, xorAnchor0, Set.mem_ofPred_eq]
  constructor
  · intro h
    refine ⟨h 0 1, h 1 2, h 0 2, ?_⟩
    have h00 : (s 0, s 0) ∈ ({(false, false)} : Set (Bool × Bool)) := h 0 0
    exact (Prod.ext_iff.mp (Set.mem_singleton_iff.mp h00)).1
  · rintro ⟨h01, h12, h02, h0⟩ i j
    fin_cases i <;> fin_cases j <;>
      cases hs0 : s 0 <;> cases hs1 : s 1 <;> cases hs2 : s 2 <;>
      simp [xorBinInit, hs0, hs1, hs2] at h0 h01 h12 h02 ⊢

/-- Step 1 of pure relational composition `pairCompStep` on `xorBinInit` narrows
every row/column incident to the anchor cell `0` to its unique singleton pair. -/
theorem pairCompStep_xorBinInit_anchor_edges :
    (∀ j : Fin 3, pairCompStep xorBinInit 0 j = {(xorBinSol 0, xorBinSol j)})
    ∧ (∀ i : Fin 3, pairCompStep xorBinInit i 0 = {(xorBinSol i, xorBinSol 0)}) := by
  have hsol_mem : xorBinSol ∈ gammaNet (pairCompStep xorBinInit) := by
    rw [gammaNet_pairCompStep, xorBinInit_exact]
    exact Set.mem_singleton _
  constructor
  · intro j
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · intro hp
      rcases p with ⟨u, v⟩
      obtain ⟨w, hw1, hw2⟩ := (mem_pairCompStep.mp hp).2 0
      have h00 : (u, w) = (false, false) := Set.mem_singleton_iff.mp hw1
      rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩
      fin_cases j <;> cases v <;> simp [xorBinInit, xorBinSol] at hw2 ⊢
    · rintro rfl
      exact hsol_mem 0 j
  · intro i
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · intro hp
      rcases p with ⟨u, v⟩
      obtain ⟨w, hw1, hw2⟩ := (mem_pairCompStep.mp hp).2 0
      have h00 : (w, v) = (false, false) := Set.mem_singleton_iff.mp hw2
      rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩
      fin_cases i <;> cases u <;> simp [xorBinInit, xorBinSol] at hw1 ⊢
    · rintro rfl
      exact hsol_mem i 0

/-- **Path consistency `pairCompStep` solves `xorBinInit` in 2 steps**:
step 1 pins every `(0, j)` and `(i, 0)` pair via `R 0 0 = {(false, false)}`;
step 2 composes `R₁ i 0 ∘ R₁ 0 j` to pin every `(i, j)` to `{(xorBinSol i, xorBinSol j)}`. -/
theorem pairCompStep_xorBinInit_solves :
    NetSolved ((pairCompStep)^[2] xorBinInit) xorBinSol := by
  have hsol_mem : xorBinSol ∈ gammaNet ((pairCompStep)^[2] xorBinInit) := by
    change xorBinSol ∈ gammaNet (pairCompStep (pairCompStep xorBinInit))
    rw [gammaNet_pairCompStep, gammaNet_pairCompStep, xorBinInit_exact]
    exact Set.mem_singleton _
  intro i j
  ext p
  rw [Set.mem_singleton_iff]
  constructor
  · intro hp
    rcases p with ⟨u, v⟩
    change (u, v) ∈ pairCompStep (pairCompStep xorBinInit) i j at hp
    obtain ⟨w, hw1, hw2⟩ := (mem_pairCompStep.mp hp).2 0
    rw [pairCompStep_xorBinInit_anchor_edges.2 i, Set.mem_singleton_iff, Prod.ext_iff] at hw1
    rw [pairCompStep_xorBinInit_anchor_edges.1 j, Set.mem_singleton_iff, Prod.ext_iff] at hw2
    exact Prod.ext hw1.1 hw2.2
  · rintro rfl
    exact hsol_mem i j

/-- **Pairwise GAC solves `xorBinCs` from `⊤` in 2 steps**, reaching `![false, true, false]`. -/
theorem pairGACStep_xorBinCs_solves :
    NetSolved ((pairGACStep xorBinCs)^[2] (⊤ : PairNet Bool 3)) xorBinSol
    ∧ gammaNet ((pairGACStep xorBinCs)^[2] (⊤ : PairNet Bool 3)) = {xorBinSol} := by
  have hsub1 : pairGACStep xorBinCs (⊤ : PairNet Bool 3) ≤ xorBinInit := by
    intro i j p hp
    rcases p with ⟨u, v⟩
    fin_cases i <;> fin_cases j
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorAnchor0 (by simp [xorBinCs])
      have hu : t 0 = u := congrArg Prod.fst htp
      have hv : t 0 = v := congrArg Prod.snd htp
      have ht0 : t 0 = false := ht
      subst hu; subst hv
      simp [xorBinInit, ht0]
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB01 (by simp [xorBinCs])
      have hu : t 0 = u := congrArg Prod.fst htp
      have hv : t 1 = v := congrArg Prod.snd htp
      have h01 : xor (t 0) (t 1) = true := ht
      subst hu; subst hv
      simpa [xorBinInit] using h01
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB02_even (by simp [xorBinCs])
      have hu : t 0 = u := congrArg Prod.fst htp
      have hv : t 2 = v := congrArg Prod.snd htp
      have h02 : xor (t 0) (t 2) = false := ht
      subst hu; subst hv
      simpa [xorBinInit] using h02
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB01 (by simp [xorBinCs])
      have hu : t 1 = u := congrArg Prod.fst htp
      have hv : t 0 = v := congrArg Prod.snd htp
      have h01 : xor (t 0) (t 1) = true := ht
      subst hu; subst hv
      rw [Bool.xor_comm] at h01
      simpa [xorBinInit] using h01
    · obtain ⟨t, _, _, htp⟩ := hp.2.1 xorAnchor0 (by simp [xorBinCs])
      have hu : t 1 = u := congrArg Prod.fst htp
      have hv : t 1 = v := congrArg Prod.snd htp
      subst hu; subst hv
      simp [xorBinInit]
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB12 (by simp [xorBinCs])
      have hu : t 1 = u := congrArg Prod.fst htp
      have hv : t 2 = v := congrArg Prod.snd htp
      have h12 : xor (t 1) (t 2) = true := ht
      subst hu; subst hv
      simpa [xorBinInit] using h12
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB02_even (by simp [xorBinCs])
      have hu : t 2 = u := congrArg Prod.fst htp
      have hv : t 0 = v := congrArg Prod.snd htp
      have h02 : xor (t 0) (t 2) = false := ht
      subst hu; subst hv
      rw [Bool.xor_comm] at h02
      simpa [xorBinInit] using h02
    · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB12 (by simp [xorBinCs])
      have hu : t 2 = u := congrArg Prod.fst htp
      have hv : t 1 = v := congrArg Prod.snd htp
      have h12 : xor (t 1) (t 2) = true := ht
      subst hu; subst hv
      rw [Bool.xor_comm] at h12
      simpa [xorBinInit] using h12
    · obtain ⟨t, _, _, htp⟩ := hp.2.1 xorAnchor0 (by simp [xorBinCs])
      have hu : t 2 = u := congrArg Prod.fst htp
      have hv : t 2 = v := congrArg Prod.snd htp
      subst hu; subst hv
      simp [xorBinInit]
  have hsol_mem : xorBinSol ∈ famCons xorBinCs := by rw [xorBin_unique]; rfl
  have hgood2 : xorBinSol ∈ gammaNet ((pairGACStep xorBinCs)^[2] (⊤ : PairNet Bool 3)) :=
    pairGACStep_iterate_sound xorBinCs 2 hsol_mem
  have hsolved : NetSolved ((pairGACStep xorBinCs)^[2] (⊤ : PairNet Bool 3)) xorBinSol := by
    intro i j
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · intro hp
      change p ∈ pairGACStep xorBinCs (pairGACStep xorBinCs (⊤ : PairNet Bool 3)) i j at hp
      obtain ⟨t, _, htR1, htp⟩ := hp.2.1 xorAnchor0 (by simp [xorBinCs])
      have ht_init : t ∈ gammaNet xorBinInit := gammaNet_mono hsub1 htR1
      rw [xorBinInit_exact, Set.mem_singleton_iff] at ht_init
      subst ht_init
      exact htp.symm
    · rintro rfl
      exact hgood2 i j
  exact ⟨hsolved, gammaNet_solved (by decide) hsolved⟩

/-! ### The unsatisfiable binary 3-XOR odd cycle -/

/-- The unsatisfiable binary 3-XOR triangle `{x₀ ⊕ x₁ = 1, x₁ ⊕ x₂ = 1, x₀ ⊕ x₂ = 1}`. -/
def xorUnsatCs : Set (Set (Str Bool 3)) := {xorB01, xorB12, xorB02_odd}

/-- Single-cell arc consistency is stuck at `⊤` on the unsatisfiable binary XOR triangle:
every value at every cell is locally supported in each edge. -/
theorem acStep_xorUnsat_stuck : acStep xorUnsatCs (⊤ : Abs Bool 3) = ⊤ := by
  funext i
  ext v
  simp only [acStep, xorUnsatCs, xorB01, xorB12, xorB02_odd, Set.top_eq_univ,
    Pi.top_apply, Set.mem_ofPred_eq, Set.mem_univ, true_and, iff_true,
    Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, forall_const]
  fin_cases i <;> cases v <;> refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The first pairwise-GAC step from `⊤` records `≠` on the three edges of the triangle. -/
theorem pairGACStep_xorUnsat_step1 :
    (∀ p : Bool × Bool, p ∈ pairGACStep xorUnsatCs (⊤ : PairNet Bool 3) 0 1 → xor p.1 p.2 = true)
    ∧ (∀ p : Bool × Bool, p ∈ pairGACStep xorUnsatCs (⊤ : PairNet Bool 3) 1 2 → xor p.1 p.2 = true)
    ∧ (∀ p : Bool × Bool, p ∈ pairGACStep xorUnsatCs (⊤ : PairNet Bool 3) 0 2 → xor p.1 p.2 = true) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB01 (by simp [xorUnsatCs])
    have h : xor (t 0) (t 1) = true := ht
    rw [← htp]; exact h
  · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB12 (by simp [xorUnsatCs])
    have h : xor (t 1) (t 2) = true := ht
    rw [← htp]; exact h
  · obtain ⟨t, ht, _, htp⟩ := hp.2.1 xorB02_odd (by simp [xorUnsatCs])
    have h : xor (t 0) (t 2) = true := ht
    rw [← htp]; exact h

/-- **Pairwise GAC refutes the odd cycle from `⊤` in 2 steps**: the second step composes
`≠ ∘ ≠ = (=)` through cell `1` against `≠` at `(0, 2)`, leaving the window empty. -/
theorem pairGACStep_xorUnsat_refutes :
    (pairGACStep xorUnsatCs)^[2] (⊤ : PairNet Bool 3) 0 2 = (∅ : Set (Bool × Bool)) := by
  ext ⟨u, v⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hp
  change (u, v) ∈ pairGACStep xorUnsatCs (pairGACStep xorUnsatCs (⊤ : PairNet Bool 3)) 0 2 at hp
  obtain ⟨w, h1, h2⟩ := hp.2.2 1
  have a := pairGACStep_xorUnsat_step1.1 _ h1
  have b := pairGACStep_xorUnsat_step1.2.1 _ h2
  have c := pairGACStep_xorUnsat_step1.2.2 _ hp.1
  cases u <;> cases v <;> cases w <;> simp at a b c

/-- **`xorUnsatCs` is unsatisfiable**, derived from the empty pair window: iterate
soundness keeps every solution inside `gammaNet` of the second pairwise-GAC iterate, and
an empty window empties that concretisation. -/
theorem xorUnsat_empty : famCons xorUnsatCs = (∅ : Set (Str Bool 3)) :=
  netConflict_unsat _ (pairGACStep_iterate_sound xorUnsatCs 2)
    ⟨0, 2, pairGACStep_xorUnsat_refutes⟩

/-- Pair network encoding the unsatisfiable binary XOR triangle (`≠` on every edge). -/
def xorUnsatInit : PairNet Bool 3 := fun i j =>
  if i = j then {p | p.1 = p.2} else {p | xor p.1 p.2 = true}

/-- `xorUnsatInit` is a sound encoding of `xorUnsatCs`: it contains the binary-projection
network, hence every solution. -/
theorem projNet_xorUnsatCs_le : projNet xorUnsatCs ≤ xorUnsatInit := by
  intro i j p hp
  obtain ⟨t₁, ht₁, e₁⟩ := mem_projNet.mp hp xorB01 (by simp [xorUnsatCs])
  obtain ⟨t₂, ht₂, e₂⟩ := mem_projNet.mp hp xorB12 (by simp [xorUnsatCs])
  obtain ⟨t₃, ht₃, e₃⟩ := mem_projNet.mp hp xorB02_odd (by simp [xorUnsatCs])
  have h₁ : xor (t₁ 0) (t₁ 1) = true := ht₁
  have h₂ : xor (t₂ 1) (t₂ 2) = true := ht₂
  have h₃ : xor (t₃ 0) (t₃ 2) = true := ht₃
  have h₁' : xor (t₁ 1) (t₁ 0) = true := by rw [Bool.xor_comm]; exact h₁
  have h₂' : xor (t₂ 2) (t₂ 1) = true := by rw [Bool.xor_comm]; exact h₂
  have h₃' : xor (t₃ 2) (t₃ 0) = true := by rw [Bool.xor_comm]; exact h₃
  fin_cases i <;> fin_cases j
  · rw [← e₁]; simp [xorUnsatInit]
  · rw [← e₁]; exact h₁
  · rw [← e₃]; exact h₃
  · rw [← e₁]; exact h₁'
  · rw [← e₁]; simp [xorUnsatInit]
  · rw [← e₂]; exact h₂
  · rw [← e₃]; exact h₃'
  · rw [← e₂]; exact h₂'
  · rw [← e₁]; simp [xorUnsatInit]

theorem xorUnsat_subset_gammaNet_init : famCons xorUnsatCs ⊆ gammaNet xorUnsatInit :=
  (projNet_sound xorUnsatCs).trans (gammaNet_mono projNet_xorUnsatCs_le)

/-- **One step of path consistency refutes `xorUnsatInit`**:
`(R 0 1 ∘ R 1 2) ∩ R 0 2 = (=) ∩ (≠) = ∅`. -/
theorem pairCompStep_xorUnsat_refutes :
    pairCompStep xorUnsatInit 0 2 = (∅ : Set (Bool × Bool)) := by
  ext ⟨u, v⟩
  simp only [mem_pairCompStep, Set.mem_empty_iff_false, iff_false, not_and]
  intro h02 hall
  obtain ⟨w, h01, h12⟩ := hall 1
  simp only [xorUnsatInit] at h02 h01 h12
  cases u <;> cases v <;> cases w <;> simp at h02 h01 h12

/-- **Unsatisfiable XOR triangle**: single-cell AC stays at `⊤`, while on the pair domain
the contradiction surfaces as an empty window, by pairwise GAC in 2 steps from `⊤` and by
path consistency in 1 step on the sound binary encoding `xorUnsatInit`.  Either empty
window certifies `famCons xorUnsatCs = ∅` through `netConflict_unsat`. -/
theorem pairComp_refutes_unsat_xor3_where_ac_stuck :
    acStep xorUnsatCs (⊤ : Abs Bool 3) = ⊤
    ∧ (pairGACStep xorUnsatCs)^[2] (⊤ : PairNet Bool 3) 0 2 = ∅
    ∧ famCons xorUnsatCs ⊆ gammaNet (pairCompStep xorUnsatInit)
    ∧ pairCompStep xorUnsatInit 0 2 = ∅
    ∧ famCons xorUnsatCs = ∅ :=
  ⟨acStep_xorUnsat_stuck, pairGACStep_xorUnsat_refutes,
    xorUnsat_subset_gammaNet_init.trans (pairCompStep_sound _),
    pairCompStep_xorUnsat_refutes,
    netConflict_unsat _ (xorUnsat_subset_gammaNet_init.trans (pairCompStep_sound _))
      ⟨0, 2, pairCompStep_xorUnsat_refutes⟩⟩

end LatticeDeduction
end Integrations
end Graphplay
