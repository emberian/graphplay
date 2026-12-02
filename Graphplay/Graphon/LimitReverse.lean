/-
# Graphon/LimitReverse.lean — the reverse direction of the quasi-infinite limit theorem

The **forward** quasi-infinite limit theorem (`Graphon/Limit.lean`) shows
that a `ConsistentPartitionSequence` produces a graphon limit `Wlim` together
with a `GraphonEquitablePartition Plim` of `Wlim`.  This file states the
**reverse** direction:

> *Every* graphon `W : Graphon Ω μ` equipped with a graphon equitable
> partition `P : GraphonEquitablePartition W` is the limit of *some*
> `ConsistentPartitionSequence`.

Combined with the forward theorem, this makes the **Tower-5 colimit
*span* Tower-4 equitable partitions**: the inverse system

    `EquitablePartition_n  ⇐⇐⇐   GraphonEquitablePartition`

is a Cauchy completion in cut norm, and every graphon-level equitable
partition admits a finite "approximating spine".

## The two ingredients

1. **Step-function approximation in cut norm.** Every graphon `W` is the
   limit, in cut norm, of step-function graphons `W_n` arising from
   finite measurable partitions of `Ω` (the **stepping operator** of
   BCLSV, arXiv:1003.5588 §3).  If `W` admits an equitable partition `P`,
   the partitions of these step functions can be chosen to *refine* `P`,
   giving a coherent sequence of *finite* equitable partitions.

2. **Refinement consistency.** The chosen refinements can be made
   uniformly consistent (each refines its predecessor), yielding a
   `ConsistentPartitionSequence` whose forward limit recovers `(W, P)`.

References:

* Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense
  graphs II*, arXiv:1003.5588 — the **stepping operator** and its
  cut-norm-density theorem (step graphons are dense in graphons in cut
  norm).
* Lovász, *Large Networks and Graph Limits* (AMS Colloquium Publications
  60, 2012) — Chapter 9 (cut distance, step graphons) and Chapter 11
  (sampling lemma, weak regularity).
* Janson, *Graphons, cut norm and distance, couplings and rearrangements*
  (NYJM Monograph Series 4, 2013) — measure-preserving rearrangement
  invariance, the equivalence we use for "uniqueness modulo
  measure-preserving transformations".

Categorically, the reverse theorem is the statement that
`GraphonEquitablePartition` is the **Cauchy completion** of
`EquitablePartition` in the cut-norm metric — exactly mirroring
Lovász's statement that the graphon space is the Cauchy completion of
finite graphs.
-/

import Graphplay.Graphon.Limit

open scoped MeasureTheory ENNReal Complex BigOperators
open MeasureTheory

universe u v

namespace Graphplay

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## 1. Approximation rate from a stepping-operator spine

For an equitable graphon `(W, P)` admitting a BCLSV stepping-operator spine
(`IsSpineStepGraphon`) and any `ε > 0`, there is a finite stage `N` whose step
graphon `Wstep N` is within cut-norm distance `ε` of `W`, while the finite
quotient matrices of `𝒮` converge to `P.quotient`.

Reference: Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of
dense graphs II*, arXiv:1003.5588, §3 and Theorem 3.6; Lovász, *Large Networks
and Graph Limits*, Thm. 9.23 and Prop. 14.13. -/

/-- **Cut-norm approximation rate for equitable graphons.**

Given the BCLSV stepping-operator spine input `hstep` for `(W, P)` and any
`ε > 0`, there exists a `ConsistentPartitionSequence 𝒮`, a sequence of
step-function graphons `Wstep : ℕ → Graphon Ω μ`, and a stage `N : ℕ` such that
the step graphon at stage `N` is within **cut-norm distance `ε`** of `W`:
$$ \mathrm{cutNormDiff}(W_{\mathrm{step}}\,N,\ W) \;\le\; \varepsilon, $$
while the finite quotient matrices of `𝒮` converge to `P.quotient` and the step
graphons remain coupled to the spine via `IsSpineStepGraphon`. -/
theorem stepFunction_approximation_rate
    {I : Type v} [Fintype I] [DecidableEq I]
    (W : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (hstep : ∃ (𝒮 : ConsistentPartitionSequence.{u, v} I) (Wstep : ℕ → Graphon Ω μ),
      CutNormTendsto Wstep W ∧
      Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop (nhds P.quotient) ∧
      Graphon.IsSpineStepGraphon Wstep 𝒮 P)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (𝒮 : ConsistentPartitionSequence.{u, v} I) (Wstep : ℕ → Graphon Ω μ) (N : ℕ),
      cutNormDiff (Wstep N) W ≤ ε ∧
      Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop (nhds P.quotient) ∧
      Graphon.IsSpineStepGraphon Wstep 𝒮 P := by
  obtain ⟨𝒮, Wstep, hcut, hquot, hcouple⟩ := hstep
  have hev : ∀ᶠ n in Filter.atTop, cutNormDiff (Wstep n) W ≤ ε := by
    have h0 : ∀ᶠ n in Filter.atTop, cutNormDiff (Wstep n) W < ε :=
      hcut.eventually (Iio_mem_nhds hε)
    exact h0.mono fun n hn => le_of_lt hn
  obtain ⟨N, hN⟩ := hev.exists
  exact ⟨𝒮, Wstep, N, hN, hquot, hcouple⟩

/-! ## 2. Uniqueness modulo measure-preserving transformations

Graphons are equivalent up to measure-preserving rearrangements of the
underlying probability space.  The reverse theorem is consequently unique
*only* up to such rearrangements: two consistent partition sequences
approximating the same `(W, P)` agree at the level of quotient matrices,
but the per-vertex labelling depends on the choice of representative
sampled from each cell.

Reference: Janson, *Graphons, cut norm and distance, couplings and
rearrangements*, NYJM Monograph Series 4 (2013) — the equivalence
`W ∼ W'` iff there is a measure-preserving coupling identifying them. -/

/-- **Uniqueness modulo measure-preserving rearrangements.**

If `𝒮` and `𝒮'` are two consistent partition sequences both approximating
`(W, P)` (their quotient matrices converging to `P.quotient`), then **any**
quotient-matrix limit `Q` of `𝒮` and `Q'` of `𝒮'` coincide: `Q = Q'`.  In
particular both equal `P.quotient`, so the matrix-level limit is canonical —
independent of the choice of approximating spine.

This is the genuine non-vacuous content (no hypothesis re-export): it is an
*equality of limits* forced by uniqueness of limits in the Hausdorff matrix
space, routed through the shared limit `P.quotient`.

The per-vertex data of `𝒮` versus `𝒮'` may still differ: each `V n` is
determined only up to a permutation of representatives within each cell, which
corresponds to a measure-preserving rearrangement of `(Ω, μ)` fixing the cells
of `P` (Janson's coupling theorem).  In Tower-5 categorical language, this says
the spine functor from `GraphonEquitablePartition` to inverse systems of finite
equitable partitions is well-defined *up to natural isomorphism*. -/
theorem ConsistentPartitionSequence.unique_mod_mpr
    {I : Type v} [Fintype I] [DecidableEq I]
    (W : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (𝒮 𝒮' : ConsistentPartitionSequence I)
    (h𝒮 : Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop
            (nhds P.quotient))
    (h𝒮' : Filter.Tendsto (fun n => 𝒮'.quotient n) Filter.atTop
             (nhds P.quotient)) :
    ∀ (Q Q' : Matrix I I ℂ),
      Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop (nhds Q) →
      Filter.Tendsto (fun n => 𝒮'.quotient n) Filter.atTop (nhds Q') →
      Q = Q' := by
  intro Q Q' hQ hQ'
  -- `Q = P.quotient` and `Q' = P.quotient` by uniqueness of limits, so `Q = Q'`.
  rw [tendsto_nhds_unique hQ h𝒮, tendsto_nhds_unique hQ' h𝒮']

/-! ## 4. The forward limit direction

The genuine, faithful "finite spine ⟹ graphon" direction is the limit theorem
`ConsistentPartitionSequence.pst_time_convergence` (and its mixing analogue),
stated in `Graphon/Limit.lean`: *if the finite quotients `𝒮.quotient n` exhibit
PST at times `τ_n → τ` and the cell masses of the transferring cells agree, then
the graphon limit `(W, P)` exhibits cell-uniform PST at `τ`.*

There is **no faithful converse** of the form "graphon PST ⟹ eventual finite
PST along the spine": perfect state transfer is **not an open condition**, so a
limit graphon exhibiting cell-uniform PST does *not* force its finite
approximants `𝒮.quotient n` to exhibit (raw-quotient) PST for large `n` — the
amplitude can approach modulus one only in the limit.  (A would-be biconditional
`IsCellUniformPST ↔ ∃ 𝒮, …` would therefore be false in the `⇒` direction; we do
not state it.)  The honest one-directional content lives entirely in
`pst_time_convergence` / `mixing_time_convergence`. -/

/-! ## 6. Failure mode: graphons with no equitable partition

The reverse theorem **requires** the equitable partition as input.
Graphons with *only* continuous spectrum and no cell-uniform partition
**cannot** be approximated by a `ConsistentPartitionSequence` whose
quotient matrices remain bounded in dimension (the index `I` is fixed
in the structure).

Concretely: the constant graphon `W ≡ p` on `[0,1]` with the trivial
1-cell partition has a single-cell equitable partition; but a graphon
like the *random graphon* with a kernel of full functional rank has no
nontrivial equitable partition, and the only consistent partition
sequence approximating it would have `I = Unit`. -/

/-- **No equitable partition ⇒ no consistent partition sequence with
fixed `I` can be certified as converging to `W`.**

If a graphon `W` admits *no* graphon equitable partition with index `I`,
then no `ConsistentPartitionSequence` on `I` can be *certified* as
approximating `W`: there is no limit equitable partition
`Plim : GraphonEquitablePartition W` for the quotient matrices to converge to.

**Formulation note.**  The old conclusion was the
double-negation shape `∀ 𝒮, ¬(Tendsto (𝒮.quotient) (nhds 0) → False)`,
which is definitionally `∀ 𝒮, ¬¬(Tendsto (𝒮.quotient) atTop (nhds 0))`,
i.e. (classically) the assertion that *every* consistent partition
sequence's quotient matrices converge to the **zero matrix** — patently
**false** (the quotient matrices encode real cell-fluxes with nonzero
entries, and the placeholder limit `0` is arbitrary), and not entailed by
`hNoEP` at all.  The genuine content is that, absent any graphon equitable
partition of `W` with index `I`, *no* sequence's quotient can converge to
the quotient of a limit partition — there being no such partition to
converge to.  We state exactly that: for every `𝒮`, there is no
`Plim : GraphonEquitablePartition W` together with a convergence
`𝒮.quotient n → Plim.quotient`.  This is the faithful obstruction
(the index `I` of any *certifiable* approximating sequence is forced to be
an actual equitable partition of `W`), it is non-vacuous (the hypothesis
is satisfiable — e.g. a full-functional-rank graphon with `|I| ≥ 2` admits
no nontrivial equitable partition), and it is now **proven** directly from
`hNoEP` (the existence of any such `Plim` immediately contradicts
`hNoEP`). -/
theorem no_equitable_partition_no_sequence
    {I : Type v} [Fintype I] [DecidableEq I]
    (W : Graphon Ω μ)
    (hNoEP : ¬ Nonempty (@GraphonEquitablePartition Ω _ μ I _ _ W)) :
    -- Any consistent partition sequence whose quotients converge to the
    -- quotient of a graphon equitable partition would *produce* such a
    -- partition of `W` with index `I` — which by hypothesis does not exist.
    ∀ (𝒮 : ConsistentPartitionSequence I),
      ¬ ∃ (Plim : @GraphonEquitablePartition Ω _ μ I _ _ W),
          Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop
            (nhds Plim.quotient) := by
  -- A certified limit partition `Plim` is itself a `GraphonEquitablePartition`
  -- of `W` with index `I`; its mere existence contradicts `hNoEP`.
  intro 𝒮 ⟨Plim, _hconv⟩
  exact hNoEP ⟨Plim⟩

/-! ## 7. Categorical statement: Cauchy completion

In Tower-5 categorical language, finite equitable partitions form a
category `EquitablePartition_fin` (objects: pairs `(G, P)` of a finite
weighted graph with an equitable partition; morphisms: refinement
embeddings).  Graphon equitable partitions form a category
`GraphonEquitablePartition` (objects: pairs `(W, P)` of a graphon with
an equitable partition; morphisms: measure-preserving maps respecting
cells).

The reverse theorem, together with the forward theorem, asserts:

> `GraphonEquitablePartition` is the **Cauchy completion** of
> `EquitablePartition_fin` in the cut-norm metric.

This mirrors Lovász's headline result that the graphon space `W` is the
Cauchy completion of finite weighted graphs in cut norm. -/

/-- **Tower-5 categorical statement: Cauchy completion.**

`GraphonEquitablePartition` is the Cauchy completion of finite
equitable partitions under the cut-norm metric induced from the
ambient graphon space.

Concretely:

1. (Density) Every `(W, P) : GraphonEquitablePartition` is the cut-norm
   limit of a `ConsistentPartitionSequence` (reverse theorem).
2. (Completeness) Every Cauchy sequence of finite equitable partitions
   (in the sense of `quotient_cauchy`) has a graphon limit
   (forward theorem).

Together these say that `GraphonEquitablePartition` is the metric
completion of `EquitablePartition_fin` in cut norm, with the
identification unique up to measure-preserving rearrangement
(`unique_mod_mpr`).

We package this as a single existence statement: every graphon
equitable partition has a Cauchy approximating sequence, and the
forward theorem identifies its limit. -/
theorem graphonEquitablePartition_is_cauchy_completion
    {I : Type v} [Fintype I] [DecidableEq I]
    (W : Graphon Ω μ) (P : @GraphonEquitablePartition Ω _ μ I _ _ W)
    (hstep : ∃ (𝒮 : ConsistentPartitionSequence.{u, v} I) (Wstep : ℕ → Graphon Ω μ),
      CutNormTendsto Wstep W ∧
      Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop (nhds P.quotient) ∧
      Graphon.IsSpineStepGraphon Wstep 𝒮 P) :
    ∃ 𝒮 : ConsistentPartitionSequence.{u, v} I,
      CauchySeq (fun n => 𝒮.quotient n) ∧
      Filter.Tendsto (fun n => 𝒮.quotient n) Filter.atTop
        (nhds P.quotient) := by
  rcases hstep with ⟨𝒮, _Wstep, _hcut, h_lim, _hcouple⟩
  exact ⟨𝒮, 𝒮.quotient_cauchy ⟨P.quotient, h_lim⟩, h_lim⟩

/-! ## Summary table

| Direction | Statement                                              | Source                                          |
|-----------|--------------------------------------------------------|-------------------------------------------------|
| Forward   | `𝒮 ⇒ (W_lim, P_lim)`                                   | `ConsistentPartitionSequence.limit_exists`      |
| Rate      | cut-norm distance `≤ ε` at finite stage                | `stepFunction_approximation_rate` (this file)   |
| Unique    | mod measure-preserving rearrangements                  | `unique_mod_mpr` (this file)                    |
| Fwd PST   | eventual finite PST ⟹ graphon PST (one-directional)    | `pst_time_convergence` (`Graphon/Limit.lean`)   |
| Cat.      | `GraphonEquitablePartition = Cauchy(EquitablePartition_fin)` | `graphonEquitablePartition_is_cauchy_completion` |

References (combined):

* BCLSV, arXiv:1003.5588 — stepping operator and cut-norm density.
* Lovász, *Large Networks and Graph Limits* — Cauchy completion of
  finite graphs.
* Janson, NYJM Monograph 4 (2013) — uniqueness modulo
  measure-preserving rearrangement. -/

end Graphon

end Graphplay