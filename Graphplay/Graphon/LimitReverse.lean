/-
# Graphon/LimitReverse.lean — approximating an equitable graphon by a finite spine

The forward limit theorems (`Graphon/Limit.lean`) pass PST / mixing / search
times from a `ConsistentPartitionSequence` to a limit graphon `(Wlim, Plim)`,
given convergence of the finite quotients.  The reverse question is whether a
given equitable graphon `(W, P)` is the limit of *some*
`ConsistentPartitionSequence`.

That reverse direction is **conditional** in this file.  Its analytic input is
the BCLSV stepping-operator density theorem (step graphons refining `P` are
cut-norm dense, arXiv:1003.5588 §3), which is not formalised.  The results
below take an approximating spine as a hypothesis: a sequence of step graphons
`Wstep` with `CutNormTendsto Wstep W`, and a `ConsistentPartitionSequence`
whose quotients converge to `P.quotient`.  What is proved is what follows from
such a spine:

* `stepFunction_approximation_of_spine` — the `ε`–`N` form of the cut-norm
  convergence of the spine (no bound on `N` in terms of `ε` is proved);
* `ConsistentPartitionSequence.unique_mod_mpr` — any two spines for `(W, P)`
  have the same quotient-matrix limit.

Whether `GraphonEquitablePartition` is the cut-norm Cauchy completion of the
finite equitable partitions is equivalent to the existence of a spine for every
`(W, P)`, and remains open here.

References:

* Borgs–Chayes–Lovász–Sós–Vesztergombi, *Convergent sequences of dense
  graphs II*, arXiv:1003.5588 — the stepping operator and its cut-norm
  density theorem.
* Lovász, *Large Networks and Graph Limits* (AMS Colloquium Publications
  60, 2012) — Chapter 9 (cut distance, step graphons) and Chapter 11
  (sampling lemma, weak regularity).
* Janson, *Graphons, cut norm and distance, couplings and rearrangements*
  (NYJM Monograph Series 4, 2013) — measure-preserving rearrangements.
-/

import Graphplay.Graphon.Limit

open scoped MeasureTheory ENNReal Complex BigOperators
open MeasureTheory

universe u v

namespace Graphplay

namespace Graphon

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## 1. Approximation along a stepping-operator spine -/

/-- **Cut-norm approximation along a spine.**  If the step graphons `Wstep`
converge to `W` in cut norm, then for every `ε > 0` all but finitely many of
them lie within cut-norm distance `ε` of `W`.  The existence of such a
sequence refining a given equitable partition is the BCLSV stepping-operator
density theorem and is an input here; no dependence of `N` on `ε` is
asserted. -/
theorem stepFunction_approximation_of_spine
    (W : Graphon Ω μ) (Wstep : ℕ → Graphon Ω μ) (hcut : CutNormTendsto Wstep W)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, cutNormDiff (Wstep n) W ≤ ε := by
  have h0 : ∀ᶠ n in Filter.atTop, cutNormDiff (Wstep n) W < ε :=
    hcut.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h0
  exact ⟨N, fun n hn => (hN n hn).le⟩

/-! ## 2. Uniqueness modulo measure-preserving transformations

Graphons are equivalent up to measure-preserving rearrangements of the
underlying probability space.  An approximating spine is consequently unique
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

This is uniqueness of limits in the Hausdorff matrix space, routed through the
shared limit `P.quotient`.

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

/-! ## 3. The forward limit direction

The "finite spine ⟹ graphon" direction is the limit theorem
`ConsistentPartitionSequence.pst_time_convergence` (and its mixing analogue),
stated in `Graphon/Limit.lean`: *if the finite quotients `𝒮.quotient n` exhibit
PST at times `τ_n → τ` and the cell masses of the transferring cells agree, then
the graphon limit `(W, P)` exhibits cell-uniform PST at `τ`.*

There is **no faithful converse** of the form "graphon PST ⟹ eventual finite
PST along the spine": perfect state transfer is **not an open condition**, so a
limit graphon exhibiting cell-uniform PST does *not* force its finite
approximants `𝒮.quotient n` to exhibit (raw-quotient) PST for large `n` — the
amplitude can approach modulus one only in the limit.  (A would-be biconditional
`IsCellUniformPST ↔ ∃ 𝒮, …` would therefore be false in the `⇒` direction.)  The
one-directional content is `pst_time_convergence` / `mixing_time_convergence`. -/

/-! ## Summary

| Direction | Statement                                           | Source                                               |
|-----------|-----------------------------------------------------|------------------------------------------------------|
| Forward   | finite PST along the spine ⟹ graphon PST            | `pst_time_convergence` (`Graphon/Limit.lean`)        |
| Reverse   | spine ⟹ cut-norm distance `≤ ε` from some stage on  | `stepFunction_approximation_of_spine` (this file)    |
| Unique    | two spines share their quotient-matrix limit        | `unique_mod_mpr` (this file)                         |

The existence of a spine for every equitable graphon is not proved. -/

end Graphon

end Graphplay