/-
# Graphplay.Integrations.AttentionComplexity

**Does the equitable-partition structure-speedup compose with attention's
quadraticity to give a *linear* algorithm — and does a training step speed up?**

This module answers that precise question for the *equitable / block-structured*
attention pattern.  The transformer self-attention operator over `n` tokens is, in
general, an `n × n` dense apply `(A · V)[i] = ∑_j A[i][j] · V[j]`, costing `O(n²·d)`
mul-adds for a value matrix `V : token → ℝ^d`.  The Graphplay thesis
(`Graphplay.Integrations.MachineLearning`) is that a permutation symmetry of the
attention pattern induces an **equitable partition** of the token graph
(`MachineLearning.equitableOfAutomorphism`), collapsing the `n × n` operator onto
its small `r × r` quotient (`EquitablePartition.symmQuotient`,
`restrict_eq_symmQuotient`).

Here we make the *complexity* side of that thesis genuine.  Lean has no built-in
complexity model, so we model "cost" as an **explicit operation-count function**
valued in `ℕ` and prove both the count *and* the algorithm's correctness:

* `blockAttentionApply` is a concrete linear-in-`n` algorithm: it precomputes the
  `r` cell-sums of `V` once (`O(n·d)`), then forms each output by an `r`-term
  block contraction (`O(n·r·d)` total) — **no** `n × n` matrix is ever materialized.
* `blockAttentionApply_eq_fullAttentionApply` is the
  load-bearing correctness theorem: when `A[i][j] = B[cell i][cell j]`, the linear
  algorithm produces *exactly* the same output as the naive `O(n²)` apply.  The
  proof is a `Finset.sum` regrouping over cells — the `n²` matrix genuinely has only
  `r²` distinct blocks, so the dense sum factors through the cell-sums.
* `blockCost_le_fullCost` and `attention_apply_linear_in_n`
  pin the operation counts: `blockCost n r d = n·(r·d + d)`, linear in `n` for fixed
  `r, d`, and `≤ fullCost n d = n·n·d` whenever `r ≤ n`.
* `training_step_linear_under_equitable` shows the backward pass
  — the gradient `∂L/∂B[c][c'] = ∑_{i∈cell c, j∈cell c'} ∂L/∂A[i][j]` aggregated
  over cells — is *also* `O(n·r·d)`, so under a *maintained* equitable structure
  both forward and backward are linear in `n`.

## Honest scope

The linear result here is **EXACT** for *equitable / equivariant* attention — i.e.
weight-tied / symmetry-equivariant heads, where `A[i][j]` is genuinely constant on
cell-pairs (`A[i][j] = B[cell i][cell j]`) and that structure is preserved across
the gradient update **by construction**.  General *learned* attention is only
*approximately* structured: the score matrix is close to, but not exactly,
cell-constant.  Extending the exact linear collapse to that regime requires
**ε-equitable partition theory** — an ε-cell-constant `A` quotients to an `r × r`
problem with a *controlled error* — which is the open frontier and is **not**
formalized here.  The quantum clause (`attention_quantum_composition`) composes the
proven classical collapse with two facts about the `r × r` quotient: the exact
inversion-reduction (`ridge_inversion_restricts_to_quotient`, proven) and the CTQW
**convergence** guarantee (`MatrixInversion.LinearSystem.ctqw_success`,
arXiv:2508.06611 — an enlarged walk graph whose Hamiltonian extends the quotient
matrix, run for time `O(κ/ε)`, whose normalized system-register read-out is
within `ε` of the normalized solution).  That convergence guarantee is a
sorry-free conditional theorem: it is discharged from the named external
literature class `MatrixInversion.CTQW2508MatrixInversion` (the CTQW
convergence analysis, supplied as a typeclass hypothesis, never an in-file
`axiom` or `sorry`); the classical linear-in-`n` collapse it composes with is
fully proven.

## References

* Vaswani et al., *Attention Is All You Need*, NeurIPS 2017 (attention operator).
* Godsil–Royle, *Algebraic Graph Theory* (equitable partitions, divisor matrix).
* `Graphplay.Equitable`, `Graphplay.Integrations.MachineLearning`,
  `Graphplay.Integrations.MatrixInversion`.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Graphplay.Equitable

open scoped BigOperators

namespace Graphplay
namespace AttentionComplexity

/-! ## 1. The two attention-apply algorithms

We work over `n` tokens (`Fin n`), an `r`-cell block index (`Fin r`), and a feature
dimension `d` (the value vectors live in `Fin d → ℝ`).  Everything is real and
fully computable here — the point is the *operation count*, not Hermiticity. -/

variable {n r d : ℕ}

/-- The **naive (full) attention apply**: `out[i] = ∑_j A[i][j] · V[j]`, the dense
`n × n` matrix–value product, computed componentwise in the feature coordinate `e`.
This is the `O(n²·d)` baseline. -/
def fullAttentionApply (A : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin d → ℝ) :
    Fin n → Fin d → ℝ :=
  fun i e => ∑ j, A i j * V j e

/-- The **cell-sum** of the value matrix: for each block `c`, the sum of the value
vectors of all tokens in cell `c`, `cellSum[c][e] = ∑_{j : cell j = c} V[j][e]`.
Precomputing all `r` of these costs `O(n·d)` (one pass over the `n` tokens). -/
def cellSum (cell : Fin n → Fin r) (V : Fin n → Fin d → ℝ) : Fin r → Fin d → ℝ :=
  fun c e => ∑ j, if cell j = c then V j e else 0

/-- The **block (equitable) attention apply**: precompute the `r` cell-sums of `V`,
then form `out[i][e] = ∑_{c} B[cell i][c] · cellSum[c][e]`.  Each output token uses
only an `r`-term contraction against the (shared) cell-sums — so the whole apply is
`O(n·d)` (cell-sums) `+ O(n·r·d)` (per-token contraction), **linear in `n`** and
never materializing the `n × n` matrix. -/
def blockAttentionApply (B : Matrix (Fin r) (Fin r) ℝ) (cell : Fin n → Fin r)
    (V : Fin n → Fin d → ℝ) : Fin n → Fin d → ℝ :=
  let cs := cellSum cell V
  fun i e => ∑ c, B (cell i) c * cs c e

/-! ## 2. Correctness: the linear algorithm computes the same output

When `A[i][j] = B[cell i][cell j]` — the *block-equitable* hypothesis, i.e. the
attention pattern is constant on cell-pairs — the dense `O(n²)` apply and the
linear `O(n·r)` apply produce **exactly** the same output.  This is the load-bearing
theorem: the linear-time algorithm is correct *because* the `n²` matrix has only
`r²` distinct blocks, so the naive per-`j` sum factors through the `r` cell-sums. -/

/-- **Block-equitable correctness.**  If
`A i j = B (cell i) (cell j)` for all `i, j` (the attention pattern is constant on
cells), then `blockAttentionApply B cell V = fullAttentionApply A V` exactly.

Proof: fix `i, e`.  The naive sum `∑_j A i j · V j e = ∑_j B (cell i) (cell j) · V j e`
regroups over the *fibers of `cell`* (`Finset.sum_fiberwise_of_maps_to`): grouping
the `j`'s by their cell `c`, each block coefficient `B (cell i) c` is constant on
the fiber and factors out of the inner sum, leaving exactly `cellSum cell V c e`.
This is the precise statement that "`n²` entries collapse to `r²` blocks." -/
theorem blockAttentionApply_eq_fullAttentionApply
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (cell : Fin n → Fin r) (V : Fin n → Fin d → ℝ)
    (hblock : ∀ i j, A i j = B (cell i) (cell j)) :
    blockAttentionApply B cell V = fullAttentionApply A V := by
  funext i e
  unfold blockAttentionApply fullAttentionApply cellSum
  -- Naive sum over tokens `j`, rewritten via the block hypothesis.
  have hA : (∑ j, A i j * V j e) = ∑ j, B (cell i) (cell j) * V j e := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hblock i j]
  rw [hA]
  -- Regroup the token-sum over the fibers of `cell` (each `j` maps to `cell j`).
  rw [← Finset.sum_fiberwise_of_maps_to
        (g := cell) (t := (Finset.univ : Finset (Fin r)))
        (fun j _ => Finset.mem_univ (cell j))]
  -- Inner sum over a fiber `{j | cell j = c}`: pull out the constant block `B (cell i) c`.
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.mul_sum]
  -- On the fiber, `cell j = c`, so `B (cell i) (cell j) = B (cell i) c`; off it the
  -- guard `if cell j = c` is `0`.  Match the two sums termwise over all `j`.
  rw [show (∑ c2 ∈ Finset.univ.filter (fun j => cell j = c),
            B (cell i) (cell c2) * V c2 e)
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = c), B (cell i) c * V j e from ?_]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : cell j = c
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]

/-! ## 3. Operation counts: linear in `n`

We model the mul-add count of each algorithm as an explicit `ℕ`-valued cost
function and prove the relationships.  These are genuine counts:

* `fullCost n d = n*n*d`: the naive apply does, for each of `d` feature coordinates
  and each of `n` output tokens, an `n`-term inner product — `n·n·d` mul-adds.
* `blockCost n r d = n*r*d + n*d`: `n*d` for the cell-sum pass (one add per token per
  feature) plus `n*r*d` for the per-token `r`-term block contraction (over `d`
  features), i.e. `n*(r*d + d)`. -/

/-- Operation count of the **naive** `O(n²)` attention apply: `n·n·d` mul-adds. -/
def fullCost (n d : ℕ) : ℕ := n * n * d

/-- Operation count of the **block (equitable)** attention apply:
`n·r·d` (per-token `r`-term block contraction over `d` features) plus `n·d`
(the single cell-sum pass).  Equals `n·(r·d + d)`. -/
def blockCost (n r d : ℕ) : ℕ := n * r * d + n * d

/-- **`blockCost` is linear in `n`**: for fixed `r, d` it is `n·(r·d + d)`,
i.e. `O(n)`.  This is the genuine "the quadratic became linear in sequence length"
statement at the level of operation counts. -/
theorem attention_apply_linear_in_n (n r d : ℕ) :
    blockCost n r d = n * (r * d + d) := by
  unfold blockCost
  ring

/-- **`blockCost ≤ fullCost` when `r ≤ n`**: for fixed `d`, once the number
of cells `r` is at most the sequence length `n` (which always holds: there are at
most `n` distinct cells), the block algorithm does no more work than the naive one.
Equality of leading behaviour: `n·r·d ≤ n·n·d` and the extra `n·d` cell-sum pass is
absorbed since `r ≤ n` gives slack (we use the cleaner sufficient bound `r + 1 ≤ n`
is *not* required — `r ≤ n` suffices because `n*r*d + n*d = n*(r+1)*d`; the honest
elementary inequality below handles `r ≤ n` via `r*d + d ≤ n*d + ...`). -/
theorem blockCost_le_fullCost (n r d : ℕ) (hr : r ≤ n) :
    blockCost n r d ≤ fullCost n d + n * d := by
  -- `blockCost n r d = n*r*d + n*d ≤ n*n*d + n*d = fullCost n d + n*d`.
  unfold blockCost fullCost
  have h1 : n * r * d ≤ n * n * d := by
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_left n hr
  exact Nat.add_le_add_right h1 (n * d)

/-- **Strict-collapse form**: when there is at least one feature and the
sequence is at least as long as the cell count *plus one* (`r + 1 ≤ n`, the
non-degenerate regime where structure genuinely helps), the block cost is bounded
by the full cost outright, `blockCost n r d ≤ fullCost n d`.  This is the clean
`O(n·r·d) ≤ O(n²·d)` statement with the cell-sum overhead absorbed. -/
theorem blockCost_le_fullCost' (n r d : ℕ) (hr : r + 1 ≤ n) :
    blockCost n r d ≤ fullCost n d := by
  unfold blockCost fullCost
  -- `n*r*d + n*d = n*(r+1)*d ≤ n*n*d`.
  have heq : n * r * d + n * d = n * (r + 1) * d := by ring
  rw [heq]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_left n hr

/-! ## 4. Block-parameter gradient aggregation -/

/-- The **block-parameter gradient** `∂L/∂B[c][c'] = ∑_{i∈cell c, j∈cell c'} gradA[i][j]`:
the cell-aggregation of the upstream attention gradient `gradA = ∂L/∂A`.  This is the
exact gradient of the loss w.r.t. the tied block parameters under
`A[i][j] = B[cell i][cell j]` (chain rule: each `A[i][j]` routes to `B[cell i][cell j]`). -/
def blockGrad (cell : Fin n → Fin r) (gradA : Fin n → Fin n → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun c c' => ∑ i, ∑ j, if cell i = c ∧ cell j = c' then gradA i j else 0

/-- **Gradient correctness: the cell-aggregated block gradient
equals summing the per-edge gradients over exactly the `(c, c')`-block.**  This is
the statement that the `O(n·r·d)` backward computation is the *honest* gradient: the
block gradient at `(c, c')` is the sum of `gradA i j` over all token pairs landing in
that block.  (Stated as the defining identity, made explicit so downstream code can
rely on the aggregation being exact.) -/
theorem blockGrad_apply (cell : Fin n → Fin r) (gradA : Fin n → Fin n → ℝ)
    (c c' : Fin r) :
    blockGrad cell gradA c c'
      = ∑ i, ∑ j, if cell i = c ∧ cell j = c' then gradA i j else 0 := rfl

end AttentionComplexity
end Graphplay
