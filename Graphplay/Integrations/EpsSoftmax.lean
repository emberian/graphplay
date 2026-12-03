/-
# Graphplay.Integrations.EpsSoftmax

**Softmax and block structure** — closing the gap between the QK-transpose-level
structure that attention *probes* measure (the pre-softmax logit matrix `S`) and
the post-softmax attention operator that the rest of the library *consumes*
(`AttentionMatrix`, a row-stochastic matrix).

The probe sees the logits `S i j` (or, in practice, an approximation of them).
The library consumes `softmaxRow S`, the row-wise softmax.  Three transfer
results bridge the two:

* **Block in ⇒ block out** (`softmaxRow_block_of_block`).  If the logits are a
  block matrix `S i j = T (cell i) (cell j)` — the exact symmetry a probe detects
  — then the *attention* `softmaxRow S` is the same shape of block matrix.  The
  row normalizer `∑_k exp(S i k) = ∑_c |fiber c|·exp(T (cell i) c)` depends only
  on the row's cell, so blockness survives softmax (the cell sizes enter the
  block *values* but not the *blockness*).

* **ε in ⇒ (exp 2ε − 1) out** (`softmaxRow_eps_of_eps`).  Softmax is Lipschitz in
  the sup norm of logits with the explicit modulus `exp(2ε) − 1`: an entrywise
  ε-perturbation of the logits moves each attention entry by at most
  `exp(2ε) − 1`.  The factor of `2` is sharp in this route — one ε from the
  numerator ratio, one from the row-sum ratio.

* **ε-block in ⇒ (exp 2ε − 1)-block out** (`softmaxRow_eps_block`), the
  composition: logits that are *approximately* block (within ε of an exact block
  matrix `T`) give attention that is approximately block with modulus
  `exp(2ε) − 1`.  This is the statement a real probe licenses: it never sees an
  exactly-block logit matrix, only an ε-block one.

* **`ℓ^∞ → ℓ^1` Lipschitz bound** (`softmaxRow_l1_lipschitz`,
  `softmaxRow_l1_mul_le`, `softmaxRow_tv_le`).  Row-wise, softmax is
  `1`-Lipschitz from the sup norm of the logits to the `ℓ^1` norm of the
  attention row, `∑ⱼ |pⱼ − p'ⱼ| ≤ 2 tanh (ε / 2) ≤ ε`, with no dependence on the
  row length; equivalently the total variation is at most `ε / 2`.

Finally `softmaxAttention` packages `softmaxRow S` as a genuine
`AttentionMatrix` (nonnegativity and row-stochasticity from the
softmax basics), feeding the equitable-partition machinery downstream.

## References

* Vaswani et al., *Attention Is All You Need*, NeurIPS 2017 (softmax attention).
-/

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Field

open scoped Matrix

namespace Graphplay
namespace EpsSoftmax

variable {n : ℕ}


/-- A row-stochastic attention score matrix over a finite token index `α`. -/
structure AttentionMatrix (α : Type*) [Fintype α] [DecidableEq α] where
  /-- The softmax-normalized attention scores. -/
  score : Matrix α α ℝ
  /-- Entrywise nonnegativity. -/
  nonneg : ∀ i j, 0 ≤ score i j
  /-- Row-stochasticity. -/
  rowStoch : ∀ i, ∑ j, score i j = 1

/-! ## 1. Softmax basics: definition, positivity, row sums -/

/-- The **row normalizer** of the softmax: the partition function
`Z_i = ∑_k exp(S i k)` for row `i`.  Positive whenever the row index type is
inhabited (witnessed by the row `i` itself). -/
noncomputable def softmaxDenom (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  ∑ k, Real.exp (S i k)

/-- The **row-wise softmax** of a logit matrix `S`: `softmaxRow S i j` is the
attention weight from query `i` onto key `j`, `exp(S i j) / ∑_k exp(S i k)`.
This is the post-softmax operator the library consumes; `S` is the pre-softmax
(QK-transpose-level) logit matrix a probe measures. -/
noncomputable def softmaxRow (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (S i j) / ∑ k, Real.exp (S i k)

theorem softmaxRow_apply (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    softmaxRow S i j = Real.exp (S i j) / softmaxDenom S i := rfl

/-- The row normalizer is strictly positive: it is a sum of exponentials over a
nonempty index set (the row `i` witnesses nonemptiness). -/
theorem softmaxDenom_pos (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 < softmaxDenom S i :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_univ i⟩

/-- Softmax entries are strictly positive. -/
theorem softmaxRow_pos (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 < softmaxRow S i j :=
  div_pos (Real.exp_pos _) (softmaxDenom_pos S i)

/-- Softmax entries are at most `1` (a single key's mass is at most the whole
row's mass). -/
theorem softmaxRow_le_one (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    softmaxRow S i j ≤ 1 := by
  rw [softmaxRow_apply, div_le_one (softmaxDenom_pos S i)]
  exact Finset.single_le_sum (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ j)

/-- **Row-stochasticity.**  Each query's softmax row sums to `1`: it is a
probability distribution over keys. -/
theorem softmaxRow_rowSum (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, softmaxRow S i j = 1 := by
  simp only [softmaxRow_apply]
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt (softmaxDenom_pos S i))

/-! ## 2. Block structure survives softmax -/

/-- **Block logits ⇒ block attention.**  If the logit matrix is constant
on cell-pairs, `S i j = T (cell i) (cell j)`, then the softmax attention matrix is
again constant on cell-pairs: `∃ T2, softmaxRow S i j = T2 (cell i) (cell j)`.

The mechanism: the row normalizer `∑_k exp(S i k) = ∑_k exp(T (cell i) (cell k))`
depends only on `cell i`, so the quotient `exp(T (cell i) (cell j)) / Z_{cell i}`
is itself a function of `(cell i, cell j)`.  Cell sizes enter the block *value*
(via the fiber-weighted normalizer) but not the *blockness*. -/
theorem softmaxRow_block_of_block (S : Matrix (Fin n) (Fin n) ℝ)
    {I : Type*} [Fintype I] [DecidableEq I]
    (cell : Fin n → I) (T : I → I → ℝ)
    (hblock : ∀ i j, S i j = T (cell i) (cell j)) :
    ∃ T2 : I → I → ℝ, ∀ i j, softmaxRow S i j = T2 (cell i) (cell j) := by
  refine ⟨fun a b => Real.exp (T a b) / (∑ k, Real.exp (T a (cell k))), fun i j => ?_⟩
  rw [softmaxRow_apply, softmaxDenom, hblock i j]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by rw [hblock i k])

/-! ## 3. Softmax is Lipschitz in the logits with modulus `exp(2ε) − 1` -/

/-- **One-sided softmax ratio bound.**  If the logits agree entrywise
within `ε`, then each softmax entry of `S` is bounded by `exp(2ε)` times the
corresponding entry of `S2`.  The factor `2`: one `ε` bounds the numerator ratio
`exp(S i j) / exp(S2 i j) ≤ exp ε`, one bounds the row-sum ratio
`Z_i^{S} / Z_i^{S2} ≤ exp ε`, and the softmax entry is the quotient of the two. -/
theorem softmaxRow_le_softmaxRow_mul (S S2 : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (hbound : ∀ a b, |S a b - S2 a b| ≤ ε) (i j : Fin n) :
    softmaxRow S i j ≤ softmaxRow S2 i j * Real.exp (2 * ε) := by
  have hee : Real.exp ε * Real.exp ε = Real.exp (2 * ε) := by
    rw [← Real.exp_add]; congr 1; ring
  -- numerator ratio: exp(S i j) ≤ exp(S2 i j)·exp ε
  have haj_le : Real.exp (S i j) ≤ Real.exp (S2 i j) * Real.exp ε := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound i j)).2])
  -- row-sum ratio: Z^{S2} ≤ Z^{S}·exp ε  (the comparison direction we need)
  have hBA : softmaxDenom S2 i ≤ softmaxDenom S i * Real.exp ε := by
    unfold softmaxDenom
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun k _ => by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound i k)).1])
  -- cross-multiplied inequality
  have key : Real.exp (S i j) * softmaxDenom S2 i
           ≤ Real.exp (S2 i j) * Real.exp (2 * ε) * softmaxDenom S i :=
    calc Real.exp (S i j) * softmaxDenom S2 i
        ≤ (Real.exp (S2 i j) * Real.exp ε) * (softmaxDenom S i * Real.exp ε) :=
          mul_le_mul haj_le hBA (softmaxDenom_pos S2 i).le
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      _ = Real.exp (S2 i j) * Real.exp (2 * ε) * softmaxDenom S i := by rw [← hee]; ring
  rw [softmaxRow_apply, softmaxRow_apply, div_mul_eq_mul_div,
    div_le_div_iff₀ (softmaxDenom_pos S i) (softmaxDenom_pos S2 i)]
  exact key

/-- **Softmax is `exp(2ε) − 1`-Lipschitz in the sup norm of logits.**
If `|S i j − S2 i j| ≤ ε` entrywise (`0 ≤ ε`), then
`|softmaxRow S i j − softmaxRow S2 i j| ≤ exp(2ε) − 1`.

The two-sided ratio bound (`softmaxRow_le_softmaxRow_mul`, applied with `S, S2`
and then with the roles swapped using `|·|` symmetry) gives
`q·exp(−2ε) ≤ p ≤ q·exp(2ε)`; since both softmax entries lie in `[0,1]`, the
difference is squeezed into `[-(exp 2ε − 1), exp 2ε − 1]`.  Non-vacuous: at `ε = 0`
the bound is `0`, forcing `softmaxRow S = softmaxRow S2` exactly. -/
theorem softmaxRow_eps_of_eps (S S2 : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hbound : ∀ i j, |S i j - S2 i j| ≤ ε) (i j : Fin n) :
    |softmaxRow S i j - softmaxRow S2 i j| ≤ Real.exp (2 * ε) - 1 := by
  have hE : (1 : ℝ) ≤ Real.exp (2 * ε) := by
    rw [show (1 : ℝ) = Real.exp 0 from Real.exp_zero.symm]
    exact Real.exp_le_exp.mpr (by linarith)
  have hple : softmaxRow S i j ≤ softmaxRow S2 i j * Real.exp (2 * ε) :=
    softmaxRow_le_softmaxRow_mul S S2 ε hbound i j
  have hother : softmaxRow S2 i j ≤ softmaxRow S i j * Real.exp (2 * ε) :=
    softmaxRow_le_softmaxRow_mul S2 S ε (fun a b => by rw [abs_sub_comm]; exact hbound a b) i j
  have hp1 : softmaxRow S i j ≤ 1 := softmaxRow_le_one S i j
  have hq1 : softmaxRow S2 i j ≤ 1 := softmaxRow_le_one S2 i j
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · nlinarith [hother, mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hE)]
  · nlinarith [hple, mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hE)]

/-! ## 4. ε-block logits give `(exp 2ε − 1)`-block attention -/

/-- **ε-block logits ⇒ `(exp 2ε − 1)`-block attention.**  This is the
result a real probe licenses.  A probe never sees an exactly-block logit matrix;
it sees one within `ε` of a block matrix `T (cell i) (cell j)`.  Composing the
block-preservation (§2) of the *exact* comparison `S2 i j := T (cell i) (cell j)`
with the Lipschitz estimate (§3) yields a block attention template `T2` that the
true softmax attention tracks within `exp(2ε) − 1` entrywise:

  `∃ T2, |softmaxRow S i j − T2 (cell i) (cell j)| ≤ exp(2ε) − 1`.

The template `T2` is the *exact* softmax of the block logits, so it is genuinely
cell-structured (load-bearing on both sides); the bound degrades gracefully to `0`
as `ε → 0`. -/
theorem softmaxRow_eps_block (S : Matrix (Fin n) (Fin n) ℝ)
    {I : Type*} [Fintype I] [DecidableEq I]
    (cell : Fin n → I) (T : I → I → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hblock : ∀ i j, |S i j - T (cell i) (cell j)| ≤ ε) :
    ∃ T2 : I → I → ℝ,
      ∀ i j, |softmaxRow S i j - T2 (cell i) (cell j)| ≤ Real.exp (2 * ε) - 1 := by
  set S2 : Matrix (Fin n) (Fin n) ℝ := fun i j => T (cell i) (cell j) with hS2
  obtain ⟨T2, hT2⟩ := softmaxRow_block_of_block S2 cell T (fun _ _ => rfl)
  refine ⟨T2, fun i j => ?_⟩
  rw [← hT2 i j]
  exact softmaxRow_eps_of_eps S S2 ε hε (fun a b => hblock a b) i j

/-! ## 5. Packaging softmax as a row-stochastic attention matrix -/

/-- **`softmaxRow S` as a `AttentionMatrix`.**  The
row-wise softmax of any logit matrix is a nonnegative, row-stochastic matrix, i.e.
exactly the data the equitable-partition / quantum-walk machinery downstream
consumes.  This is the bridge object: feed it `S` from the QK-transpose probe and
get the attention operator the library analyses. -/
noncomputable def softmaxAttention (S : Matrix (Fin n) (Fin n) ℝ) :
    AttentionMatrix (Fin n) where
  score := softmaxRow S
  nonneg := fun i j => (softmaxRow_pos S i j).le
  rowStoch := fun i => softmaxRow_rowSum S i

@[simp] theorem softmaxAttention_score (S : Matrix (Fin n) (Fin n) ℝ) :
    (softmaxAttention S).score = softmaxRow S := rfl

/-! ## 6. Softmax is `1`-Lipschitz from `ℓ^∞` to `ℓ^1` -/

/-- `sinh u ≤ u · cosh u` for `u ≥ 0`, i.e. `tanh u ≤ u`. -/
theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  have hmono : MonotoneOn (fun v : ℝ => v * Real.cosh v - Real.sinh v) (Set.Ici 0) := by
    have hd : ∀ v : ℝ, HasDerivAt (fun v : ℝ => v * Real.cosh v - Real.sinh v)
        (1 * Real.cosh v + v * Real.sinh v - Real.cosh v) v := fun v =>
      ((hasDerivAt_id v).mul (Real.hasDerivAt_cosh v)).sub (Real.hasDerivAt_sinh v)
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt).continuousOn
      (fun v _ => (hd v).differentiableAt.differentiableWithinAt) ?_
    intro v hv
    rw [interior_Ici] at hv
    rw [(hd v).deriv]
    have hs : 0 ≤ Real.sinh v := Real.sinh_nonneg_iff.mpr (le_of_lt hv)
    nlinarith [mul_nonneg (le_of_lt hv) hs]
  have h := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  simp only [zero_mul, Real.sinh_zero, sub_self] at h
  linarith

/-- `2 (e^ε − 1) ≤ ε (e^ε + 1)` for `ε ≥ 0`: the inequality `tanh (ε / 2) ≤ ε / 2`
with denominators cleared. -/
theorem two_mul_exp_sub_one_le {ε : ℝ} (hε : 0 ≤ ε) :
    2 * (Real.exp ε - 1) ≤ ε * (Real.exp ε + 1) := by
  have h := sinh_le_mul_cosh (u := ε / 2) (by linarith)
  rw [Real.sinh_eq, Real.cosh_eq] at h
  have he : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hinv : Real.exp (-(ε / 2)) * Real.exp (ε / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h3 := mul_le_mul_of_nonneg_right h (Real.exp_pos (ε / 2)).le
  have e1 : (Real.exp (ε / 2) - Real.exp (-(ε / 2))) / 2 * Real.exp (ε / 2)
      = (Real.exp (ε / 2) * Real.exp (ε / 2) - 1) / 2 := by
    linear_combination (-1 / 2 : ℝ) * hinv
  have e2 : ε / 2 * ((Real.exp (ε / 2) + Real.exp (-(ε / 2))) / 2) * Real.exp (ε / 2)
      = ε * (Real.exp (ε / 2) * Real.exp (ε / 2) + 1) / 4 := by
    linear_combination (ε / 4) * hinv
  rw [e1, e2] at h3
  rw [he]
  linarith

/-- **Total variation between two probability vectors with bounded likelihood
ratio oscillation.**  If `p`, `q` are probability vectors on a finite type with
`p j · q k ≤ x² · q j · p k` for all `j`, `k` (the likelihood ratio `p / q`
varies by at most the factor `x²`), then

  `‖p − q‖₁ ≤ 2 (x − 1) / (x + 1)`.

With `P = p(A)`, `a = q(A)` for `A = {q ≤ p}`, one has `‖p − q‖₁ = 2 (P − a)`
and `P (1 − a) ≤ x² a (1 − P)`; the bound is the maximum of `P − a` under that
constraint, attained at `a = 1 / (x + 1)`. -/
theorem l1_dist_mul_le_of_ratio {ι : Type*} [Fintype ι] (p q : ι → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (hp1 : ∑ j, p j = 1) (hq1 : ∑ j, q j = 1)
    {x : ℝ} (hx : 1 ≤ x) (h : ∀ j k, p j * q k ≤ x ^ 2 * (q j * p k)) :
    (∑ j, |p j - q j|) * (x + 1) ≤ 2 * (x - 1) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ι, A = Finset.univ.filter (fun j => q j ≤ p j) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ j ∈ A, p j := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = ∑ j ∈ A, q j := ⟨_, rfl⟩
  have hPc : ∑ j ∈ Aᶜ, p j = 1 - P := by
    rw [← hp1, ← Finset.sum_add_sum_compl A p, hP]; ring
  have hac : ∑ j ∈ Aᶜ, q j = 1 - a := by
    rw [← hq1, ← Finset.sum_add_sum_compl A q, ha]; ring
  have hl1 : ∑ j, |p j - q j| = 2 * (P - a) := by
    rw [← Finset.sum_add_sum_compl A]
    have h1 : ∑ j ∈ A, |p j - q j| = P - a := by
      rw [hP, ha, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => abs_of_nonneg (sub_nonneg.mpr ?_)
      rw [hA] at hj
      exact (Finset.mem_filter.mp hj).2
    have h2 : ∑ j ∈ Aᶜ, |p j - q j| = (1 - a) - (1 - P) := by
      rw [← hac, ← hPc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : ¬ q j ≤ p j := by
        rw [Finset.mem_compl, hA] at hj
        exact fun hle => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)
      rw [abs_of_neg (by linarith [not_le.mp hj'])]
      ring
    rw [h1, h2]; ring
  have hcross : P * (1 - a) ≤ x ^ 2 * (a * (1 - P)) := by
    rw [← hac, ← hPc, hP, ha, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => h j k
  have hP0 : 0 ≤ P := hP ▸ Finset.sum_nonneg fun j _ => hp j
  have ha0 : 0 ≤ a := ha ▸ Finset.sum_nonneg fun j _ => hq j
  have hP1 : P ≤ 1 := by
    have : 0 ≤ ∑ j ∈ Aᶜ, p j := Finset.sum_nonneg fun j _ => hp j
    linarith
  have ha1 : a ≤ 1 := by
    have : 0 ≤ ∑ j ∈ Aᶜ, q j := Finset.sum_nonneg fun j _ => hq j
    linarith
  rw [hl1]
  have hD : 0 < 1 - a + x ^ 2 * a := by nlinarith [mul_nonneg (sq_nonneg x) ha0, sq_nonneg (x - 1)]
  have hPD : P * (1 - a + x ^ 2 * a) ≤ x ^ 2 * a := by linarith
  have key : (2 * (P - a) * (x + 1)) * (1 - a + x ^ 2 * a)
      ≤ (2 * (x - 1)) * (1 - a + x ^ 2 * a) := by
    have h1 := mul_nonneg (by linarith : (0 : ℝ) ≤ x + 1) (sub_nonneg.mpr hPD)
    have h2 := mul_nonneg (sub_nonneg.mpr hx) (sq_nonneg (a * (x + 1) - 1))
    linarith
  exact le_of_mul_le_mul_right key hD

/-- **Sharp `ℓ^∞ → ℓ^1` modulus of softmax.**  If the logits of row `i` agree
within `ε`, the two softmax rows satisfy

  `‖softmax(S i) − softmax(S' i)‖₁ ≤ 2 (e^ε − 1) / (e^ε + 1) = 2 tanh (ε / 2)`,

independently of the row length.  Equality holds for a two-point row with
logits `(ε / 2, −ε / 2)` against `(−ε / 2, ε / 2)`. -/
theorem softmaxRow_l1_mul_le (S S' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {ε : ℝ}
    (h : ∀ j, |S i j - S' i j| ≤ ε) :
    (∑ j, |softmaxRow S i j - softmaxRow S' i j|) * (Real.exp ε + 1)
      ≤ 2 * (Real.exp ε - 1) := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h i)
  refine l1_dist_mul_le_of_ratio (fun j => softmaxRow S i j) (fun j => softmaxRow S' i j)
    (fun j => (softmaxRow_pos S i j).le) (fun j => (softmaxRow_pos S' i j).le)
    (softmaxRow_rowSum S i) (softmaxRow_rowSum S' i) (Real.one_le_exp hε) fun j k => ?_
  have hnum : Real.exp (S i j) * Real.exp (S' i k)
      ≤ Real.exp ε ^ 2 * (Real.exp (S' i j) * Real.exp (S i k)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h j)).2, (abs_le.mp (h k)).1])
  have hZ : 0 < softmaxDenom S i * softmaxDenom S' i :=
    mul_pos (softmaxDenom_pos S i) (softmaxDenom_pos S' i)
  have e1 : softmaxRow S i j * softmaxRow S' i k
      = Real.exp (S i j) * Real.exp (S' i k) / (softmaxDenom S i * softmaxDenom S' i) := by
    rw [softmaxRow_apply, softmaxRow_apply]; ring
  have e2 : Real.exp ε ^ 2 * (softmaxRow S' i j * softmaxRow S i k)
      = Real.exp ε ^ 2 * (Real.exp (S' i j) * Real.exp (S i k))
          / (softmaxDenom S i * softmaxDenom S' i) := by
    rw [softmaxRow_apply, softmaxRow_apply]; ring
  rw [e1, e2]
  exact div_le_div_of_nonneg_right hnum hZ.le

/-- **Softmax is `1`-Lipschitz from `ℓ^∞` to `ℓ^1`.**  If the logits of row `i`
agree within `ε`, then `∑ⱼ |softmax(S i)ⱼ − softmax(S' i)ⱼ| ≤ ε`, with no
dependence on the row length `n`. -/
theorem softmaxRow_l1_lipschitz (S S' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {ε : ℝ}
    (h : ∀ j, |S i j - S' i j| ≤ ε) :
    ∑ j, |softmaxRow S i j - softmaxRow S' i j| ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans (h i)
  have h1 := softmaxRow_l1_mul_le S S' i h
  have h2 := two_mul_exp_sub_one_le hε
  have hpos : 0 < Real.exp ε + 1 := by positivity
  exact le_of_mul_le_mul_right (h1.trans h2) hpos

/-- **Total variation.**  Under an `ε` perturbation of the logits of row `i`,
the softmax mass of every set of keys moves by at most `ε / 2`:
`TV(softmax(S i), softmax(S' i)) ≤ ε / 2`. -/
theorem softmaxRow_tv_le (S S' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {ε : ℝ}
    (h : ∀ j, |S i j - S' i j| ≤ ε) (A : Finset (Fin n)) :
    |∑ j ∈ A, softmaxRow S i j - ∑ j ∈ A, softmaxRow S' i j| ≤ ε / 2 := by
  have hl1 := softmaxRow_l1_lipschitz S S' i h
  have hzero : ∑ j ∈ A, (softmaxRow S i j - softmaxRow S' i j)
      + ∑ j ∈ Aᶜ, (softmaxRow S i j - softmaxRow S' i j) = 0 := by
    rw [Finset.sum_add_sum_compl, Finset.sum_sub_distrib, softmaxRow_rowSum, softmaxRow_rowSum,
      sub_self]
  have hA : |∑ j ∈ A, (softmaxRow S i j - softmaxRow S' i j)|
      ≤ ∑ j ∈ A, |softmaxRow S i j - softmaxRow S' i j| := Finset.abs_sum_le_sum_abs _ _
  have hAc : |∑ j ∈ Aᶜ, (softmaxRow S i j - softmaxRow S' i j)|
      ≤ ∑ j ∈ Aᶜ, |softmaxRow S i j - softmaxRow S' i j| := Finset.abs_sum_le_sum_abs _ _
  have hsplit := Finset.sum_add_sum_compl A fun j => |softmaxRow S i j - softmaxRow S' i j|
  have heq : |∑ j ∈ Aᶜ, (softmaxRow S i j - softmaxRow S' i j)|
      = |∑ j ∈ A, (softmaxRow S i j - softmaxRow S' i j)| := by
    rw [eq_neg_of_add_eq_zero_right hzero, abs_neg]
  rw [← Finset.sum_sub_distrib]
  linarith

/-- The half-sum form of the total-variation bound:
`½ ∑ⱼ |softmax(S i)ⱼ − softmax(S' i)ⱼ| ≤ ε / 2`. -/
theorem softmaxRow_half_l1_le (S S' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {ε : ℝ}
    (h : ∀ j, |S i j - S' i j| ≤ ε) :
    (1 / 2 : ℝ) * ∑ j, |softmaxRow S i j - softmaxRow S' i j| ≤ ε / 2 := by
  linarith [softmaxRow_l1_lipschitz S S' i h]

/-- **Averages under perturbed softmax weights.**  For values bounded by `c`,
the two softmax averages of row `i` differ by at most `ε · c`. -/
theorem abs_sum_softmaxRow_sub_mul_le (S S' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) {ε : ℝ}
    (h : ∀ j, |S i j - S' i j| ≤ ε) (f : Fin n → ℝ) {c : ℝ} (hf : ∀ j, |f j| ≤ c) :
    |∑ j, (softmaxRow S i j - softmaxRow S' i j) * f j| ≤ ε * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (hf i)
  calc |∑ j, (softmaxRow S i j - softmaxRow S' i j) * f j|
      ≤ ∑ j, |(softmaxRow S i j - softmaxRow S' i j) * f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |softmaxRow S i j - softmaxRow S' i j| * c := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hf j) (abs_nonneg _)
    _ = (∑ j, |softmaxRow S i j - softmaxRow S' i j|) * c := by rw [Finset.sum_mul]
    _ ≤ ε * c := mul_le_mul_of_nonneg_right (softmaxRow_l1_lipschitz S S' i h) hc

end EpsSoftmax
end Graphplay
