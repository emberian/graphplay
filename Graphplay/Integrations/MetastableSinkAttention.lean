/-
# Graphplay.Integrations.MetastableSinkAttention

**Spectral and metastable dynamics of softmax and unitary walk-transformers:
cluster quotients, doubly-exponential rank collapse, two-mechanism attention
sinks, and $O(1/K)$ looped Cesàro convergence to Godsil's AAKV matrix.**

This module develops three foundational pillars connecting continuous-time and
looped graph dynamics in `Graphplay` to 2024–2026 transformer theory:

1. **Exact & Metastable $\delta$-Cluster Softmax Quotients**:
   - Exact $r$-clustered token embeddings `x i = μ (c i)` induce exact block
     softmax weights and an exact $r \times r$ row-stochastic cluster quotient
     matrix `clusterQuotientAttn`, under which one residual attention step
     preserves exact $r$-clustering (`x^+ i = μ^+ (c i)`).
   - Perturbing token embeddings within radius `δ` around bounded centroids
     (`‖x i - μ (c i)‖ ≤ δ`, `‖x i‖, ‖μ a‖ ≤ R`) makes bilinear QK logits
     `2 |β| ‖Q‖ ‖K‖ R δ`-block, which feeds directly into
     `EpsSoftmax.softmaxRow_eps_block` to certify `IsEpsBlock` and
     `EpsEquitablePartition` with modulus
     `exp (4 |β| ‖Q‖ ‖K‖ R δ) - 1`.
   - Under an intra-cluster logit overlap gap `Δ ≥ 0`, total inter-cluster
     attention leak decays exponentially as
     `(n - m) / ((n - m) + m · exp(β Δ)) ≤ (n / m) · exp(-β Δ)`.

2. **Doubly-Exponential Rank Collapse vs. Two-Mechanism Attention Sinks**:
   - **Doeblin contraction**: a row-stochastic operator with uniform floor
     `P i k ≥ α ≥ 0` contracts pairwise token oscillation by `(1 - n α)`.
   - **Self-consistent quadratic contraction**: when logit row differences scale
     with token oscillation `D` (`|S i k - S j k| ≤ K D`),
     `EpsSoftmax.softmaxRow_eps_of_eps` bounds row variation by
     `exp(2 K D) - 1`, giving `‖(P X)_i - (P X)_j‖ ≤ n (exp(2 K D) - 1) D`
     (and `≤ 4 n K D²` once `4 K D ≤ 1`), whose discrete iteration obeys
     `c · d_t ≤ (c · d_0) ^ (2 ^ t)`.
   - **Attention-sink escape** on `Fin (n + 1)` with sink token `0`:
     an *adaptive NOP sink* (`V (X 0) = 0`, `P i 0 ≥ 1 - η`) arrests residual
     drift linearly across depth (`‖X_L i - X_0 i‖ ≤ L η M`), while a
     *broadcast sink* (`V (X 0) = g`, cell-uniform sink mass `σ`) induces an
     exact `(r + 1)`-cell equitable block decomposition.

3. **Looped Unitary Walk-Transformer $O(1/K)$ Cesàro Convergence**:
   - For any `WeightedGraph` and non-resonant time step `Δt`
     (`λ ≠ μ ⇒ exp(i Δt (λ - μ)) ≠ 1`), the $K$-loop Cesàro transition average
     `loopedCesaroMixing G Δt K u v = K⁻¹ ∑_{k < K} G.mixing (k Δt) u v`
     converges at an explicit geometric-sum rate `C / K` to Godsil's
     Aharonov–Ambainis–Kempe–Vazirani (AAKV) spectral projector overlap
     `∑_λ ‖eigenProjEntry G λ u v‖²`, and intertwines identically with the
     symmetric quotient of any nonempty `EquitablePartition`.

## References

* Geshkovski, Letrouit, Polyanskiy, Rigollet, *A mathematical perspective on
  Transformers*, Bull. AMS (arXiv:2312.10794).
* Rigollet, *Mean-field dynamics of Transformers* (arXiv:2512.01868);
  Alcalde, Geshkovski (arXiv:2508.09628); metastable cluster leak suppression
  (arXiv:2608.08922).
* Dong, Cordonnier, Loukas, *Attention is not all you need: pure attention loses
  rank doubly exponentially with depth*, ICML 2021 (arXiv:2103.03404).
* Barbero et al., *Why do LLMs attend to the first token?* (arXiv:2504.02732);
  Fesser, Kakade, *Attention sinks: two mechanisms* (arXiv:2606.08105).
* Godsil, *Average mixing of continuous quantum walks*, J. Comb. Theory Ser. A
  120 (2013), 1649–1662.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.GodsilRatio
import Graphplay.PST.Cospectrality
import Graphplay.Mixing
import Graphplay.Integrations.EpsEquitable
import Graphplay.Integrations.EpsSoftmax

open scoped BigOperators Matrix

namespace Graphplay
namespace MetastableSinkAttention

/-! ## §1. Exact & Metastable $\delta$-Cluster Softmax Quotients -/

section MetastableClusters

/-- Bilinear query-key logit matrix `S i j = β * ⟨Q (x i), K (x j)⟩` for token
embeddings `x : Fin n → E` in a real inner-product space. -/
noncomputable def qkLogitMatrix {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K : E →L[ℝ] E) (x : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => β * inner ℝ (Q (x i)) (K (x j))

/-- Reduced `r × r` centroid logit matrix `T a b = β * ⟨Q (μ a), K (μ b)⟩`. -/
noncomputable def clusterBlockLogit {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K : E →L[ℝ] E) (μ : Fin r → E) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b => β * inner ℝ (Q (μ a)) (K (μ b))

/-- Exact `r × r` per-entry softmax template induced by block logits `T` and
token-to-cluster assignment `c : Fin n → Fin r`. -/
noncomputable def clusterBlockSoftmax {n r : ℕ}
    (T : Matrix (Fin r) (Fin r) ℝ) (c : Fin n → Fin r) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b => Real.exp (T a b) / ∑ k : Fin n, Real.exp (T a (c k))

/-- The **`r × r` cluster quotient attention matrix** `Q_att`: entry `(a, b)` is
the total softmax attention mass routed from a query in cluster `a` into all keys
of cluster `b`, i.e., `|C_b| · T₂(a, b)`. -/
noncomputable def clusterQuotientAttn {n r : ℕ}
    (T : Matrix (Fin r) (Fin r) ℝ) (c : Fin n → Fin r) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b => (EpsEquitable.fiberCard c b : ℝ) * clusterBlockSoftmax T c a b

/-- Single residual attention layer `x^+ i = x i + Δt • ∑_j P_{ij} • W_V (x_j)`. -/
def residualAttnStep {n : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (W_V : E → E)
    (x : Fin n → E) (i : Fin n) : E :=
  x i + Δt • ∑ j : Fin n, P i j • W_V (x j)

/-- Exact $r$-clustered token embeddings (`x i = μ (c i)`) produce an exact block
post-softmax matrix `softmaxRow S i j = clusterBlockSoftmax T c (c i) (c j)`. -/
theorem exact_cluster_softmaxRow_eq {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K : E →L[ℝ] E) (x : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hclust : ∀ i : Fin n, x i = μ (c i)) (i j : Fin n) :
    EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x) i j
      = clusterBlockSoftmax (clusterBlockLogit β Q K μ) c (c i) (c j) := by
  rw [EpsSoftmax.softmaxRow_apply, EpsSoftmax.softmaxDenom]
  unfold clusterBlockSoftmax qkLogitMatrix clusterBlockLogit
  rw [hclust i, hclust j]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hclust k]

/-- `clusterQuotientAttn` has nonnegative entries. -/
theorem clusterQuotientAttn_nonneg {n r : ℕ}
    (T : Matrix (Fin r) (Fin r) ℝ) (c : Fin n → Fin r) (a b : Fin r) :
    0 ≤ clusterQuotientAttn T c a b := by
  unfold clusterQuotientAttn clusterBlockSoftmax
  refine mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Real.exp_pos _).le ?_)
  exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

/-- **Row-stochasticity of `clusterQuotientAttn`**: for nonempty sequences (`0 < n`),
every row of the `r × r` cluster quotient sums to `1`. -/
theorem clusterQuotientAttn_rowSum {n r : ℕ} (hn : 0 < n)
    (T : Matrix (Fin r) (Fin r) ℝ) (c : Fin n → Fin r) (a : Fin r) :
    ∑ b : Fin r, clusterQuotientAttn T c a b = 1 := by
  unfold clusterQuotientAttn clusterBlockSoftmax
  set Z : ℝ := ∑ k : Fin n, Real.exp (T a (c k))
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hnum : (∑ b : Fin r, (EpsEquitable.fiberCard c b : ℝ) * Real.exp (T a b)) = Z := by
    dsimp [Z]
    rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfib : (∑ k ∈ Finset.univ.filter (fun k => c k = b), Real.exp (T a (c k)))
        = ∑ _k ∈ EpsEquitable.fiber c b, Real.exp (T a b) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [(Finset.mem_filter.mp hk).2]
    rw [hfib, Finset.sum_const, nsmul_eq_mul, EpsEquitable.fiberCard]
  calc (∑ b : Fin r, (EpsEquitable.fiberCard c b : ℝ) * (Real.exp (T a b) / Z))
      = (∑ b : Fin r, (EpsEquitable.fiberCard c b : ℝ) * Real.exp (T a b)) / Z := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm
    _ = 1 := by rw [hnum, div_self hZ_pos.ne']

/-- **Exact Cluster Equivariance of Residual Attention**: if `x i = μ (c i)` for
all `i`, one residual attention step preserves exact $r$-clustering with updated
centroids `μ^+ a = μ a + Δt • ∑_b Q_att a b • W_V (μ b)`. -/
theorem residualAttnStep_preserves_clusters {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δt β : ℝ) (Q K : E →L[ℝ] E) (W_V : E → E)
    (x : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hclust : ∀ i : Fin n, x i = μ (c i)) (i : Fin n) :
    let T := clusterBlockLogit β Q K μ
    let Q_att := clusterQuotientAttn T c
    residualAttnStep Δt (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x)) W_V x i
      = μ (c i) + Δt • ∑ b : Fin r, Q_att (c i) b • W_V (μ b) := by
  intro T Q_att
  unfold residualAttnStep
  rw [hclust i]
  congr 2
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib :
      (∑ j ∈ Finset.univ.filter (fun j => c j = b),
        EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x) i j • W_V (x j))
        = ∑ _j ∈ EpsEquitable.fiber c b,
            (clusterBlockSoftmax T c (c i) b • W_V (μ b)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcj : c j = b := (Finset.mem_filter.mp hj).2
    rw [exact_cluster_softmaxRow_eq β Q K x μ c hclust i j, hclust j, hcj]
  rw [hfib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  rfl

/-- Specialization of `residualAttnStep_preserves_clusters` to concrete
`EuclideanSpace ℝ (Fin d)` token embeddings. -/
theorem residualAttnStep_preserves_clusters_euclidean {n r d : ℕ}
    (Δt β : ℝ)
    (Q K : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (W_V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d))
    (μ : Fin r → EuclideanSpace ℝ (Fin d))
    (c : Fin n → Fin r)
    (hclust : ∀ i : Fin n, x i = μ (c i)) (i : Fin n) :
    let T := clusterBlockLogit β Q K μ
    let Q_att := clusterQuotientAttn T c
    residualAttnStep Δt (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x)) W_V x i
      = μ (c i) + Δt • ∑ b : Fin r, Q_att (c i) b • W_V (μ b) :=
  residualAttnStep_preserves_clusters Δt β Q K W_V x μ c hclust i

/-- **Metastable $\delta$-Cluster Logit Perturbation Bound**: if every token `x i`
lies within `δ` of its cluster centroid `μ (c i)` inside the ball of radius `R`,
then the QK logit matrix is within `2 |β| ‖Q‖ ‖K‖ R δ` of `clusterBlockLogit`. -/
theorem metastable_qkLogit_eps_block {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (Q K : E →L[ℝ] E) (x : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i : Fin n, ‖x i - μ (c i)‖ ≤ δ)
    (hxR : ∀ i : Fin n, ‖x i‖ ≤ R)
    (hμR : ∀ a : Fin r, ‖μ a‖ ≤ R)
    (i j : Fin n) :
    |qkLogitMatrix β Q K x i j - clusterBlockLogit β Q K μ (c i) (c j)|
      ≤ 2 * |β| * ‖Q‖ * ‖K‖ * R * δ := by
  unfold qkLogitMatrix clusterBlockLogit
  rw [← mul_sub, abs_mul]
  have hdecomp :
      inner ℝ (Q (x i)) (K (x j)) - inner ℝ (Q (μ (c i))) (K (μ (c j)))
        = inner ℝ (Q (x i - μ (c i))) (K (x j))
          + inner ℝ (Q (μ (c i))) (K (x j - μ (c j))) := by
    rw [map_sub, map_sub, inner_sub_left, inner_sub_right]
    ring
  have h1 : |inner ℝ (Q (x i - μ (c i))) (K (x j))| ≤ ‖Q‖ * δ * (‖K‖ * R) := by
    calc |inner ℝ (Q (x i - μ (c i))) (K (x j))|
        ≤ ‖Q (x i - μ (c i))‖ * ‖K (x j)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Q‖ * ‖x i - μ (c i)‖) * (‖K‖ * ‖x j‖) :=
          mul_le_mul (Q.le_opNorm _) (K.le_opNorm _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg Q) (norm_nonneg _))
      _ ≤ (‖Q‖ * δ) * (‖K‖ * R) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hdist i) (norm_nonneg Q))
            (mul_le_mul_of_nonneg_left (hxR j) (norm_nonneg K))
            (mul_nonneg (norm_nonneg K) (norm_nonneg _))
            (mul_nonneg (norm_nonneg Q) hδ)
  have h2 : |inner ℝ (Q (μ (c i))) (K (x j - μ (c j)))| ≤ ‖Q‖ * R * (‖K‖ * δ) := by
    calc |inner ℝ (Q (μ (c i))) (K (x j - μ (c j)))|
        ≤ ‖Q (μ (c i))‖ * ‖K (x j - μ (c j))‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Q‖ * ‖μ (c i)‖) * (‖K‖ * ‖x j - μ (c j)‖) :=
          mul_le_mul (Q.le_opNorm _) (K.le_opNorm _) (norm_nonneg _)
            (mul_nonneg (norm_nonneg Q) (norm_nonneg _))
      _ ≤ (‖Q‖ * R) * (‖K‖ * δ) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (hμR (c i)) (norm_nonneg Q))
            (mul_le_mul_of_nonneg_left (hdist j) (norm_nonneg K))
            (mul_nonneg (norm_nonneg K) (norm_nonneg _))
            (mul_nonneg (norm_nonneg Q) hR)
  have hsum :
      |inner ℝ (Q (x i)) (K (x j)) - inner ℝ (Q (μ (c i))) (K (μ (c j)))|
        ≤ 2 * ‖Q‖ * ‖K‖ * R * δ := by
    rw [hdecomp]
    calc |inner ℝ (Q (x i - μ (c i))) (K (x j)) + inner ℝ (Q (μ (c i))) (K (x j - μ (c j)))|
        ≤ |inner ℝ (Q (x i - μ (c i))) (K (x j))|
            + |inner ℝ (Q (μ (c i))) (K (x j - μ (c j)))| := abs_add_le _ _
      _ ≤ ‖Q‖ * δ * (‖K‖ * R) + ‖Q‖ * R * (‖K‖ * δ) := add_le_add h1 h2
      _ = 2 * ‖Q‖ * ‖K‖ * R * δ := by ring
  calc |β| * |inner ℝ (Q (x i)) (K (x j)) - inner ℝ (Q (μ (c i))) (K (μ (c j)))|
      ≤ |β| * (2 * ‖Q‖ * ‖K‖ * R * δ) :=
        mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
    _ = 2 * |β| * ‖Q‖ * ‖K‖ * R * δ := by ring

/-- **Metastable $\delta$-Cluster $\implies$ Certified $\varepsilon$-Block Softmax**:
feeding `metastable_qkLogit_eps_block` into `EpsSoftmax.softmaxRow_eps_block`
yields a certified `IsEpsBlock` attention bound with
`ε = Real.exp (4 * |β| * ‖Q‖ * ‖K‖ * R * δ) - 1`. -/
theorem metastable_softmaxRow_eps_block {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (Q K : E →L[ℝ] E) (x : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i : Fin n, ‖x i - μ (c i)‖ ≤ δ)
    (hxR : ∀ i : Fin n, ‖x i‖ ≤ R)
    (hμR : ∀ a : Fin r, ‖μ a‖ ≤ R) :
    ∃ T₂ : Matrix (Fin r) (Fin r) ℝ,
      EpsEquitable.IsEpsBlock (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x)) T₂ c
        (Real.exp (4 * |β| * ‖Q‖ * ‖K‖ * R * δ) - 1) := by
  let ε_logit : ℝ := 2 * |β| * ‖Q‖ * ‖K‖ * R * δ
  have hε_nonneg : 0 ≤ ε_logit := by
    dsimp [ε_logit]
    positivity
  obtain ⟨T₂, hT₂⟩ := EpsSoftmax.softmaxRow_eps_block
    (qkLogitMatrix β Q K x) c (clusterBlockLogit β Q K μ) ε_logit hε_nonneg
    (metastable_qkLogit_eps_block β R δ hR hδ Q K x μ c hdist hxR hμR)
  refine ⟨T₂, fun i j => ?_⟩
  have h4 : 2 * ε_logit = 4 * |β| * ‖Q‖ * ‖K‖ * R * δ := by
    dsimp [ε_logit]
    ring
  rw [← h4]
  exact hT₂ i j

/-- Explicit `EpsEquitablePartition` extracted from a metastable $\delta$-clustered
token configuration. -/
noncomputable def metastable_softmaxRow_epsEquitable {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R δ : ℝ) (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    (Q K : E →L[ℝ] E) (x : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i : Fin n, ‖x i - μ (c i)‖ ≤ δ)
    (hxR : ∀ i : Fin n, ‖x i‖ ≤ R)
    (hμR : ∀ a : Fin r, ‖μ a‖ ≤ R) :
    EpsEquitable.EpsEquitablePartition
      (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x)) r
      (2 * (Real.exp (4 * |β| * ‖Q‖ * ‖K‖ * R * δ) - 1) * n) :=
  let h := Classical.choose_spec
    (metastable_softmaxRow_eps_block β R δ hR hδ Q K x μ c hdist hxR hμR)
  h.toEpsEquitable

/-! ### Overlap-Gap Exponential Leak Suppression (`2608.08922`) -/

/-- **Overlap-Gap Leak Suppression (Exact Ratio Form)**: if query `i` belongs to a
cluster of size `m = fiberCard c (c i)` whose intra-cluster logits exceed an
inter-cluster threshold `s_i` by at least `Δ ≥ 0` (`S i j ≥ s_i + Δ` on `c j = c i`
and `S i j ≤ s_i` on `c j ≠ c i`), then for any inverse temperature `β ≥ 0`,

  `∑_{c j ≠ c i} softmaxRow (β • S) i j ≤ (n - m) / ((n - m) + m · exp(β Δ))`. -/
theorem overlap_gap_leak_le_exact {n r : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin r) (i : Fin n)
    (s_i Δ β : ℝ) (hβ : 0 ≤ β)
    (hintra : ∀ j : Fin n, c j = c i → s_i + Δ ≤ S i j)
    (hinter : ∀ j : Fin n, c j ≠ c i → S i j ≤ s_i) :
    let m : ℝ := (EpsEquitable.fiberCard c (c i) : ℝ)
    ∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i), EpsSoftmax.softmaxRow (β • S) i j
      ≤ ((n : ℝ) - m) / (((n : ℝ) - m) + m * Real.exp (β * Δ)) := by
  intro m
  let intraSet : Finset (Fin n) := Finset.univ.filter (fun j => c j = c i)
  let leakSet : Finset (Fin n) := Finset.univ.filter (fun j => c j ≠ c i)
  have hintra_eq : intraSet = EpsEquitable.fiber c (c i) := rfl
  have hm_pos_nat : 1 ≤ intraSet.card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  have hm_pos : 0 < m := by
    dsimp [m, EpsEquitable.fiberCard]
    rw [← hintra_eq]
    exact_mod_cast hm_pos_nat
  have hcard_part : intraSet.card + leakSet.card = n := by
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => c j = c i) (f := fun _ => (1 : ℕ))
    simpa [intraSet, leakSet] using h
  have hleak_card : (leakSet.card : ℝ) = (n : ℝ) - m := by
    have hcast : (intraSet.card : ℝ) + (leakSet.card : ℝ) = (n : ℝ) := by
      exact_mod_cast hcard_part
    have hm_eq : (intraSet.card : ℝ) = m := rfl
    linarith
  have hnm_nonneg : 0 ≤ (n : ℝ) - m := by
    rw [← hleak_card]
    exact Nat.cast_nonneg _
  let A : ℝ := ∑ j ∈ leakSet, Real.exp ((β • S) i j)
  let B : ℝ := ∑ j ∈ intraSet, Real.exp ((β • S) i j)
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hdenom_split : EpsSoftmax.softmaxDenom (β • S) i = A + B := by
    unfold EpsSoftmax.softmaxDenom
    have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun j => c j = c i) (f := fun j => Real.exp ((β • S) i j))
    rw [← h]
    exact add_comm B A
  have hA_le : A ≤ ((n : ℝ) - m) * Real.exp (β * s_i) := by
    dsimp [A]
    calc ∑ j ∈ leakSet, Real.exp ((β • S) i j)
        ≤ ∑ _j ∈ leakSet, Real.exp (β * s_i) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : c j ≠ c i := (Finset.mem_filter.mp hj).2
          exact Real.exp_le_exp.mpr (by
            simp only [Matrix.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hinter j hne) hβ)
      _ = ((n : ℝ) - m) * Real.exp (β * s_i) := by
          rw [Finset.sum_const, nsmul_eq_mul, hleak_card]
  have hB_ge : m * Real.exp (β * s_i) * Real.exp (β * Δ) ≤ B := by
    dsimp [B]
    calc m * Real.exp (β * s_i) * Real.exp (β * Δ)
        = (intraSet.card : ℝ) * Real.exp (β * (s_i + Δ)) := by
          rw [mul_assoc, ← Real.exp_add, mul_add]
          rfl
      _ = ∑ _j ∈ intraSet, Real.exp (β * (s_i + Δ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ intraSet, Real.exp ((β • S) i j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have heq : c j = c i := (Finset.mem_filter.mp hj).2
          exact Real.exp_le_exp.mpr (by
            simp only [Matrix.smul_apply, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hintra j heq) hβ)
  have hB_pos : 0 < B :=
    lt_of_lt_of_le (mul_pos (mul_pos hm_pos (Real.exp_pos _)) (Real.exp_pos _)) hB_ge
  have hAB_pos : 0 < A + B := by linarith
  have hden_rhs_pos : 0 < ((n : ℝ) - m) + m * Real.exp (β * Δ) :=
    add_pos_of_nonneg_of_pos hnm_nonneg (mul_pos hm_pos (Real.exp_pos _))
  have hlhs_eq :
      (∑ j ∈ leakSet, EpsSoftmax.softmaxRow (β • S) i j) = A / (A + B) := by
    simp only [EpsSoftmax.softmaxRow_apply, hdenom_split]
    rw [← Finset.sum_div]
  change (∑ j ∈ leakSet, EpsSoftmax.softmaxRow (β • S) i j) ≤ _
  rw [hlhs_eq, div_le_div_iff₀ hAB_pos hden_rhs_pos]
  have hcross : A * (m * Real.exp (β * Δ)) ≤ ((n : ℝ) - m) * B := by
    calc A * (m * Real.exp (β * Δ))
        ≤ (((n : ℝ) - m) * Real.exp (β * s_i)) * (m * Real.exp (β * Δ)) :=
          mul_le_mul_of_nonneg_right hA_le (mul_pos hm_pos (Real.exp_pos _)).le
      _ = ((n : ℝ) - m) * (m * Real.exp (β * s_i) * Real.exp (β * Δ)) := by ring
      _ ≤ ((n : ℝ) - m) * B := mul_le_mul_of_nonneg_left hB_ge hnm_nonneg
  nlinarith

/-- **Overlap-Gap Exponential Leak Suppression**: immediate `(n / m) · exp(-β Δ)`
corollary of `overlap_gap_leak_le_exact`. -/
theorem overlap_gap_leak_le_exp_neg {n r : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (c : Fin n → Fin r) (i : Fin n)
    (s_i Δ β : ℝ) (hβ : 0 ≤ β)
    (hintra : ∀ j : Fin n, c j = c i → s_i + Δ ≤ S i j)
    (hinter : ∀ j : Fin n, c j ≠ c i → S i j ≤ s_i) :
    let m : ℝ := (EpsEquitable.fiberCard c (c i) : ℝ)
    ∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i), EpsSoftmax.softmaxRow (β • S) i j
      ≤ ((n : ℝ) / m) * Real.exp (-(β * Δ)) := by
  intro m
  have hexact := overlap_gap_leak_le_exact S c i s_i Δ β hβ hintra hinter
  dsimp at hexact
  have hm_pos_nat : 1 ≤ EpsEquitable.fiberCard c (c i) :=
    Finset.card_pos.mpr ⟨i, EpsEquitable.mem_fiber.mpr rfl⟩
  have hm_pos : 0 < m := Nat.cast_pos.mpr (by omega)
  have hnm_nonneg : 0 ≤ (n : ℝ) - m := by
    have hle : EpsEquitable.fiberCard c (c i) ≤ n := by
      simpa [EpsEquitable.fiberCard] using
        Finset.card_le_univ (EpsEquitable.fiber c (c i))
    have hleR : m ≤ (n : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hden1_pos : 0 < ((n : ℝ) - m) + m * Real.exp (β * Δ) :=
    add_pos_of_nonneg_of_pos hnm_nonneg (mul_pos hm_pos (Real.exp_pos _))
  have hden2_pos : 0 < m * Real.exp (β * Δ) := mul_pos hm_pos (Real.exp_pos _)
  refine hexact.trans ?_
  calc ((n : ℝ) - m) / (((n : ℝ) - m) + m * Real.exp (β * Δ))
      ≤ ((n : ℝ) - m) / (m * Real.exp (β * Δ)) := by
        rw [div_le_div_iff₀ hden1_pos hden2_pos]
        nlinarith [mul_nonneg hnm_nonneg hnm_nonneg]
    _ ≤ (n : ℝ) / (m * Real.exp (β * Δ)) :=
        div_le_div_of_nonneg_right (by linarith) hden2_pos.le
    _ = ((n : ℝ) / m) * Real.exp (-(β * Δ)) := by
        rw [Real.exp_neg, div_mul_eq_div_div, div_eq_mul_inv]

end MetastableClusters

/-! ## §2. Doubly-Exponential Rank Collapse vs. Two-Mechanism Attention Sinks -/

section RankCollapseAndSinks

/-- Pairwise token oscillation `sup_{i, j} ‖X i - X j‖` (`0` when `n = 0`). -/
noncomputable def tokenOsc {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → E) : ℝ :=
  sSup (Set.range (fun p : Fin n × Fin n => ‖X p.1 - X p.2‖))

theorem norm_sub_le_tokenOsc {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → E) (i j : Fin n) :
    ‖X i - X j‖ ≤ tokenOsc X :=
  le_csSup (Set.finite_range _).bddAbove ⟨(i, j), rfl⟩

theorem tokenOsc_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → E) {D : ℝ} (hD : 0 ≤ D) (h : ∀ i j : Fin n, ‖X i - X j‖ ≤ D) :
    tokenOsc X ≤ D := by
  unfold tokenOsc
  rcases isEmpty_or_nonempty (Fin n) with hemp | hne
  · have hrange : Set.range (fun p : Fin n × Fin n => ‖X p.1 - X p.2‖) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨⟨i, _⟩, _⟩ => hemp.false i
    rw [hrange, Real.sSup_empty]
    exact hD
  · refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact h i j

/-- **Doeblin / Ergodic Contraction**: if `P : Matrix (Fin n) (Fin n) ℝ` is
row-stochastic with uniform lower bound `P i k ≥ α`, then for any token
vectors `X : Fin n → E` with pairwise oscillation at most `D ≥ 0`,

  `‖(∑ k, P i k • X k) - (∑ k, P j k • X k)‖ ≤ (1 - n · α) · D`. -/
theorem doeblin_contraction {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin n) (Fin n) ℝ) (α D : ℝ) (hD : 0 ≤ D)
    (hP_lb : ∀ i k : Fin n, α ≤ P i k)
    (hP_stoch : ∀ i : Fin n, ∑ k : Fin n, P i k = 1)
    (X : Fin n → E) (hosc : ∀ k l : Fin n, ‖X k - X l‖ ≤ D)
    (i j : Fin n) :
    ‖(∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)‖
      ≤ (1 - (n : ℝ) * α) * D := by
  let m : Fin n → ℝ := fun k => min (P i k) (P j k)
  let r : Fin n → ℝ := fun k => P i k - m k
  let s : Fin n → ℝ := fun k => P j k - m k
  let θ : ℝ := ∑ k : Fin n, m k
  have hr_nonneg : ∀ k : Fin n, 0 ≤ r k := fun k => sub_nonneg.mpr (min_le_left _ _)
  have hs_nonneg : ∀ k : Fin n, 0 ≤ s k := fun k => sub_nonneg.mpr (min_le_right _ _)
  have hθ_lb : (n : ℝ) * α ≤ θ := by
    calc (n : ℝ) * α
        = ∑ _k : Fin n, α := by simp [Finset.sum_const]
      _ ≤ ∑ k : Fin n, m k :=
          Finset.sum_le_sum fun k _ => le_min (hP_lb i k) (hP_lb j k)
  have hr_sum : (∑ k : Fin n, r k) = 1 - θ := by
    dsimp [r, θ]
    rw [Finset.sum_sub_distrib, hP_stoch i]
  have hs_sum : (∑ k : Fin n, s k) = 1 - θ := by
    dsimp [s, θ]
    rw [Finset.sum_sub_distrib, hP_stoch j]
  have h1θ_nonneg : 0 ≤ 1 - θ := by
    rw [← hr_sum]
    exact Finset.sum_nonneg fun k _ => hr_nonneg k
  have hdiff_rs :
      (∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)
        = (∑ k : Fin n, r k • X k) - (∑ k : Fin n, s k • X k) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sub_smul, ← sub_smul]
    congr 1
    dsimp [r, s]
    ring
  rw [hdiff_rs]
  by_cases h1θ_zero : 1 - θ = 0
  · have hr0 : ∀ k : Fin n, r k = 0 := by
      intro k
      have hsum0 : ∑ x : Fin n, r x = 0 := hr_sum.trans h1θ_zero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hr_nonneg x)).mp hsum0 k
        (Finset.mem_univ k)
    have hs0 : ∀ k : Fin n, s k = 0 := by
      intro k
      have hsum0 : ∑ x : Fin n, s x = 0 := hs_sum.trans h1θ_zero
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hs_nonneg x)).mp hsum0 k
        (Finset.mem_univ k)
    simp only [hr0, hs0, zero_smul, Finset.sum_const_zero, sub_self, norm_zero]
    exact mul_nonneg (by linarith) hD
  · have h1θ_pos : 0 < 1 - θ := lt_of_le_of_ne h1θ_nonneg (Ne.symm h1θ_zero)
    have hdouble :
        (1 - θ) • ((∑ k : Fin n, r k • X k) - (∑ l : Fin n, s l • X l))
          = ∑ k : Fin n, ∑ l : Fin n, (r k * s l) • (X k - X l) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
      congr 1
      · calc (1 - θ) • ∑ k : Fin n, r k • X k
            = ∑ k : Fin n, ((1 - θ) * r k) • X k := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun k _ => smul_smul _ _ _
          _ = ∑ k : Fin n, ∑ l : Fin n, (r k * s l) • X k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Finset.sum_smul, ← Finset.mul_sum, hs_sum, mul_comm]
      · calc (1 - θ) • ∑ l : Fin n, s l • X l
            = ∑ l : Fin n, ((1 - θ) * s l) • X l := by
              rw [Finset.smul_sum]
              exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
          _ = ∑ l : Fin n, ∑ k : Fin n, (r k * s l) • X l := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [← Finset.sum_smul, ← Finset.sum_mul, hr_sum]
          _ = ∑ k : Fin n, ∑ l : Fin n, (r k * s l) • X l := Finset.sum_comm
    have hnorm_double :
        (1 - θ) * ‖(∑ k : Fin n, r k • X k) - (∑ l : Fin n, s l • X l)‖
          ≤ (1 - θ) * ((1 - θ) * D) := by
      calc (1 - θ) * ‖(∑ k : Fin n, r k • X k) - (∑ l : Fin n, s l • X l)‖
          = ‖(1 - θ) • ((∑ k : Fin n, r k • X k) - (∑ l : Fin n, s l • X l))‖ := by
            rw [norm_smul, Real.norm_of_nonneg h1θ_pos.le]
        _ = ‖∑ k : Fin n, ∑ l : Fin n, (r k * s l) • (X k - X l)‖ := by rw [hdouble]
        _ ≤ ∑ k : Fin n, ‖∑ l : Fin n, (r k * s l) • (X k - X l)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin n, ∑ l : Fin n, ‖(r k * s l) • (X k - X l)‖ :=
            Finset.sum_le_sum fun k _ => norm_sum_le _ _
        _ ≤ ∑ k : Fin n, ∑ l : Fin n, (r k * s l) * D := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (hr_nonneg k) (hs_nonneg l))]
            exact mul_le_mul_of_nonneg_left (hosc k l) (mul_nonneg (hr_nonneg k) (hs_nonneg l))
        _ = (1 - θ) * ((1 - θ) * D) := by
            have hfact :
                (∑ k : Fin n, ∑ l : Fin n, r k * s l * D)
                  = (∑ k : Fin n, r k) * (∑ l : Fin n, s l) * D := by
              rw [Finset.sum_mul (Finset.univ : Finset (Fin n)) r (∑ l : Fin n, s l),
                Finset.sum_mul (Finset.univ : Finset (Fin n)) _ D]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
            rw [hfact, hr_sum, hs_sum, mul_assoc]
    have hle1 : ‖(∑ k : Fin n, r k • X k) - (∑ l : Fin n, s l • X l)‖ ≤ (1 - θ) * D :=
      le_of_mul_le_mul_left hnorm_double h1θ_pos
    exact hle1.trans (mul_le_mul_of_nonneg_right (by linarith) hD)

/-- Row-comparison transfer for `EpsSoftmax.softmaxRow`: if any two rows of `S`
differ by at most `ε ≥ 0` in every column, then any two rows of `softmaxRow S`
differ by at most `exp(2 ε) - 1` entrywise. -/
theorem softmaxRow_row_diff_le {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hrow : ∀ a b k : Fin n, |S a k - S b k| ≤ ε) (i j k : Fin n) :
    |EpsSoftmax.softmaxRow S i k - EpsSoftmax.softmaxRow S j k|
      ≤ Real.exp (2 * ε) - 1 := by
  let S' : Matrix (Fin n) (Fin n) ℝ := fun _ col => S j col
  have hS' : EpsSoftmax.softmaxRow S' i k = EpsSoftmax.softmaxRow S j k := rfl
  rw [← hS']
  exact EpsSoftmax.softmaxRow_eps_of_eps S S' ε hε (fun a col => hrow a j col) i k

/-- **Self-Consistent Quadratic Softmax Contraction (`2103.03404`)**: when logit
row variation scales linearly with token oscillation `D` (`|S a k - S b k| ≤ K * D`),
the post-softmax operator contracts oscillation to `n · (exp(2 K D) - 1) · D`. -/
theorem quadratic_softmax_contraction {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix (Fin n) (Fin n) ℝ) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hlogit : ∀ a b k : Fin n, |S a k - S b k| ≤ K * D)
    (X : Fin n → E) (hosc : ∀ k l : Fin n, ‖X k - X l‖ ≤ D)
    (i j : Fin n) :
    let P := EpsSoftmax.softmaxRow S
    ‖(∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)‖
      ≤ (n : ℝ) * (Real.exp (2 * (K * D)) - 1) * D := by
  intro P
  have hKD : 0 ≤ K * D := mul_nonneg hK hD
  have hcenter :
      (∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)
        = ∑ k : Fin n, (P i k - P j k) • (X k - X j) := by
    have hzero : ∑ k : Fin n, (P i k - P j k) • X j = 0 := by
      rw [← Finset.sum_smul, Finset.sum_sub_distrib,
        EpsSoftmax.softmaxRow_rowSum S i, EpsSoftmax.softmaxRow_rowSum S j,
        sub_self, zero_smul]
    calc (∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)
        = ((∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k))
            - ∑ k : Fin n, (P i k - P j k) • X j := by rw [hzero, sub_zero]
      _ = ∑ k : Fin n, (P i k - P j k) • (X k - X j) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← sub_smul, smul_sub]
  rw [hcenter]
  have hexp_nonneg : 0 ≤ Real.exp (2 * (K * D)) - 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp (2 * (K * D)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  calc ‖∑ k : Fin n, (P i k - P j k) • (X k - X j)‖
      ≤ ∑ k : Fin n, ‖(P i k - P j k) • (X k - X j)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, |P i k - P j k| * ‖X k - X j‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _k : Fin n, (Real.exp (2 * (K * D)) - 1) * D := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul
          (softmaxRow_row_diff_le S (K * D) hKD hlogit i j k)
          (hosc k j) (norm_nonneg _) hexp_nonneg
    _ = (n : ℝ) * (Real.exp (2 * (K * D)) - 1) * D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Elementary linear upper bound `exp x - 1 ≤ 2 x` on `[0, 1/2]` proved directly
from `1 - x ≤ exp(-x)`. -/
private theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hneg : 1 - x ≤ Real.exp (-x) := by
    have h := Real.add_one_le_exp (-x)
    linarith
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_le_two : Real.exp x ≤ 2 := by nlinarith [Real.exp_pos x]
  nlinarith

/-- **Quadratic $O(D^2)$ Regime (`4 K D ≤ 1`)**: once `4 * K * D ≤ 1`, softmax
attention contracts oscillation quadratically as `4 · n · K · D ^ 2`. -/
theorem quadratic_softmax_contraction_sq {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix (Fin n) (Fin n) ℝ) (K D : ℝ) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hsmall : 4 * K * D ≤ 1)
    (hlogit : ∀ a b k : Fin n, |S a k - S b k| ≤ K * D)
    (X : Fin n → E) (hosc : ∀ k l : Fin n, ‖X k - X l‖ ≤ D)
    (i j : Fin n) :
    let P := EpsSoftmax.softmaxRow S
    ‖(∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)‖
      ≤ 4 * (n : ℝ) * K * D ^ 2 := by
  intro P
  have hbase := quadratic_softmax_contraction S K D hK hD hlogit X hosc i j
  dsimp at hbase
  have hexp_le : Real.exp (2 * (K * D)) - 1 ≤ 4 * (K * D) := by
    have hlin := exp_sub_one_le_two_mul (x := 2 * (K * D)) (by positivity) (by linarith)
    linarith
  refine hbase.trans ?_
  calc (n : ℝ) * (Real.exp (2 * (K * D)) - 1) * D
      ≤ (n : ℝ) * (4 * (K * D)) * D :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_le (Nat.cast_nonneg n)) hD
    _ = 4 * (n : ℝ) * K * D ^ 2 := by ring

/-- **Discrete Doubly-Exponential Decay**: any nonnegative sequence satisfying
`d (t + 1) ≤ c * d t ^ 2` (`c ≥ 0`) obeys `c * d t ≤ (c * d 0) ^ (2 ^ t)` for all
depths `t : ℕ` (decaying doubly exponentially whenever `c * d 0 < 1`). -/
theorem doubly_exponential_decay (d : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hd : ∀ t : ℕ, 0 ≤ d t) (hstep : ∀ t : ℕ, d (t + 1) ≤ c * (d t) ^ 2) :
    ∀ t : ℕ, c * d t ≤ (c * d 0) ^ (2 ^ t) := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc c * d (t + 1)
        ≤ c * (c * (d t) ^ 2) := mul_le_mul_of_nonneg_left (hstep t) hc
      _ = (c * d t) ^ 2 := by ring
      _ ≤ ((c * d 0) ^ (2 ^ t)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hc (hd t)) ih 2
      _ = (c * d 0) ^ (2 ^ (t + 1)) := by rw [← pow_mul, pow_succ]

/-! ### Two-Mechanism Attention-Sink Escape (`Fin (n + 1)`, Sink at `0`) -/

/-- **Adaptive NOP Sink (Single-Step Drift Arrest)**: on `Fin (n + 1)`, if sink
`0` lies in the value nullspace (`V (X 0) = 0`), all values are bounded by `M ≥ 0`,
and query `i` routes at least `1 - η` attention mass to sink `0`, then the
residual update moves token `i` by at most `η * M`. -/
theorem nop_sink_single_step_drift {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_stoch : ∀ i, ∑ j : Fin (n + 1), P i j = 1)
    (V : E → E) (X : Fin (n + 1) → E)
    (hV0 : V (X 0) = 0)
    (M η : ℝ) (hM : 0 ≤ M)
    (hV_bound : ∀ j : Fin (n + 1), ‖V (X j)‖ ≤ M)
    (i : Fin (n + 1)) (hsink : 1 - η ≤ P i 0) :
    ‖(X i + ∑ j : Fin (n + 1), P i j • V (X j)) - X i‖ ≤ η * M := by
  rw [add_sub_cancel_left, Fin.sum_univ_succ, hV0, smul_zero, zero_add]
  have htail_sum : (∑ j : Fin n, P i j.succ) = 1 - P i 0 := by
    have htot := hP_stoch i
    rw [Fin.sum_univ_succ] at htot
    linarith
  have htail_le : (∑ j : Fin n, P i j.succ) ≤ η := by linarith
  calc ‖∑ j : Fin n, P i j.succ • V (X j.succ)‖
      ≤ ∑ j : Fin n, ‖P i j.succ • V (X j.succ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin n, P i j.succ * ‖V (X j.succ)‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i j.succ)]
    _ ≤ ∑ j : Fin n, P i j.succ * M :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hV_bound j.succ) (hP_nonneg i j.succ)
    _ = (∑ j : Fin n, P i j.succ) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ η * M := mul_le_mul_of_nonneg_right htail_le hM

/-- **Adaptive NOP Sink (Depth-`L` Drift Arrest)**: across `L` residual attention
layers with sink mass `P ℓ i 0 ≥ 1 - η` and `V ℓ (X ℓ 0) = 0`, cumulative drift
is bounded linearly by `L · η · M`. -/
theorem nop_sink_multilayer_drift {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (V : ℕ → E → E) (X : ℕ → Fin (n + 1) → E)
    (M η : ℝ) (hM : 0 ≤ M)
    (hstep : ∀ ℓ i, X (ℓ + 1) i = X ℓ i + ∑ j : Fin (n + 1), P ℓ i j • V ℓ (X ℓ j))
    (hP_nonneg : ∀ ℓ i j, 0 ≤ P ℓ i j)
    (hP_stoch : ∀ ℓ i, ∑ j : Fin (n + 1), P ℓ i j = 1)
    (hV0 : ∀ ℓ, V ℓ (X ℓ 0) = 0)
    (hV_bound : ∀ ℓ j, ‖V ℓ (X ℓ j)‖ ≤ M)
    (i : Fin (n + 1)) (hsink : ∀ ℓ, 1 - η ≤ P ℓ i 0) :
    ∀ L : ℕ, ‖X L i - X 0 i‖ ≤ (L : ℝ) * η * M := by
  intro L
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 := nop_sink_single_step_drift (P L) (hP_nonneg L) (hP_stoch L)
      (V L) (X L) (hV0 L) M η hM (hV_bound L) i (hsink L)
    rw [← hstep L i] at h1
    calc ‖X (L + 1) i - X 0 i‖
        = ‖(X (L + 1) i - X L i) + (X L i - X 0 i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖X (L + 1) i - X L i‖ + ‖X L i - X 0 i‖ := norm_add_le _ _
      _ ≤ η * M + (L : ℝ) * η * M := add_le_add h1 ih
      _ = ((L + 1 : ℕ) : ℝ) * η * M := by push_cast; ring

/-- Extended `(r + 1)`-cell partition on `Fin (n + 1)` placing sink `0` in its
dedicated singleton cell `0` and mapping content token `i.succ` to `(c i).succ`. -/
def sinkCellMap {n r : ℕ} (c : Fin n → Fin r) : Fin (n + 1) → Fin (r + 1) :=
  Fin.cases 0 (fun i => (c i).succ)

/-- Reduced `(r + 1) × (r + 1)` block template for a broadcast sink with
self-absorbing sink row `[1, 0, ..., 0]`, content-to-sink attention `σ : Fin r → ℝ`,
and content-to-content block matrix `B : Matrix (Fin r) (Fin r) ℝ`. -/
def broadcastSinkTemplate {r : ℕ}
    (σ : Fin r → ℝ) (B : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (fun a => Fin.cases (σ a) (fun b => B a b))

/-- **Broadcast Sink Exact `(r + 1)`-Cell Block Decomposition**: a broadcast sink
attention matrix is an exact `0`-block matrix (`IsEpsBlock P ... 0`) over
`sinkCellMap c`, hence also induces an exact `0`-equitable partition. -/
theorem broadcastSink_isExactBlock {n r : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → Fin r) (σ : Fin r → ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (h00 : P 0 0 = 1)
    (h0s : ∀ j : Fin n, P 0 j.succ = 0)
    (hs0 : ∀ i : Fin n, P i.succ 0 = σ (c i))
    (hss : ∀ i j : Fin n, P i.succ j.succ = B (c i) (c j)) :
    EpsEquitable.IsEpsBlock P (broadcastSinkTemplate σ B) (sinkCellMap c) 0 := by
  rw [EpsEquitable.isEpsBlock_zero_iff]
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · simpa [sinkCellMap, broadcastSinkTemplate] using h00
  · simpa [sinkCellMap, broadcastSinkTemplate] using h0s j'
  · simpa [sinkCellMap, broadcastSinkTemplate] using hs0 i'
  · simpa [sinkCellMap, broadcastSinkTemplate] using hss i' j'

/-- Exact `0`-equitable partition induced by `broadcastSink_isExactBlock`. -/
def broadcastSink_epsEquitable {n r : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → Fin r) (σ : Fin r → ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (h00 : P 0 0 = 1)
    (h0s : ∀ j : Fin n, P 0 j.succ = 0)
    (hs0 : ∀ i : Fin n, P i.succ 0 = σ (c i))
    (hss : ∀ i j : Fin n, P i.succ j.succ = B (c i) (c j)) :
    EpsEquitable.EpsEquitablePartition P (r + 1) 0 := by
  have hb := broadcastSink_isExactBlock P c σ B h00 h0s hs0 hss
  simpa using hb.toEpsEquitable

/-- **Broadcast Sink Output Decomposition**: on clustered content tokens
`X j.succ = μ (c j)` with global sink value `V (X 0) = g`, the attention output
at content token `i.succ` decomposes into the rank-1 global bias `σ (c i) • g`
plus the `r`-cell quotient aggregation. -/
theorem broadcastSink_output_decomposition {n r : ℕ} {E : Type*}
    [AddCommGroup E] [Module ℝ E]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → Fin r) (σ : Fin r → ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (V : E → E) (X : Fin (n + 1) → E) (g : E) (μ : Fin r → E)
    (hg : V (X 0) = g)
    (hclust : ∀ j : Fin n, X j.succ = μ (c j))
    (hs0 : ∀ i : Fin n, P i.succ 0 = σ (c i))
    (hss : ∀ i j : Fin n, P i.succ j.succ = B (c i) (c j))
    (i : Fin n) :
    (∑ j : Fin (n + 1), P i.succ j • V (X j))
      = σ (c i) • g
        + ∑ b : Fin r, ((EpsEquitable.fiberCard c b : ℝ) * B (c i) b) • V (μ b) := by
  rw [Fin.sum_univ_succ, hs0 i, hg]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := c) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hfib :
      (∑ j ∈ Finset.univ.filter (fun j => c j = b), P i.succ j.succ • V (X j.succ))
        = ∑ _j ∈ EpsEquitable.fiber c b, (B (c i) b • V (μ b)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hcj : c j = b := (Finset.mem_filter.mp hj).2
    rw [hss i j, hclust j, hcj]
  rw [hfib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, EpsEquitable.fiberCard]

end RankCollapseAndSinks

/-! ## §3. Looped Unitary Walk-Transformer $O(1/K)$ Cesàro Convergence to AAKV -/

section LoopedCesaroAAKV

/-- Distinct real eigenvalues of `G.adj` as a `Finset ℝ`. -/
noncomputable def specFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Finset ℝ :=
  Finset.univ.image G.herm.eigenvalues

/-- **Godsil / AAKV Average Mixing Matrix**: `(aakvMixing G) u v = ∑_λ ‖(E_λ)_{u,v}‖²`,
summed over the distinct eigenvalues of `G.adj`. -/
noncomputable def aakvMixing {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Matrix V V ℝ :=
  fun u v => ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖ ^ 2

/-- **$K$-Loop Cesàro Mixing Matrix**: discrete time average of `G.mixing (k * Δt)`
over `k = 0, 1, ..., K - 1`. -/
noncomputable def loopedCesaroMixing {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (K : ℕ) : Matrix V V ℝ :=
  fun u v => (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G.mixing ((k : ℝ) * Δt) u v

theorem loopedCesaroMixing_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (K : ℕ) (u v : V) :
    0 ≤ loopedCesaroMixing G Δt K u v := by
  unfold loopedCesaroMixing
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun k _ => mixing_nonneg G ((k : ℝ) * Δt) u v)

theorem loopedCesaroMixing_rowSum {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) {K : ℕ} (hK : 1 ≤ K) (u : V) :
    ∑ v : V, loopedCesaroMixing G Δt K u v = 1 := by
  unfold loopedCesaroMixing
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hinner : ∀ k : ℕ, (∑ v : V, G.mixing ((k : ℝ) * Δt) u v) = 1 :=
    fun k => mixing_row_sum G ((k : ℝ) * Δt) u
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact inv_mul_cancel₀ hKne

/-- Non-resonance condition on the loop step `Δt`: no distinct eigenvalue pair
`λ ≠ μ` aliases modulo `2π / Δt` (`exp(i Δt (λ - μ)) ≠ 1`). -/
def IsNonResonantStep {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) : Prop :=
  ∀ lam ∈ specFinset G, ∀ mu ∈ specFinset G, lam ≠ mu →
    Complex.exp (Complex.I * (Δt : ℂ) * ((lam - mu : ℝ) : ℂ)) ≠ 1

/-- Explicit off-diagonal geometric-sum constant governing the `C / K` Cesàro
convergence rate at vertex pair `(u, v)`. -/
noncomputable def cesaroErrorConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (u v : V) : ℝ :=
  ∑ lam ∈ specFinset G,
    ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
      (2 / ‖Complex.exp (-(Complex.I * (Δt : ℂ)) * ((lam - mu : ℝ) : ℂ)) - 1‖)
        * ‖eigenProjEntry G lam u v‖ * ‖eigenProjEntry G mu u v‖

private theorem geom_sum_mul_sub_one (z : ℂ) (K : ℕ) :
    (z - 1) * (∑ k ∈ Finset.range K, z ^ k) = z ^ K - 1 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

private theorem norm_geom_sum_le_two_div {z : ℂ} (hz1 : z ≠ 1) (hznorm : ‖z‖ ≤ 1) (K : ℕ) :
    ‖∑ k ∈ Finset.range K, z ^ k‖ ≤ 2 / ‖z - 1‖ := by
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr hsub_ne
  rw [le_div_iff₀' hpos, ← norm_mul, geom_sum_mul_sub_one]
  calc ‖z ^ K - 1‖
      ≤ ‖z ^ K‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖z‖ ^ K + 1 := by rw [norm_pow, norm_one]
    _ ≤ 1 + 1 := add_le_add_left (pow_le_one₀ (norm_nonneg z) hznorm) 1
    _ = 2 := by norm_num

private theorem evolve_eq_projSum_entry {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (u v : V) :
    G.evolve t u v
      = ∑ lam ∈ specFinset G,
          Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ)) * eigenProjEntry G lam u v := by
  rw [PST.evolve_eq_projSum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [eigenProjEntry_eq_local]

private theorem mixing_eq_double_proj_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (u v : V) :
    G.mixing t u v
      = (∑ lam ∈ specFinset G, ∑ mu ∈ specFinset G,
          Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
            * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))).re := by
  unfold WeightedGraph.mixing
  rw [WeightedGraph.evolve'_eq]
  have hsq : ‖G.evolve t u v‖ ^ 2 = (G.evolve t u v * star (G.evolve t u v)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, evolve_eq_projSum_entry G t u v, star_sum]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [star_mul']
  have hexp_conj :
      star (Complex.exp (-(Complex.I * (t : ℂ)) * (mu : ℂ)))
        = Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [hexp_conj]
  calc (Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ)) * eigenProjEntry G lam u v)
          * (Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)) * star (eigenProjEntry G mu u v))
      = (Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ))
          * Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)))
          * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := by ring
    _ = Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
          * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- **$O(1/K)$ Looped Cesàro Convergence Rate to Godsil's AAKV Matrix**:
for any non-resonant step `Δt` and loop count `1 ≤ K`, the $K$-loop Cesàro
transition average lies within `cesaroErrorConst G Δt u v / K` of the exact
infinite-time AAKV projector overlap `aakvMixing G u v`. -/
theorem loopedCesaroMixing_sub_aakv_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (hnr : IsNonResonantStep G Δt)
    {K : ℕ} (hK : 1 ≤ K) (u v : V) :
    |loopedCesaroMixing G Δt K u v - aakvMixing G u v|
      ≤ cesaroErrorConst G Δt u v / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  let ω : ℝ → ℝ → ℂ :=
    fun lam mu => Complex.exp (-(Complex.I * (Δt : ℂ)) * ((lam - mu : ℝ) : ℂ))
  have hω_pow : ∀ (lam mu : ℝ) (k : ℕ),
      (ω lam mu) ^ k
        = Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * ((lam - mu : ℝ) : ℂ)) := by
    intro lam mu k
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_split :
      (∑ k ∈ Finset.range K, G.mixing ((k : ℝ) * Δt) u v)
        = (K : ℝ) * aakvMixing G u v
          + (∑ lam ∈ specFinset G,
              ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
                (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
                  * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))).re := by
    simp_rw [mixing_eq_double_proj_sum]
    rw [← Complex.re_sum]
    have hswap :
        (∑ k ∈ Finset.range K,
          ∑ lam ∈ specFinset G, ∑ mu ∈ specFinset G,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * ((lam - mu : ℝ) : ℂ))
              * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)))
          = ∑ lam ∈ specFinset G, ∑ mu ∈ specFinset G,
              (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
                * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hω_pow]
    rw [hswap]
    have hdiag_off :
        (∑ lam ∈ specFinset G, ∑ mu ∈ specFinset G,
          (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
            * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)))
          = (∑ lam ∈ specFinset G,
              ∑ mu ∈ (specFinset G).filter (fun mu => lam = mu),
                (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
                  * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)))
            + (∑ lam ∈ specFinset G,
                ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
                  (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
                    * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => ?_
      exact (Finset.sum_filter_add_sum_filter_not (specFinset G) (fun mu => lam = mu) _).symm
    rw [hdiag_off, Complex.add_re]
    congr 1
    rw [Complex.re_sum]
    unfold aakvMixing
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    have hfilt_eq : (specFinset G).filter (fun mu => lam = mu) = {lam} := by
      ext mu
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hlam, h.symm⟩⟩
    rw [hfilt_eq, Finset.sum_singleton]
    have hω_diag : ω lam lam = 1 := by
      dsimp [ω]
      simp
    rw [hω_diag]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcast_mul :
        (K : ℂ) * ((‖eigenProjEntry G lam u v‖ ^ 2 : ℝ) : ℂ)
          = (((K : ℝ) * ‖eigenProjEntry G lam u v‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast_mul, Complex.ofReal_re]
  have hdiff_eq :
      loopedCesaroMixing G Δt K u v - aakvMixing G u v
        = (K : ℝ)⁻¹ * (∑ lam ∈ specFinset G,
            ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
              (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
                * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))).re := by
    unfold loopedCesaroMixing
    rw [hsum_split, mul_add, inv_mul_cancel_left₀ hK_pos.ne', add_sub_cancel_left]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hK_pos), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hK_pos).le
  calc |(∑ lam ∈ specFinset G,
          ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
              * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))).re|
      ≤ ‖∑ lam ∈ specFinset G,
          ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
              * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ∑ lam ∈ specFinset G,
          ‖∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range K, (ω lam mu) ^ k)
              * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ lam ∈ specFinset G,
          ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
            ‖(∑ k ∈ Finset.range K, (ω lam mu) ^ k)
              * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))‖ :=
        Finset.sum_le_sum fun lam _ => norm_sum_le _ _
    _ ≤ cesaroErrorConst G Δt u v := by
        unfold cesaroErrorConst
        refine Finset.sum_le_sum fun lam hlam => Finset.sum_le_sum fun mu hmu_f => ?_
        have hmu : mu ∈ specFinset G := (Finset.mem_filter.mp hmu_f).1
        have hne : lam ≠ mu := (Finset.mem_filter.mp hmu_f).2
        have hω_ne_one : ω lam mu ≠ 1 := by
          intro h1
          apply hnr lam hlam mu hmu hne
          have hprod :
              Complex.exp (Complex.I * (Δt : ℂ) * ((lam - mu : ℝ) : ℂ)) * ω lam mu = 1 := by
            dsimp [ω]
            rw [← Complex.exp_add]
            have hz : Complex.I * (Δt : ℂ) * ((lam - mu : ℝ) : ℂ)
                + -(Complex.I * (Δt : ℂ)) * ((lam - mu : ℝ) : ℂ) = 0 := by ring
            rw [hz, Complex.exp_zero]
          rw [h1, mul_one] at hprod
          exact hprod
        have hω_norm : ‖ω lam mu‖ ≤ 1 := by
          dsimp [ω]
          have harg : -(Complex.I * (Δt : ℂ)) * ((lam - mu : ℝ) : ℂ)
              = ((-(Δt * (lam - mu)) : ℝ) : ℂ) * Complex.I := by
            push_cast
            ring
          rw [harg, Complex.norm_exp_ofReal_mul_I]
        have hgeom := norm_geom_sum_le_two_div hω_ne_one hω_norm K
        rw [norm_mul, norm_mul, norm_star, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)) (norm_nonneg _)

/-- **Asymptotic Cesàro Convergence (`K → ∞`)**: for any non-resonant step `Δt`,
`loopedCesaroMixing G Δt K u v` converges to `aakvMixing G u v`. -/
theorem tendsto_loopedCesaroMixing_aakv {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (hnr : IsNonResonantStep G Δt) (u v : V) :
    Filter.Tendsto (fun K : ℕ => loopedCesaroMixing G Δt K u v)
      Filter.atTop (nhds (aakvMixing G u v)) := by
  let C : ℝ := cesaroErrorConst G Δt u v
  have hzero : Filter.Tendsto (fun K : ℕ => C / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun K : ℕ => aakvMixing G u v - C / (K : ℝ))
      Filter.atTop (nhds (aakvMixing G u v)) := by
    simpa using tendsto_const_nhds.sub hzero
  have hhigh : Filter.Tendsto (fun K : ℕ => aakvMixing G u v + C / (K : ℝ))
      Filter.atTop (nhds (aakvMixing G u v)) := by
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hb := (abs_le.mp (loopedCesaroMixing_sub_aakv_le G Δt hnr hK u v)).1
    dsimp [C]
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hb := (abs_le.mp (loopedCesaroMixing_sub_aakv_le G Δt hnr hK u v)).2
    dsimp [C]
    linarith

/-- Cell-uniform $K$-loop Cesàro transition probability between normalized
cell-indicator states `|C_i⟩` and `|C_j⟩` of an `EquitablePartition`. -/
noncomputable def cellUniformLoopedCesaro {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (Δt : ℝ) (K : ℕ) (i j : I) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
    ‖(P.cellEmbedᴴ * G.evolve ((k : ℝ) * Δt) * P.cellEmbed) i j‖ ^ 2

/-- **Exact Equitable Quotient Intertwining for Looped Cesàro Mixing**:
for any `EquitablePartition` with nonempty cells, the cell-uniform $K$-loop
Cesàro transition probability on `G` coincides identically with the $K$-loop
Cesàro transition probability of the `I × I` symmetric quotient `P.symmQuotient`. -/
theorem cellUniformLoopedCesaro_eq_symmQuotient {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0)
    (Δt : ℝ) (K : ℕ) (i j : I) :
    cellUniformLoopedCesaro P Δt K i j
      = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K,
          ‖NormedSpace.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) • P.symmQuotient) i j‖ ^ 2 := by
  unfold cellUniformLoopedCesaro
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  set s : ℂ := -(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))
  have hBEB :
      P.cellEmbedᴴ * G.evolve ((k : ℝ) * Δt) * P.cellEmbed
        = NormedSpace.exp (s • P.symmQuotient) := by
    calc P.cellEmbedᴴ * G.evolve ((k : ℝ) * Δt) * P.cellEmbed
        = P.cellEmbedᴴ * (NormedSpace.exp (s • G.adj) * P.cellEmbed) := by
          rw [WeightedGraph.evolve, Matrix.mul_assoc]
      _ = P.cellEmbedᴴ * (P.cellEmbed * NormedSpace.exp (s • P.symmQuotient)) := by
          rw [P.exp_smul_adj_mul_cellEmbed s]
      _ = (P.cellEmbedᴴ * P.cellEmbed) * NormedSpace.exp (s • P.symmQuotient) := by
          rw [Matrix.mul_assoc]
      _ = NormedSpace.exp (s • P.symmQuotient) := by
          rw [P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mul]
  rw [hBEB]

/-- When every cell of `P` is internally edgeless (`∀ i, P.symmQuotient i i = 0`,
as in bipartite covers and $\mathbb{F}_2$ parity lifts), `P.symmQuotient` forms a
genuine `WeightedGraph I` whose `loopedCesaroMixing` equals
`cellUniformLoopedCesaro P` at every loop depth `K`. -/
theorem cellUniformLoopedCesaro_eq_quotientGraph {V I : Type*}
    [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I)
    (hne : ∀ i : I, P.cellCard i ≠ 0)
    (hloopless : ∀ i : I, P.symmQuotient i i = 0)
    (Δt : ℝ) (K : ℕ) (i j : I) :
    let Q_graph : WeightedGraph I :=
      { adj := P.symmQuotient
        herm := P.symmQuotient_isHermitian
        loopless := hloopless }
    cellUniformLoopedCesaro P Δt K i j = loopedCesaroMixing Q_graph Δt K i j := by
  intro Q_graph
  rw [cellUniformLoopedCesaro_eq_symmQuotient P hne Δt K i j]
  rfl

end LoopedCesaroAAKV

end MetastableSinkAttention
end Graphplay
