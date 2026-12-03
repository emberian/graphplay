/-
# Graphplay.Integrations.MetastableSinkAttention

**Spectral and metastable dynamics of softmax and unitary walk-transformers:
cluster quotients, doubly-exponential rank collapse, two-mechanism attention
sinks, multi-layer metastability, and $O(1/K)$ looped Cesàro convergence to
Godsil's average mixing matrix.**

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
   - **Attention sinks** on `Fin (n + 1)` with sink token `0`:
     an *adaptive NOP sink* (`V (X 0) = 0`, `P i 0 ≥ 1 - η`) arrests residual
     drift linearly across depth (`‖X_L i - X_0 i‖ ≤ L η M`), while a
     *broadcast sink* induces an `(r + 1)`-cell block decomposition: exactly for
     causal softmax (`causalSoftmaxRow`, whose first row is `[1, 0, …, 0]`), and
     up to `ε` for bidirectional softmax with sink mass `P i 0 ≥ 1 - ε`.
   - **Sink value bound** (`fesser_kakade_sink_value_bound`): an `ε`-sink with
     `δ`-small head outputs has value norm at most `(δ + ε V_max) / (1 - ε)`.
   - **Key-bias non-collapse** (`bos_keyBias_noncollapse`): an exogenous key bias
     on token `0` dominating the content logits keeps sink mass
     `≥ 1 - n exp(-β Δ)` and token oscillation `≥ tokenOsc X₀ - 2 L η M` through
     `L` layers (a sufficient condition; not the causal-mask mechanism of
     arXiv:2504.02732).
   - **Causal row-sum equitability** (`causal_rowSum_equitable`): causal attention
     is exactly row-sum equitable over contiguous cells as soon as the mass into
     earlier cells is cell-constant, although it is an exact entrywise block
     matrix only over singleton content cells
     (`causal_rowSum_equitable_not_exactBlock`).

2′. **Multi-Layer Trajectories**:
   - `residualAttnTraj_metastable`: for identity values, tokens started near
     centroids with overlap gap `Δ` keep bounded spread, overlap gap `≥ Δ / 2`,
     and leak `≤ n exp(-β Δ / 2)` for all depths up to
     `metastableHorizon ∝ exp(β Δ / 2)`.
   - `pureAttnTraj_tokenOsc_doubly_exponential`: residual-free attention with
     contractive values collapses as `c · tokenOsc X_L ≤ (c · tokenOsc X₀) ^ (2 ^ L)`.

3. **Looped Unitary Walk-Transformer and Average Mixing**:
   - For any `WeightedGraph` and non-resonant time step `Δt`
     (`λ ≠ μ ⇒ exp(i Δt (λ - μ)) ≠ 1`), the $K$-loop Cesàro transition average
     `loopedCesaroMixing G Δt K u v = K⁻¹ ∑_{k < K} G.mixing (k Δt) u v`
     converges at an explicit geometric-sum rate `C / K` to Godsil's average
     mixing matrix `StdLib.AverageMixing.avgMixing G = ∑_λ E_λ ∘ E_λ`, and
     intertwines identically with the symmetric quotient of any nonempty
     `EquitablePartition`.
   - The continuous Cesàro limit `WeightedGraph.averageMixing` equals
     `avgMixing` (`averageMixing_eq_avgMixing`), with rate `C / T`.
   - Stopping the looped head at a perfect-state-transfer depth `K · Δt = τ`
     retrieves the target vertex exactly (`looped_walk_pst_retrieval`).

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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Interval.Finset.Fin
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.GodsilRatio
import Graphplay.PST.Cospectrality
import Graphplay.Mixing
import Graphplay.StdLib.AverageMixing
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

/-! ### Causal softmax sinks -/

/-- **Causal (lower-triangular) row softmax**: query `i` attends only to keys
`j ≤ i`, with weights `exp (S i j) / ∑_{k ≤ i} exp (S i k)`. -/
noncomputable def causalSoftmaxRow {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if j ≤ i then Real.exp (S i j) / ∑ k ∈ Finset.Iic i, Real.exp (S i k) else 0

theorem causalSoftmaxDenom_pos {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    0 < ∑ k ∈ Finset.Iic i, Real.exp (S i k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨i, Finset.mem_Iic.mpr le_rfl⟩

theorem causalSoftmaxRow_nonneg {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    0 ≤ causalSoftmaxRow S i j := by
  unfold causalSoftmaxRow
  split_ifs
  · exact div_nonneg (Real.exp_pos _).le (causalSoftmaxDenom_pos S i).le
  · exact le_rfl

theorem causalSoftmaxRow_pos_of_le {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hji : j ≤ i) : 0 < causalSoftmaxRow S i j := by
  unfold causalSoftmaxRow
  rw [ite_eq_left hji]
  exact div_pos (Real.exp_pos _) (causalSoftmaxDenom_pos S i)

theorem causalSoftmaxRow_of_lt {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) : causalSoftmaxRow S i j = 0 := by
  unfold causalSoftmaxRow
  rw [ite_eq_right (not_le.mpr hij)]

/-- Every row of the causal softmax is a probability distribution. -/
theorem causalSoftmaxRow_rowSum {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j : Fin n, causalSoftmaxRow S i j = 1 := by
  unfold causalSoftmaxRow
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter fun j : Fin n => j ≤ i) = Finset.Iic i := by
    ext j
    simp
  rw [hfilter, ← Finset.sum_div]
  exact div_self (causalSoftmaxDenom_pos S i).ne'

/-- The first token of a causal softmax attends only to itself. -/
theorem causalSoftmaxRow_zero_zero {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    causalSoftmaxRow S 0 0 = 1 := by
  have hIic : Finset.Iic (0 : Fin (n + 1)) = {0} := by
    ext j
    simp
  unfold causalSoftmaxRow
  rw [ite_eq_left le_rfl, hIic, Finset.sum_singleton]
  exact div_self (Real.exp_pos _).ne'

theorem causalSoftmaxRow_zero_succ {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (j : Fin n) : causalSoftmaxRow S 0 j.succ = 0 :=
  causalSoftmaxRow_of_lt S (Fin.succ_pos j)

/-- **Causal Broadcast Sink**: for causal softmax attention the sink-row hypotheses
of `broadcastSink_isExactBlock` hold identically, so any cell-uniform content block
structure yields an exact `(r + 1)`-cell block decomposition with sink cell `{0}`. -/
theorem causalSink_isExactBlock {n r : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → Fin r) (σ : Fin r → ℝ) (B : Matrix (Fin r) (Fin r) ℝ)
    (hs0 : ∀ i : Fin n, causalSoftmaxRow S i.succ 0 = σ (c i))
    (hss : ∀ i j : Fin n, causalSoftmaxRow S i.succ j.succ = B (c i) (c j)) :
    EpsEquitable.IsEpsBlock (causalSoftmaxRow S) (broadcastSinkTemplate σ B) (sinkCellMap c) 0 :=
  broadcastSink_isExactBlock (causalSoftmaxRow S) c σ B (causalSoftmaxRow_zero_zero S)
    (causalSoftmaxRow_zero_succ S) hs0 hss

/-- Every causal softmax attention matrix is an exact broadcast-sink block matrix
over the partition into the sink cell `{0}` and singleton content cells. -/
theorem causalSink_isExactBlock_singleton {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    EpsEquitable.IsEpsBlock (causalSoftmaxRow S)
      (broadcastSinkTemplate (fun i : Fin n => causalSoftmaxRow S i.succ 0)
        (fun i j : Fin n => causalSoftmaxRow S i.succ j.succ))
      (sinkCellMap (id : Fin n → Fin n)) 0 :=
  causalSink_isExactBlock S id _ _ (fun _ => rfl) (fun _ _ => rfl)

/-- Singleton content cells are forced: an exact block decomposition of a causal
softmax over `sinkCellMap c` requires `c` to be injective, since the causal mask
distinguishes the two orderings of any pair of content tokens. -/
theorem causalSink_exactBlock_injective {n r : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (c : Fin n → Fin r) (T : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ)
    (hblock : EpsEquitable.IsEpsBlock (causalSoftmaxRow S) T (sinkCellMap c) 0) :
    Function.Injective c := by
  rw [EpsEquitable.isEpsBlock_zero_iff] at hblock
  have key : ∀ i j : Fin n, i < j → c i ≠ c j := by
    intro i j hij hc
    have hcell : sinkCellMap c j.succ = sinkCellMap c i.succ := by
      simp [sinkCellMap, hc]
    have h1 : causalSoftmaxRow S i.succ j.succ = 0 :=
      causalSoftmaxRow_of_lt S (Fin.succ_lt_succ_iff.mpr hij)
    have h2 : 0 < causalSoftmaxRow S j.succ i.succ :=
      causalSoftmaxRow_pos_of_le S (Fin.succ_le_succ_iff.mpr hij.le)
    rw [hblock, hcell] at h1
    rw [hblock, hcell, h1] at h2
    exact lt_irrefl _ h2
  intro i j hc
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hc (key i j h)
  · exact h
  · exact absurd hc.symm (key j i h)

/-! ### Row-sum equitability of causal attention on contiguous cells -/

/-- Under a monotone cell labelling (cells are contiguous intervals in increasing
order), a matrix supported on `j ≤ i` routes no mass from a token into any strictly
later cell. -/
theorem causal_cellMass_eq_zero_of_lt {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP_causal : ∀ i j : Fin n, i < j → P i j = 0)
    (cell : Fin n → Fin r) (hmono : Monotone cell) (i : Fin n) (b : Fin r)
    (hb : cell i < b) :
    ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i j = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjb : cell j = b := (Finset.mem_filter.mp hj).2
  refine hP_causal i j ?_
  by_contra hle
  have hcell := hmono (not_lt.mp hle)
  rw [hjb] at hcell
  exact absurd hb (not_lt.mpr hcell)

/-- Mass routed into cell `b` by a representative token of cell `a` (`0` when the
cell `a` is empty). -/
noncomputable def cellRepMass {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (cell : Fin n → Fin r) (a b : Fin r) : ℝ :=
  if h : ∃ i, cell i = a then
    ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P h.choose j
  else 0

/-- The **lower-triangular cell quotient** of a causal row-stochastic matrix over
contiguous cells: below the diagonal it records the mass a cell sends into an
earlier cell, the diagonal carries the remaining mass, and the entries above the
diagonal vanish. -/
noncomputable def causalIntervalQuotient {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (cell : Fin n → Fin r) : Matrix (Fin r) (Fin r) ℝ :=
  fun a b =>
    if b < a then cellRepMass P cell a b
    else if b = a then 1 - ∑ b' ∈ Finset.Iio a, cellRepMass P cell a b'
    else 0

theorem causalIntervalQuotient_of_lt {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (cell : Fin n → Fin r) {a b : Fin r} (hab : a < b) :
    causalIntervalQuotient P cell a b = 0 := by
  unfold causalIntervalQuotient
  rw [ite_eq_right (not_lt.mpr hab.le), ite_eq_right hab.ne']

theorem causalIntervalQuotient_diag {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (cell : Fin n → Fin r) (a : Fin r) :
    causalIntervalQuotient P cell a a
      = 1 - ∑ b ∈ Finset.Iio a, causalIntervalQuotient P cell a b := by
  have hsum : ∑ b ∈ Finset.Iio a, causalIntervalQuotient P cell a b
      = ∑ b ∈ Finset.Iio a, cellRepMass P cell a b := by
    refine Finset.sum_congr rfl fun b hb => ?_
    unfold causalIntervalQuotient
    rw [ite_eq_left (Finset.mem_Iio.mp hb)]
  rw [hsum]
  unfold causalIntervalQuotient
  rw [ite_eq_right (lt_irrefl a), ite_eq_left rfl]

/-- **Causal attention is row-sum equitable on contiguous cells.**  Let `P` be
row-stochastic and supported on `j ≤ i`, and let `cell` be monotone, so that the
cells are consecutive intervals `C_0 < C_1 < ⋯`.  If the mass a token sends into
each strictly earlier cell depends only on the token's cell, then every block row
sum is cell-constant, with the lower-triangular quotient
`causalIntervalQuotient P cell`: the mass into a later cell vanishes by causality
and the mass into the token's own cell is the complement of the earlier masses. -/
theorem causal_rowSum_equitable {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP_stoch : ∀ i, ∑ j : Fin n, P i j = 1)
    (hP_causal : ∀ i j : Fin n, i < j → P i j = 0)
    (cell : Fin n → Fin r) (hmono : Monotone cell)
    (hearlier : ∀ i i' : Fin n, cell i = cell i' → ∀ b : Fin r, b < cell i →
      ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i j
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i' j)
    (i : Fin n) (b : Fin r) :
    ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i j
      = causalIntervalQuotient P cell (cell i) b := by
  have hex : ∃ i', cell i' = cell i := ⟨i, rfl⟩
  have hrep : ∀ b' : Fin r, b' < cell i →
      cellRepMass P cell (cell i) b'
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = b'), P i j := by
    intro b' hb'
    unfold cellRepMass
    rw [dite_eq_left hex]
    exact (hearlier i hex.choose hex.choose_spec.symm b' hb').symm
  rcases lt_trichotomy b (cell i) with hlt | heq | hgt
  · unfold causalIntervalQuotient
    rw [ite_eq_left hlt, hrep b hlt]
  · subst heq
    rw [causalIntervalQuotient_diag]
    have hQ : ∑ b' ∈ Finset.Iio (cell i), causalIntervalQuotient P cell (cell i) b'
        = ∑ b' ∈ Finset.Iio (cell i),
            ∑ j ∈ Finset.univ.filter (fun j => cell j = b'), P i j := by
      refine Finset.sum_congr rfl fun b' hb' => ?_
      have hlt : b' < cell i := Finset.mem_Iio.mp hb'
      unfold causalIntervalQuotient
      rw [ite_eq_left hlt, hrep b' hlt]
    rw [hQ]
    have htot : ∑ b' : Fin r, ∑ j ∈ Finset.univ.filter (fun j => cell j = b'), P i j = 1 := by
      rw [Finset.sum_fiberwise_of_maps_to (g := cell) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
      exact hP_stoch i
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin r)))
      (p := fun b' => b' < cell i)
      (f := fun b' => ∑ j ∈ Finset.univ.filter (fun j => cell j = b'), P i j)
    have hIio : (Finset.univ.filter fun b' : Fin r => b' < cell i) = Finset.Iio (cell i) := by
      ext b'
      simp
    have hrest : ∑ b' ∈ Finset.univ.filter (fun b' : Fin r => ¬ b' < cell i),
        ∑ j ∈ Finset.univ.filter (fun j => cell j = b'), P i j
          = ∑ j ∈ Finset.univ.filter (fun j => cell j = cell i), P i j := by
      refine Finset.sum_eq_single_of_mem (cell i)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩) fun b' hb' hne => ?_
      have hle : cell i ≤ b' := not_lt.mp (Finset.mem_filter.mp hb').2
      exact causal_cellMass_eq_zero_of_lt P hP_causal cell hmono i b'
        (lt_of_le_of_ne hle (Ne.symm hne))
    rw [hIio, hrest, htot] at hsplit
    linarith
  · rw [causalIntervalQuotient_of_lt P cell hgt]
    exact causal_cellMass_eq_zero_of_lt P hP_causal cell hmono i b hgt

/-- The exact (`ε = 0`) equitable partition of `causal_rowSum_equitable`. -/
def causalIntervalEquitable {n r : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (hP_stoch : ∀ i, ∑ j : Fin n, P i j = 1)
    (hP_causal : ∀ i j : Fin n, i < j → P i j = 0)
    (cell : Fin n → Fin r) (hmono : Monotone cell)
    (hearlier : ∀ i i' : Fin n, cell i = cell i' → ∀ b : Fin r, b < cell i →
      ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i j
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = b), P i' j) :
    EpsEquitable.EpsEquitablePartition P r 0 where
  cells := cell
  uniform_approx := by
    intro b x y hxy
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      causal_rowSum_equitable P hP_stoch hP_causal cell hmono hearlier x b,
      causal_rowSum_equitable P hP_stoch hP_causal cell hmono hearlier y b, hxy, sub_self,
      abs_zero]

/-- `causal_rowSum_equitable` for the causal softmax of any logit matrix. -/
theorem causalSoftmaxRow_rowSum_equitable {n r : ℕ}
    (S : Matrix (Fin n) (Fin n) ℝ) (cell : Fin n → Fin r) (hmono : Monotone cell)
    (hearlier : ∀ i i' : Fin n, cell i = cell i' → ∀ b : Fin r, b < cell i →
      ∑ j ∈ Finset.univ.filter (fun j => cell j = b), causalSoftmaxRow S i j
        = ∑ j ∈ Finset.univ.filter (fun j => cell j = b), causalSoftmaxRow S i' j)
    (i : Fin n) (b : Fin r) :
    ∑ j ∈ Finset.univ.filter (fun j => cell j = b), causalSoftmaxRow S i j
      = causalIntervalQuotient (causalSoftmaxRow S) cell (cell i) b :=
  causal_rowSum_equitable (causalSoftmaxRow S) (causalSoftmaxRow_rowSum S)
    (fun _ _ hij => causalSoftmaxRow_of_lt S hij) cell hmono hearlier i b

theorem sinkCellMap_monotone {n r : ℕ} (c : Fin n → Fin r) (hc : Monotone c) :
    Monotone (sinkCellMap c) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · intro _
    exact Fin.zero_le _
  · refine Fin.cases ?_ (fun j' => ?_) j
    · intro h
      exact absurd h (not_le.mpr (Fin.succ_pos i'))
    · intro h
      simpa [sinkCellMap] using hc (Fin.succ_le_succ_iff.mp h)

theorem sum_sinkCellMap_zero {n r : ℕ} (c : Fin n → Fin r) (f : Fin (n + 1) → ℝ) :
    ∑ j ∈ Finset.univ.filter (fun j => sinkCellMap c j = 0), f j = f 0 := by
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp [sinkCellMap, Fin.succ_ne_zero]

theorem sum_sinkCellMap_succ {n r : ℕ} (c : Fin n → Fin r) (f : Fin (n + 1) → ℝ)
    (b : Fin r) :
    ∑ j ∈ Finset.univ.filter (fun j => sinkCellMap c j = b.succ), f j
      = ∑ j ∈ Finset.univ.filter (fun j => c j = b), f j.succ := by
  rw [Finset.sum_filter, Fin.sum_univ_succ, Finset.sum_filter]
  simp [sinkCellMap, (Fin.succ_ne_zero b).symm]

/-- **BOS instance of causal row-sum equitability.**  For causal softmax attention
with the first token alone in the cell `C_0 = {0}` and the content tokens grouped
into contiguous cells by a monotone `c`, cell-constancy of the mass sent to the
first token and to each strictly earlier content cell makes every block row sum
cell-constant.  The quotient has first row `[1, 0, …, 0]` and first column the
common attention to the first token. -/
theorem causalSink_rowSum_equitable {n r : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (c : Fin n → Fin r) (hc : Monotone c)
    (hsink : ∀ i i' : Fin n, c i = c i' →
      causalSoftmaxRow S i.succ 0 = causalSoftmaxRow S i'.succ 0)
    (hearlier : ∀ i i' : Fin n, c i = c i' → ∀ b : Fin r, b < c i →
      ∑ j ∈ Finset.univ.filter (fun j => c j = b), causalSoftmaxRow S i.succ j.succ
        = ∑ j ∈ Finset.univ.filter (fun j => c j = b), causalSoftmaxRow S i'.succ j.succ) :
    (∀ (i : Fin (n + 1)) (b : Fin (r + 1)),
        ∑ j ∈ Finset.univ.filter (fun j => sinkCellMap c j = b), causalSoftmaxRow S i j
          = causalIntervalQuotient (causalSoftmaxRow S) (sinkCellMap c) (sinkCellMap c i) b) ∧
      causalIntervalQuotient (causalSoftmaxRow S) (sinkCellMap c) 0 0 = 1 ∧
      (∀ i : Fin n, causalSoftmaxRow S i.succ 0
        = causalIntervalQuotient (causalSoftmaxRow S) (sinkCellMap c) (c i).succ 0) := by
  have hall : ∀ (i : Fin (n + 1)) (b : Fin (r + 1)),
      ∑ j ∈ Finset.univ.filter (fun j => sinkCellMap c j = b), causalSoftmaxRow S i j
        = causalIntervalQuotient (causalSoftmaxRow S) (sinkCellMap c) (sinkCellMap c i) b := by
    refine causalSoftmaxRow_rowSum_equitable S (sinkCellMap c) (sinkCellMap_monotone c hc) ?_
    intro i i'
    refine Fin.cases ?_ (fun i₁ => ?_) i
    · intro _ b hb
      exact absurd hb (Fin.not_lt_zero b)
    · refine Fin.cases ?_ (fun i₂ => ?_) i'
      · intro h
        exact absurd h (by simp [sinkCellMap, Fin.succ_ne_zero])
      · intro h b
        have hcc : c i₁ = c i₂ := by simpa [sinkCellMap] using h
        refine Fin.cases ?_ (fun b' => ?_) b
        · intro _
          rw [sum_sinkCellMap_zero, sum_sinkCellMap_zero]
          exact hsink i₁ i₂ hcc
        · intro hb
          have hb' : b' < c i₁ := by simpa [sinkCellMap] using hb
          rw [sum_sinkCellMap_succ, sum_sinkCellMap_succ]
          exact hearlier i₁ i₂ hcc b' hb'
  refine ⟨hall, ?_, fun i => ?_⟩
  · rw [causalIntervalQuotient_diag, Finset.sum_eq_zero fun b hb =>
      absurd (Finset.mem_Iio.mp hb) (Fin.not_lt_zero b), sub_zero]
  · have h := hall i.succ 0
    rw [sum_sinkCellMap_zero] at h
    simpa [sinkCellMap] using h

/-- Logits on three tokens whose causal softmax sends mass `1 / 2` from each of
the tokens `1` and `2` to token `0`. -/
noncomputable def halfSinkLogit : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if i = 2 ∧ j = 0 then Real.log 2 else 0

/-- **Row-sum equitability is strictly weaker than exact blockness on causal
attention.**  For `halfSinkLogit` and the cells `{0}, {1, 2}`, the causal softmax
has cell-constant block row sums, while it is an exact block matrix over these
cells for no template. -/
theorem causal_rowSum_equitable_not_exactBlock :
    (∀ (i : Fin 3) (b : Fin 2),
        ∑ j ∈ Finset.univ.filter (fun j => sinkCellMap (fun _ : Fin 2 => (0 : Fin 1)) j = b),
            causalSoftmaxRow halfSinkLogit i j
          = causalIntervalQuotient (causalSoftmaxRow halfSinkLogit)
              (sinkCellMap (fun _ : Fin 2 => (0 : Fin 1)))
              (sinkCellMap (fun _ : Fin 2 => (0 : Fin 1)) i) b) ∧
      ∀ T : Matrix (Fin 2) (Fin 2) ℝ,
        ¬ EpsEquitable.IsEpsBlock (causalSoftmaxRow halfSinkLogit) T
          (sinkCellMap (fun _ : Fin 2 => (0 : Fin 1))) 0 := by
  have hden : ∀ (i : Fin 3) (f : Fin 3 → ℝ),
      ∑ k ∈ Finset.Iic i, f k = ∑ k : Fin 3, if k ≤ i then f k else 0 := by
    intro i f
    rw [← Finset.sum_filter]
    congr 1
    ext k
    simp
  have h1 : causalSoftmaxRow halfSinkLogit 1 0 = 1 / 2 := by
    unfold causalSoftmaxRow
    rw [hden, Fin.sum_univ_three]
    simp (config := { decide := true }) [halfSinkLogit]
    norm_num
  have h2 : causalSoftmaxRow halfSinkLogit 2 0 = 1 / 2 := by
    unfold causalSoftmaxRow
    rw [hden, Fin.sum_univ_three]
    simp (config := { decide := true }) [halfSinkLogit, Real.exp_log]
    norm_num
  have hhalf : ∀ i : Fin 2, causalSoftmaxRow halfSinkLogit i.succ 0 = 1 / 2 := by
    rw [Fin.forall_fin_two]
    exact ⟨h1, h2⟩
  refine ⟨(causalSink_rowSum_equitable halfSinkLogit (fun _ : Fin 2 => (0 : Fin 1))
    (fun _ _ _ => le_rfl) (fun i i' _ => by rw [hhalf i, hhalf i'])
    (fun i _ _ b hb => absurd hb (Fin.not_lt_zero b))).1, fun T hT => ?_⟩
  have hinj := causalSink_exactBlock_injective halfSinkLogit _ T hT
  exact absurd (hinj (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-! ### Bidirectional `ε`-broadcast sinks -/

/-- **Bidirectional `ε`-Sink**: a row-stochastic attention matrix on `Fin (n + 1)`
in which every query routes mass at least `1 - ε` to token `0` is entrywise within
`ε` of the rank-one matrix all of whose rows equal `[1, 0, …, 0]`.

The statement is phrased as `IsEpsBlock` over `sinkCellMap c` with the pure-sink
template, whose content block is `0`.  The template does not depend on the content
labelling `c`, which is arbitrary and carries no information: the conclusion says
nothing about block structure among the content tokens. -/
theorem broadcastSink_isEpsBlock {n r : ℕ}
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_stoch : ∀ i, ∑ j : Fin (n + 1), P i j = 1)
    (c : Fin n → Fin r) (ε : ℝ) (hsink : ∀ i, 1 - ε ≤ P i 0) :
    EpsEquitable.IsEpsBlock P
      (broadcastSinkTemplate (fun _ : Fin r => 1) (0 : Matrix (Fin r) (Fin r) ℝ))
      (sinkCellMap c) ε := by
  have hcol0 : ∀ a : Fin (r + 1),
      broadcastSinkTemplate (fun _ : Fin r => (1 : ℝ)) (0 : Matrix (Fin r) (Fin r) ℝ) a 0 = 1 := by
    intro a
    refine Fin.cases ?_ (fun a' => ?_) a <;> simp [broadcastSinkTemplate]
  have hcolS : ∀ (a : Fin (r + 1)) (b : Fin r),
      broadcastSinkTemplate (fun _ : Fin r => (1 : ℝ)) (0 : Matrix (Fin r) (Fin r) ℝ) a b.succ
        = 0 := by
    intro a b
    refine Fin.cases ?_ (fun a' => ?_) a <;> simp [broadcastSinkTemplate]
  have htail : ∀ i, (∑ j : Fin n, P i j.succ) = 1 - P i 0 := by
    intro i
    have htot := hP_stoch i
    rw [Fin.sum_univ_succ] at htot
    linarith
  intro i j
  refine Fin.cases ?_ (fun j' => ?_) j
  · have hc0 : sinkCellMap c (0 : Fin (n + 1)) = 0 := by simp [sinkCellMap]
    rw [hc0, hcol0]
    have hle : P i 0 ≤ 1 := by
      have := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin n)))
        (fun j _ => hP_nonneg i j.succ)
      linarith [htail i]
    rw [abs_le]
    constructor <;> linarith [hsink i]
  · have hcs : sinkCellMap c j'.succ = (c j').succ := by simp [sinkCellMap]
    rw [hcs, hcolS, sub_zero, abs_of_nonneg (hP_nonneg i _)]
    have hsingle : P i j'.succ ≤ ∑ j : Fin n, P i j.succ :=
      Finset.single_le_sum (f := fun j : Fin n => P i j.succ)
        (fun j _ => hP_nonneg i j.succ) (Finset.mem_univ j')
    linarith [htail i, hsink i]

/-- **Key-Bias Sink Mass**: if in row `i` the logit of key `0` exceeds every other
logit by at least `Δ`, then at inverse temperature `β ≥ 0` the softmax mass on key
`0` is at least `1 - n · exp (-β Δ)`. -/
theorem softmaxRow_sink_mass_ge {n : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (β Δ : ℝ) (hβ : 0 ≤ β)
    (i : Fin (n + 1)) (hgap : ∀ j : Fin n, S i j.succ + Δ ≤ S i 0) :
    1 - (n : ℝ) * Real.exp (-(β * Δ)) ≤ EpsSoftmax.softmaxRow (β • S) i 0 := by
  have htail_le : ∀ j : Fin n,
      EpsSoftmax.softmaxRow (β • S) i j.succ ≤ Real.exp (-(β * Δ)) := by
    intro j
    rw [EpsSoftmax.softmaxRow_apply, div_le_iff₀ (EpsSoftmax.softmaxDenom_pos _ i)]
    have hZ : Real.exp ((β • S) i 0) ≤ EpsSoftmax.softmaxDenom (β • S) i := by
      unfold EpsSoftmax.softmaxDenom
      exact Finset.single_le_sum (f := fun k => Real.exp ((β • S) i k))
        (fun k _ => (Real.exp_pos _).le) (Finset.mem_univ 0)
    calc Real.exp ((β • S) i j.succ)
        ≤ Real.exp (-(β * Δ)) * Real.exp ((β • S) i 0) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          simp only [Matrix.smul_apply, smul_eq_mul]
          nlinarith [mul_le_mul_of_nonneg_left (hgap j) hβ]
      _ ≤ Real.exp (-(β * Δ)) * EpsSoftmax.softmaxDenom (β • S) i :=
          mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le
  have hsum := EpsSoftmax.softmaxRow_rowSum (β • S) i
  rw [Fin.sum_univ_succ] at hsum
  have htail : (∑ j : Fin n, EpsSoftmax.softmaxRow (β • S) i j.succ)
      ≤ (n : ℝ) * Real.exp (-(β * Δ)) := by
    calc (∑ j : Fin n, EpsSoftmax.softmaxRow (β • S) i j.succ)
        ≤ ∑ _j : Fin n, Real.exp (-(β * Δ)) := Finset.sum_le_sum fun j _ => htail_le j
      _ = (n : ℝ) * Real.exp (-(β * Δ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

/-- Bidirectional softmax with a uniform key-`0` logit gap `Δ` is an
`n · exp (-β Δ)`-broadcast-sink block matrix. -/
theorem softmaxRow_broadcastSink_isEpsBlock {n r : ℕ}
    (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (β Δ : ℝ) (hβ : 0 ≤ β)
    (hgap : ∀ (i : Fin (n + 1)) (j : Fin n), S i j.succ + Δ ≤ S i 0)
    (c : Fin n → Fin r) :
    EpsEquitable.IsEpsBlock (EpsSoftmax.softmaxRow (β • S))
      (broadcastSinkTemplate (fun _ : Fin r => 1) (0 : Matrix (Fin r) (Fin r) ℝ))
      (sinkCellMap c) ((n : ℝ) * Real.exp (-(β * Δ))) :=
  broadcastSink_isEpsBlock _ (fun i j => (EpsSoftmax.softmaxRow_pos _ i j).le)
    (EpsSoftmax.softmaxRow_rowSum _) c _
    (fun i => softmaxRow_sink_mass_ge S β Δ hβ i (hgap i))

/-! ### Sink value bound (Fesser–Kakade, arXiv:2606.08105, Lemma 1) -/

/-- **Uniqueness of the No-Op Sink Value**: let `s` be an `ε`-sink (`ε < 1`) for a
nonempty query set `I` of a row-stochastic attention head with values `v`, and
suppose the head outputs `∑_j P i j • v j` have norm at most `δ` on `I`.  Then
`‖v s‖ ≤ (δ + ε · V_max) / (1 - ε)` whenever `‖v j‖ ≤ V_max` for all `j`. -/
theorem fesser_kakade_sink_value_bound {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_stoch : ∀ i, ∑ j : Fin n, P i j = 1)
    (v : Fin n → E) (s : Fin n) (I : Finset (Fin n)) (hI : I.Nonempty)
    (ε δ V_max : ℝ) (hε : ε < 1)
    (hsink : ∀ i ∈ I, 1 - ε ≤ P i s ∧ ‖∑ j : Fin n, P i j • v j‖ ≤ δ)
    (hV : ∀ j : Fin n, ‖v j‖ ≤ V_max) :
    ‖v s‖ ≤ (δ + ε * V_max) / (1 - ε) := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨hmass, hout⟩ := hsink i hi
  have hVmax : 0 ≤ V_max := (norm_nonneg _).trans (hV s)
  have hadd := Finset.add_sum_erase Finset.univ (fun j => P i j • v j) (Finset.mem_univ s)
  have hsplit : P i s • v s
      = (∑ j : Fin n, P i j • v j) - ∑ j ∈ Finset.univ.erase s, P i j • v j := by
    rw [← hadd, add_sub_cancel_right]
  have hrest_mass : (∑ j ∈ Finset.univ.erase s, P i j) = 1 - P i s := by
    have h := Finset.add_sum_erase Finset.univ (fun j => P i j) (Finset.mem_univ s)
    rw [hP_stoch i] at h
    linarith
  have hrest : ‖∑ j ∈ Finset.univ.erase s, P i j • v j‖ ≤ (1 - P i s) * V_max := by
    calc ‖∑ j ∈ Finset.univ.erase s, P i j • v j‖
        ≤ ∑ j ∈ Finset.univ.erase s, ‖P i j • v j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase s, P i j * V_max := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i j)]
          exact mul_le_mul_of_nonneg_left (hV j) (hP_nonneg i j)
      _ = (1 - P i s) * V_max := by rw [← Finset.sum_mul, hrest_mass]
  have h1 : P i s * ‖v s‖ ≤ δ + ε * V_max := by
    calc P i s * ‖v s‖ = ‖P i s • v s‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i s)]
      _ ≤ ‖∑ j : Fin n, P i j • v j‖ + ‖∑ j ∈ Finset.univ.erase s, P i j • v j‖ := by
          rw [hsplit]
          exact norm_sub_le _ _
      _ ≤ δ + (1 - P i s) * V_max := add_le_add hout hrest
      _ ≤ δ + ε * V_max := by nlinarith
  rw [le_div_iff₀ (by linarith)]
  nlinarith [norm_nonneg (v s)]

/-! ### Non-collapse under an exogenous key bias on the first token -/

theorem tokenOsc_nonneg {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (X : Fin n → E) : 0 ≤ tokenOsc X := by
  unfold tokenOsc
  refine Real.sSup_nonneg ?_
  rintro _ ⟨p, rfl⟩
  exact norm_nonneg _

/-- A sink row is within `η · M` of the sink value: if query `i` routes mass at
least `1 - η` to token `0` and every value lies within `M` of the sink value, then
`‖∑_j P i j • V (X j) - V (X 0)‖ ≤ η · M`. -/
theorem sink_output_sub_sinkValue_le {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_stoch : ∀ i, ∑ j : Fin (n + 1), P i j = 1)
    (V : E → E) (X : Fin (n + 1) → E) (M η : ℝ) (hM : 0 ≤ M)
    (hVosc : ∀ j : Fin (n + 1), ‖V (X j) - V (X 0)‖ ≤ M)
    (i : Fin (n + 1)) (hsink : 1 - η ≤ P i 0) :
    ‖(∑ j : Fin (n + 1), P i j • V (X j)) - V (X 0)‖ ≤ η * M := by
  have hcenter : (∑ j : Fin (n + 1), P i j • V (X j)) - V (X 0)
      = ∑ j : Fin n, P i j.succ • (V (X j.succ) - V (X 0)) := by
    have h1 : (∑ j : Fin (n + 1), P i j • (V (X j) - V (X 0)))
        = (∑ j : Fin (n + 1), P i j • V (X j)) - V (X 0) := by
      simp only [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hP_stoch i, one_smul]
    rw [← h1, Fin.sum_univ_succ, sub_self, smul_zero, zero_add]
  have htail_sum : (∑ j : Fin n, P i j.succ) = 1 - P i 0 := by
    have htot := hP_stoch i
    rw [Fin.sum_univ_succ] at htot
    linarith
  rw [hcenter]
  calc ‖∑ j : Fin n, P i j.succ • (V (X j.succ) - V (X 0))‖
      ≤ ∑ j : Fin n, ‖P i j.succ • (V (X j.succ) - V (X 0))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, P i j.succ * M := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i j.succ)]
        exact mul_le_mul_of_nonneg_left (hVosc j.succ) (hP_nonneg i j.succ)
    _ = (∑ j : Fin n, P i j.succ) * M := (Finset.sum_mul _ _ _).symm
    _ ≤ η * M := mul_le_mul_of_nonneg_right (by linarith) hM

/-- **Single-Layer Sink Non-Collapse**: one residual attention layer in which every
query routes mass at least `1 - η` to token `0` lowers the pairwise token
oscillation by at most `2 · η · M`, where `M` bounds the deviation of the values
from the sink value.  The common sink contribution `V (X 0)` cancels in every
pairwise difference. -/
theorem sink_step_tokenOsc_ge {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j)
    (hP_stoch : ∀ i, ∑ j : Fin (n + 1), P i j = 1)
    (V : E → E) (X : Fin (n + 1) → E) (M η : ℝ) (hM : 0 ≤ M)
    (hVosc : ∀ j : Fin (n + 1), ‖V (X j) - V (X 0)‖ ≤ M)
    (hsink : ∀ i, 1 - η ≤ P i 0) :
    tokenOsc X - 2 * η * M
      ≤ tokenOsc (fun i => X i + ∑ j : Fin (n + 1), P i j • V (X j)) := by
  set X' : Fin (n + 1) → E := fun i => X i + ∑ j : Fin (n + 1), P i j • V (X j) with hX'
  have hη : 0 ≤ η := by
    have hle : P 0 0 ≤ 1 := by
      rw [← hP_stoch 0]
      exact Finset.single_le_sum (f := fun j => P 0 j) (fun j _ => hP_nonneg 0 j)
        (Finset.mem_univ 0)
    linarith [hsink 0]
  have hout := fun i => sink_output_sub_sinkValue_le P hP_nonneg hP_stoch V X M η hM hVosc i
    (hsink i)
  have hpair : ∀ i j, ‖X i - X j‖ ≤ tokenOsc X' + 2 * η * M := by
    intro i j
    have hdecomp : X i - X j
        = (X' i - X' j)
          - (((∑ k : Fin (n + 1), P i k • V (X k)) - V (X 0))
            - ((∑ k : Fin (n + 1), P j k • V (X k)) - V (X 0))) := by
      simp only [hX']
      abel
    rw [hdecomp]
    calc ‖(X' i - X' j)
            - (((∑ k : Fin (n + 1), P i k • V (X k)) - V (X 0))
              - ((∑ k : Fin (n + 1), P j k • V (X k)) - V (X 0)))‖
        ≤ ‖X' i - X' j‖
            + ‖((∑ k : Fin (n + 1), P i k • V (X k)) - V (X 0))
              - ((∑ k : Fin (n + 1), P j k • V (X k)) - V (X 0))‖ := norm_sub_le _ _
      _ ≤ ‖X' i - X' j‖
            + (‖(∑ k : Fin (n + 1), P i k • V (X k)) - V (X 0)‖
              + ‖(∑ k : Fin (n + 1), P j k • V (X k)) - V (X 0)‖) :=
          add_le_add le_rfl (norm_sub_le _ _)
      _ ≤ tokenOsc X' + (η * M + η * M) :=
          add_le_add (norm_sub_le_tokenOsc X' i j) (add_le_add (hout i) (hout j))
      _ = tokenOsc X' + 2 * η * M := by ring
  have hD : 0 ≤ tokenOsc X' + 2 * η * M :=
    add_nonneg (tokenOsc_nonneg X') (mul_nonneg (mul_nonneg (by norm_num) hη) hM)
  linarith [tokenOsc_le X hD hpair]

/-- Query–key logits with an exogenous additive key bias `b` on token `0`:
`S i j = ⟨Q (x i), K (x j)⟩ + b · [j = 0]`. -/
noncomputable def bosLogit {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : ℝ) (Q K : E →L[ℝ] E) (x : Fin (n + 1) → E) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j => inner ℝ (Q (x i)) (K (x j)) + if j = 0 then b else 0

/-- Depth-`ℓ` residual self-attention trajectory with BOS key bias `b`, inverse
temperature `β`, and value map `V`:
`X_{ℓ+1} i = X_ℓ i + ∑_j softmax (β • bosLogit b Q K X_ℓ) i j • V (X_ℓ j)`. -/
noncomputable def bosAttnTraj {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β b : ℝ) (Q K : E →L[ℝ] E) (V : E → E) (X₀ : Fin (n + 1) → E) :
    ℕ → Fin (n + 1) → E
  | 0 => X₀
  | ℓ + 1 => fun i =>
      bosAttnTraj β b Q K V X₀ ℓ i
        + ∑ j : Fin (n + 1),
            EpsSoftmax.softmaxRow (β • bosLogit b Q K (bosAttnTraj β b Q K V X₀ ℓ)) i j
              • V (bosAttnTraj β b Q K V X₀ ℓ j)

/-- Tokens of `bosAttnTraj` grow at most linearly in depth when the value map is
bounded by `M_V`. -/
theorem bosAttnTraj_norm_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β b R M_V : ℝ) (Q K : E →L[ℝ] E) (V : E → E) (X₀ : Fin (n + 1) → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) (hV : ∀ x, ‖V x‖ ≤ M_V) :
    ∀ (ℓ : ℕ) (i : Fin (n + 1)), ‖bosAttnTraj β b Q K V X₀ ℓ i‖ ≤ R + ℓ * M_V := by
  intro ℓ
  induction ℓ with
  | zero => intro i; simpa [bosAttnTraj] using hX₀ i
  | succ ℓ ih =>
    intro i
    set X := bosAttnTraj β b Q K V X₀ ℓ with hX
    set P := EpsSoftmax.softmaxRow (β • bosLogit b Q K X) with hP
    have hout : ‖∑ j : Fin (n + 1), P i j • V (X j)‖ ≤ M_V := by
      calc ‖∑ j : Fin (n + 1), P i j • V (X j)‖
          ≤ ∑ j : Fin (n + 1), ‖P i j • V (X j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (n + 1), P i j * M_V := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (EpsSoftmax.softmaxRow_pos _ i j).le]
            exact mul_le_mul_of_nonneg_left (hV _) (EpsSoftmax.softmaxRow_pos _ i j).le
        _ = M_V := by rw [← Finset.sum_mul, EpsSoftmax.softmaxRow_rowSum, one_mul]
    calc ‖bosAttnTraj β b Q K V X₀ (ℓ + 1) i‖
        = ‖X i + ∑ j : Fin (n + 1), P i j • V (X j)‖ := rfl
      _ ≤ ‖X i‖ + ‖∑ j : Fin (n + 1), P i j • V (X j)‖ := norm_add_le _ _
      _ ≤ (R + ℓ * M_V) + M_V := add_le_add (ih i) hout
      _ = R + ((ℓ + 1 : ℕ) : ℝ) * M_V := by push_cast; ring

/-- Key-`0` logit gap of `bosLogit` on tokens of norm at most `ρ`. -/
theorem bosLogit_gap {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b ρ : ℝ) (Q K : E →L[ℝ] E) (x : Fin (n + 1) → E)
    (hx : ∀ i, ‖x i‖ ≤ ρ) (i : Fin (n + 1)) (j : Fin n) :
    bosLogit b Q K x i j.succ + (b - 2 * ‖Q‖ * ‖K‖ * ρ ^ 2) ≤ bosLogit b Q K x i 0 := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hx i)
  have hbound : ∀ k : Fin (n + 1), |inner ℝ (Q (x i)) (K (x k))| ≤ ‖Q‖ * ‖K‖ * ρ ^ 2 := by
    intro k
    calc |inner ℝ (Q (x i)) (K (x k))|
        ≤ ‖Q (x i)‖ * ‖K (x k)‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Q‖ * ρ) * (‖K‖ * ρ) :=
          mul_le_mul ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx i) (norm_nonneg Q)))
            ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hx k) (norm_nonneg K)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg Q) hρ)
      _ = ‖Q‖ * ‖K‖ * ρ ^ 2 := by ring
  have h0 := abs_le.mp (hbound 0)
  have hj := abs_le.mp (hbound j.succ)
  unfold bosLogit
  rw [ite_eq_right (Fin.succ_ne_zero j), ite_eq_left rfl]
  linarith [h0.1, hj.2]

/-- **Non-collapse under a dominating key bias on token `0`.**  Let the value map
satisfy `‖V x‖ ≤ M_V` and `‖V x - V y‖ ≤ M`, let the initial tokens have norm at
most `R`, and let an exogenous additive key bias `b` on token `0` dominate the
content logits through depth `L`: `Δ + 2 ‖Q‖ ‖K‖ (R + L · M_V)² ≤ b`.  Then at every
layer `ℓ ≤ L` of `bosAttnTraj`

* every query routes mass at least `1 - n · exp (-β Δ)` to token `0`, and
* `tokenOsc X_ℓ ≥ tokenOsc X₀ - 2 · ℓ · (n · exp (-β Δ)) · M`.

The bias `b` is a parameter of the model, of size quadratic in the depth, and the
attention here is bidirectional.  This is a sufficient condition for a persistent
sink in the style of the attention-sink literature (arXiv:2606.08105); it is not
the mechanism of Barbero et al. (arXiv:2504.02732), where the sink on the first
token arises from the causal mask with no exogenous bias. -/
theorem bos_keyBias_noncollapse {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β b R M_V M Δ : ℝ) (hβ : 0 ≤ β)
    (Q K : E →L[ℝ] E) (V : E → E) (X₀ : Fin (n + 1) → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) (hV : ∀ x, ‖V x‖ ≤ M_V) (hVosc : ∀ x y, ‖V x - V y‖ ≤ M)
    (L : ℕ) (hgap : Δ + 2 * ‖Q‖ * ‖K‖ * (R + L * M_V) ^ 2 ≤ b) :
    (∀ ℓ ≤ L, ∀ i : Fin (n + 1),
        1 - (n : ℝ) * Real.exp (-(β * Δ))
          ≤ EpsSoftmax.softmaxRow (β • bosLogit b Q K (bosAttnTraj β b Q K V X₀ ℓ)) i 0) ∧
    (∀ ℓ ≤ L,
        tokenOsc X₀ - 2 * ℓ * ((n : ℝ) * Real.exp (-(β * Δ))) * M
          ≤ tokenOsc (bosAttnTraj β b Q K V X₀ ℓ)) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hX₀ 0)
  have hMV : 0 ≤ M_V := (norm_nonneg _).trans (hV 0)
  have hM : 0 ≤ M := (norm_nonneg _).trans (hVosc 0 0)
  have hattn : ∀ ℓ ≤ L, ∀ i : Fin (n + 1),
      1 - (n : ℝ) * Real.exp (-(β * Δ))
        ≤ EpsSoftmax.softmaxRow (β • bosLogit b Q K (bosAttnTraj β b Q K V X₀ ℓ)) i 0 := by
    intro ℓ hℓ i
    refine softmaxRow_sink_mass_ge _ β Δ hβ i fun j => ?_
    have hnorm := bosAttnTraj_norm_le β b R M_V Q K V X₀ hX₀ hV ℓ
    have hgapℓ := bosLogit_gap b (R + ℓ * M_V) Q K _ hnorm i j
    have hℓR : (ℓ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hℓ
    have hmono : (R + ℓ * M_V) ^ 2 ≤ (R + L * M_V) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg hR (mul_nonneg (Nat.cast_nonneg ℓ) hMV))
        (by nlinarith) 2
    have hQK : 0 ≤ 2 * ‖Q‖ * ‖K‖ :=
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg Q)) (norm_nonneg K)
    have := mul_le_mul_of_nonneg_left hmono hQK
    linarith
  refine ⟨hattn, ?_⟩
  intro ℓ
  induction ℓ with
  | zero => intro _; simp [bosAttnTraj]
  | succ ℓ ih =>
    intro hℓ
    have hℓ' : ℓ ≤ L := Nat.le_of_succ_le hℓ
    set X := bosAttnTraj β b Q K V X₀ ℓ with hX
    have hstep := sink_step_tokenOsc_ge
      (EpsSoftmax.softmaxRow (β • bosLogit b Q K X))
      (fun i j => (EpsSoftmax.softmaxRow_pos _ i j).le)
      (EpsSoftmax.softmaxRow_rowSum _) V X M ((n : ℝ) * Real.exp (-(β * Δ))) hM
      (fun j => hVosc _ _) (hattn ℓ hℓ')
    have hrec : bosAttnTraj β b Q K V X₀ (ℓ + 1)
        = fun i => X i + ∑ j : Fin (n + 1),
            EpsSoftmax.softmaxRow (β • bosLogit b Q K X) i j • V (X j) := rfl
    rw [hrec]
    have ih' := ih hℓ'
    push_cast
    linarith

end RankCollapseAndSinks

/-! ## §2′. Multi-Layer Trajectories: Cluster Metastability and Rank Collapse -/

section Trajectories

/-- Depth-`ℓ` residual self-attention trajectory: iterate `residualAttnStep` with
the softmax attention of the current tokens,
`x_{ℓ+1} = residualAttnStep Δt (softmaxRow (qkLogitMatrix β Q K x_ℓ)) W_V x_ℓ`. -/
noncomputable def residualAttnTraj {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δt β : ℝ) (Q K : E →L[ℝ] E) (W_V : E → E) (x₀ : Fin n → E) : ℕ → Fin n → E
  | 0 => x₀
  | ℓ + 1 =>
      residualAttnStep Δt
        (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K (residualAttnTraj Δt β Q K W_V x₀ ℓ)))
        W_V (residualAttnTraj Δt β Q K W_V x₀ ℓ)

/-- Exact `r`-clustering is preserved along the whole residual trajectory. -/
theorem residualAttnTraj_preserves_clusters {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δt β : ℝ) (Q K : E →L[ℝ] E) (W_V : E → E)
    (x₀ : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hclust : ∀ i : Fin n, x₀ i = μ (c i)) (ℓ : ℕ) :
    ∃ μ' : Fin r → E, ∀ i : Fin n, residualAttnTraj Δt β Q K W_V x₀ ℓ i = μ' (c i) := by
  induction ℓ with
  | zero => exact ⟨μ, hclust⟩
  | succ ℓ ih =>
    obtain ⟨μ', hμ'⟩ := ih
    refine ⟨fun a => μ' a + Δt • ∑ b : Fin r,
      clusterQuotientAttn (clusterBlockLogit β Q K μ') c a b • W_V (μ' b), fun i => ?_⟩
    exact residualAttnStep_preserves_clusters Δt β Q K W_V _ μ' c hμ' i

theorem smul_qkLogitMatrix_one {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K : E →L[ℝ] E) (x : Fin n → E) :
    β • qkLogitMatrix 1 Q K x = qkLogitMatrix β Q K x := by
  ext i j
  simp [qkLogitMatrix]

/-- **One-Layer Cluster Drift**: let the tokens `x` lie within `d` of centroids
`ν (c i)`, with all tokens and centroids of norm at most `ρ`, and let `P` be
row-stochastic with inter-cluster leak at most `ε` in every row.  One residual
step with identity values and step `κ ≥ 0` keeps the tokens within
`(1 + κ) · d + 2 κ ρ ε` of the dilated centroids `(1 + κ) • ν (c i)`, and of norm
at most `(1 + κ) · ρ`. -/
theorem residualAttnStep_cluster_drift {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (κ ρ d ε : ℝ) (hκ : 0 ≤ κ) (hd : 0 ≤ d)
    (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nonneg : ∀ i j, 0 ≤ P i j) (hP_stoch : ∀ i, ∑ j : Fin n, P i j = 1)
    (x : Fin n → E) (ν : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i, ‖x i - ν (c i)‖ ≤ d) (hxρ : ∀ i, ‖x i‖ ≤ ρ) (hνρ : ∀ a, ‖ν a‖ ≤ ρ)
    (hleak : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i), P i j ≤ ε)
    (i : Fin n) :
    ‖residualAttnStep κ P id x i‖ ≤ (1 + κ) * ρ ∧
      ‖residualAttnStep κ P id x i - (1 + κ) • ν (c i)‖ ≤ (1 + κ) * d + 2 * κ * ρ * ε := by
  have hρ : 0 ≤ ρ := (norm_nonneg _).trans (hxρ i)
  constructor
  · unfold residualAttnStep
    have hsum : ‖∑ j : Fin n, P i j • id (x j)‖ ≤ ρ := by
      calc ‖∑ j : Fin n, P i j • id (x j)‖
          ≤ ∑ j : Fin n, ‖P i j • id (x j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, P i j * ρ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i j)]
            exact mul_le_mul_of_nonneg_left (hxρ j) (hP_nonneg i j)
        _ = ρ := by rw [← Finset.sum_mul, hP_stoch i, one_mul]
    calc ‖x i + κ • ∑ j : Fin n, P i j • id (x j)‖
        ≤ ‖x i‖ + ‖κ • ∑ j : Fin n, P i j • id (x j)‖ := norm_add_le _ _
      _ ≤ ρ + κ * ρ := by
          rw [norm_smul, Real.norm_of_nonneg hκ]
          exact add_le_add (hxρ i) (mul_le_mul_of_nonneg_left hsum hκ)
      _ = (1 + κ) * ρ := by ring
  · have hcenter : (∑ j : Fin n, P i j • (x j - ν (c i)))
        = (∑ j : Fin n, P i j • id (x j)) - ν (c i) := by
      simp only [smul_sub, id]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hP_stoch i, one_smul]
    have hdecomp : residualAttnStep κ P id x i - (1 + κ) • ν (c i)
        = (x i - ν (c i)) + κ • ∑ j : Fin n, P i j • (x j - ν (c i)) := by
      unfold residualAttnStep
      rw [hcenter]
      module
    have hterm : ∀ j : Fin n,
        ‖x j - ν (c i)‖ ≤ d + if c j ≠ c i then 2 * ρ else 0 := by
      intro j
      by_cases hj : c j = c i
      · rw [ite_eq_right (not_not.mpr hj), add_zero, ← hj]
        exact hdist j
      · rw [ite_eq_left hj]
        calc ‖x j - ν (c i)‖ ≤ ‖x j‖ + ‖ν (c i)‖ := norm_sub_le _ _
          _ ≤ ρ + ρ := add_le_add (hxρ j) (hνρ _)
          _ ≤ d + 2 * ρ := by linarith
    have hsum : ‖∑ j : Fin n, P i j • (x j - ν (c i))‖ ≤ d + 2 * ρ * ε := by
      calc ‖∑ j : Fin n, P i j • (x j - ν (c i))‖
          ≤ ∑ j : Fin n, ‖P i j • (x j - ν (c i))‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, (P i j * d + if c j ≠ c i then P i j * (2 * ρ) else 0) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (hP_nonneg i j)]
            have h := mul_le_mul_of_nonneg_left (hterm j) (hP_nonneg i j)
            by_cases hj : c j ≠ c i
            · rw [ite_eq_left hj] at h ⊢
              linarith
            · rw [ite_eq_right hj] at h ⊢
              linarith
        _ = d + (∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i), P i j) * (2 * ρ) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP_stoch i, one_mul,
              ← Finset.sum_filter, Finset.sum_mul]
        _ ≤ d + ε * (2 * ρ) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right (hleak i) (by linarith))
        _ = d + 2 * ρ * ε := by ring
    rw [hdecomp]
    calc ‖(x i - ν (c i)) + κ • ∑ j : Fin n, P i j • (x j - ν (c i))‖
        ≤ ‖x i - ν (c i)‖ + ‖κ • ∑ j : Fin n, P i j • (x j - ν (c i))‖ := norm_add_le _ _
      _ ≤ d + κ * (d + 2 * ρ * ε) := by
          rw [norm_smul, Real.norm_of_nonneg hκ]
          exact add_le_add (hdist i) (mul_le_mul_of_nonneg_left hsum hκ)
      _ = (1 + κ) * d + 2 * κ * ρ * ε := by ring

/-- **Token Overlap Threshold from Centroid Overlap Gap**: if the tokens lie within
`d` of their centroids `ν (c i)` (all of norm at most `ρ`) and the centroid overlaps
have gap `G` (`⟨Q ν_a, K ν_b⟩ + G ≤ ⟨Q ν_a, K ν_a⟩` for `a ≠ b`), then the threshold
`s = ⟨Q ν_a, K ν_a⟩ - G + 2 ‖Q‖ ‖K‖ ρ d` (`a = c i`) separates the inter-cluster
overlaps of query `i` from its intra-cluster overlaps with margin
`G - 4 ‖Q‖ ‖K‖ ρ d`. -/
theorem cluster_overlap_threshold {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ d G : ℝ) (hρ : 0 ≤ ρ) (hd : 0 ≤ d)
    (Q K : E →L[ℝ] E) (x : Fin n → E) (ν : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i, ‖x i - ν (c i)‖ ≤ d) (hxρ : ∀ i, ‖x i‖ ≤ ρ) (hνρ : ∀ a, ‖ν a‖ ≤ ρ)
    (hgap : ∀ a b : Fin r, a ≠ b → inner ℝ (Q (ν a)) (K (ν b)) + G ≤ inner ℝ (Q (ν a)) (K (ν a)))
    (i : Fin n) :
    (∀ k, c k ≠ c i → inner ℝ (Q (x i)) (K (x k))
        ≤ inner ℝ (Q (ν (c i))) (K (ν (c i))) - G + 2 * ‖Q‖ * ‖K‖ * ρ * d) ∧
    (∀ j, c j = c i →
        (inner ℝ (Q (ν (c i))) (K (ν (c i))) - G + 2 * ‖Q‖ * ‖K‖ * ρ * d)
          + (G - 4 * ‖Q‖ * ‖K‖ * ρ * d) ≤ inner ℝ (Q (x i)) (K (x j))) := by
  have hblock := metastable_qkLogit_eps_block 1 ρ d hρ hd Q K x ν c hdist hxρ hνρ
  constructor
  · intro k hk
    have hik := abs_le.mp (hblock i k)
    simp only [qkLogitMatrix, clusterBlockLogit, one_mul, abs_one, mul_one] at hik
    have hg := hgap (c i) (c k) (Ne.symm hk)
    linarith [hik.2]
  · intro j hj
    have hij := abs_le.mp (hblock i j)
    simp only [qkLogitMatrix, clusterBlockLogit, one_mul, abs_one, mul_one] at hij
    rw [hj] at hij
    linarith [hij.1]

/-- Per-layer leak scale of the metastable regime:
`2 · Δt · R · n · exp (-β Δ / 2)`. -/
noncomputable def metastableLeakRate (n : ℕ) (Δt β R Δ : ℝ) : ℝ :=
  2 * Δt * R * ((n : ℝ) * Real.exp (-(β * (Δ / 2))))

theorem metastableLeakRate_nonneg (n : ℕ) {Δt β R Δ : ℝ} (hΔt : 0 ≤ Δt) (hR : 0 ≤ R) :
    0 ≤ metastableLeakRate n Δt β R Δ := by
  unfold metastableLeakRate
  have := Real.exp_pos (-(β * (Δ / 2)))
  positivity

/-- **Multi-Layer Cluster Metastability (discrete Grönwall bootstrap).**
Consider the residual self-attention trajectory with identity values, step
`Δt ≥ 0` and inverse temperature `β ≥ 0`, started within `δ₀` of centroids
`μ (c i)` whose overlaps have gap `Δ`:
`⟨Q μ_a, K μ_b⟩ + Δ ≤ ⟨Q μ_a, K μ_a⟩` for `a ≠ b`.  Write
`E = metastableLeakRate n Δt β R Δ = 2 Δt R n exp (-β Δ / 2)` and suppose the depth
`L` satisfies `8 ‖Q‖ ‖K‖ R (δ₀ + L · E) ≤ Δ`.  Then at every layer `ℓ ≤ L`:

* **bounded spread**: every token stays within `(1 + Δt) ^ ℓ · (δ₀ + ℓ · E)` of
  its dilated centroid `(1 + Δt) ^ ℓ • μ (c i)`;
* **persistent overlap gap**: intra-cluster overlaps exceed inter-cluster overlaps
  by at least `Δ / 2`;
* **exponentially small leak**: every query routes at most `n · exp (-β Δ / 2)`
  attention mass outside its own cluster. -/
theorem residualAttnTraj_metastable {n r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Δt β R δ₀ Δ : ℝ) (hΔt : 0 ≤ Δt) (hβ : 0 ≤ β) (hR : 0 ≤ R) (hδ₀ : 0 ≤ δ₀) (hΔ : 0 ≤ Δ)
    (Q K : E →L[ℝ] E) (x₀ : Fin n → E) (μ : Fin r → E) (c : Fin n → Fin r)
    (hdist : ∀ i, ‖x₀ i - μ (c i)‖ ≤ δ₀) (hxR : ∀ i, ‖x₀ i‖ ≤ R) (hμR : ∀ a, ‖μ a‖ ≤ R)
    (hgap : ∀ a b : Fin r, a ≠ b →
      inner ℝ (Q (μ a)) (K (μ b)) + Δ ≤ inner ℝ (Q (μ a)) (K (μ a)))
    (L : ℕ)
    (hL : 8 * ‖Q‖ * ‖K‖ * R * (δ₀ + L * metastableLeakRate n Δt β R Δ) ≤ Δ) :
    ∀ ℓ ≤ L,
      (∀ i, ‖residualAttnTraj Δt β Q K id x₀ ℓ i - (1 + Δt) ^ ℓ • μ (c i)‖
          ≤ (1 + Δt) ^ ℓ * (δ₀ + ℓ * metastableLeakRate n Δt β R Δ)) ∧
      (∀ i j k, c j = c i → c k ≠ c i →
          inner ℝ (Q (residualAttnTraj Δt β Q K id x₀ ℓ i))
              (K (residualAttnTraj Δt β Q K id x₀ ℓ k)) + Δ / 2
            ≤ inner ℝ (Q (residualAttnTraj Δt β Q K id x₀ ℓ i))
              (K (residualAttnTraj Δt β Q K id x₀ ℓ j))) ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i),
          EpsSoftmax.softmaxRow (qkLogitMatrix β Q K (residualAttnTraj Δt β Q K id x₀ ℓ)) i j
            ≤ (n : ℝ) * Real.exp (-(β * (Δ / 2)))) := by
  set g : ℝ := 1 + Δt with hg_def
  set E₀ : ℝ := metastableLeakRate n Δt β R Δ with hE₀_def
  have hg1 : 1 ≤ g := by linarith
  have hg0 : 0 < g := by linarith
  have hE₀ : 0 ≤ E₀ := metastableLeakRate_nonneg n hΔt hR
  have hQK : 0 ≤ ‖Q‖ * ‖K‖ := mul_nonneg (norm_nonneg Q) (norm_nonneg K)
  have hlayer : ∀ ℓ ≤ L, ∀ x : Fin n → E,
      (∀ i, ‖x i‖ ≤ g ^ ℓ * R) →
      (∀ i, ‖x i - g ^ ℓ • μ (c i)‖ ≤ g ^ ℓ * (δ₀ + ℓ * E₀)) →
      (∀ i j k, c j = c i → c k ≠ c i →
          inner ℝ (Q (x i)) (K (x k)) + Δ / 2 ≤ inner ℝ (Q (x i)) (K (x j))) ∧
      (∀ i, ∑ j ∈ Finset.univ.filter (fun j => c j ≠ c i),
          EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x) i j
            ≤ (n : ℝ) * Real.exp (-(β * (Δ / 2)))) := by
    intro ℓ hℓ x hxn hxd
    have hgℓ : 0 < g ^ ℓ := pow_pos hg0 ℓ
    have hgℓ1 : 1 ≤ g ^ ℓ := one_le_pow₀ hg1
    have hgg1 : 1 ≤ g ^ ℓ * g ^ ℓ := one_le_mul_of_one_le_of_one_le hgℓ1 hgℓ1
    have hdℓ : 0 ≤ δ₀ + ℓ * E₀ := add_nonneg hδ₀ (mul_nonneg (Nat.cast_nonneg ℓ) hE₀)
    have hdL : δ₀ + ℓ * E₀ ≤ δ₀ + L * E₀ := by
      have hcast : (ℓ : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hℓ
      have := mul_le_mul_of_nonneg_right hcast hE₀
      linarith
    have hsmall : 4 * ‖Q‖ * ‖K‖ * R * (δ₀ + ℓ * E₀) ≤ Δ / 2 := by
      have h8 : 0 ≤ 8 * ‖Q‖ * ‖K‖ * R := by positivity
      have := mul_le_mul_of_nonneg_left hdL h8
      linarith
    have hνgap : ∀ a b : Fin r, a ≠ b →
        inner ℝ (Q (g ^ ℓ • μ a)) (K (g ^ ℓ • μ b)) + g ^ ℓ * g ^ ℓ * Δ
          ≤ inner ℝ (Q (g ^ ℓ • μ a)) (K (g ^ ℓ • μ a)) := by
      intro a b hab
      simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      have := mul_le_mul_of_nonneg_left (hgap a b hab) (mul_pos hgℓ hgℓ).le
      linarith
    have hνρ : ∀ a, ‖g ^ ℓ • μ a‖ ≤ g ^ ℓ * R := by
      intro a
      rw [norm_smul, Real.norm_of_nonneg hgℓ.le]
      exact mul_le_mul_of_nonneg_left (hμR a) hgℓ.le
    have hmargin : Δ / 2 ≤ g ^ ℓ * g ^ ℓ * Δ
        - 4 * ‖Q‖ * ‖K‖ * (g ^ ℓ * R) * (g ^ ℓ * (δ₀ + ℓ * E₀)) := by
      have hscale : 4 * ‖Q‖ * ‖K‖ * (g ^ ℓ * R) * (g ^ ℓ * (δ₀ + ℓ * E₀))
          = g ^ ℓ * g ^ ℓ * (4 * ‖Q‖ * ‖K‖ * R * (δ₀ + ℓ * E₀)) := by ring
      rw [hscale]
      have h1 := mul_le_mul_of_nonneg_left hsmall (mul_pos hgℓ hgℓ).le
      have h2 := mul_le_mul_of_nonneg_right hgg1 (by linarith : (0 : ℝ) ≤ Δ / 2)
      linarith
    have hthr := fun i => cluster_overlap_threshold (g ^ ℓ * R) (g ^ ℓ * (δ₀ + ℓ * E₀))
      (g ^ ℓ * g ^ ℓ * Δ) (mul_nonneg hgℓ.le hR) (mul_nonneg hgℓ.le hdℓ) Q K x
      (fun a => g ^ ℓ • μ a) c hxd hxn hνρ hνgap i
    refine ⟨fun i j k hj hk => ?_, fun i => ?_⟩
    · have h1 := (hthr i).1 k hk
      have h2 := (hthr i).2 j hj
      linarith
    · have hm_pos_nat : 1 ≤ EpsEquitable.fiberCard c (c i) :=
        Finset.card_pos.mpr ⟨i, EpsEquitable.mem_fiber.mpr rfl⟩
      have hm1 : (1 : ℝ) ≤ (EpsEquitable.fiberCard c (c i) : ℝ) := by exact_mod_cast hm_pos_nat
      have hleak := overlap_gap_leak_le_exp_neg (qkLogitMatrix 1 Q K x) c i
        (inner ℝ (Q (g ^ ℓ • μ (c i))) (K (g ^ ℓ • μ (c i))) - g ^ ℓ * g ^ ℓ * Δ
          + 2 * ‖Q‖ * ‖K‖ * (g ^ ℓ * R) * (g ^ ℓ * (δ₀ + ℓ * E₀))) (Δ / 2) β hβ
        (fun j hj => by
          have h := (hthr i).2 j hj
          simp only [qkLogitMatrix, one_mul]
          linarith)
        (fun j hj => by
          have h := (hthr i).1 j hj
          simp only [qkLogitMatrix, one_mul]
          linarith)
      rw [smul_qkLogitMatrix_one] at hleak
      refine hleak.trans ?_
      exact mul_le_mul_of_nonneg_right
        (div_le_self (Nat.cast_nonneg n) hm1) (Real.exp_pos _).le
  have hinv : ∀ ℓ ≤ L,
      (∀ i, ‖residualAttnTraj Δt β Q K id x₀ ℓ i‖ ≤ g ^ ℓ * R) ∧
      (∀ i, ‖residualAttnTraj Δt β Q K id x₀ ℓ i - g ^ ℓ • μ (c i)‖
          ≤ g ^ ℓ * (δ₀ + ℓ * E₀)) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro _
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simpa [residualAttnTraj] using hxR i
      · simpa [residualAttnTraj] using hdist i
    | succ ℓ ih =>
      intro hℓ
      have hℓ' : ℓ ≤ L := Nat.le_of_succ_le hℓ
      obtain ⟨hxn, hxd⟩ := ih hℓ'
      have hgℓ : 0 < g ^ ℓ := pow_pos hg0 ℓ
      have hdℓ : 0 ≤ δ₀ + ℓ * E₀ := add_nonneg hδ₀ (mul_nonneg (Nat.cast_nonneg ℓ) hE₀)
      set x := residualAttnTraj Δt β Q K id x₀ ℓ with hx
      have hνρ : ∀ a, ‖g ^ ℓ • μ a‖ ≤ g ^ ℓ * R := by
        intro a
        rw [norm_smul, Real.norm_of_nonneg hgℓ.le]
        exact mul_le_mul_of_nonneg_left (hμR a) hgℓ.le
      have hdrift := fun i => residualAttnStep_cluster_drift Δt (g ^ ℓ * R)
        (g ^ ℓ * (δ₀ + ℓ * E₀)) ((n : ℝ) * Real.exp (-(β * (Δ / 2)))) hΔt
        (mul_nonneg hgℓ.le hdℓ)
        (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x))
        (fun i j => (EpsSoftmax.softmaxRow_pos _ i j).le)
        (EpsSoftmax.softmaxRow_rowSum _) x (fun a => g ^ ℓ • μ a) c hxd hxn hνρ
        (hlayer ℓ hℓ' x hxn hxd).2 i
      have hrec : residualAttnTraj Δt β Q K id x₀ (ℓ + 1)
          = residualAttnStep Δt (EpsSoftmax.softmaxRow (qkLogitMatrix β Q K x)) id x := rfl
      rw [hrec]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · refine (hdrift i).1.trans (le_of_eq ?_)
        rw [pow_succ]
        ring
      · have h := (hdrift i).2
        have hsm : (1 + Δt) • g ^ ℓ • μ (c i) = g ^ (ℓ + 1) • μ (c i) := by
          rw [smul_smul, pow_succ, mul_comm]
        rw [hsm] at h
        refine h.trans ?_
        have hE : 2 * Δt * (g ^ ℓ * R) * ((n : ℝ) * Real.exp (-(β * (Δ / 2)))) = g ^ ℓ * E₀ := by
          rw [hE₀_def]
          unfold metastableLeakRate
          ring
        rw [hE, pow_succ]
        push_cast
        have hmono : g ^ ℓ * E₀ ≤ g ^ ℓ * g * E₀ := by
          have := mul_le_mul_of_nonneg_left hg1 (mul_nonneg hgℓ.le hE₀)
          nlinarith
        nlinarith
  intro ℓ hℓ
  obtain ⟨hxn, hxd⟩ := hinv ℓ hℓ
  obtain ⟨hgapℓ, hleakℓ⟩ := hlayer ℓ hℓ _ hxn hxd
  exact ⟨hxd, hgapℓ, hleakℓ⟩

/-- **Metastability Horizon** `T_meta = (Δ / (8 ‖Q‖ ‖K‖ R) - δ₀) / (2 Δt R n) · exp (β Δ / 2)`,
exponentially long in the overlap gap. -/
noncomputable def metastableHorizon {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (Δt β R δ₀ Δ : ℝ) (Q K : E →L[ℝ] E) : ℝ :=
  (Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀) / (2 * Δt * R * n) * Real.exp (β * (Δ / 2))

/-- Every depth `L ≤ metastableHorizon` satisfies the depth hypothesis of
`residualAttnTraj_metastable`. -/
theorem depth_bound_of_le_metastableHorizon {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (n : ℕ) (Δt β R δ₀ Δ : ℝ) (Q K : E →L[ℝ] E)
    (hn : 0 < n) (hΔt : 0 < Δt) (hR : 0 < R) (hQ : 0 < ‖Q‖) (hK : 0 < ‖K‖)
    (L : ℕ) (hL : (L : ℝ) ≤ metastableHorizon n Δt β R δ₀ Δ Q K) :
    8 * ‖Q‖ * ‖K‖ * R * (δ₀ + L * metastableLeakRate n Δt β R Δ) ≤ Δ := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hA : 0 < 2 * Δt * R * n := by positivity
  have hB : 0 < 8 * ‖Q‖ * ‖K‖ * R := by positivity
  have hexp : Real.exp (β * (Δ / 2)) * Real.exp (-(β * (Δ / 2))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hem : 0 < Real.exp (-(β * (Δ / 2))) := Real.exp_pos _
  have hrate : metastableLeakRate n Δt β R Δ
      = 2 * Δt * R * n * Real.exp (-(β * (Δ / 2))) := by
    unfold metastableLeakRate
    ring
  have h1 : (L : ℝ) * metastableLeakRate n Δt β R Δ ≤ Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀ := by
    have hmul := mul_le_mul_of_nonneg_right hL (mul_pos hA hem).le
    unfold metastableHorizon at hmul
    have hcancel : (Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀) / (2 * Δt * R * n)
          * Real.exp (β * (Δ / 2)) * (2 * Δt * R * n * Real.exp (-(β * (Δ / 2))))
        = Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀ := by
      calc (Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀) / (2 * Δt * R * n)
            * Real.exp (β * (Δ / 2)) * (2 * Δt * R * n * Real.exp (-(β * (Δ / 2))))
          = (Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀) / (2 * Δt * R * n) * (2 * Δt * R * n)
              * (Real.exp (β * (Δ / 2)) * Real.exp (-(β * (Δ / 2)))) := by ring
        _ = Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀ := by
            rw [hexp, mul_one, div_mul_cancel₀ _ hA.ne']
    rw [hcancel] at hmul
    rw [hrate]
    exact hmul
  have h2 := mul_le_mul_of_nonneg_left h1 hB.le
  have h3 : 8 * ‖Q‖ * ‖K‖ * R * (Δ / (8 * ‖Q‖ * ‖K‖ * R) - δ₀)
      = Δ - 8 * ‖Q‖ * ‖K‖ * R * δ₀ := by
    rw [mul_sub, mul_div_cancel₀ _ hB.ne']
  linarith

/-! ### Trajectory-level doubly-exponential collapse of pure attention -/

/-- Depth-`ℓ` pure (residual-free) self-attention trajectory
`X_{ℓ+1} i = W_V (∑_j softmaxRow (qkLogitMatrix β Q K X_ℓ) i j • X_ℓ j)`. -/
noncomputable def pureAttnTraj {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K W_V : E →L[ℝ] E) (X₀ : Fin n → E) : ℕ → Fin n → E
  | 0 => X₀
  | ℓ + 1 => fun i =>
      W_V (∑ j : Fin n,
        EpsSoftmax.softmaxRow (qkLogitMatrix β Q K (pureAttnTraj β Q K W_V X₀ ℓ)) i j
          • pureAttnTraj β Q K W_V X₀ ℓ j)

/-- A contractive value map keeps the pure-attention tokens in the initial ball. -/
theorem pureAttnTraj_norm_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X₀ : Fin n → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) :
    ∀ (ℓ : ℕ) (i : Fin n), ‖pureAttnTraj β Q K W_V X₀ ℓ i‖ ≤ R := by
  intro ℓ
  induction ℓ with
  | zero => exact hX₀
  | succ ℓ ih =>
    intro i
    set X := pureAttnTraj β Q K W_V X₀ ℓ with hX
    set P := EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) with hP
    have hsum : ‖∑ j : Fin n, P i j • X j‖ ≤ R := by
      calc ‖∑ j : Fin n, P i j • X j‖
          ≤ ∑ j : Fin n, ‖P i j • X j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, P i j * R := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_smul, Real.norm_of_nonneg (EpsSoftmax.softmaxRow_pos _ i j).le]
            exact mul_le_mul_of_nonneg_left (ih j) (EpsSoftmax.softmaxRow_pos _ i j).le
        _ = R := by rw [← Finset.sum_mul, EpsSoftmax.softmaxRow_rowSum, one_mul]
    calc ‖pureAttnTraj β Q K W_V X₀ (ℓ + 1) i‖
        = ‖W_V (∑ j : Fin n, P i j • X j)‖ := rfl
      _ ≤ ‖W_V‖ * ‖∑ j : Fin n, P i j • X j‖ := W_V.le_opNorm _
      _ ≤ 1 * R := mul_le_mul hW hsum (norm_nonneg _) zero_le_one
      _ = R := one_mul R

/-- **One-Layer Quadratic Collapse of Pure Attention**: on tokens of norm at most
`R` with oscillation `D = tokenOsc X` in the regime `4 |β| ‖Q‖ ‖K‖ R · D ≤ 1`, one
pure-attention layer with contractive values has oscillation at most
`4 n |β| ‖Q‖ ‖K‖ R · D²`. -/
theorem pureAttn_step_tokenOsc_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X : Fin n → E)
    (hXR : ∀ i, ‖X i‖ ≤ R) (hR : 0 ≤ R)
    (hsmall : 4 * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X ≤ 1) :
    tokenOsc (fun i => W_V (∑ j : Fin n,
        EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • X j))
      ≤ 4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X ^ 2 := by
  set D := tokenOsc X with hD
  have hD0 : 0 ≤ D := tokenOsc_nonneg X
  have hKc : 0 ≤ |β| * ‖Q‖ * ‖K‖ * R := by positivity
  have hlogit : ∀ a b k : Fin n,
      |qkLogitMatrix β Q K X a k - qkLogitMatrix β Q K X b k|
        ≤ (|β| * ‖Q‖ * ‖K‖ * R) * D := by
    intro a b k
    unfold qkLogitMatrix
    rw [← mul_sub, ← inner_sub_left, ← map_sub, abs_mul]
    calc |β| * |inner ℝ (Q (X a - X b)) (K (X k))|
        ≤ |β| * (‖Q (X a - X b)‖ * ‖K (X k)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg β)
      _ ≤ |β| * ((‖Q‖ * D) * (‖K‖ * R)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
          exact mul_le_mul
            ((Q.le_opNorm _).trans
              (mul_le_mul_of_nonneg_left (norm_sub_le_tokenOsc X a b) (norm_nonneg Q)))
            ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hXR k) (norm_nonneg K)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg Q) hD0)
      _ = (|β| * ‖Q‖ * ‖K‖ * R) * D := by ring
  refine tokenOsc_le _ (by positivity) fun i j => ?_
  have hq := quadratic_softmax_contraction_sq (qkLogitMatrix β Q K X)
    (|β| * ‖Q‖ * ‖K‖ * R) D hKc hD0 hsmall hlogit X (norm_sub_le_tokenOsc X) i j
  dsimp only at hq
  calc ‖W_V (∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i k • X k)
          - W_V (∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) j k • X k)‖
      = ‖W_V ((∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i k • X k)
          - (∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) j k • X k))‖ := by
        rw [map_sub]
    _ ≤ ‖W_V‖ * ‖(∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i k • X k)
          - (∑ k : Fin n, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) j k • X k)‖ :=
        W_V.le_opNorm _
    _ ≤ 1 * (4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * D ^ 2) :=
        mul_le_mul hW hq (norm_nonneg _) zero_le_one
    _ = 4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * D ^ 2 := one_mul _

/-- **Trajectory-Level Doubly-Exponential Rank Collapse (`2103.03404`)**: for the
pure self-attention trajectory with contractive values (`‖W_V‖ ≤ 1`) started in
the ball of radius `R`, put `c = 4 n |β| ‖Q‖ ‖K‖ R`.  If `c · tokenOsc X₀ ≤ 1`,
then at every depth `L`

  `c · tokenOsc (pureAttnTraj β Q K W_V X₀ L) ≤ (c · tokenOsc X₀) ^ (2 ^ L)`. -/
theorem pureAttnTraj_tokenOsc_doubly_exponential {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X₀ : Fin n → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) (hR : 0 ≤ R)
    (hq : 4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀ ≤ 1) (L : ℕ) :
    4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc (pureAttnTraj β Q K W_V X₀ L)
      ≤ (4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀) ^ (2 ^ L) := by
  set Kc : ℝ := |β| * ‖Q‖ * ‖K‖ * R with hKc_def
  set c : ℝ := 4 * (n : ℝ) * Kc with hc_def
  set d : ℕ → ℝ := fun ℓ => tokenOsc (pureAttnTraj β Q K W_V X₀ ℓ) with hd_def
  have hKc : 0 ≤ Kc := by positivity
  have hc : 0 ≤ c := by positivity
  have hd0 : ∀ ℓ, 0 ≤ d ℓ := fun ℓ => tokenOsc_nonneg _
  have hnorm := pureAttnTraj_norm_le β R Q K W_V hW X₀ hX₀
  -- `c * d ℓ ≤ 1` places layer `ℓ` in the quadratic regime.
  have hregime : ∀ ℓ, c * d ℓ ≤ 1 → 4 * Kc * d ℓ ≤ 1 := by
    intro ℓ hℓ
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      have hzero : d ℓ ≤ 0 := tokenOsc_le _ le_rfl fun i _ => i.elim0
      have : d ℓ = 0 := le_antisymm hzero (hd0 ℓ)
      rw [this]
      norm_num
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hnn : 4 * Kc * d ℓ ≤ c * d ℓ := by
        rw [hc_def]
        have := mul_le_mul_of_nonneg_right hn1 (mul_nonneg (mul_nonneg (by norm_num) hKc) (hd0 ℓ) :
          (0 : ℝ) ≤ 4 * Kc * d ℓ)
        linarith
      linarith
  have hstep_of : ∀ ℓ, c * d ℓ ≤ 1 → d (ℓ + 1) ≤ c * d ℓ ^ 2 := by
    intro ℓ hℓ
    have h := pureAttn_step_tokenOsc_le β R Q K W_V hW (pureAttnTraj β Q K W_V X₀ ℓ)
      (hnorm ℓ) hR (hregime ℓ hℓ)
    exact h
  have hle_one : ∀ ℓ, c * d ℓ ≤ 1 := by
    intro ℓ
    induction ℓ with
    | zero => exact hq
    | succ ℓ ih =>
      calc c * d (ℓ + 1) ≤ c * (c * d ℓ ^ 2) := mul_le_mul_of_nonneg_left (hstep_of ℓ ih) hc
        _ = (c * d ℓ) ^ 2 := by ring
        _ ≤ 1 := pow_le_one₀ (mul_nonneg hc (hd0 ℓ)) ih
  exact doubly_exponential_decay d c hc hd0 (fun t => hstep_of t (hle_one t)) L

/-- Explicit form of `pureAttnTraj_tokenOsc_doubly_exponential`:
`tokenOsc X_L ≤ c⁻¹ · q ^ (2 ^ L)` with `c = 4 n |β| ‖Q‖ ‖K‖ R > 0` and
`q = c · tokenOsc X₀ ≤ 1`. -/
theorem pureAttnTraj_tokenOsc_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X₀ : Fin n → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) (hR : 0 ≤ R)
    (hc : 0 < 4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R))
    (hq : 4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀ ≤ 1) (L : ℕ) :
    tokenOsc (pureAttnTraj β Q K W_V X₀ L)
      ≤ (4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R))⁻¹
        * (4 * (n : ℝ) * (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀) ^ (2 ^ L) := by
  have h := pureAttnTraj_tokenOsc_doubly_exponential β R Q K W_V hW X₀ hX₀ hR hq L
  rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
  exact h

/-! ### N-free quadratic contraction via softmax ℓ^∞ → ℓ^1 Lipschitz -/

private theorem softmaxRow_row_eq' (S : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :
    EpsSoftmax.softmaxRow S j k
      = EpsSoftmax.softmaxRow (Matrix.updateRow S i (S j)) i k := by
  unfold EpsSoftmax.softmaxRow
  simp [Matrix.updateRow_apply]

/-- **N-free quadratic softmax contraction** (via `softmaxRow_l1_lipschitz`).  If
logit rows differ by at most `κ * D` entrywise and tokens oscillate by at most `D`,
the softmax-weighted difference is at most `κ * D²`, with no factor of `n`. -/
theorem quadratic_softmax_contraction_nfree {n : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Matrix (Fin n) (Fin n) ℝ) (κ D : ℝ) (_hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hlogit : ∀ a b k : Fin n, |S a k - S b k| ≤ κ * D)
    (X : Fin n → E) (hosc : ∀ k l : Fin n, ‖X k - X l‖ ≤ D)
    (i j : Fin n) :
    let P := EpsSoftmax.softmaxRow S
    ‖(∑ k : Fin n, P i k • X k) - (∑ k : Fin n, P j k • X k)‖
      ≤ κ * D ^ 2 := by
  intro P
  have hrowsum_diff : ∑ k : Fin n, (P i k - P j k) = 0 := by
    rw [Finset.sum_sub_distrib, EpsSoftmax.softmaxRow_rowSum, EpsSoftmax.softmaxRow_rowSum,
      sub_self]
  set S' := Matrix.updateRow S i (S j) with hS'
  have hl1 : ∑ k : Fin n, |P i k - P j k| ≤ κ * D := by
    have hP'eq : ∀ k, EpsSoftmax.softmaxRow S' i k = P j k :=
      fun k => (softmaxRow_row_eq' S i j k).symm
    have hpert : ∀ k, |S i k - S' i k| ≤ κ * D := by
      intro k; simp [hS', Matrix.updateRow_apply]; exact hlogit i j k
    have := EpsSoftmax.softmaxRow_l1_lipschitz S S' i hpert
    simp_rw [hP'eq] at this; exact this
  have heq : (∑ k, P i k • X k) - (∑ k, P j k • X k)
      = ∑ k, (P i k - P j k) • (X k - X j) := by
    simp_rw [sub_smul, smul_sub]
    simp only [Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, P i k • X j = ∑ k : Fin n, P j k • X j := by
      rw [← Finset.sum_smul, ← Finset.sum_smul,
        EpsSoftmax.softmaxRow_rowSum, EpsSoftmax.softmaxRow_rowSum]
    rw [h1]; abel
  rw [heq]
  calc ‖∑ k : Fin n, (P i k - P j k) • (X k - X j)‖
      ≤ ∑ k : Fin n, ‖(P i k - P j k) • (X k - X j)‖ := norm_sum_le _ _
    _ = ∑ k : Fin n, |P i k - P j k| * ‖X k - X j‖ :=
        Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ k : Fin n, |P i k - P j k| * D :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hosc k j) (abs_nonneg _)
    _ = (∑ k : Fin n, |P i k - P j k|) * D := by rw [Finset.sum_mul]
    _ ≤ κ * D * D := mul_le_mul_of_nonneg_right hl1 hD
    _ = κ * D ^ 2 := by ring

/-- **N-free pure-attention step bound.**  One step of pure self-attention with
contractive values on tokens in the ball of radius `R` contracts token oscillation
quadratically with constant `|β| ‖Q‖ ‖K‖ R`, independent of the sequence length. -/
theorem pureAttn_step_tokenOsc_le_nfree {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X : Fin n → E)
    (hXR : ∀ i, ‖X i‖ ≤ R) (hR : 0 ≤ R) :
    tokenOsc (fun i => W_V (∑ j : Fin n,
        EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • X j))
      ≤ (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X ^ 2 := by
  set D := tokenOsc X; set κ := |β| * ‖Q‖ * ‖K‖ * R
  have hD0 : 0 ≤ D := tokenOsc_nonneg X; have hκ0 : 0 ≤ κ := by positivity
  have hlogit : ∀ a b k : Fin n,
      |qkLogitMatrix β Q K X a k - qkLogitMatrix β Q K X b k| ≤ κ * D := by
    intro a b k; unfold qkLogitMatrix
    rw [← mul_sub, ← inner_sub_left, ← map_sub, abs_mul]
    calc |β| * |inner ℝ (Q (X a - X b)) (K (X k))|
        ≤ |β| * (‖Q (X a - X b)‖ * ‖K (X k)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg β)
      _ ≤ |β| * ((‖Q‖ * D) * (‖K‖ * R)) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg β)
          exact mul_le_mul
            ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le_tokenOsc X a b) (norm_nonneg Q)))
            ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hXR k) (norm_nonneg K)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg Q) hD0)
      _ = κ * D := by ring
  refine tokenOsc_le _ (by positivity) fun i j => ?_
  calc ‖W_V (∑ k, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i k • X k)
        - W_V (∑ k, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) j k • X k)‖
      ≤ 1 * (κ * D ^ 2) := by
        rw [← map_sub]; exact (W_V.le_opNorm _).trans (mul_le_mul hW
          (quadratic_softmax_contraction_nfree _ κ D hκ0 hD0 hlogit X (norm_sub_le_tokenOsc X) i j)
          (norm_nonneg _) zero_le_one)
    _ = κ * D ^ 2 := one_mul _

/-- **N-free doubly-exponential rank collapse.**  The constant `c = |β| ‖Q‖ ‖K‖ R`
has no factor of `n`, improving `pureAttnTraj_tokenOsc_doubly_exponential`. -/
theorem pureAttnTraj_tokenOsc_doubly_exponential_nfree {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β R : ℝ) (Q K W_V : E →L[ℝ] E) (hW : ‖W_V‖ ≤ 1) (X₀ : Fin n → E)
    (hX₀ : ∀ i, ‖X₀ i‖ ≤ R) (hR : 0 ≤ R)
    (_hq : (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀ ≤ 1) (L : ℕ) :
    (|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc (pureAttnTraj β Q K W_V X₀ L)
      ≤ ((|β| * ‖Q‖ * ‖K‖ * R) * tokenOsc X₀) ^ (2 ^ L) :=
  doubly_exponential_decay (fun ℓ => tokenOsc (pureAttnTraj β Q K W_V X₀ ℓ))
    (|β| * ‖Q‖ * ‖K‖ * R) (by positivity) (fun ℓ => tokenOsc_nonneg _)
    (fun ℓ => pureAttn_step_tokenOsc_le_nfree β R Q K W_V hW _
      (pureAttnTraj_norm_le β R Q K W_V hW X₀ hX₀ ℓ) hR) L


end Trajectories


/-! ### Spherical / normalized residual attention on `𝕊^{d-1}` -/

/-- Normalisation contraction: `‖‖b‖⁻¹ • b - a‖ ≤ 2 ‖b - a‖` for unit `a`, `b ≠ 0`. -/
theorem norm_normalize_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E} (ha : ‖a‖ = 1) (hb : 0 < ‖b‖) :
    ‖‖b‖⁻¹ • b - a‖ ≤ 2 * ‖b - a‖ := by
  set u := ‖b‖⁻¹ • b
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hb.ne']
  -- u - a = (1 - ‖b‖) • u + (b - a)
  have hbu : ‖b‖ • u = b := by
    show ‖b‖ • (‖b‖⁻¹ • b) = b
    rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hdecomp : u - a = (1 - ‖b‖) • u + (b - a) := by
    have : ‖b‖ • u - a = b - a := by rw [hbu]
    have : u - a = u - ‖b‖ • u + (‖b‖ • u - a) := by abel
    rw [this]; congr 1; rw [sub_smul, one_smul]
  calc ‖u - a‖ = ‖(1 - ‖b‖) • u + (b - a)‖ := by rw [hdecomp]
    _ ≤ ‖(1 - ‖b‖) • u‖ + ‖b - a‖ := norm_add_le _ _
    _ = |1 - ‖b‖| * ‖u‖ + ‖b - a‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |1 - ‖b‖| + ‖b - a‖ := by rw [hu1, mul_one]
    _ ≤ ‖b - a‖ + ‖b - a‖ := by
        have : |1 - ‖b‖| = |‖a‖ - ‖b‖| := by rw [ha]
        linarith [abs_norm_sub_norm_le a b, norm_sub_rev a b]
    _ = 2 * ‖b - a‖ := by ring

/-- The spherical (RMSNorm) residual attention step: `x_i ↦ normalize(x_i + η · attn(x)_i)`. -/
noncomputable def sphericalAttnStep {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η β : ℝ) (Q K : E →L[ℝ] E) (V : E → E) (X : Fin n → E) (i : Fin n) : E :=
  let y := X i + η • ∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • V (X j)
  ‖y‖⁻¹ • y

/-- The spherical trajectory: iteration of `sphericalAttnStep`. -/
noncomputable def sphericalTraj {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η β : ℝ) (Q K : E →L[ℝ] E) (V : E → E) (X₀ : Fin n → E) : ℕ → Fin n → E
  | 0 => X₀
  | ℓ + 1 => sphericalAttnStep η β Q K V (sphericalTraj η β Q K V X₀ ℓ)

theorem spherical_attnOut_norm_le {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (β : ℝ) (Q K : E →L[ℝ] E) (V : E → E) (X : Fin n → E) (B : ℝ)
    (hV : ∀ x, ‖V x‖ ≤ B) (i : Fin n) :
    ‖∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • V (X j)‖ ≤ B := by
  calc ‖∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • V (X j)‖
      ≤ ∑ j, ‖EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • V (X j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j * B :=
        Finset.sum_le_sum fun j _ => by
          rw [norm_smul, Real.norm_of_nonneg (EpsSoftmax.softmaxRow_pos _ i j).le]
          exact mul_le_mul_of_nonneg_left (hV _) (EpsSoftmax.softmaxRow_pos _ i j).le
    _ = B := by rw [← Finset.sum_mul, EpsSoftmax.softmaxRow_rowSum, one_mul]

theorem spherical_residual_norm_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x s : E} {η B : ℝ} (hx : ‖x‖ = 1) (hs : ‖s‖ ≤ B) (hη0 : 0 ≤ η) (hηB : η * B < 1) :
    0 < ‖x + η • s‖ := by
  have h1 : ‖x‖ - ‖η • s‖ ≤ ‖x + η • s‖ := by
    have := norm_add_le (x + η • s) (-(η • s))
    rw [show x + η • s + -(η • s) = x by abel, norm_neg] at this; linarith
  have h2 : ‖η • s‖ ≤ η * B := by
    rw [norm_smul, Real.norm_of_nonneg hη0]; exact mul_le_mul_of_nonneg_left hs hη0
  linarith

/-- Spherical tokens stay on the unit sphere. -/
theorem norm_sphericalAttnStep {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η β B : ℝ} {Q K : E →L[ℝ] E} {V : E → E} {X : Fin n → E}
    (hunit : ∀ i, ‖X i‖ = 1) (hV : ∀ x, ‖V x‖ ≤ B) (hη : η * B < 1) (hη0 : 0 ≤ η)
    (i : Fin n) :
    ‖sphericalAttnStep η β Q K V X i‖ = 1 := by
  simp only [sphericalAttnStep]
  have hs := spherical_attnOut_norm_le β Q K V X B hV i
  have hp := spherical_residual_norm_pos (hunit i) hs hη0 hη
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hp.ne']

/-- The spherical trajectory preserves unit norms. -/
theorem sphericalTraj_norm {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η β B : ℝ} {Q K : E →L[ℝ] E} {V : E → E} {X₀ : Fin n → E}
    (hunit : ∀ i, ‖X₀ i‖ = 1) (hV : ∀ x, ‖V x‖ ≤ B) (hη : η * B < 1) (hη0 : 0 ≤ η) :
    ∀ ℓ i, ‖sphericalTraj η β Q K V X₀ ℓ i‖ = 1 := by
  intro ℓ; induction ℓ with
  | zero => exact hunit
  | succ ℓ ih => exact fun i => norm_sphericalAttnStep ih hV hη hη0 i

/-- **Spherical metastability on `𝕊^{d-1}`**: normalised residual attention with unit
tokens, small step `η`, bounded values `‖V x‖ ≤ B`, and per-step drift `≤ δ` keeps
tokens within `2 L η δ` of their initial positions through `L` layers, with norm
exactly `1` at every layer (zero blowup, in contrast with the un-normalised
`residualAttnTraj_metastable` whose tokens dilate as `(1 + Δt)^ℓ`). -/
theorem spherical_metastability {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {η β B δ : ℝ} {Q K : E →L[ℝ] E} {V : E → E} {X₀ : Fin n → E}
    (hunit : ∀ i, ‖X₀ i‖ = 1) (hV : ∀ x, ‖V x‖ ≤ B)
    (hη : η * B < 1) (hη0 : 0 ≤ η)
    (hdrift : ∀ (X : Fin n → E), (∀ i, ‖X i‖ = 1) →
      ∀ i, ‖∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K X) i j • V (X j)‖ ≤ δ)
    (L : ℕ) (i : Fin n) :
    ‖sphericalTraj η β Q K V X₀ L i‖ = 1 ∧
    ‖sphericalTraj η β Q K V X₀ L i - X₀ i‖ ≤ 2 * (L : ℝ) * η * δ := by
  have hnorm := sphericalTraj_norm (β := β) (Q := Q) (K := K) hunit hV hη hη0
  refine ⟨hnorm L i, ?_⟩
  induction L with
  | zero => simp [sphericalTraj]
  | succ L ih =>
    have hstep : ‖sphericalAttnStep η β Q K V (sphericalTraj η β Q K V X₀ L) i
        - sphericalTraj η β Q K V X₀ L i‖ ≤ 2 * η * δ := by
      have hp := spherical_residual_norm_pos (hnorm L i)
        (spherical_attnOut_norm_le β Q K V (sphericalTraj η β Q K V X₀ L) B hV i) hη0 hη
      simp only [sphericalAttnStep]
      set Xℓ := sphericalTraj η β Q K V X₀ L
      set sℓ := ∑ j, EpsSoftmax.softmaxRow (qkLogitMatrix β Q K Xℓ) i j • V (Xℓ j)
      calc ‖‖Xℓ i + η • sℓ‖⁻¹ • (Xℓ i + η • sℓ) - Xℓ i‖
          ≤ 2 * ‖(Xℓ i + η • sℓ) - Xℓ i‖ := norm_normalize_sub_le (hnorm L i) hp
        _ = 2 * ‖η • sℓ‖ := by rw [add_sub_cancel_left]
        _ = 2 * (η * ‖sℓ‖) := by rw [norm_smul, Real.norm_of_nonneg hη0]
        _ ≤ 2 * (η * δ) := by linarith [mul_le_mul_of_nonneg_left (hdrift Xℓ (hnorm L) i) hη0]
        _ = 2 * η * δ := by ring
    calc ‖sphericalTraj η β Q K V X₀ (L + 1) i - X₀ i‖
        ≤ ‖sphericalAttnStep η β Q K V (sphericalTraj η β Q K V X₀ L) i
            - sphericalTraj η β Q K V X₀ L i‖
          + ‖sphericalTraj η β Q K V X₀ L i - X₀ i‖ := by
          rw [show sphericalTraj η β Q K V X₀ (L + 1) i - X₀ i
            = (sphericalAttnStep η β Q K V (sphericalTraj η β Q K V X₀ L) i
              - sphericalTraj η β Q K V X₀ L i)
            + (sphericalTraj η β Q K V X₀ L i - X₀ i) by rw [sphericalTraj]; abel]
          exact norm_add_le _ _
      _ ≤ 2 * η * δ + 2 * (L : ℝ) * η * δ := add_le_add hstep ih
      _ = 2 * (↑(L + 1) : ℝ) * η * δ := by push_cast; ring

/-! ## §3. Looped Unitary Walk-Transformer $O(1/K)$ Cesàro Convergence to AAKV -/

section LoopedCesaroAAKV

/-- Distinct real eigenvalues of `G.adj` as a `Finset ℝ`. -/
noncomputable def specFinset {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Finset ℝ :=
  Finset.univ.image G.herm.eigenvalues

/-- Entry formula for Godsil's average mixing matrix `StdLib.AverageMixing.avgMixing`
(the Aharonov–Ambainis–Kempe–Vazirani limit) over `specFinset G`:
`M̂_{u,v} = ∑_λ ‖(E_λ)_{u,v}‖²`. -/
theorem avgMixing_eq_sum_eigenProjEntry {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) :
    StdLib.AverageMixing.avgMixing G u v
      = ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖ ^ 2 := by
  rw [StdLib.AverageMixing.avgMixing_apply]
  unfold specFinset
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [eigenProjEntry_eq_local, PST.eigenProj_apply]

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
infinite-time AAKV projector overlap `StdLib.AverageMixing.avgMixing G u v`. -/
theorem loopedCesaroMixing_sub_aakv_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (hnr : IsNonResonantStep G Δt)
    {K : ℕ} (hK : 1 ≤ K) (u v : V) :
    |loopedCesaroMixing G Δt K u v - StdLib.AverageMixing.avgMixing G u v|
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
        = (K : ℝ) * StdLib.AverageMixing.avgMixing G u v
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
    rw [avgMixing_eq_sum_eigenProjEntry, Finset.mul_sum]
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
      loopedCesaroMixing G Δt K u v - StdLib.AverageMixing.avgMixing G u v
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
`loopedCesaroMixing G Δt K u v` converges to `StdLib.AverageMixing.avgMixing G u v`. -/
theorem tendsto_loopedCesaroMixing_aakv {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (hnr : IsNonResonantStep G Δt) (u v : V) :
    Filter.Tendsto (fun K : ℕ => loopedCesaroMixing G Δt K u v)
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
  let C : ℝ := cesaroErrorConst G Δt u v
  have hzero : Filter.Tendsto (fun K : ℕ => C / (K : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow : Filter.Tendsto (fun K : ℕ => StdLib.AverageMixing.avgMixing G u v - C / (K : ℝ))
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
    simpa using tendsto_const_nhds.sub hzero
  have hhigh : Filter.Tendsto (fun K : ℕ => StdLib.AverageMixing.avgMixing G u v + C / (K : ℝ))
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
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

/-! ### Continuous Cesàro average: `WeightedGraph.averageMixing` is `avgMixing` -/

/-- Off-diagonal oscillatory part of the mixing entry `(u, v)` at time `t`. -/
private noncomputable def mixingOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (t : ℝ) : ℂ :=
  ∑ lam ∈ specFinset G, ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
    Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (t : ℂ))
      * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v))

private theorem continuous_mixingOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) : Continuous (mixingOffDiag G u v) := by
  unfold mixingOffDiag
  refine continuous_finsetSum _ fun lam _ => continuous_finsetSum _ fun mu _ => ?_
  exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
    continuous_const

private theorem mixing_eq_avgMixing_add_offDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ) (u v : V) :
    G.mixing t u v
      = StdLib.AverageMixing.avgMixing G u v + (mixingOffDiag G u v t).re := by
  unfold mixingOffDiag
  rw [mixing_eq_double_proj_sum, avgMixing_eq_sum_eigenProjEntry]
  have hterm : ∀ lam ∈ specFinset G,
      (∑ mu ∈ specFinset G,
        Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
          * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)))
        = ((‖eigenProjEntry G lam u v‖ ^ 2 : ℝ) : ℂ)
          + ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
              Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (t : ℂ))
                * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := by
    intro lam hlam
    have hfilt_eq : (specFinset G).filter (fun mu => lam = mu) = {lam} := by
      ext mu
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hlam, h.symm⟩⟩
    have hsplit := (Finset.sum_filter_add_sum_filter_not (specFinset G) (fun mu => lam = mu)
      (fun mu => Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
        * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)))).symm
    rw [hsplit, hfilt_eq, Finset.sum_singleton, sub_self, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, add_right_inj]
    refine Finset.sum_congr rfl fun mu _ => ?_
    have harg : -(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ)
        = -(Complex.I * ((lam - mu : ℝ) : ℂ)) * (t : ℂ) := by ring
    rw [harg]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Complex.add_re,
    ← Complex.ofReal_sum, Complex.ofReal_re]

private theorem intervalIntegral_mixingOffDiag {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (T : ℝ) :
    ∫ t in (0 : ℝ)..T, mixingOffDiag G u v t
      = ∑ lam ∈ specFinset G, ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
          ((Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ)) - 1)
            / (-(Complex.I * ((lam - mu : ℝ) : ℂ))))
            * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := by
  have hc : ∀ lam mu : ℝ, Continuous fun t : ℝ =>
      Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (t : ℂ))
        * (eigenProjEntry G lam u v * star (eigenProjEntry G mu u v)) := fun lam mu =>
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      continuous_const
  unfold mixingOffDiag
  rw [intervalIntegral.integral_finsetSum fun lam _ =>
    (continuous_finsetSum _ fun mu _ => hc lam mu).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [intervalIntegral.integral_finsetSum fun mu _ => (hc lam mu).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun mu hmu => ?_
  have hne : lam ≠ mu := (Finset.mem_filter.mp hmu).2
  have hω : -(Complex.I * ((lam - mu : ℝ) : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr
      (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)))
  rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex hω,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- Explicit constant of the `C / T` convergence rate of the continuous Cesàro
average of the mixing entry `(u, v)`. -/
noncomputable def cesaroIntegralConst {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) : ℝ :=
  ∑ lam ∈ specFinset G, ∑ mu ∈ (specFinset G).filter (fun mu => lam ≠ mu),
    (2 / |lam - mu|) * ‖eigenProjEntry G lam u v‖ * ‖eigenProjEntry G mu u v‖

/-- **`O(1/T)` Continuous Cesàro Convergence**: for every `T > 0`,

  `|T⁻¹ ∫₀ᵀ |U(t)_{uv}|² dt - M̂_{uv}| ≤ cesaroIntegralConst G u v / T`,

where `M̂ = avgMixing G = ∑_λ E_λ ∘ E_λ`. -/
theorem intervalAverage_mixing_sub_avgMixing_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) {T : ℝ} (hT : 0 < T) :
    |T⁻¹ * (∫ t in (0 : ℝ)..T, G.mixing t u v) - StdLib.AverageMixing.avgMixing G u v|
      ≤ cesaroIntegralConst G u v / T := by
  have hcont := continuous_mixingOffDiag G u v
  have hfun : (fun t => G.mixing t u v)
      = fun t => StdLib.AverageMixing.avgMixing G u v
          + Complex.reCLM (mixingOffDiag G u v t) :=
    funext fun t => by rw [mixing_eq_avgMixing_add_offDiag, Complex.reCLM_apply]
  have hint : (∫ t in (0 : ℝ)..T, G.mixing t u v)
      = T * StdLib.AverageMixing.avgMixing G u v
        + (∫ t in (0 : ℝ)..T, mixingOffDiag G u v t).re := by
    have hre : IntervalIntegrable (fun t => Complex.reCLM (mixingOffDiag G u v t))
        MeasureTheory.volume 0 T := (Complex.reCLM.continuous.comp hcont).intervalIntegrable _ _
    rw [hfun, intervalIntegral.integral_add intervalIntegrable_const hre,
      intervalIntegral.integral_const,
      ContinuousLinearMap.intervalIntegral_comp_comm _ (hcont.intervalIntegrable _ _),
      sub_zero, smul_eq_mul, Complex.reCLM_apply]
  have hdiff : T⁻¹ * (∫ t in (0 : ℝ)..T, G.mixing t u v)
        - StdLib.AverageMixing.avgMixing G u v
      = T⁻¹ * (∫ t in (0 : ℝ)..T, mixingOffDiag G u v t).re := by
    rw [hint, mul_add, inv_mul_cancel_left₀ hT.ne', add_sub_cancel_left]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hT).le
  rw [intervalIntegral_mixingOffDiag]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans ?_
  unfold cesaroIntegralConst
  refine Finset.sum_le_sum fun lam _ => (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun mu hmu => ?_
  have hne : lam ≠ mu := (Finset.mem_filter.mp hmu).2
  have hωnorm : ‖-(Complex.I * ((lam - mu : ℝ) : ℂ))‖ = |lam - mu| := by
    rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hexp : ‖Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ))‖ = 1 := by
    have harg : -(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ)
        = ((-((lam - mu) * T) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ)) - 1‖
        ≤ ‖Complex.exp (-(Complex.I * ((lam - mu : ℝ) : ℂ)) * (T : ℂ))‖ + ‖(1 : ℂ)‖ :=
          norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
  rw [norm_mul, norm_mul, norm_star, norm_div, hωnorm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum (abs_nonneg _))
      (norm_nonneg _)) (norm_nonneg _)

/-- The continuous Cesàro average of the mixing matrix converges entrywise to
Godsil's average mixing matrix `∑_λ E_λ ∘ E_λ`. -/
theorem tendsto_intervalAverage_mixing {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) :
    Filter.Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, G.mixing t u v)
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
  let C : ℝ := cesaroIntegralConst G u v
  have hzero : Filter.Tendsto (fun T : ℝ => C / T) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop Filter.tendsto_id
  have hlow : Filter.Tendsto (fun T : ℝ => StdLib.AverageMixing.avgMixing G u v - C / T)
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
    simpa using tendsto_const_nhds.sub hzero
  have hhigh : Filter.Tendsto (fun T : ℝ => StdLib.AverageMixing.avgMixing G u v + C / T)
      Filter.atTop (nhds (StdLib.AverageMixing.avgMixing G u v)) := by
    simpa using tendsto_const_nhds.add hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have hb := (abs_le.mp (intervalAverage_mixing_sub_avgMixing_le G u v hT)).1
    dsimp [C]
    linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with T hT
    have hb := (abs_le.mp (intervalAverage_mixing_sub_avgMixing_le G u v hT)).2
    dsimp [C]
    linarith

/-- **The Cesàro limit is the Schur square of the spectral idempotents**: the
average mixing matrix `lim_{T → ∞} T⁻¹ ∫₀ᵀ M(t) dt` of `Graphplay.Mixing` equals
`StdLib.AverageMixing.avgMixing G = ∑_λ E_λ ∘ E_λ`. -/
theorem averageMixing_eq_avgMixing {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : G.averageMixing = StdLib.AverageMixing.avgMixing G := by
  ext u v
  exact (tendsto_intervalAverage_mixing G u v).limUnder_eq

/-- The two formulations of average uniform mixing agree. -/
theorem isAverageUniformMixing_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) :
    IsAverageUniformMixing G ↔ StdLib.AverageMixing.IsUniformAverageMixing G := by
  unfold IsAverageUniformMixing StdLib.AverageMixing.IsUniformAverageMixing
  rw [averageMixing_eq_avgMixing]

/-! ### Looped walk head: exact retrieval at the PST depth versus Cesàro averaging -/

/-- `K` applications of the one-step walk unitary `U(Δt)` evolve for time `K · Δt`. -/
theorem evolve_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (K : ℕ) :
    G.evolve Δt ^ K = G.evolve ((K : ℝ) * Δt) := by
  induction K with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, WeightedGraph.evolve_zero]
  | succ K ih =>
    rw [pow_succ, ih, ← WeightedGraph.evolve_add]
    congr 1
    push_cast
    ring

/-- `loopedCesaroMixing` is the running average of the transition probabilities of
the iterated walk head `U(Δt) ^ k`. -/
theorem loopedCesaroMixing_eq_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (Δt : ℝ) (K : ℕ) (u v : V) :
    loopedCesaroMixing G Δt K u v
      = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, ‖(G.evolve Δt ^ k) u v‖ ^ 2 := by
  unfold loopedCesaroMixing WeightedGraph.mixing
  simp only [WeightedGraph.evolve'_eq, evolve_pow]

/-- **Exact Retrieval at the PST Depth**: if `G` has perfect state transfer from
`u` to `v` at time `τ`, then the walk head with step `Δt = τ / K` looped exactly
`K` times is the PST unitary `U(τ)`: it routes query `u` to key `v` with
probability `1` and to every other key with amplitude `0`. -/
theorem looped_walk_pst_retrieval {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (τ : ℝ) (hpst : IsPST G u v τ)
    {K : ℕ} (hK : 1 ≤ K) :
    G.evolve (τ / K) ^ K = G.evolve τ ∧
      ‖(G.evolve (τ / K) ^ K) u v‖ ^ 2 = 1 ∧
      ∀ w : V, w ≠ v → (G.evolve (τ / K) ^ K) u w = 0 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : G.evolve (τ / K) ^ K = G.evolve τ := by
    rw [evolve_pow, mul_div_cancel₀ _ hKne]
  have hv : ‖G.evolve τ u v‖ ^ 2 = 1 := by
    rw [show ‖G.evolve τ u v‖ = 1 from hpst, one_pow]
  refine ⟨hpow, by rw [hpow]; exact hv, fun w hw => ?_⟩
  rw [hpow]
  have hrow := mixing_row_sum G τ u
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v)] at hrow
  have hv' : G.mixing τ u v = 1 := hv
  have hrest : (∑ w ∈ Finset.univ.erase v, G.mixing τ u w) = 0 := by linarith
  have hw0 : G.mixing τ u w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun x _ => mixing_nonneg G τ u x).mp hrest w
      (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  have hnorm : ‖G.evolve τ u w‖ ^ 2 = 0 := hw0
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp hnorm)

/-- **Stopping Depth versus Infinite Depth**: under perfect state transfer
`u → v` at time `τ = K · Δt`, the `K`-fold looped walk head retrieves `v` from `u`
exactly, whereas for a non-resonant step the depth-averaged head converges at rate
`cesaroErrorConst G Δt u v / K'` to the average mixing entry
`avgMixing G u v = ∑_λ |(E_λ)_{uv}|²`. -/
theorem looped_walk_pst_vs_cesaro {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (Δt : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (hpst : IsPST G u v ((K : ℝ) * Δt)) (hnr : IsNonResonantStep G Δt) :
    ‖(G.evolve Δt ^ K) u v‖ ^ 2 = 1 ∧
      (∀ w : V, w ≠ v → (G.evolve Δt ^ K) u w = 0) ∧
      ∀ K' : ℕ, 1 ≤ K' →
        |loopedCesaroMixing G Δt K' u v - StdLib.AverageMixing.avgMixing G u v|
          ≤ cesaroErrorConst G Δt u v / (K' : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := looped_walk_pst_retrieval G u v ((K : ℝ) * Δt) hpst hK
  rw [mul_div_cancel_left₀ _ hKne] at h
  exact ⟨h.2.1, h.2.2, fun K' hK' => loopedCesaroMixing_sub_aakv_le G Δt hnr hK' u v⟩

end LoopedCesaroAAKV

end MetastableSinkAttention
end Graphplay
