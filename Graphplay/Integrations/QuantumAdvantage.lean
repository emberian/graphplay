/-
# Graphplay.Integrations.QuantumAdvantage

**Grover / CTQW quadratic search speedup on `K_n`, against the classical `Ω(n)`
query bound.**

  (1) **Quantum upper bound, on `searchEvolve` itself.**  For the complete graph
      `completeGraph n` with marked vertex `w` and the Childs–Goldstone coupling
      `γ = 1/n`, the repository's search evolution
      `U(τ) = (completeGraph n).searchEvolve {w} (1/n) τ = exp(-iτ(-γA − |w⟩⟨w|))`
      has the exact marked amplitude (`completeGraph_marked_amplitude`)

        `⟨w|U(τ)|s⟩ = e^{-iτ(1/n−1)} · (i·sin(τ/√n) + cos(τ/√n)/√n)`,

      from the eigenvectors `√n·|w⟩ ± 𝟙` of the search Hamiltonian, which span
      `span{|w⟩, |s⟩}`.  The success probability is
      `sin²(τ/√n) + cos²(τ/√n)/n` (`completeGraph_success_probability`), equal to
      `1` at `τ* = (π/2)·√n` (`completeGraph_amplitude_at_optimal_time`), so
      `IsOptimalSearch (completeGraph n) {w} (1/n) τ*` and
      `IsOptimalCTQWSearch (completeGraph n) w` hold for every `n` and `w`
      (`completeGraph_isOptimalSearch`, `completeGraph_isOptimalCTQWSearch`).

  (2) **Classical lower bound.**  A deterministic adaptive algorithm is a
      decision tree over the oracle `searchOracle m v = (v == m)`.  A tree of
      depth `k` with `k + 1 < n` is wrong for some marked vertex
      (`DecisionTree.not_correct_of_depth_lt`).

  (3) **The separation** (`quantum_search_quadratic_advantage`): success
      probability `1` at evolution time `(π/2)·√n`, against `n − 1` adaptive
      classical queries.
-/

import Graphplay.Search
import Graphplay.Search.CNO
import Graphplay.Weighted
import Graphplay.Equitable
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential

open scoped Matrix
open NormedSpace

namespace Graphplay

namespace QuantumAdvantage

/-! ## Part 1 : exact CTQW search on `K_n`

The repository's search Hamiltonian is `H = -γ·A − |w⟩⟨w|`
(`WeightedGraph.searchHamiltonian`).  On `K_n`, `A = 𝟙𝟙ᵀ − 1`, so at the
Childs–Goldstone coupling `γ = 1/n`

  `H x = (1/n)·x − (1/n)·(∑ᵤ xᵤ)·𝟙 − x_w·|w⟩`.

With `r = √n`, the vectors `φ± = r·|w⟩ ± 𝟙` are eigenvectors of `H` with
eigenvalues `1/n − 1 ∓ 1/r`, and `𝟙 = (φ₊ − φ₋)/2`.  Hence `U(τ)𝟙` is explicit,
and its `w`-entry divided by `√n` (the Childs–Goldstone amplitude `⟨w|U(τ)|s⟩`,
`|s⟩ = 𝟙/√n`) is `e^{-iτ(1/n−1)}(i·sin(τ/r) + cos(τ/r)/r)`. -/

section CompleteGraph

variable {n : ℕ}

/-- The complete graph `K_n` on `Fin n` as a `WeightedGraph`: adjacency `1`
off-diagonal, `0` on the diagonal. -/
noncomputable def completeGraph (n : ℕ) : WeightedGraph (Fin n) where
  adj := fun u v => if u = v then 0 else 1
  herm := by
    unfold Matrix.IsHermitian
    ext i j
    dsimp only [Matrix.conjTranspose, Matrix.transpose, Matrix.map, Matrix.of_apply]
    rw [apply_ite (star : ℂ → ℂ), star_one, star_zero]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h, ite_eq_right (fun h' : j = i => h h'.symm)]
  loopless := by intro v; simp

@[simp] theorem completeGraph_adj (n : ℕ) (u v : Fin n) :
    (completeGraph n).adj u v = if u = v then 0 else 1 := rfl

/-- The marked-vertex indicator `|w⟩` (standard basis vector at `w`). -/
def wVec (w : Fin n) : Fin n → ℂ := fun v => if v = w then 1 else 0

/-- **The `K_n` search Hamiltonian at `γ = 1/n`.**
`H x = (1/n)·x − (1/n)·(∑ᵤ xᵤ)·𝟙 − x_w·|w⟩`. -/
theorem completeGraph_searchHamiltonian_mulVec (w : Fin n) (x : Fin n → ℂ) :
    ((completeGraph n).searchHamiltonian {w} (1 / n)).mulVec x
      = fun v => (1 / (n : ℂ)) * x v - (1 / (n : ℂ)) * ∑ u, x u
          - (if v = w then x v else 0) := by
  funext v
  simp only [WeightedGraph.searchHamiltonian, Matrix.mulVec, dotProduct,
    completeGraph_adj, sub_mul, Finset.sum_sub_distrib]
  have hA : ∑ u, -(((1 / n : ℝ) : ℂ)) * (if v = u then (0 : ℂ) else 1) * x u
      = (1 / (n : ℂ)) * x v - (1 / (n : ℂ)) * ∑ u, x u := by
    have hterm : ∀ u, -(((1 / n : ℝ) : ℂ)) * (if v = u then (0 : ℂ) else 1) * x u
        = -(1 / (n : ℂ)) * x u + (1 / (n : ℂ)) * (if v = u then x u else 0) := by
      intro u; by_cases h : v = u <;> simp [h]
    rw [Finset.sum_congr rfl (fun u _ => hterm u), Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    ring
  have hP : ∑ u, (if v = u ∧ v ∈ ({w} : Finset (Fin n)) then (1 : ℂ) else 0) * x u
      = if v = w then x v else 0 := by
    rw [Finset.sum_eq_single v]
    · by_cases h : v = w <;> simp [h]
    · intro u _ hu; rw [ite_eq_right (fun h => hu h.1.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ v) h
  rw [hA, hP]

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- **Exponential of a matrix on an eigenvector.**  If `H φ = μ φ` then
`exp(s•H) φ = exp(s μ) φ`.  This is `exp_intertwine_cellEmbed` for the one-column
embedding of `φ` and the `1 × 1` generator `μ`. -/
theorem exp_smul_mulVec_of_eigen {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (φ : V → ℂ) (μ s : ℂ) (h : H.mulVec φ = μ • φ) :
    (NormedSpace.exp (s • H)).mulVec φ = NormedSpace.exp (s * μ) • φ := by
  let E : Matrix V Unit ℂ := Matrix.of fun v _ => φ v
  have hHE : H * E = E * Matrix.diagonal (fun _ : Unit => μ) := by
    ext v u
    have hv := congrFun h v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hv
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, E, Matrix.of_apply]
    rw [hv, mul_comm]
  have hexp := exp_intertwine_cellEmbed H E _ s hHE
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal] at hexp
  funext v
  have hv := congrFun (congrFun hexp v) ()
  rw [Matrix.mul_diagonal] at hv
  simp only [Matrix.mul_apply, E, Matrix.of_apply, Pi.exp_def, Pi.smul_apply,
    smul_eq_mul] at hv
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hv, mul_comm]

/-- `√n` as a complex number squares to `n`. -/
private theorem sqrt_cast_sq (n : ℕ) : ((Real.sqrt n : ℝ) : ℂ) ^ 2 = n := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]

private theorem sqrt_cast_ne_zero (w : Fin n) : ((Real.sqrt n : ℝ) : ℂ) ≠ 0 := by
  have : (0 : ℝ) < n := by exact_mod_cast w.pos
  exact_mod_cast (Real.sqrt_pos.mpr this).ne'

/-- **Eigenvectors of the `K_n` search Hamiltonian.**  With `r = √n` and
`σ = ±1`, `H (r|w⟩ + σ𝟙) = (1/n − 1 − σ/r)·(r|w⟩ + σ𝟙)`. -/
theorem completeGraph_searchHamiltonian_eigen (w : Fin n) (σ : ℂ) (hσ : σ ^ 2 = 1) :
    ((completeGraph n).searchHamiltonian {w} (1 / n)).mulVec
        (fun v => (Real.sqrt n : ℂ) * wVec w v + σ)
      = (1 / (n : ℂ) - 1 - σ / (Real.sqrt n : ℂ)) •
          (fun v => (Real.sqrt n : ℂ) * wVec w v + σ) := by
  set r : ℂ := (Real.sqrt n : ℂ) with hr
  have hr0 : r ≠ 0 := sqrt_cast_ne_zero w
  have hrn : (n : ℂ) = r ^ 2 := (sqrt_cast_sq n).symm
  have hsum : ∑ u, (r * wVec w u + σ) = r + σ * r ^ 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [wVec, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hrn]
    ring
  rw [completeGraph_searchHamiltonian_mulVec, hsum]
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, hrn]
  by_cases h : v = w
  · simp only [h, wVec, ite_true]
    field_simp
    linear_combination r * hσ
  · simp only [h, wVec, ite_false]
    field_simp
    linear_combination r * hσ

/-- **Exact marked amplitude of CTQW search on `K_n`.**  For the search
evolution `U(τ) = (completeGraph n).searchEvolve {w} (1/n) τ`, the
Childs–Goldstone amplitude `⟨w|U(τ)|s⟩ = (∑ᵥ U(τ)_{w,v})/√n` is

  `e^{-iτ(1/n−1)} · (i·sin(τ/√n) + cos(τ/√n)/√n)`. -/
theorem completeGraph_marked_amplitude (w : Fin n) (τ : ℝ) :
    (∑ v, (completeGraph n).searchEvolve {w} (1 / n) τ w v) / (Real.sqrt n : ℂ)
      = Complex.exp (-(Complex.I * τ) * (1 / n - 1))
        * (Complex.I * Real.sin (τ / Real.sqrt n)
            + Real.cos (τ / Real.sqrt n) / (Real.sqrt n : ℂ)) := by
  set r : ℂ := (Real.sqrt n : ℂ) with hr
  have hr0 : r ≠ 0 := sqrt_cast_ne_zero w
  set H := (completeGraph n).searchHamiltonian {w} (1 / n) with hH
  set s : ℂ := -(Complex.I * (τ : ℂ)) with hs
  set φp : Fin n → ℂ := fun v => r * wVec w v + 1 with hφp
  set φm : Fin n → ℂ := fun v => r * wVec w v + (-1) with hφm
  have hUp : (NormedSpace.exp (s • H)).mulVec φp
      = NormedSpace.exp (s * (1 / (n : ℂ) - 1 - 1 / r)) • φp :=
    exp_smul_mulVec_of_eigen H φp _ s (completeGraph_searchHamiltonian_eigen w 1 (by ring))
  have hUm : (NormedSpace.exp (s • H)).mulVec φm
      = NormedSpace.exp (s * (1 / (n : ℂ) - 1 - (-1) / r)) • φm :=
    exp_smul_mulVec_of_eigen H φm _ s (completeGraph_searchHamiltonian_eigen w (-1) (by ring))
  have hones : (fun _ : Fin n => (1 : ℂ)) = (1 / 2 : ℂ) • (φp - φm) := by
    funext v; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hφp, hφm]; ring
  have hrow : ∑ v, (completeGraph n).searchEvolve {w} (1 / n) τ w v
      = ((NormedSpace.exp (s • H)).mulVec (fun _ => (1 : ℂ))) w := by
    simp only [Matrix.mulVec, dotProduct, mul_one, WeightedGraph.searchEvolve, hs, hH]
  rw [hrow, hones, Matrix.mulVec_smul, Matrix.mulVec_sub, hUp, hUm]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hφp, hφm, wVec, ite_true, mul_one]
  simp only [← Complex.exp_eq_exp_ℂ]
  have hθ : ((τ / Real.sqrt n : ℝ) : ℂ) = (τ : ℂ) / r := by rw [hr]; push_cast; ring
  rw [Complex.ofReal_sin, Complex.ofReal_cos, hθ]
  have hsin := Complex.two_sin ((τ : ℂ) / r)
  have hcos := Complex.two_cos ((τ : ℂ) / r)
  have hp : s * (1 / (n : ℂ) - 1 - 1 / r)
      = s * (1 / n - 1) + (τ : ℂ) / r * Complex.I := by
    rw [hs]; ring
  have hm : s * (1 / (n : ℂ) - 1 - (-1) / r)
      = s * (1 / n - 1) + -((τ : ℂ) / r) * Complex.I := by
    rw [hs]; ring
  rw [hp, hm, Complex.exp_add, Complex.exp_add]
  set P := Complex.exp (s * (1 / n - 1))
  set ep := Complex.exp ((τ : ℂ) / r * Complex.I)
  set em := Complex.exp (-((τ : ℂ) / r) * Complex.I)
  have hsin' : Complex.sin ((τ : ℂ) / r) = (em - ep) * Complex.I / 2 := by
    linear_combination hsin / 2
  have hcos' : Complex.cos ((τ : ℂ) / r) = (ep + em) / 2 := by
    linear_combination hcos / 2
  rw [hsin', hcos']
  field_simp
  linear_combination (-(P * r * em) + P * r * ep) * Complex.I_mul_I

/-- **Success probability of CTQW search on `K_n`.**
`|⟨w|U(τ)|s⟩|² = sin²(τ/√n) + cos²(τ/√n)/n`. -/
theorem completeGraph_success_probability (w : Fin n) (τ : ℝ) :
    ‖(∑ v, (completeGraph n).searchEvolve {w} (1 / n) τ w v) / (Real.sqrt n : ℂ)‖ ^ 2
      = Real.sin (τ / Real.sqrt n) ^ 2 + Real.cos (τ / Real.sqrt n) ^ 2 / n := by
  rw [completeGraph_marked_amplitude, norm_mul, mul_pow]
  have hph : -(Complex.I * τ) * (1 / n - 1)
      = ((-(τ * (1 / n - 1)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hph, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul]
  have hz : Complex.I * (Real.sin (τ / Real.sqrt n) : ℂ)
        + (Real.cos (τ / Real.sqrt n) : ℂ) / (Real.sqrt n : ℂ)
      = ((Real.cos (τ / Real.sqrt n) / Real.sqrt n : ℝ) : ℂ)
        + (Real.sin (τ / Real.sqrt n) : ℂ) * Complex.I := by push_cast; ring
  rw [hz, Complex.sq_norm, Complex.normSq_add_mul_I, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

/-- **Full success at `τ* = (π/2)·√n`.**  The marked amplitude of the `K_n`
search evolution has modulus exactly `1` at `τ* = (π/2)·√n`. -/
theorem completeGraph_amplitude_at_optimal_time (w : Fin n) :
    ‖(∑ v, (completeGraph n).searchEvolve {w} (1 / n) (Real.pi / 2 * Real.sqrt n) w v)
        / (Real.sqrt n : ℂ)‖ = 1 := by
  have hpos : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast w.pos)
  have hsq := completeGraph_success_probability w (Real.pi / 2 * Real.sqrt n)
  rw [show Real.pi / 2 * Real.sqrt n / Real.sqrt n = Real.pi / 2 by field_simp,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at hsq
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [hsq]; ring

/-- **Optimal search on `K_n`.**  At coupling `γ = 1/n` and time
`τ* = (π/2)·√n`, CTQW spatial search on the complete graph for any marked
vertex satisfies `IsOptimalSearch`: the marked success probability is `1 ≥ 1/2`. -/
theorem completeGraph_isOptimalSearch (w : Fin n) :
    IsOptimalSearch (completeGraph n) {w} (1 / n) (Real.pi / 2 * Real.sqrt n) := by
  unfold IsOptimalSearch
  rw [Finset.sum_singleton, Fintype.card_fin, completeGraph_amplitude_at_optimal_time]
  norm_num

/-- **`K_n` search is optimal CTQW search** (`IsOptimalCTQWSearch`): coupling
`γ = 1/n > 0`, time `0 ≤ τ* = (π/2)·√n ≤ π·√n`, and `IsOptimalSearch` at `τ*`. -/
theorem completeGraph_isOptimalCTQWSearch (w : Fin n) :
    IsOptimalCTQWSearch (completeGraph n) w := by
  have hn : (0 : ℝ) < n := by exact_mod_cast w.pos
  refine ⟨1 / n, Real.pi / 2 * Real.sqrt n, by positivity, by positivity, ?_,
    completeGraph_isOptimalSearch w⟩
  rw [Fintype.card_fin]
  have := Real.sqrt_nonneg (n : ℝ)
  nlinarith [Real.pi_pos]

end CompleteGraph

/-! ## Part 2 : the classical lower bound

The marked vertex is `m : V` and the oracle answers `searchOracle m v = (v == m)`.
A deterministic adaptive algorithm is a decision tree: each internal node
queries a vertex and branches on the answer, each leaf outputs a vertex.  Along
the branch on which every answer is "no" the tree queries at most `depth`
vertices; two marked vertices outside that set drive the tree down the same
branch to the same leaf.  Hence a tree that is correct for every placement has
depth at least `|V| − 1` (`DecisionTree.not_correct_of_depth_lt`). -/

section Classical

variable {V : Type*} [DecidableEq V]

/-- The search oracle for marked vertex `m`: answers `true` at `v` iff `v = m`. -/
def searchOracle (m : V) : V → Bool := fun v => v == m

@[simp] theorem searchOracle_apply (m v : V) :
    searchOracle m v = (v == m) := rfl

/-- The oracle of `m` answers `false` at every `v ≠ m`. -/
theorem searchOracle_eq_false_of_ne {m v : V} (h : v ≠ m) :
    searchOracle m v = false := by
  simp [searchOracle, beq_eq_false_iff_ne, h]

/-- A deterministic adaptive query algorithm: `leaf v` outputs `v`;
`query v t₀ t₁` asks the oracle at `v` and continues with `t₀` on answer `false`
and `t₁` on answer `true`. -/
inductive DecisionTree (V : Type*) : Type _
  | leaf : V → DecisionTree V
  | query : V → DecisionTree V → DecisionTree V → DecisionTree V

namespace DecisionTree

/-- The output of the tree on the oracle `f`. -/
def eval : DecisionTree V → (V → Bool) → V
  | leaf v, _ => v
  | query v t₀ t₁, f => if f v then eval t₁ f else eval t₀ f

/-- The worst-case number of queries. -/
def depth : DecisionTree V → ℕ
  | leaf _ => 0
  | query _ t₀ t₁ => max (depth t₀) (depth t₁) + 1

/-- The vertices queried along the branch on which every answer is `false`. -/
def falsePath : DecisionTree V → Finset V
  | leaf _ => ∅
  | query v t₀ _ => insert v (falsePath t₀)

theorem card_falsePath_le (t : DecisionTree V) : t.falsePath.card ≤ t.depth := by
  induction t with
  | leaf v => simp [falsePath, depth]
  | query v t₀ t₁ ih₀ _ =>
    simp only [falsePath, depth]
    calc (insert v t₀.falsePath).card ≤ t₀.falsePath.card + 1 := Finset.card_insert_le _ _
      _ ≤ max t₀.depth t₁.depth + 1 := by omega

/-- An oracle that answers `false` on the all-`false` branch follows it. -/
theorem eval_eq_of_false_on_falsePath (t : DecisionTree V) (f : V → Bool)
    (hf : ∀ v ∈ t.falsePath, f v = false) :
    t.eval f = t.eval (fun _ => false) := by
  induction t with
  | leaf v => rfl
  | query v t₀ t₁ ih₀ _ =>
    have hv : f v = false := hf v (by simp [falsePath])
    have h₀ : ∀ u ∈ t₀.falsePath, f u = false :=
      fun u hu => hf u (by simp [falsePath, hu])
    simp [eval, hv, ih₀ h₀]

/-- **Adaptive classical lower bound.**  A decision tree of depth `k` with
`k + 1 < |V|` is wrong for some placement of the marked vertex: unstructured
search needs `|V| − 1` adaptive queries in the worst case. -/
theorem not_correct_of_depth_lt [Fintype V] (t : DecisionTree V)
    (hlt : t.depth + 1 < Fintype.card V) :
    ¬ ∀ m : V, t.eval (searchOracle m) = m := by
  intro hcorr
  have hcompl : 1 < t.falsePathᶜ.card := by
    rw [Finset.card_compl]
    have := t.card_falsePath_le
    omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcompl
  have key : ∀ m : V, m ∉ t.falsePath →
      t.eval (searchOracle m) = t.eval (fun _ => false) := fun m hm =>
    t.eval_eq_of_false_on_falsePath _
      (fun v hv => searchOracle_eq_false_of_ne (fun h => hm (h ▸ hv)))
  have h₁ := key m₁ (Finset.mem_compl.mp hm₁)
  have h₂ := key m₂ (Finset.mem_compl.mp hm₂)
  rw [hcorr m₁] at h₁
  rw [hcorr m₂] at h₂
  exact hne (h₁.trans h₂.symm)

/-- The bound is sharp at `|V| = 2`: one query suffices. -/
example : ∀ m : Fin 2,
    (query 0 (leaf 1) (leaf 0) : DecisionTree (Fin 2)).eval (searchOracle m) = m := by
  decide

end DecisionTree

end Classical

/-! ## Part 3 : the separation -/

section Separation

/-- **Quadratic separation on `K_n`.**

* Quantum: at evolution time `τ* = (π/2)·√n`, CTQW search on `K_n` with coupling
  `γ = 1/n` reaches marked amplitude of modulus `1` for every marked vertex.
* Classical: every adaptive decision tree of depth `k` with `k + 1 < n` fails
  for some marked vertex. -/
theorem quantum_search_quadratic_advantage (n : ℕ) :
    (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.pi / 2 * Real.sqrt n ∧
        ∀ w : Fin n,
          ‖(∑ v, (completeGraph n).searchEvolve {w} (1 / n) τ w v)
              / (Real.sqrt n : ℂ)‖ = 1)
    ∧
    (∀ t : DecisionTree (Fin n), t.depth + 1 < n →
        ¬ ∀ m : Fin n, t.eval (searchOracle m) = m) :=
  ⟨⟨Real.pi / 2 * Real.sqrt n, by positivity, le_rfl,
      fun w => completeGraph_amplitude_at_optimal_time w⟩,
    fun t hlt => t.not_correct_of_depth_lt (by rw [Fintype.card_fin]; exact hlt)⟩

end Separation

end QuantumAdvantage

end Graphplay
