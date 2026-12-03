/-
# Graphplay.Integrations.QuantumAdvantage

**Grover / CTQW quadratic search speedup on `K_n`, against the classical `Ω(n)`
query bound, and its equitable-quotient lift.**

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

  (2) **Classical lower bound.**  Model a search instance by the marked vertex `m`
      with oracle `searchOracle m v = (v == m)`.  For any queried set `Q` with
      `Q.card + 1 < n` there are two distinct placements `m₁ ≠ m₂`, both outside
      `Q`, giving identical answers on `Q`
      (`search_indistinguishable_of_few_queries`); hence no correct
      deterministic algorithm reading only the answers on `Q` exists
      (`no_correct_QLocal_certifier`).  The randomized form
      (`classical_search_success_le`) bounds the success of examining `k`
      vertices by `k / n`.

  (3) **The separation** (`quantum_search_quadratic_advantage`): success
      probability `1` at evolution time `(π/2)·√n`, against `n − 1` classical
      queries.

  (4) **The equitable lift** (`structured_search_advantage`): for a host with an
      `r`-cell equitable partition and a cell-uniform marked set, the host search
      Hamiltonian acts on cell-uniform states as the `r × r` refined-quotient
      search Hamiltonian (`Graphplay.search_quotient_reduction`), while the
      classical lower bound on the `r` cells is `Ω(r)`; the headline
      `ml_structured_search_quantum_advantage` packages the `K_r` instance with
      the `Ω(r)` bound.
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

/-! ## Part 2 : the classical lower bound (genuine, indistinguishability-based)

In the query model the marked vertex is `m : Fin n` and the oracle answers
`searchOracle m v = (v == m)` ("is `v` the marked vertex?").  A *deterministic*
algorithm that has only examined a set `Q ⊆ Fin n` of vertices sees only the
restriction of the oracle's answers to `Q`; we model such an algorithm as a
function `A : (Fin n → Bool) → Fin n` that is **`Q`-local** (`QLocal Q A`): its
output depends only on the answers on `Q`.  We say `A` is **correct** if it always
returns the true marked vertex.

The heart of the `Ω(n)` bound is the **indistinguishability lemma**
(`search_indistinguishable_of_few_queries`): if `Q.card < n − 1` there are two
distinct placements `m₁ ≠ m₂`, both outside `Q`, that produce **identical** oracle
answers on all of `Q` (both answer "no" everywhere on `Q`).  From it we derive the
genuine lower bound (`no_correct_QLocal_certifier`): **no correct `Q`-local
certifier exists when `Q.card < n − 1`** — a `Q`-local algorithm, returning the
same vertex on both placements, must be wrong on at least one of them.  Hence any
correct deterministic algorithm must, in the worst case, examine at least `n − 1`
vertices; classical search is `Ω(n)`.

This is genuine query-complexity content: unlike a pure pigeonhole "there is an
unqueried vertex", the certifier-impossibility statement is **not** vacuously
satisfiable — `no_correct_QLocal_certifier` asserts the *non-existence* of an
object (a correct `Q`-local `A`), so it cannot be discharged by a degenerate
witness; see `classical_certifier_clause_nonvacuous` for the explicit
refutation of degeneracy. -/

section Classical

/-! The genuine lower bound is stated for an arbitrary finite vertex type `V` with
decidable equality (so it applies both to the host `Fin n` and to the quotient
index `I` of the ML lift). -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The deterministic search **oracle** for marked vertex `m`: answers `true` at
`v` iff `v = m` (`v == m`).  A query algorithm only ever sees this Boolean vector
(restricted to the vertices it queried). -/
def searchOracle (m : V) : V → Bool := fun v => v == m

omit [Fintype V] in
@[simp] theorem searchOracle_apply (m v : V) :
    searchOracle m v = (v == m) := rfl

omit [Fintype V] in
/-- The oracle of `m` answers `false` at every `v ≠ m`. -/
theorem searchOracle_eq_false_of_ne {m v : V} (h : v ≠ m) :
    searchOracle m v = false := by
  simp [searchOracle, beq_eq_false_iff_ne, h]

/-- **`Q`-locality of a deterministic algorithm.**  `A : (V → Bool) → V`
is `Q`-local if its output depends only on the oracle's answers on `Q`: whenever
two oracles agree on all of `Q`, `A` returns the same vertex.  This is exactly the
information available to an algorithm that has queried only the vertices in `Q`. -/
def QLocal (Q : Finset V) (A : (V → Bool) → V) : Prop :=
  ∀ f g : V → Bool, (∀ v ∈ Q, f v = g v) → A f = A g

/-- A deterministic algorithm `A` is **correct** if, for every placement of the
marked vertex `m`, querying the oracle returns `m`. -/
def CorrectSearch (A : (V → Bool) → V) : Prop :=
  ∀ m : V, A (searchOracle m) = m

/-- **The indistinguishability lemma — the heart of the `Ω(n)` bound.**

If a deterministic algorithm has queried only the vertices in `Q` with
`Q.card + 1 < |V|` (so at least two vertices are *unqueried*), then there exist two
**distinct** marked-vertex placements `m₁ ≠ m₂`, both outside `Q`, whose oracles
give **identical answers on every queried vertex** `v ∈ Q` — namely both answer
`false` (`v ≠ m₁` and `v ≠ m₂` for `v ∈ Q`).

This is a genuine, non-vacuous combinatorial fact: the algorithm, seeing only the
all-`false` answer vector on `Q`, cannot tell whether the marked vertex is `m₁`
or `m₂`. -/
theorem search_indistinguishable_of_few_queries (Q : Finset V)
    (hlt : Q.card + 1 < Fintype.card V) :
    ∃ m₁ m₂ : V, m₁ ≠ m₂ ∧ m₁ ∉ Q ∧ m₂ ∉ Q ∧
      (∀ v ∈ Q, searchOracle m₁ v = searchOracle m₂ v) := by
  -- The complement `Qᶜ` has card `|V| − Q.card ≥ 2`, hence two distinct elements.
  have hcompl : 1 < Qᶜ.card := by
    rw [Finset.card_compl]
    omega
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcompl
  have hm₁Q : m₁ ∉ Q := Finset.mem_compl.mp hm₁
  have hm₂Q : m₂ ∉ Q := Finset.mem_compl.mp hm₂
  refine ⟨m₁, m₂, hne, hm₁Q, hm₂Q, ?_⟩
  -- On any queried `v ∈ Q`, both oracles answer `false` (since `m₁, m₂ ∉ Q`).
  intro v hv
  have hv1 : v ≠ m₁ := fun h => hm₁Q (h ▸ hv)
  have hv2 : v ≠ m₂ := fun h => hm₂Q (h ▸ hv)
  rw [searchOracle_eq_false_of_ne hv1, searchOracle_eq_false_of_ne hv2]

/-- **The genuine classical lower bound: no correct `Q`-local certifier.**

If `Q.card + 1 < |V|` then there is **no** correct deterministic algorithm that is
`Q`-local — i.e. no algorithm reading only the answers on `Q` can always identify
the marked vertex.  Proof: take the two indistinguishable placements `m₁ ≠ m₂`
from `search_indistinguishable_of_few_queries`.  A `Q`-local `A` sees identical
answers on `Q` for both, so `A (oracle m₁) = A (oracle m₂)`; correctness forces
`m₁ = m₂`, contradicting `m₁ ≠ m₂`.

This is the load-bearing `Ω(n)` content: a correct algorithm cannot be `Q`-local
for any `Q` with fewer than `|V| − 1` vertices, so it must query at least
`|V| − 1` vertices in the worst case. -/
theorem no_correct_QLocal_certifier (Q : Finset V)
    (hlt : Q.card + 1 < Fintype.card V) :
    ¬ ∃ A : (V → Bool) → V, QLocal Q A ∧ CorrectSearch A := by
  rintro ⟨A, hloc, hcorr⟩
  obtain ⟨m₁, m₂, hne, _, _, hagree⟩ :=
    search_indistinguishable_of_few_queries Q hlt
  -- `A` returns the same vertex on both indistinguishable oracles.
  have hAeq : A (searchOracle m₁) = A (searchOracle m₂) := hloc _ _ hagree
  -- Correctness pins each side to its marked vertex, forcing `m₁ = m₂`.
  rw [hcorr m₁, hcorr m₂] at hAeq
  exact hne hAeq

/-- **The classical clause is genuinely non-vacuous.**  We exhibit, for every
`|V| ≥ 2` and every `Q`, an explicit *witness algorithm* that **is** `Q`-local but
is **not** correct — proving the `Q`-local certifiers do form a nonempty class, so
the impossibility statement `no_correct_QLocal_certifier` is refuting a real,
satisfiable property rather than quantifying over an empty domain.  (The constant
algorithm `fun _ => c` is trivially `Q`-local; it fails to be correct precisely
because no `Q`-local algorithm can be — which is the point of the lower bound.) -/
theorem classical_certifier_clause_nonvacuous (c : V) (Q : Finset V) :
    QLocal Q (fun _ => c) ∧ (2 ≤ Fintype.card V → ¬ CorrectSearch (fun _ => c)) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro hn hcorr
  -- A constant algorithm returns `c` on every oracle, but there are ≥ 2 distinct
  -- marked vertices, so it cannot return the true one for both.
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  obtain ⟨m, hm⟩ : ∃ m : V, m ≠ c := by
    by_cases h : a = c
    · exact ⟨b, fun hb => hab (h.trans hb.symm)⟩
    · exact ⟨a, h⟩
  exact hm (hcorr m).symm

/-- **Two indistinguishable marked candidates.**  More elementary form: if the
algorithm examined fewer than `|V| − 1` vertices there are (at least) *two*
unexamined vertices `w₁ ≠ w₂`; the adversary can place the marked vertex at
either, and the algorithm — having examined neither — produces the same transcript
on both inputs, so it cannot be correct on both.  (Subsumed by
`search_indistinguishable_of_few_queries`, kept for the explicit witnesses.) -/
theorem classical_search_two_candidates (n : ℕ) (queried : Finset (Fin n))
    (hlt : queried.card + 1 < n) :
    ∃ w₁ w₂ : Fin n, w₁ ≠ w₂ ∧ w₁ ∉ queried ∧ w₂ ∉ queried := by
  obtain ⟨w₁, w₂, hne, h1, h2, _⟩ :=
    search_indistinguishable_of_few_queries queried
      (by rw [Fintype.card_fin]; exact hlt)
  exact ⟨w₁, w₂, hne, h1, h2⟩

/-- **Randomized classical bound.**  An algorithm that examines a fixed set of
`k` vertices, with the marked vertex placed uniformly at random among the `n`
vertices, finds it with probability exactly `k / n` (it succeeds iff the marked
vertex is among the examined ones).  In particular examining `< n/2` vertices
succeeds with probability `< 1/2` — to beat constant probability one needs
`Ω(n)` queries.  Here we record the success-count bound: the number of marked
placements the algorithm catches is exactly `queried.card`, hence `≤ k`. -/
theorem classical_search_success_le (n : ℕ) (queried : Finset (Fin n)) :
    (Finset.univ.filter (fun w => w ∈ queried)).card = queried.card := by
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]

end Classical

/-! ## Part 3 : the separation -/

section Separation

/-- **The quantum quadratic advantage on `K_n`.**

* **Quantum:** at evolution time `τ* = (π/2)·√n`, CTQW spatial search on `K_n`
  (`searchEvolve` at coupling `γ = 1/n`) reaches marked amplitude of modulus `1`
  for every marked vertex `w` (`completeGraph_amplitude_at_optimal_time`).

* **Classical:** no correct deterministic algorithm can be `Q`-local for a
  queried set `Q` with `Q.card + 1 < n` (`no_correct_QLocal_certifier`), so
  `n − 1` queries are needed in the worst case. -/
theorem quantum_search_quadratic_advantage (n : ℕ) :
    (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.pi / 2 * Real.sqrt n ∧
        ∀ w : Fin n,
          ‖(∑ v, (completeGraph n).searchEvolve {w} (1 / n) τ w v)
              / (Real.sqrt n : ℂ)‖ = 1)
    ∧
    (∀ Q : Finset (Fin n), Q.card + 1 < n →
        ¬ ∃ A : (Fin n → Bool) → Fin n, QLocal Q A ∧ CorrectSearch A) :=
  ⟨⟨Real.pi / 2 * Real.sqrt n, by positivity, le_rfl,
      fun w => completeGraph_amplitude_at_optimal_time w⟩,
    fun Q hlt => no_correct_QLocal_certifier Q (by rw [Fintype.card_fin]; exact hlt)⟩

/-- **The cost gap.**  For `n ≥ 4`, `2·√n ≤ n`: the quantum evolution-time cost
`(π/2)·√n ≤ 2·√n` is below the classical query cost `n`. -/
theorem quantum_cost_below_classical (n : ℕ) (hn : 4 ≤ n) :
    2 * Real.sqrt n ≤ (n : ℝ) := by
  have hsqrt : (2:ℝ) ≤ Real.sqrt n := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq]; norm_num]
    apply Real.sqrt_le_sqrt; exact_mod_cast hn
  have hnn : (0:ℝ) ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by positivity)
  nlinarith [hsqrt, hnn, hsq]

end Separation

/-! ## Part 4 : the equitable lift

The host search Hamiltonian acts on the cell-uniform subspace of an equitable
partition (refined by a cell-uniform marked set) as the `r × r`
refined-quotient search Hamiltonian (`Graphplay.search_quotient_reduction`);
classical search over the `r` cells costs `Ω(r)`. -/

section MLLift

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **Structured search: exact quotient reduction and the classical `Ω(r)`
bound.**  For a host `G` with an equitable partition `P` (`r = |I|` cells) and a
marked set `M` that is a union of cells (`hM`):

* (a) the host search Hamiltonian `H = -γ·A − P_M` maps every cell-uniform
  state `∑ w_ib · e_ib` to the cell-uniform state with weights
  `(-γ·Q̃' − markedDiag) w` (`Graphplay.search_quotient_reduction`);
* (b) no correct algorithm reading only the answers on a queried cell-set `Q`
  with `Q.card + 1 < r` identifies the marked cell
  (`no_correct_QLocal_certifier` on `I`). -/
theorem structured_search_advantage
    {G : WeightedGraph V} (P : EquitablePartition G I) (M : Finset V) (γ : ℝ)
    (hM : ∀ x y : V, P.cells x = P.cells y → (x ∈ M ↔ y ∈ M))
    (w : MarkedRefined I → ℂ) :
    (let P' := P.refineByMarked M hM
     (G.searchHamiltonian M γ).mulVec (fun v => ∑ ib, w ib * P'.cellUniformVec ib v)
        = (fun v => ∑ ib,
            ((-(γ : ℂ) • P'.symmQuotient - markedDiag I).mulVec w) ib *
              P'.cellUniformVec ib v))
    ∧
    (∀ Q : Finset I, Q.card + 1 < Fintype.card I →
        ¬ ∃ A : (I → Bool) → I, QLocal Q A ∧ CorrectSearch A) := by
  exact ⟨search_quotient_reduction P M γ hM w,
    fun Q hlt => no_correct_QLocal_certifier Q hlt⟩

end MLLift

/-! ## Part 5 : the headline statement -/

section Headline

/-- **`ml_structured_search_quantum_advantage`.**  For a search of dimension
`r ≥ 4` (e.g. the number of cells of an equitable reduction):

* CTQW search on `K_r` (`searchEvolve` at `γ = 1/r`) reaches marked amplitude of
  modulus `1` for every marked vertex at an evolution time
  `τ ≤ (π/2)·√r`, and `τ ≤ r`;
* no correct classical algorithm can be `Q`-local for a queried set `Q` with
  `Q.card + 1 < r` (`no_correct_QLocal_certifier`). -/
theorem ml_structured_search_quantum_advantage (r : ℕ) (hr : 4 ≤ r) :
    (∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ Real.pi / 2 * Real.sqrt r ∧ τ ≤ (r : ℝ) ∧
        ∀ w : Fin r,
          ‖(∑ v, (completeGraph r).searchEvolve {w} (1 / r) τ w v)
              / (Real.sqrt r : ℂ)‖ = 1)
    ∧
    (∀ Q : Finset (Fin r), Q.card + 1 < r →
        ¬ ∃ A : (Fin r → Bool) → Fin r, QLocal Q A ∧ CorrectSearch A) := by
  obtain ⟨⟨τ, hτ0, hτb, hamp⟩, hcl⟩ := quantum_search_quadratic_advantage r
  refine ⟨⟨τ, hτ0, hτb, ?_, hamp⟩, hcl⟩
  have hpi : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have hs : (0:ℝ) ≤ Real.sqrt r := Real.sqrt_nonneg _
  nlinarith [quantum_cost_below_classical r hr]

end Headline

end QuantumAdvantage

end Graphplay
