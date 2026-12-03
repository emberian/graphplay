/-
# Graphplay.StdLib.AverageMixing

**The average mixing matrix** of a continuous-time quantum walk.

For the walk `U(t) = exp(-i t A)` on a graph `G` with spectral
decomposition `A = ∑_λ λ E_λ`, the *mixing matrix* at time `t` is the
entrywise (Hadamard / Schur) square of the modulus of `U(t)`:
`(M_t)_{u,v} = |U(t)_{u,v}|²` — a doubly-stochastic matrix giving the
probability of finding a walker started at `u` at vertex `v` at time `t`.

The **average mixing matrix** is the Cesàro time-average
`M̂ = lim_{T→∞} (1/T) ∫₀^T U(t) ∘ U(-t) dt`.  Because
`U(t) ∘ U(-t) = U(t) ∘ conj(U(t))` and the cross terms
`e^{-it(λ-μ)}` integrate to `0` for `λ ≠ μ` while the diagonal terms
`e^{0} = 1` survive, the limit collapses to the **Schur square of the
spectral idempotents**:

  `M̂ = ∑_λ E_λ ∘ E_λ`,  i.e.  `M̂_{u,v} = ∑_λ |(E_λ)_{u,v}|²`.

(Aharonov–Ambainis–Kempe–Vazirani introduced the average distribution;
Godsil, "Average mixing of continuous quantum walks", J. Combin. Theory
Ser. A 120 (2013) 1649–1662, arXiv:1103.2578, established the entry
formula and the rationality theorem.)

This file:

1. defines `avgMixing G` **concretely** as the matrix with entries
   `M̂_{u,v} = ∑_{λ ∈ spec} |(E_λ)_{u,v}|²`, reusing the projector
   calculus (`eigenProj`, `eigenProj_apply`, `eigenProj_idem`,
   `eigenProj_conjTranspose_apply`) from `Graphplay.PST.GodsilRatio`;
2. proves the *genuinely easy* facts — symmetry, entrywise
   nonnegativity, the diagonal-as-row-norm formula, the projector
   row-sum identity, and that **rows sum to 1** (doubly-stochastic);
3. proves the correct sum-of-ranks bound on `rank M̂` (the naive
   `rank ≤ #distinct eigenvalues` is false), and Godsil's rationality
   theorem (2013): for Gaussian-rational matrices with rational spectrum by
   Lagrange idempotents (`avgMixing_rational`), and for every rational
   adjacency matrix, with no spectral hypothesis, by Galois descent from the
   splitting field of the characteristic polynomial
   (`avgMixing_rational_of_rat_adj`).

Cross references:
* Aharonov, Ambainis, Kempe, Vazirani, "Quantum walks on graphs",
  STOC 2001.
* Godsil, "Average mixing of continuous quantum walks", JCTA 120 (2013)
  1649–1662, arXiv:1103.2578.
* Coutinho, Godsil, *Graph Spectra and Continuous Quantum Walks* (2021),
  Ch. 14 (average mixing).
-/

import Graphplay.PST.GodsilRatio
import Graphplay.PST.PeakStateTransfer

open scoped Matrix

namespace Graphplay
namespace StdLib
namespace AverageMixing

open Graphplay.PST

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## 1. The average mixing matrix

We define `M̂` directly by its entry formula `M̂_{u,v} = ∑_λ |(E_λ)_{u,v}|²`,
summing over the *distinct* eigenvalues of `G.adj` (the image of the
eigenvalue function), with `(E_λ)_{u,v} = eigenProj G λ u v` the spectral
projector entry already developed in `Graphplay.PST.GodsilRatio`.  Since the
summands are squared norms (nonnegative reals), `M̂` is a real,
entrywise-nonnegative matrix; we record it valued in `ℝ`. -/

/-- The **average mixing matrix** `M̂` of the quantum walk on `G`, defined
entrywise as the Schur square of the spectral idempotents:
`M̂_{u,v} = ∑_λ |(E_λ)_{u,v}|²`, the sum over distinct eigenvalues `λ` of
`G.adj`.  This is the genuine Godsil average mixing matrix
(`= lim_{T→∞} (1/T)∫₀^T U(t) ∘ U(-t) dt`); the Cesàro limit collapses to
this finite sum because off-diagonal phases `e^{-it(λ-μ)}` average to
zero. -/
noncomputable def avgMixing (G : WeightedGraph V) : Matrix V V ℝ :=
  fun u v => ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, ‖eigenProj G lam u v‖ ^ 2

/-- The defining entry formula. -/
theorem avgMixing_apply (G : WeightedGraph V) (u v : V) :
    avgMixing G u v
      = ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, ‖eigenProj G lam u v‖ ^ 2 :=
  rfl

/-! ## 2. Easy structural facts -/

/-- **Entrywise nonnegativity.**  Every entry of `M̂` is a sum of squared
norms, hence `≥ 0`. -/
theorem avgMixing_nonneg (G : WeightedGraph V) (u v : V) :
    0 ≤ avgMixing G u v := by
  rw [avgMixing_apply]
  apply Finset.sum_nonneg
  intro lam _
  positivity

/-- **Symmetry.**  `M̂` is a symmetric matrix: `M̂_{u,v} = M̂_{v,u}`.  This is
because each projector is self-adjoint, `(E_λ)_{v,u} = conj (E_λ)_{u,v}`, so
the two have equal modulus. -/
theorem avgMixing_symm (G : WeightedGraph V) (u v : V) :
    avgMixing G u v = avgMixing G v u := by
  rw [avgMixing_apply, avgMixing_apply]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProj_conjTranspose_apply, norm_star]

/-- **Diagonal-as-row-norm.**  The diagonal entry `M̂_{u,u}` equals the sum
over eigenvalues of the squared norm of the `u`-th row of `E_λ` *restricted
to its own column at `u`* — concretely `M̂_{u,u} = ∑_λ ((E_λ)_{u,u})²`,
since `(E_λ)_{u,u}` is a (nonnegative) real number whose modulus is itself.
This is the diagonal special case `‖(E_λ)_{u,u}‖² = (E_λ)_{u,u}²`. -/
theorem avgMixing_diag (G : WeightedGraph V) (u : V) :
    avgMixing G u u
      = ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, (eigenProjDiagLocal G lam u) ^ 2 := by
  rw [avgMixing_apply]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProj_diag, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### The projector row-sum identity

For a fixed eigenvalue `λ`, summing the Schur-square over a row gives the
diagonal projector entry: `∑_v |(E_λ)_{u,v}|² = (E_λ)_{u,u}`.  This is
`(E_λ E_λ^H)_{u,u} = (E_λ²)_{u,u} = (E_λ)_{u,u}` using `E_λ` Hermitian and
idempotent — the engine behind the doubly-stochastic row-sum. -/

/-- **Per-eigenvalue row-sum of the Schur square.**
`∑_v ‖(E_λ)_{u,v}‖² = (E_λ)_{u,u}`.  Proof: `‖(E_λ)_{u,v}‖² =
(E_λ)_{u,v} · conj (E_λ)_{u,v} = (E_λ)_{u,v} · (E_λ)_{v,u}` (Hermitian), and
summing over `v` is the `(u,u)` entry of `E_λ · E_λ = E_λ` (idempotent). -/
theorem eigenProj_row_normSq (G : WeightedGraph V) (lam : ℝ) (u : V) :
    ∑ v : V, ‖eigenProj G lam u v‖ ^ 2 = eigenProjDiagLocal G lam u := by
  -- Realify: `‖z‖² = (z * conj z).re`, and `conj (E_λ)_{u,v} = (E_λ)_{v,u}`.
  have hcast : ((∑ v : V, ‖eigenProj G lam u v‖ ^ 2 : ℝ) : ℂ)
      = (eigenProj G lam * eigenProj G lam) u u := by
    rw [Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    -- `(E_λ)_{u,v} * (E_λ)_{v,u} = (E_λ)_{u,v} * conj (E_λ)_{u,v} = ‖(E_λ)_{u,v}‖²`.
    rw [eigenProj_conjTranspose_apply (a := u) (b := v)]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [eigenProj_idem] at hcast
  rw [eigenProj_diag] at hcast
  exact_mod_cast hcast

/-! ### Spectral resolution of the identity

`∑_λ E_λ = 1`, hence `∑_λ (E_λ)_{u,u} = 1`.  We obtain this from the
evolution identity `U(τ) = ∑_λ e^{-iτλ} E_λ` at `τ = 0`, where
`U(0) = exp(0) = 1`. -/

/-- The walk at time `0` is the identity: `U(0) = 1`. -/
theorem evolve_zero (G : WeightedGraph V) : G.evolve 0 = (1 : Matrix V V ℂ) := by
  unfold WeightedGraph.evolve
  simp [NormedSpace.exp_zero]

/-- **Resolution of the identity (diagonal form).**
`∑_λ (E_λ)_{u,u} = 1` for every vertex `u`.  Proof: evaluate
`U(0) = ∑_λ e^0 • E_λ = ∑_λ E_λ` at `(u,u)`; the left side is `1`. -/
theorem sum_eigenProjDiag (G : WeightedGraph V) (u : V) :
    ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, eigenProjDiagLocal G lam u = 1 := by
  have hsum := evolve_eq_sum_eigenProj G 0
  rw [evolve_zero] at hsum
  have huu := congrFun (congrFun hsum u) u
  rw [Matrix.one_apply_eq, Matrix.sum_apply] at huu
  -- Each summand `(e^0 • E_λ) u u = (E_λ)_{u,u} = (eigenProjDiagLocal ... : ℂ)`.
  have hsimp : ∀ lam ∈ Finset.univ.image G.herm.eigenvalues,
      (Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ)) * (lam : ℂ)) • eigenProj G lam) u u
        = ((eigenProjDiagLocal G lam u : ℝ) : ℂ) := by
    intro lam _
    rw [Matrix.smul_apply, smul_eq_mul, eigenProj_diag]
    simp
  rw [Finset.sum_congr rfl hsimp] at huu
  rw [← Complex.ofReal_sum] at huu
  exact_mod_cast huu.symm

/-- **Rows sum to 1 (right stochastic).**  `∑_v M̂_{u,v} = 1` for every
`u`: combine the per-eigenvalue row-sum `∑_v ‖(E_λ)_{u,v}‖² = (E_λ)_{u,u}`
with the resolution of the identity `∑_λ (E_λ)_{u,u} = 1`.  Together with
symmetry this makes `M̂` **doubly stochastic**. -/
theorem avgMixing_row_sum (G : WeightedGraph V) (u : V) :
    ∑ v : V, avgMixing G u v = 1 := by
  -- Swap the order of summation: ∑_v ∑_λ = ∑_λ ∑_v.
  simp_rw [avgMixing_apply]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun lam _ => eigenProj_row_normSq G lam u)]
  exact sum_eigenProjDiag G u

/-- **Columns sum to 1 (left stochastic).**  By symmetry of `M̂`,
`∑_u M̂_{u,v} = 1`. -/
theorem avgMixing_col_sum (G : WeightedGraph V) (v : V) :
    ∑ u : V, avgMixing G u v = 1 := by
  rw [Finset.sum_congr rfl (fun u _ => avgMixing_symm G u v)]
  exact avgMixing_row_sum G v

/-- **Doubly stochastic, packaged.**  `M̂` is entrywise nonnegative,
symmetric, and both its rows and columns sum to `1`. -/
theorem avgMixing_doublyStochastic (G : WeightedGraph V) :
    (∀ u v, 0 ≤ avgMixing G u v)
      ∧ (∀ u v, avgMixing G u v = avgMixing G v u)
      ∧ (∀ u, ∑ v, avgMixing G u v = 1)
      ∧ (∀ v, ∑ u, avgMixing G u v = 1) :=
  ⟨avgMixing_nonneg G, avgMixing_symm G, avgMixing_row_sum G, avgMixing_col_sum G⟩

/-! ## 3. Rationality of the average mixing matrix (Godsil 2013)

Godsil's rationality theorem (arXiv:1103.2578, Thm 3.1) says that the average
mixing matrix of a graph is rational.  For a Hermitian matrix with **rational
spectrum** the statement has an elementary proof through the **Lagrange
idempotent**: with distinct eigenvalues `μ₁, …, μ_d`,

  `E_λ = (∏_{μ ≠ λ}(λ − μ))⁻¹ · ∏_{μ ≠ λ} (A − μ·1)`

is a polynomial in `A` with rational coefficients.  Hence the entries of every
`E_λ` lie in any `ℚ`-subalgebra `S ⊆ ℂ` containing the entries of `A`
(`eigenProj_mem_of_rational_spectrum`).  Taking `S = ℚ(i)`, the Gaussian
rationals, the Schur squares `‖(E_λ)_{u,v}‖²` and therefore the entries of
`M̂ = ∑_λ E_λ ∘ E_λ` are rational (`avgMixing_rational`).

Some hypothesis on the entries is necessary: the real symmetric matrix
`!![a, b; b, -a]` with `a² + b² = 1` has eigenvalues `±1` and
`‖(E₁)₀₁‖² = b² / 4`, which is irrational whenever `b²` is. -/

/-- The Lagrange linear factor `A − μ·1`. -/
noncomputable def matFactor (G : WeightedGraph V) (mu : ℝ) : Matrix V V ℂ :=
  G.adj - (Complex.ofReal mu) • (1 : Matrix V V ℂ)

/-- The Lagrange product `∏_{μ ∈ L} (A − μ·1)` over a list `L` of (other)
eigenvalues. -/
noncomputable def prodFactorL (G : WeightedGraph V) (L : List ℝ) : Matrix V V ℂ :=
  (L.map (matFactor G)).prod

/-- **Action of the Lagrange product on a projector.**
`(∏_{μ∈L}(A − μ·1)) · E_λ = (∏_{μ∈L}(λ − μ)) · E_λ`, by peeling factors and the
right-eigenvalue relation `A · E_λ = λ · E_λ`. -/
theorem prodFactorL_mul_eigenProj (G : WeightedGraph V) (L : List ℝ) (lam : ℝ) :
    prodFactorL G L * eigenProj G lam
      = (L.map (fun mu => Complex.ofReal lam - Complex.ofReal mu)).prod • eigenProj G lam := by
  classical
  induction L with
  | nil => simp [prodFactorL]
  | cons a l ih =>
      unfold prodFactorL
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, Matrix.mul_assoc]
      change matFactor G a * (prodFactorL G l * eigenProj G lam) = _
      rw [ih, Matrix.mul_smul, matFactor, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
        adj_mul_eigenProj, smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1; ring

/-- The distinct eigenvalues other than `λ`, as a list (the Lagrange index set). -/
noncomputable def specEraseList (G : WeightedGraph V) (lam : ℝ) : List ℝ :=
  ((Finset.univ.image G.herm.eigenvalues).erase lam).toList

/-- The Lagrange scalar `c_λ = ∏_{μ ≠ λ}(λ − μ)`. -/
noncomputable def cScalar (G : WeightedGraph V) (lam : ℝ) : ℝ :=
  ((specEraseList G lam).map (fun mu => lam - mu)).prod

theorem cScalar_cast (G : WeightedGraph V) (lam : ℝ) :
    (Complex.ofReal (cScalar G lam))
      = ((specEraseList G lam).map (fun mu => Complex.ofReal lam - Complex.ofReal mu)).prod := by
  unfold cScalar
  rw [show Complex.ofReal (((specEraseList G lam).map (fun mu => lam - mu)).prod)
        = Complex.ofRealHom (((specEraseList G lam).map (fun mu => lam - mu)).prod) from rfl]
  rw [map_list_prod Complex.ofRealHom, List.map_map]
  congr 1; ext mu; simp [Complex.ofRealHom]

/-- `c_λ ≠ 0`: every factor `λ − μ` is nonzero since `μ ≠ λ` on the erase-list. -/
theorem cScalar_ne_zero (G : WeightedGraph V) (lam : ℝ) : cScalar G lam ≠ 0 := by
  unfold cScalar specEraseList
  intro hz
  rw [List.prod_eq_zero_iff, List.mem_map] at hz
  obtain ⟨mu, hmu, hmuz⟩ := hz
  rw [Finset.mem_toList, Finset.mem_erase] at hmu
  exact (sub_ne_zero.mpr (fun h => hmu.1 h.symm)) hmuz

/-- A product of rational differences `∏(λ − μ)` over a list of rationals is
rational. -/
theorem listProd_sub_isRat (lam : ℝ) (L : List ℝ)
    (hlam : ∃ q : ℚ, lam = (q : ℝ)) (hL : ∀ mu ∈ L, ∃ q : ℚ, mu = (q : ℝ)) :
    ∃ c : ℚ, (L.map (fun mu => lam - mu)).prod = (c : ℝ) := by
  obtain ⟨ql, rfl⟩ := hlam
  induction L with
  | nil => exact ⟨1, by simp⟩
  | cons a l ih =>
      obtain ⟨qa, rfl⟩ := hL a (by simp)
      obtain ⟨qr, hqr⟩ := ih (fun mu hmu => hL mu (by simp [hmu]))
      refine ⟨(ql - qa) * qr, ?_⟩
      rw [List.map_cons, List.prod_cons, hqr, Rat.cast_mul, Rat.cast_sub]

/-- `c_λ` is rational when `λ` and all other eigenvalues are rational. -/
theorem cScalar_isRat (G : WeightedGraph V) (lam : ℝ)
    (hlam : ∃ q : ℚ, lam = (q : ℝ))
    (hL : ∀ mu ∈ specEraseList G lam, ∃ q : ℚ, mu = (q : ℝ)) :
    ∃ c : ℚ, cScalar G lam = (c : ℝ) :=
  listProd_sub_isRat lam (specEraseList G lam) hlam hL

/-- **Lagrange idempotent identity.**  When `λ` is an eigenvalue,
`∏_{μ ≠ λ}(A − μ·1) = c_λ · E_λ`: distribute over `∑_μ E_μ = 1`; the `μ ≠ λ`
terms vanish (a zero factor `(μ − μ)`), the `μ = λ` term is `c_λ · E_λ`. -/
theorem prodFactorL_specErase_eq (G : WeightedGraph V) (lam : ℝ)
    (hlam : lam ∈ Finset.univ.image G.herm.eigenvalues) :
    prodFactorL G (specEraseList G lam)
      = (Complex.ofReal (cScalar G lam)) • eigenProj G lam := by
  classical
  have h1 : prodFactorL G (specEraseList G lam)
      = prodFactorL G (specEraseList G lam) *
          (∑ mu ∈ Finset.univ.image G.herm.eigenvalues, eigenProj G mu) := by
    rw [sum_eigenProj, Matrix.mul_one]
  rw [h1, Finset.mul_sum, Finset.sum_eq_single lam]
  · rw [prodFactorL_mul_eigenProj, cScalar_cast]
  · intro mu hmu hne
    rw [prodFactorL_mul_eigenProj]
    have hmuL : mu ∈ specEraseList G lam := by
      unfold specEraseList; rw [Finset.mem_toList, Finset.mem_erase]; exact ⟨hne, hmu⟩
    have hzero : ((specEraseList G lam).map
        (fun mu' => Complex.ofReal mu - Complex.ofReal mu')).prod = 0 := by
      apply List.prod_eq_zero; rw [List.mem_map]; exact ⟨mu, hmuL, by simp⟩
    rw [hzero, zero_smul]
  · intro h; exact absurd hlam h

/-- The Lagrange linear factor `A − μ·1` has entries in any `ℚ`-subalgebra
containing the entries of `A`, for rational `μ`. -/
theorem matFactor_mem (G : WeightedGraph V) (S : Subalgebra ℚ ℂ)
    (hA : ∀ u v, G.adj u v ∈ S) (mu : ℝ) (hmu : ∃ q : ℚ, mu = (q : ℝ)) (u v : V) :
    matFactor G mu u v ∈ S := by
  obtain ⟨q, rfl⟩ := hmu
  unfold matFactor
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  refine sub_mem (hA u v) (mul_mem ?_ ?_)
  · have hq : Complex.ofReal (q : ℝ) = algebraMap ℚ ℂ q := by simp
    rw [hq]
    exact S.algebraMap_mem q
  · split_ifs
    · exact one_mem S
    · exact zero_mem S

/-- The Lagrange product `∏_{μ ∈ L} (A − μ·1)` over rational `μ` has entries in
any `ℚ`-subalgebra containing the entries of `A`. -/
theorem prodFactorL_mem (G : WeightedGraph V) (S : Subalgebra ℚ ℂ)
    (hA : ∀ u v, G.adj u v ∈ S) (L : List ℝ) (hL : ∀ mu ∈ L, ∃ q : ℚ, mu = (q : ℝ))
    (u v : V) : prodFactorL G L u v ∈ S := by
  unfold prodFactorL
  induction L generalizing u v with
  | nil =>
      rw [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · exact one_mem S
      · exact zero_mem S
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
      exact sum_mem (fun x _ => mul_mem (matFactor_mem G S hA a (hL a (by simp)) u x)
        (ih (fun mu hmu => hL mu (by simp [hmu])) x v))

/-- **Spectral idempotents are defined over the field of the entries.**  If the
spectrum of `G` is rational, every entry of every spectral idempotent `E_λ` lies
in any `ℚ`-subalgebra `S ⊆ ℂ` containing the entries of the adjacency matrix:
`E_λ = c_λ⁻¹ ∏_{μ ≠ λ}(A − μ·1)` with `c_λ ∈ ℚ`. -/
theorem eigenProj_mem_of_rational_spectrum (G : WeightedGraph V) (S : Subalgebra ℚ ℂ)
    (hA : ∀ u v, G.adj u v ∈ S)
    (hSpec : ∀ i, ∃ q : ℚ, G.herm.eigenvalues i = (q : ℝ))
    (lam : ℝ) (u v : V) : eigenProj G lam u v ∈ S := by
  classical
  by_cases hlam : lam ∈ Finset.univ.image G.herm.eigenvalues
  · have hlamRat : ∃ q : ℚ, lam = (q : ℝ) := by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hlam
      exact hSpec i
    have hL : ∀ mu ∈ specEraseList G lam, ∃ q : ℚ, mu = (q : ℝ) := by
      intro mu hmu
      unfold specEraseList at hmu
      rw [Finset.mem_toList, Finset.mem_erase, Finset.mem_image] at hmu
      obtain ⟨_, i, _, rfl⟩ := hmu
      exact hSpec i
    obtain ⟨c, hc⟩ := cScalar_isRat G lam hlamRat hL
    have hcC : Complex.ofReal (cScalar G lam) = (c : ℂ) := by rw [hc]; simp
    have hcne : (c : ℂ) ≠ 0 := by
      rw [← hcC]
      exact Complex.ofReal_ne_zero.mpr (cScalar_ne_zero G lam)
    have hdec := congrFun (congrFun (prodFactorL_specErase_eq G lam hlam) u) v
    rw [Matrix.smul_apply, smul_eq_mul, hcC] at hdec
    have hE : eigenProj G lam u v
        = algebraMap ℚ ℂ c⁻¹ * prodFactorL G (specEraseList G lam) u v := by
      rw [hdec, eq_ratCast, Rat.cast_inv, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    rw [hE]
    exact mul_mem (S.algebraMap_mem _) (prodFactorL_mem G S hA _ hL u v)
  · have hz : eigenProj G lam u v = 0 := by
      rw [eigenProj_apply, eigenProjEntryLocal]
      apply Finset.sum_eq_zero
      intro i _
      apply ite_eq_right
      intro he
      exact hlam (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [hz]
    exact zero_mem S

/-- The **Gaussian rationals** `ℚ(i) ⊆ ℂ`: complex numbers with rational real
and imaginary parts. -/
def gaussRat : Subalgebra ℚ ℂ where
  carrier := {z | (∃ a : ℚ, z.re = (a : ℝ)) ∧ ∃ b : ℚ, z.im = (b : ℝ)}
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a * c - b * d, by rw [Complex.mul_re, ha, hb, hc, hd]; push_cast; ring⟩,
      ⟨a * d + b * c, by rw [Complex.mul_im, ha, hb, hc, hd]; push_cast; ring⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, b, hb⟩ ⟨⟨c, hc⟩, d, hd⟩
    exact ⟨⟨a + c, by rw [Complex.add_re, ha, hc, Rat.cast_add]⟩,
      ⟨b + d, by rw [Complex.add_im, hb, hd, Rat.cast_add]⟩⟩
  algebraMap_mem' := fun q => ⟨⟨q, by simp⟩, 0, by simp⟩

theorem mem_gaussRat {z : ℂ} :
    z ∈ gaussRat ↔ (∃ a : ℚ, z.re = (a : ℝ)) ∧ ∃ b : ℚ, z.im = (b : ℝ) :=
  Iff.rfl

/-- The squared modulus of a Gaussian rational is rational. -/
theorem sq_norm_rational_of_mem_gaussRat {z : ℂ} (hz : z ∈ gaussRat) :
    ∃ q : ℚ, ‖z‖ ^ 2 = (q : ℝ) := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hz
  exact ⟨a * a + b * b, by rw [Complex.sq_norm, Complex.normSq_apply, ha, hb]; push_cast; ring⟩

/-- **Schur-square rationality.**  If the adjacency entries of `G` are Gaussian
rationals and its spectrum is rational, every Schur square `‖(E_λ)_{u,v}‖²` is
rational. -/
theorem schur_rational (G : WeightedGraph V)
    (hA : ∀ u v, G.adj u v ∈ gaussRat)
    (hSpec : ∀ i, ∃ q : ℚ, G.herm.eigenvalues i = (q : ℝ))
    (lam : ℝ) (u v : V) :
    ∃ q : ℚ, ‖eigenProj G lam u v‖ ^ 2 = (q : ℝ) :=
  sq_norm_rational_of_mem_gaussRat
    (eigenProj_mem_of_rational_spectrum G gaussRat hA hSpec lam u v)

/-- **Godsil's rationality theorem** (arXiv:1103.2578, Thm 3.1) for rational
spectrum.  If the adjacency entries of `G` are Gaussian rationals and all its
eigenvalues are rational, every entry of the average mixing matrix
`M̂_{u,v} = ∑_λ ‖(E_λ)_{u,v}‖²` is rational. -/
theorem avgMixing_rational (G : WeightedGraph V)
    (hA : ∀ u v, G.adj u v ∈ gaussRat)
    (hSpec : ∀ i, ∃ q : ℚ, G.herm.eigenvalues i = (q : ℝ)) (u v : V) :
    ∃ q : ℚ, avgMixing G u v = (q : ℝ) := by
  rw [avgMixing_apply]
  choose qf hq using fun lam : ℝ => schur_rational G hA hSpec lam u v
  exact ⟨∑ lam ∈ Finset.univ.image G.herm.eigenvalues, qf lam, by
    rw [Rat.cast_sum]
    exact Finset.sum_congr rfl (fun lam _ => hq lam)⟩

/-! ### Rationality without a spectral hypothesis

For a rational adjacency matrix the spectral hypothesis can be dropped.  Let `L` be the splitting
field over `ℚ` of the characteristic polynomial, embedded in `ℂ` by `ι`.  Over `L` each root `r`
has the Lagrange idempotent `E_r = L_r(A)`, so
`m = ∑_r (E_r)_{u,v} (E_r)_{v,u} ∈ L` and `ι m = ∑_λ (E_λ)_{u,v} (E_λ)_{v,u} = M̂_{u,v}`, the last
step by self-adjointness `(E_λ)_{v,u} = conj (E_λ)_{u,v}`.  Every `σ ∈ Gal(L/ℚ)` fixes `A`, permutes
the roots and satisfies `σ(E_r) = E_{σ r}`, so it fixes `m`; hence `m ∈ ℚ`. -/

/-- **Godsil's rationality theorem** (arXiv:1103.2578, Thm 3.1).  If every adjacency entry of `G`
is rational, every entry of the average mixing matrix is rational; no hypothesis on the spectrum
is needed. -/
theorem avgMixing_rational_of_rat_adj (G : WeightedGraph V)
    (hrat : ∀ x y : V, ∃ q : ℚ, G.adj x y = q) (u v : V) :
    ∃ q : ℚ, avgMixing G u v = (q : ℝ) := by
  classical
  choose A₀ hA₀ using hrat
  set Aℚ : Matrix V V ℚ := Matrix.of A₀
  have hAdj_map : G.adj = Aℚ.map (algebraMap ℚ ℂ) := by
    ext x y
    simp [Aℚ, hA₀]
  set p : Polynomial ℚ := Aℚ.charpoly
  have hp_monic : p.Monic := Matrix.charpoly_monic Aℚ
  have hp_ne : p ≠ 0 := hp_monic.ne_zero
  have hp_map : p.map (algebraMap ℚ ℂ) = G.adj.charpoly := by
    rw [hAdj_map, Matrix.charpoly_map]
  have hroot_iff : ∀ z : ℂ,
      (p.map (algebraMap ℚ ℂ)).IsRoot z ↔ z ∈ (specFinset G).image Complex.ofReal := by
    intro z
    rw [hp_map, ← Matrix.mem_spectrum_iff_isRoot_charpoly, G.spectrum_subset_real]
    simp [mem_specFinset_iff]
  -- The splitting field `L` of `p`, embedded in `ℂ`.
  let L := p.SplittingField
  have hgal : IsGalois ℚ L := isGalois_iff.mpr ⟨inferInstance, Normal.of_isSplittingField p⟩
  let ι : L →ₐ[ℚ] ℂ := Polynomial.IsSplittingField.lift L p (IsAlgClosed.splits _)
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  set SL : Finset L := (p.map (algebraMap ℚ L)).roots.toFinset
  have hSL_mem : ∀ r : L, r ∈ SL ↔ Polynomial.aeval r p = 0 := by
    intro r
    change r ∈ (p.map (algebraMap ℚ L)).roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp_ne),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  have hSL_image : SL.image ι.toRingHom = (specFinset G).image Complex.ofReal := by
    ext w
    constructor
    · intro hw
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hw
      refine (hroot_iff _).mp ?_
      rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
      change Polynomial.aeval (ι r) p = 0
      rw [Polynomial.aeval_algHom_apply ι r p, (hSL_mem r).mp hr, map_zero]
    · intro hw
      have hw_root : (p.map (algebraMap ℚ ℂ)).IsRoot w := (hroot_iff w).mpr hw
      have hprodL := (Polynomial.IsSplittingField.splits L p).eq_prod_roots_of_monic
        (hp_monic.map _)
      have hmap_ι : (p.map (algebraMap ℚ L)).map ι.toRingHom = p.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]
        congr 1
        ext q
        exact ι.commutes q
      have hprodC : p.map (algebraMap ℚ ℂ) =
          (((p.map (algebraMap ℚ L)).roots.map ι.toRingHom).map
            (fun c => Polynomial.X - Polynomial.C c)).prod := by
        rw [← hmap_ι]
        conv_lhs => rw [hprodL]
        rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl (fun r _ => ?_)
        simp
      rw [Polynomial.IsRoot.def, hprodC, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff, Multiset.map_map, Multiset.map_map,
        Multiset.mem_map] at hw_root
      obtain ⟨r, hr, hev⟩ := hw_root
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hev
      exact Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr, hev.symm⟩
  -- Lagrange idempotents over `L`.
  set AL : Matrix V V L := Aℚ.map (algebraMap ℚ L)
  have hAL_ι : ι.toRingHom.mapMatrix AL = G.adj := by
    rw [hAdj_map]
    ext x y
    simp [AL]
  set E : L → Matrix V V L := fun r => Polynomial.aeval AL (lagrangeInterpPoly SL r)
  have hE_ι : ∀ r ∈ SL, (ι r).re ∈ specFinset G ∧ ι r = ((ι r).re : ℂ) ∧
      ι (E r u v) * ι (E r v u) = ((‖eigenProj G (ι r).re u v‖ ^ 2 : ℝ) : ℂ) := by
    intro r hr
    obtain ⟨μ, hμ, hrμ⟩ := Finset.mem_image.mp
      (hSL_image ▸ Finset.mem_image_of_mem ι.toRingHom hr)
    have hre : (ι r).re = μ := by
      change (ι.toRingHom r).re = μ
      rw [← hrμ, Complex.ofReal_re]
    have hmat : ι.toRingHom.mapMatrix (E r) = eigenProj G μ := by
      simp only [E]
      rw [mapMatrix_aeval, hAL_ι, lagrangeInterpPoly_map, hSL_image, ← hrμ,
        ← eigenProj_eq_aeval_lagrange G hμ]
    have huv := congrFun (congrFun hmat u) v
    have hvu := congrFun (congrFun hmat v) u
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at huv hvu
    refine ⟨hre ▸ hμ, ?_, ?_⟩
    · rw [hre]
      exact hrμ.symm
    · rw [hre]
      change ι.toRingHom (E r u v) * ι.toRingHom (E r v u) = _
      rw [huv, hvu, eigenProj_conjTranspose_apply G μ u v, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
  -- The Galois-invariant element `m`.
  set m : L := ∑ r ∈ SL, E r u v * E r v u
  have hm_fixed : ∀ σ : Gal(L/ℚ), σ m = m := by
    intro σ
    have hSL_σ : SL.image σ.toRingHom = SL := by
      ext s
      simp only [Finset.mem_image, hSL_mem]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have hmap : Polynomial.aeval (σ t) p = σ (Polynomial.aeval t p) := by
          simpa using Polynomial.aeval_algHom_apply σ.toAlgHom t p
        change Polynomial.aeval (σ t) p = 0
        rw [hmap, ht, map_zero]
      · intro hs
        refine ⟨σ.symm s, ?_, σ.apply_symm_apply s⟩
        have hmap : Polynomial.aeval (σ.symm s) p = σ.symm (Polynomial.aeval s p) := by
          simpa using Polynomial.aeval_algHom_apply σ.symm.toAlgHom s p
        rw [hmap, hs, map_zero]
    have hAL_σ : σ.toRingHom.mapMatrix AL = AL := by
      ext x y
      simp [AL]
    have hE_σ : ∀ r, σ.toRingHom.mapMatrix (E r) = E (σ r) := by
      intro r
      simp only [E]
      rw [mapMatrix_aeval, hAL_σ, lagrangeInterpPoly_map, hSL_σ]
      rfl
    have hentry : ∀ r a b, σ (E r a b) = E (σ r) a b := fun r a b =>
      congrFun (congrFun (hE_σ r) a) b
    calc σ m = ∑ r ∈ SL, E (σ r) u v * E (σ r) v u := by
          simp only [m, map_sum, map_mul, hentry]
      _ = ∑ s ∈ SL.image σ.toRingHom, E s u v * E s v u :=
          (Finset.sum_image (f := fun s => E s u v * E s v u) (g := σ.toRingHom)
            (fun a _ b _ h => σ.injective h)).symm
      _ = m := by rw [hSL_σ]
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) m).mpr hm_fixed
  refine ⟨q, ?_⟩
  have hιm : ι m = ((avgMixing G u v : ℝ) : ℂ) := by
    rw [avgMixing_apply, Complex.ofReal_sum]
    change ι (∑ r ∈ SL, E r u v * E r v u) = _
    simp only [map_sum, map_mul]
    refine Finset.sum_bij (fun r _ => (ι r).re) (fun r hr => (hE_ι r hr).1) ?_ ?_
      (fun r hr => (hE_ι r hr).2.2)
    · intro r₁ h₁ r₂ h₂ h
      apply hι_inj
      rw [(hE_ι r₁ h₁).2.1, (hE_ι r₂ h₂).2.1, h]
    · intro μ hμ
      obtain ⟨r, hr, hrμ⟩ := Finset.mem_image.mp
        (hSL_image.symm ▸ Finset.mem_image_of_mem Complex.ofReal hμ)
      exact ⟨r, hr, by change (ι.toRingHom r).re = μ; rw [hrμ, Complex.ofReal_re]⟩
  have hιq : ι m = (q : ℂ) := by rw [← hq, AlgHom.commutes]; simp
  exact_mod_cast hιm.symm.trans hιq

/-- A complex matrix **has integer entries** if every entry is the cast of an
integer. -/
def HasIntEntries (M : Matrix V V ℂ) : Prop := ∀ u v, ∃ z : ℤ, M u v = (z : ℂ)

omit [Fintype V] [DecidableEq V] in
theorem HasIntEntries.mem_gaussRat {M : Matrix V V ℂ} (hM : HasIntEntries M) (u v : V) :
    M u v ∈ gaussRat := by
  obtain ⟨z, hz⟩ := hM u v
  rw [hz]
  exact ⟨⟨z, by simp⟩, 0, by simp⟩

/-- Schur-square rationality for an integer matrix with integral spectrum. -/
theorem schur_rational_of_integral (G : WeightedGraph V)
    (hA : HasIntEntries G.adj)
    (hSpec : ∀ i, ∃ k : ℤ, G.herm.eigenvalues i = (k : ℝ))
    (lam : ℝ) (u v : V) :
    ∃ q : ℚ, ‖eigenProj G lam u v‖ ^ 2 = (q : ℝ) :=
  schur_rational G hA.mem_gaussRat
    (fun i => let ⟨k, hk⟩ := hSpec i; ⟨k, by rw [hk, Rat.cast_intCast]⟩) lam u v

/-- **Godsil's rationality theorem for integral graphs.**  A graph with integer
adjacency matrix and integral spectrum has a rational average mixing matrix. -/
theorem avgMixing_rational_of_integral (G : WeightedGraph V)
    (hA : HasIntEntries G.adj)
    (hSpec : ∀ i, ∃ k : ℤ, G.herm.eigenvalues i = (k : ℝ)) (u v : V) :
    ∃ q : ℚ, avgMixing G u v = (q : ℝ) :=
  avgMixing_rational G hA.mem_gaussRat
    (fun i => let ⟨k, hk⟩ := hSpec i; ⟨k, by rw [hk, Rat.cast_intCast]⟩) u v

/-- **Unweighted graphs with integral spectrum.**  If every adjacency entry is
`0` or `1` and the spectrum is integral, the average mixing matrix is
rational. -/
theorem avgMixing_rational_of_zero_one (G : WeightedGraph V)
    (h01 : ∀ u v, G.adj u v = 0 ∨ G.adj u v = 1)
    (hSpec : ∀ i, ∃ k : ℤ, G.herm.eigenvalues i = (k : ℝ)) (u v : V) :
    ∃ q : ℚ, avgMixing G u v = (q : ℝ) :=
  avgMixing_rational_of_integral G
    (fun a b => (h01 a b).elim (fun h => ⟨0, by rw [h, Int.cast_zero]⟩)
      (fun h => ⟨1, by rw [h, Int.cast_one]⟩)) hSpec u v

/-- The edgeless graph on `W`: adjacency `0`. -/
noncomputable def edgelessWG (W : Type*) [Fintype W] [DecidableEq W] : WeightedGraph W where
  adj := 0
  herm := by unfold Matrix.IsHermitian; simp
  loopless := by intro v; simp

theorem edgelessWG_eigenvalues_zero (i : V) : (edgelessWG V).herm.eigenvalues i = 0 := by
  have hne : Nonempty V := ⟨i⟩
  have hmem : (edgelessWG V).herm.eigenvalues i ∈ spectrum ℝ (0 : Matrix V V ℂ) :=
    (edgelessWG V).herm.eigenvalues_mem_spectrum_real i
  rw [spectrum.zero_eq] at hmem
  simpa using hmem

/-- The edgeless graph has a rational average mixing matrix (the identity):
single eigenvalue `0`, `E₀ = 1`, empty Lagrange product. -/
theorem avgMixing_edgelessWG_rational (u v : V) :
    ∃ q : ℚ, avgMixing (edgelessWG V) u v = (q : ℝ) :=
  avgMixing_rational_of_zero_one (edgelessWG V) (fun _ _ => Or.inl rfl)
    (fun i => ⟨0, by rw [edgelessWG_eigenvalues_zero i, Int.cast_zero]⟩) u v

/-- **Average uniform mixing.**  A graph admits *uniform average mixing*
when `M̂` is the flat doubly-stochastic matrix `J / |V|` (every entry
`1/|V|`).  Godsil (2013) showed this is extremely restrictive (essentially
only `K_2` and a few sporadic examples among the connected graphs).  We
state the predicate concretely. -/
def IsUniformAverageMixing (G : WeightedGraph V) : Prop :=
  ∀ u v, avgMixing G u v = (1 : ℝ) / (Fintype.card V : ℝ)

/-! ### Rank bounds

The average mixing matrix decomposes as a sum, over the distinct eigenvalues, of
the per-eigenvalue **Schur-square** matrices `(E_λ ∘ E_λ)_{u,v} = ‖(E_λ)_{u,v}‖²`.
Rank is subadditive over finite sums, so `M̂`'s rank is bounded by the sum of the
per-eigenvalue Schur-square ranks.  (The naive "`rank ≤ #distinct eigenvalues`"
bound is *false* — each Schur square can itself have rank `> 1` — so we prove the
correct sum-of-ranks bound, the genuinely reachable structural statement.  The
sharp refinement is Godsil, JCTA 120 (2013), §4.) -/

/-- The per-eigenvalue **Schur-square matrix** `E_λ ∘ E_λ` (entrywise modulus
squared of the spectral projector), valued in `ℝ`. -/
noncomputable def eigenSchurSq (G : WeightedGraph V) (lam : ℝ) : Matrix V V ℝ :=
  fun u v => ‖eigenProj G lam u v‖ ^ 2

/-- `M̂` is the sum of the per-eigenvalue Schur squares. -/
theorem avgMixing_eq_sum_schurSq (G : WeightedGraph V) :
    avgMixing G
      = ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, eigenSchurSq G lam := by
  ext u v
  rw [avgMixing_apply, Matrix.sum_apply]
  rfl

/-- **Subadditivity of matrix rank under addition** (over a field).  A general
helper: `rank (A + B) ≤ rank A + rank B`, from `range (f+g) ≤ range f ⊔ range g`
on the associated linear maps and subadditivity of `finrank` over `⊔`. -/
theorem matrix_rank_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)).trans ?_
  exact Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)

/-- **Subadditivity of matrix rank under a finite sum.** -/
theorem matrix_rank_sum_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin n) (Fin n) ℝ) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction with
  | empty => simp [Matrix.rank_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (matrix_rank_add_le _ _).trans (by gcongr)

/-- **Rank bound (sum-of-ranks form).**  When the vertex set is `Fin n`, the rank
of the average mixing matrix is at most the sum, over distinct eigenvalues, of the
ranks of the per-eigenvalue Schur squares.  This is the correct, reachable rank
bound; the sharp count is Godsil, JCTA 120 (2013), §4. -/
theorem avgMixing_rank_le_sum_schurSq {n : ℕ} (G : WeightedGraph (Fin n)) :
    (avgMixing G).rank
      ≤ ∑ lam ∈ Finset.univ.image G.herm.eigenvalues, (eigenSchurSq G lam).rank := by
  rw [avgMixing_eq_sum_schurSq]
  exact matrix_rank_sum_le _ _

end AverageMixing
end StdLib
end Graphplay
