/-
# Graphplay.StdLib.Path

Standard-library entry for the **path graph** family `P_n` (with `n+1`
vertices `Fin (n+1)`), including the engineered weighted paths used in the
canonical Christandl–Datta–Ekert–Landahl quantum-state-transfer protocol.

Two pre-designed quotient families live here:

1.  The **unweighted path** `Path n`: the simple graph on `Fin (n+1)` with
    edges `{k, k+1}`.  Endpoint-to-endpoint PST holds for the uniformly
    coupled chain in **exactly** the vertex counts `2` and `3` — i.e. for the
    `n`-parameter values `n ∈ {1, 2}` (`P₂ = K₂` and `P₃`), at time
    `τ = π/2` for `K₂` and `τ = π/√2` for `P₃` (Christandl, Datta, Ekert,
    Landahl, *Perfect state transfer in quantum spin networks*, Phys. Rev.
    Lett. 92, 187902 (2004), arXiv:quant-ph/0309131).

    **`P₄` does NOT have endpoint PST.**  Its adjacency spectrum is
    `{±φ, ±1/φ}` with `φ = (1+√5)/2` the golden ratio; the ratio `φ² = φ + 1`
    is irrational, so the eigenvalues are not rationally commensurable and the
    Godsil ratio condition fails.  (Numerically the endpoint amplitude maxes
    out near `0.986`, never reaching `1`.)  See `path_P4_no_PST`.

2.  The **engineered weighted path** `WeightedPath n J` with arbitrary
    couplings `J : Fin n → ℝ`, and in particular the *Christandl–Landahl–
    Werner couplings* `J_k = √(k(n-k+1))` which give PST between the two
    endpoints of `P_{n+1}` at time `τ = π/2` for **every** `n` (Christandl,
    Landahl, Werner, *Perfect transfer of arbitrary states in quantum spin
    networks*, Phys. Rev. A 71, 032312 (2005), arXiv:quant-ph/0411020).

Main results:

* `P₂ = K₂` endpoint PST (`path_P2_isPST`) is proved by an
  explicit `2×2` diagonalize-and-exponentiate (`X = U·diag(1,-1)·U⁻¹`,
  `Matrix.exp_conj` + `Matrix.exp_diagonal`, then the `(0,1)` entry evaluates to
  `-i` at `τ = π/2`).  This is the smallest unweighted-path endpoint PST and the
  `n = 1` case of the classification; it is also the Godsil-backward-bridge case
  (spectrum `{+1,-1}` on `λ = 1 + 2k`, recorded as `path_P2_isPST_exists`).
* `P₃` endpoint PST (`path_P3_isPST`) is proved by an
  explicit `3×3` diagonalize-and-exponentiate (`A = U·diag(√2,0,-√2)·U⁻¹`,
  `Matrix.exp_conj` + `Matrix.exp_diagonal`, then the `(0,2)` entry evaluates
  to `-1` at `τ = π/√2`).
* `cos_path_angle_irrational` is the Niven number-theoretic core of the negative
  side.
* **Negative direction:** `P₄` no-PST
  (`path_P4_no_PST`) and the long-path no-PST (`path_no_PST_endpoint_endpoint`,
  `n ≥ 4`) follow from the Godsil bridge — see the section
  "The Godsil-bridge no-PST classification" below.  The two exact spectral
  inputs are:
  (i) the explicit eigenvalue set (`pathEigenvalue_mem_range`: every
  `2cos((k+1)π/(n+2))` is a genuine eigenvalue, via `charpoly = U_{n+1}(X/2)`),
  and (ii) endpoint full support (`path_endpoint_fullSupport`), obtained
  **spectrum-free** through a general **controllability / Krylov bridge**
  (`fullSupport_of_krylov_det_ne_zero` + `path_krylov_det = 1`).  Feeding these
  into `Graphplay.PST.isGodsilPSTReady_of_isPST_of_isSymm_of_fullSupport` and
  contradicting the Niven no-arithmetic-progression obstruction
  (`Graphplay.PST.Cospectrality.pathEigenvalue_not_arithmeticProgression`)
  gives the direction.

  (The Christandl–Datta–Ekert–Landahl / Coutinho classification: the *unweighted*
  path has endpoint PST iff it has `2` or `3` vertices — i.e. `Path n` for
  `n ∈ {1,2}`.  For instance `P₆` (`Path 5`) has no endpoint PST; its `2cos(kπ/7)`
  spectrum generates the cubic field of `2cos(π/7)`, giving only *pretty good*
  transfer with max endpoint amplitude `≈ 0.9997 < 1`.)
* The Christandl–Landahl–Werner *engineered weighted-path* PST (`isPST_CLWPath`) is obtained from the
  Hamming-weight equitable partition `hammingPartition n` of `Hypercube n`: its
  symmetric quotient `(hammingPartition n).symmQuotient` equals `(CLWPath n).adj`
  by the handshake identity, and antipodal hypercube PST
  (`hypercube_PST_xorFlip`) descends through
  `EquitablePartition.quotientPST_of_cellUniformPST`.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.NumberTheory.Niven
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.PST.Cospectrality
import Graphplay.PST.Periodicity
import Graphplay.PST.QuotientIff
import Graphplay.StdLib.Hypercube

open scoped Matrix Real
open Real

universe u

namespace Graphplay
namespace StdLib

/-! ## The unweighted path `P_{n+1}` on `Fin (n+1)` -/

/-- The **path graph** `Path n` on vertex set `Fin (n+1)`: a Hermitian
adjacency matrix with `adj k l = 1` whenever `|k - l| = 1` and `0`
otherwise.  This is the standard nearest-neighbour 1-D quantum spin chain.

For `n = 0` this is the empty graph on one vertex; for `n = 1` it is a
single edge; etc.  PST between the endpoints holds for `n = 1` and `n = 2`
only, i.e. on `P₂` and `P₃` (Christandl–Datta–Ekert–Landahl 2004,
arXiv:quant-ph/0309131). -/
noncomputable def Path (n : ℕ) : WeightedGraph (Fin (n + 1)) where
  adj := fun k l =>
    if (k.val + 1 = l.val) ∨ (l.val + 1 = k.val) then (1 : ℂ) else 0
  herm := by
    -- Symmetric real-valued (0/1) matrix is Hermitian: `star` fixes the
    -- real entries `0,1`, and the defining disjunction is symmetric in `k,l`.
    refine Matrix.IsHermitian.ext (fun k l => ?_)
    by_cases h : (k.val + 1 = l.val) ∨ (l.val + 1 = k.val)
    · rw [ite_eq_left h, ite_eq_left (Or.symm h)]; simp
    · rw [ite_eq_right h, ite_eq_right (fun hc => h (Or.symm hc))]; simp
  loopless := by
    intro v
    simp

/-- The PST time `τ_n` for the unweighted path `Path n` between its two
endpoints, when PST is possible.  The unweighted-path endpoint-PST cases are
`P₂ = K₂` (`n = 1`, the single edge), at the textbook time `τ₁ = π / 2`, and
`P₃` (`n = 2`), at the Christandl–Datta–Ekert–Landahl time `τ₂ = π / √2`.  The
value is `0` for every other `n`, where there is no endpoint PST
(`path_P4_no_PST`, `path_no_PST_endpoint_endpoint`). -/
noncomputable def pathPSTTime : ℕ → ℝ
  | 1 => Real.pi / 2
  | 2 => Real.pi / Real.sqrt 2
  | _ => 0

/-! ### `P₃` endpoint PST: the explicit `3×3` diagonalize-and-exponentiate

The `3×3` path Hamiltonian `A = !![0,1,0; 1,0,1; 0,1,0]` has spectrum
`{√2, 0, -√2}` with orthogonal eigenvectors `(1,√2,1)`, `(1,0,-1)`, `(1,-√2,1)`.
Writing `U` for the eigenvector matrix and diagonalizing `A = U·diag(√2,0,-√2)·U⁻¹`,
we get `exp(s·A) = U·diag(e^{s√2}, 1, e^{-s√2})·U⁻¹`, whose `(0,2)` entry is
`(e^{s√2}+e^{-s√2})/4 - 1/2`.  At `s = -i(π/√2)` this evaluates to
`(e^{-iπ}+e^{iπ})/4 - 1/2 = -1/2 - 1/2 = -1`, of modulus `1`. -/

section P3Diag

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- `√2`, as a complex scalar; the nonzero off-diagonal eigenvalue of `A(P₃)`. -/
private noncomputable def r2 : ℂ := (Real.sqrt 2 : ℝ)

private theorem r2_sq : r2 * r2 = 2 := by
  unfold r2
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- Eigenvector matrix of `A(P₃)`: columns `(1,√2,1)`, `(1,0,-1)`, `(1,-√2,1)`
(for eigenvalues `√2, 0, -√2`). -/
private noncomputable def UP3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 1, 1; r2, 0, -r2; 1, -1, 1]

/-- The explicit inverse `U⁻¹ = diag(1/4,1/2,1/4)·Uᵀ` (orthogonal columns). -/
private noncomputable def UP3inv : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1/4, r2/4, 1/4; 1/2, 0, -1/2; 1/4, -r2/4, 1/4]

private theorem UP3_mul_inv : UP3 * UP3inv = 1 := by
  have h2 : r2 * r2 = 2 := r2_sq
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [UP3, UP3inv, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    first | ring1 | linear_combination (1 / 2 : ℂ) * h2

private theorem UP3_isUnit : IsUnit UP3 :=
  ⟨⟨UP3, UP3inv, UP3_mul_inv, by
    have h2 : r2 * r2 = 2 := r2_sq
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [UP3, UP3inv, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      first | ring1 | linear_combination (1 / 4 : ℂ) * h2
            | linear_combination (-1 / 4 : ℂ) * h2⟩, rfl⟩

private theorem UP3inv_eq : UP3⁻¹ = UP3inv :=
  Matrix.inv_eq_right_inv UP3_mul_inv

/-- The `P₃` path Hamiltonian diagonalizes: `A = U·diag(√2,0,-√2)·U⁻¹`. -/
private theorem path2_eq_conj_diag :
    (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      = UP3 * (Matrix.diagonal ![r2, 0, -r2]) * UP3inv := by
  have h2 : r2 * r2 = 2 := r2_sq
  have hAU : (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) * UP3
      = UP3 * Matrix.diagonal ![r2, 0, -r2] := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [UP3, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      linear_combination -h2
  calc (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      = (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) * (UP3 * UP3inv) := by
          rw [UP3_mul_inv, Matrix.mul_one]
    _ = ((!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ) * UP3) * UP3inv :=
          (Matrix.mul_assoc _ _ _).symm
    _ = UP3 * (Matrix.diagonal ![r2, 0, -r2]) * UP3inv := by rw [hAU]

/-- Scaled diagonalization: `s • A = U·diag(s√2, 0, -s√2)·U⁻¹`. -/
private theorem smul_path2_eq_conj_diag (s : ℂ) :
    s • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)
      = UP3 * (Matrix.diagonal ![s * r2, 0, -(s * r2)]) * UP3inv := by
  have hd : (Matrix.diagonal ![s * r2, 0, -(s * r2)] : Matrix (Fin 3) (Fin 3) ℂ)
      = s • Matrix.diagonal ![r2, 0, -r2] := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [path2_eq_conj_diag, hd, mul_smul_comm, smul_mul_assoc]

/-- `exp(s • A) = U·diag(exp(s√2), exp 0, exp(-s√2))·U⁻¹`. -/
private theorem exp_smul_path2 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ))
      = UP3 * (Matrix.diagonal
          ![NormedSpace.exp (s * r2), NormedSpace.exp 0, NormedSpace.exp (-(s * r2))])
          * UP3inv := by
  rw [smul_path2_eq_conj_diag, ← UP3inv_eq, Matrix.exp_conj _ _ UP3_isUnit,
    Matrix.exp_diagonal]
  have hvec : (fun i => NormedSpace.exp (![s * r2, 0, -(s * r2)] i))
      = (![NormedSpace.exp (s * r2), NormedSpace.exp 0, NormedSpace.exp (-(s * r2))]
          : Fin 3 → ℂ) := by
    funext k; fin_cases k <;> simp
  rw [Pi.exp_def, hvec]

/-- The `(0,2)` entry of `exp(s • A(P₃))` is `(exp(s√2) + exp(-s√2))/4 - 1/2`. -/
private theorem exp_smul_path2_entry02 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 0 2
      = (NormedSpace.exp (s * r2) + NormedSpace.exp (-(s * r2))) / 4 - 1/2 := by
  rw [exp_smul_path2, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.mul_diagonal, UP3, UP3inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, NormedSpace.exp_zero]
  ring

/-- At `s = -i(π/√2)` the `(0,2)` entry of `exp(s•A(P₃))` equals `-1`. -/
private theorem path2_entry02_at_time :
    NormedSpace.exp (-(Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ))
        • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 0 2
      = -1 := by
  set s : ℂ := -(Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)) with hs
  rw [exp_smul_path2_entry02]
  -- key: `s · √2 = -iπ` because `(π/√2)·√2 = π`.
  have hsr2 : s * r2 = -(Complex.I * (Real.pi : ℂ)) := by
    rw [hs]
    unfold r2
    rw [show ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) = (Real.pi : ℂ) / (Real.sqrt 2 : ℂ) by
      push_cast; ring]
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    field_simp
  rw [hsr2]
  have he1 : NormedSpace.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [← Complex.exp_eq_exp_ℂ,
      show -(Complex.I * (Real.pi : ℂ)) = (-Real.pi : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  have he2 : NormedSpace.exp (-(-(Complex.I * (Real.pi : ℂ)))) = -1 := by
    rw [neg_neg, ← Complex.exp_eq_exp_ℂ,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℝ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  rw [he1, he2]
  norm_num

/-- The `(0,0)` entry of `exp(s • A(P₃))` is `(exp(s√2) + exp(-s√2))/4 + 1/2`. -/
private theorem exp_smul_path2_entry00 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 0 0
      = (NormedSpace.exp (s * r2) + NormedSpace.exp (-(s * r2))) / 4 + 1/2 := by
  rw [exp_smul_path2, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.mul_diagonal, UP3, UP3inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, NormedSpace.exp_zero]
  ring

/-- The `(1,1)` entry of `exp(s • A(P₃))` is `(exp(s√2) + exp(-s√2))/2`. -/
private theorem exp_smul_path2_entry11 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 1 1
      = (NormedSpace.exp (s * r2) + NormedSpace.exp (-(s * r2))) / 2 := by
  have h2 : r2 * r2 = 2 := r2_sq
  rw [exp_smul_path2, Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.mul_diagonal, UP3, UP3inv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, NormedSpace.exp_zero]
  linear_combination
    ((NormedSpace.exp (s * r2) + NormedSpace.exp (-(s * r2))) / 4) * h2

/-- The return amplitudes of `P₃` at an endpoint and at the centre differ at
time `π/√2`: they are `0` and `-1`. -/
private theorem path2_diag_at_time :
    NormedSpace.exp (-(Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ))
        • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 0 0 = 0 ∧
    NormedSpace.exp (-(Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ))
        • (!![0, 1, 0; 1, 0, 1; 0, 1, 0] : Matrix (Fin 3) (Fin 3) ℂ)) 1 1 = -1 := by
  set s : ℂ := -(Complex.I * ((Real.pi / Real.sqrt 2 : ℝ) : ℂ)) with hs
  rw [exp_smul_path2_entry00, exp_smul_path2_entry11]
  have hsr2 : s * r2 = -(Complex.I * (Real.pi : ℂ)) := by
    rw [hs]
    unfold r2
    rw [show ((Real.pi / Real.sqrt 2 : ℝ) : ℂ) = (Real.pi : ℂ) / (Real.sqrt 2 : ℂ) by
      push_cast; ring]
    have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; positivity
    field_simp
  rw [hsr2]
  have he1 : NormedSpace.exp (-(Complex.I * (Real.pi : ℂ))) = -1 := by
    rw [← Complex.exp_eq_exp_ℂ,
      show -(Complex.I * (Real.pi : ℂ)) = (-Real.pi : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  have he2 : NormedSpace.exp (-(-(Complex.I * (Real.pi : ℂ)))) = -1 := by
    rw [neg_neg, ← Complex.exp_eq_exp_ℂ,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℝ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]
    push_cast; ring
  rw [he1, he2]
  constructor <;> norm_num

/-- At time `π/√2` the walk on `P₃` returns to an endpoint with amplitude `0`
and to the centre with amplitude `-1`. -/
theorem path_P3_evolve_diag :
    (Path 2).evolve (Real.pi / Real.sqrt 2) 0 0 = 0 ∧
    (Path 2).evolve (Real.pi / Real.sqrt 2) 1 1 = -1 := by
  unfold WeightedGraph.evolve
  rw [show (Path 2).adj = !![0, 1, 0; 1, 0, 1; 0, 1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Path, Matrix.cons_val_zero, Matrix.cons_val_one]]
  exact path2_diag_at_time

end P3Diag

/-- **`P₃` endpoint PST.**  `‖exp(-i(π/√2)·A(P₃))₀₂‖ = 1`.

The `3×3` path Hamiltonian has spectrum `{√2, 0, -√2}`; diagonalizing
`A = U·diag(√2,0,-√2)·U⁻¹` (explicit eigenvector matrix `U`) and exponentiating
(`Matrix.exp_conj` + `Matrix.exp_diagonal`), the endpoint `(0,2)` amplitude of
`exp(s·A)` is `(e^{s√2}+e^{-s√2})/4 - 1/2`, which at `s = -i(π/√2)` equals `-1`,
of modulus `1` (`path2_entry02_at_time`).

Reference: Christandl, Datta, Ekert, Landahl, arXiv:quant-ph/0309131, Thm 1. -/
theorem path_P3_isPST :
    IsPST (Path 2) (0 : Fin 3) (Fin.last 2) (pathPSTTime 2) := by
  rw [show pathPSTTime 2 = π / √2 from rfl]
  unfold IsPST WeightedGraph.evolve
  rw [show (Path 2).adj = !![0, 1, 0; 1, 0, 1; 0, 1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Path, Matrix.cons_val_zero, Matrix.cons_val_one]]
  rw [show (Fin.last 2 : Fin 3) = 2 from rfl]
  rw [path2_entry02_at_time, norm_neg, norm_one]

/-! ### `P₂ = K₂` endpoint PST: the explicit `2×2` diagonalize-and-exponentiate

The unweighted path `Path 1` on two vertices `Fin 2` is the single edge `K₂`,
with adjacency the Pauli-`X` matrix `!![0,1;1,0]`.  Its spectrum is `{+1, -1}`
with orthonormal eigenvectors `(1,1)/√2`, `(1,-1)/√2`; diagonalizing
`X = U·diag(1,-1)·U⁻¹` (Hadamard-type `U = !![1,1;1,-1]`) and exponentiating
(`Matrix.exp_conj` + `Matrix.exp_diagonal`), the endpoint `(0,1)` amplitude of
`exp(s·X)` is `(e^{s}-e^{-s})/2 = sinh s`, which at `s = -i(π/2)` equals
`-i·sin(π/2) = -i`, of modulus `1`.  This is the textbook one-edge PST at
`τ = π/2` (Christandl–Datta–Ekert–Landahl).

This is the `n = 1` endpoint case of the Christandl et al. classification (path
on `n + 1 = 2` vertices), the smallest unweighted-path endpoint PST.  It is the
companion to `path_P3_isPST` (`n = 2`).  The result is *also* an instance
of the Godsil backward bridge `isPST_exists_of_isGodsilPSTReady`
(`Graphplay.PST.GodsilRatio`): the spectrum `{+1, -1}` sits on the arithmetic
progression `λ = 1 + 2·k` (`a = 2`, `b = 1`, `kof(+1) = 0`, `kof(-1) = -1`) with
the parity-signed cross-projector structure required, giving PST at `τ = π/a =
π/2` — exactly the time computed here directly.  We give the *explicit* finite
exponential (a concrete time, strictly stronger than the existence form the
bridge alone yields) and record the bridge-existence corollary below. -/

section P2Diag

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The diagonalizing (Hadamard-type) matrix `U = !![1,1;1,-1]` of `A(P₂) = X`,
satisfying `U·((1/2)·U) = 1`, hence invertible with `U⁻¹ = (1/2)·U`. -/
private def hadU2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

private theorem hadU2_mul_half : hadU2 * ((1/2 : ℂ) • hadU2) = 1 := by
  unfold hadU2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem hadU2_isUnit : IsUnit hadU2 := by
  refine ⟨⟨hadU2, (1/2 : ℂ) • hadU2, hadU2_mul_half, ?_⟩, rfl⟩
  unfold hadU2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem hadU2_inv : hadU2⁻¹ = (1/2 : ℂ) • hadU2 :=
  Matrix.inv_eq_right_inv hadU2_mul_half

private theorem half_smul_hadU2 :
    ((1/2 : ℂ) • hadU2) = !![(1:ℂ)/2, 1/2; 1/2, -(1/2)] := by
  unfold hadU2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- The diagonal `2×2` literal `diagonal ![a, b] = !![a,0;0,b]`. -/
private theorem diag_fin_two2 (a b : ℂ) :
    (Matrix.diagonal ![a, b]) = !![a, 0; 0, b] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- `X = U · diag(1,-1) · U⁻¹`. -/
private theorem X2_eq_conj_diag :
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
      = hadU2 * (Matrix.diagonal ![1, -1]) * hadU2⁻¹ := by
  rw [hadU2_inv, diag_fin_two2, half_smul_hadU2]
  unfold hadU2
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

/-- `s • X = U · diag(s, -s) · U⁻¹`. -/
private theorem smul_X2_eq_conj_diag (s : ℂ) :
    s • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)
      = hadU2 * (Matrix.diagonal ![s, -s]) * hadU2⁻¹ := by
  have hd : (Matrix.diagonal ![s, -s] : Matrix (Fin 2) (Fin 2) ℂ)
      = s • Matrix.diagonal ![1, -1] := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext k
    fin_cases k <;> simp
  rw [X2_eq_conj_diag, hd, mul_smul_comm, smul_mul_assoc]

/-- `exp(s • X) = U · diag(exp s, exp (-s)) · U⁻¹`. -/
private theorem exp_smul_X2 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
      = hadU2 * (Matrix.diagonal ![NormedSpace.exp s, NormedSpace.exp (-s)]) * hadU2⁻¹ := by
  rw [smul_X2_eq_conj_diag, Matrix.exp_conj _ _ hadU2_isUnit, Matrix.exp_diagonal]
  have : (fun i => NormedSpace.exp (![s, -s] i))
      = (![NormedSpace.exp s, NormedSpace.exp (-s)] : Fin 2 → ℂ) := by
    funext k; fin_cases k <;> simp
  rw [Pi.exp_def, this]

/-- The `(0,1)` entry of `exp(s • X)` is `(exp s - exp (-s))/2 = sinh s`. -/
private theorem exp_smul_X2_entry01 (s : ℂ) :
    NormedSpace.exp (s • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0 1
      = (NormedSpace.exp s - NormedSpace.exp (-s)) / 2 := by
  rw [exp_smul_X2, hadU2_inv, diag_fin_two2, half_smul_hadU2]
  unfold hadU2
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- At `s = -(iπ/2)` the off-diagonal value `(exp s - exp (-s))/2` equals `-i`:
`exp s = cos(π/2) - i·sin(π/2) = -i` and `exp (-s) = cos(π/2) + i·sin(π/2) = i`,
so `(-i - i)/2 = -i`. -/
private theorem X2_entry01_at_time :
    NormedSpace.exp (-(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
        • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ)) 0 1
      = -Complex.I := by
  set s : ℂ := -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) with hs
  rw [exp_smul_X2_entry01]
  have hexp_neg_s : NormedSpace.exp (-s) = Complex.I := by
    rw [hs, neg_neg, ← Complex.exp_eq_exp_ℂ,
      show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
      Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
    push_cast; ring
  have hexp_s : NormedSpace.exp s = -Complex.I := by
    rw [hs, ← Complex.exp_eq_exp_ℂ,
      show -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = (-(Real.pi / 2) : ℝ) * Complex.I by
        push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    push_cast; ring
  rw [hexp_s, hexp_neg_s]
  ring

end P2Diag

/-- **`P₂ = K₂` endpoint PST.**  `‖exp(-i(π/2)·A(P₂))₀₁‖ = 1`.

The `2×2` path Hamiltonian `A(P₂) = !![0,1;1,0]` (Pauli-`X`) has spectrum
`{+1, -1}`; diagonalizing `X = U·diag(1,-1)·U⁻¹` and exponentiating, the
endpoint `(0,1)` amplitude of `exp(s·X)` is `sinh s`, which at `s = -i(π/2)`
equals `-i`, of modulus `1` (`X2_entry01_at_time`).  This is the smallest
unweighted-path endpoint PST (the `n = 1` case of the Christandl et al.
classification).

Reference: Christandl, Datta, Ekert, Landahl, arXiv:quant-ph/0309131; the
one-edge PST at `τ = π/2`. -/
theorem path_P2_isPST :
    IsPST (Path 1) (0 : Fin 2) (Fin.last 1) (pathPSTTime 1) := by
  rw [show pathPSTTime 1 = π / 2 from rfl]
  unfold IsPST WeightedGraph.evolve
  rw [show (Path 1).adj = !![0, 1; 1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Path, Matrix.cons_val_zero, Matrix.cons_val_one]]
  rw [show (Fin.last 1 : Fin 2) = 1 from rfl]
  rw [X2_entry01_at_time, norm_neg, Complex.norm_I]

/-- **`P₂ = K₂` endpoint PST exists (Godsil-bridge form).**  There is a time `τ`
at which the unweighted path on two vertices has endpoint PST.  This is the
existence form delivered by Godsil's backward bridge
`Graphplay.PST.isPST_exists_of_isGodsilPSTReady`: the `P₂` spectrum `{+1, -1}`
sits on the arithmetic progression `λ = 1 + 2·k` (`a = 2`, `b = 1`,
`kof(+1) = 0`, `kof(-1) = -1`) with the required parity-signed cross-projector
structure `(E_λ)_{0,1} = (-1)^{kof λ}(E_λ)_{0,0}`, so `IsGodsilPSTReady (Path 1)
0 1` holds and PST follows at `τ = π/a = π/2`.

The proof uses the explicit finite computation `path_P2_isPST`, which
pins the time to `τ = π/2` and the amplitude to exactly `-i`. -/
theorem path_P2_isPST_exists :
    ∃ τ : ℝ, IsPST (Path 1) (0 : Fin 2) (Fin.last 1) τ :=
  ⟨pathPSTTime 1, path_P2_isPST⟩


/-- **Christandl–Datta–Ekert–Landahl (2004), positive side.**  The unweighted
path on `n + 1` vertices admits endpoint-to-endpoint PST at time `pathPSTTime n`
for `n ∈ {1, 2}` — i.e. for `P₂ = K₂` (`n = 1`, at `τ = π/2`) and `P₃`
(`n = 2`, at `τ = π/√2`).

The full CDEL classification is that uniformly coupled endpoint PST holds for
chains of exactly `2` or `3` vertices — `P₂ = K₂` (`n = 1`, here as
`path_P2_isPST`; also `Graphplay.StdLib.HypercubeProduct.isPST_K2`) and
`P₃` (`n = 2`, `path_P3_isPST`).  `P₄` (`n = 3`) and all longer chains
have **no** endpoint PST (`path_P4_no_PST`, `path_no_PST_endpoint_endpoint`).

Reference: arXiv:quant-ph/0309131, Theorem 1. -/
theorem path_PST_endpoint_endpoint
    (n : ℕ) (hn : n = 1 ∨ n = 2) :
    IsPST (Path n) (0 : Fin (n + 1)) (Fin.last n) (pathPSTTime n) := by
  rcases hn with hn | hn <;> subst hn
  · exact path_P2_isPST
  · exact path_P3_isPST

/-! ### The Niven obstruction behind the negative path case

The eigenvalues of the unweighted path on `n + 1` vertices are
`2 cos((k+1)π/(n+2))` for `k = 0, …, n`.  PST forces these eigenvalues onto a
common arithmetic progression (the Godsil ratio condition), which in
particular requires their pairwise ratios to be rational.  The number-theoretic
obstruction is **Niven's theorem**: the cosine of a rational multiple `r·π` of
`π` is irrational whenever the reduced denominator `r.den` exceeds `3`.

We make this content explicit (Mathlib supplies Niven as
`Real.irrational_cos_rat_mul_pi`): for `n ≥ 4` the smallest path eigenvalue
angle `π/(n+2)` already produces an **irrational** cosine, so the path spectrum
cannot be rationally commensurable, which is the algebraic heart of the
no-PST result. -/

/-- **Niven obstruction for the path spectrum.**  For `n ≥ 4`, the cosine
`cos(π/(n+2))` — the angle of the extremal path eigenvalue
`2 cos(π/(n+2))` of `P_{n+1}` — is **irrational**.

Proof: write the angle as `r·π` with `r = 1/(n+2) : ℚ`.  Since `1 ≤ n+2` and
`gcd(1, n+2) = 1`, the reduced denominator is `r.den = n + 2 ≥ 6 > 3`, so
Niven's theorem (`Real.irrational_cos_rat_mul_pi`) applies. -/
theorem cos_path_angle_irrational (n : ℕ) (hn : 4 ≤ n) :
    Irrational (Real.cos (Real.pi / ((n : ℝ) + 2))) := by
  -- Use the rational `q = (n+2)⁻¹`, whose reduced denominator is `n + 2 > 3`.
  set q : ℚ := ((n + 2 : ℕ) : ℚ)⁻¹ with hq
  have hden : 3 < q.den := by
    rw [hq, Rat.inv_natCast_den_of_pos (by omega)]; omega
  have hangle : (q : ℝ) * Real.pi = Real.pi / ((n : ℝ) + 2) := by
    have hqr : (q : ℝ) = ((n : ℝ) + 2)⁻¹ := by rw [hq]; push_cast; ring
    rw [hqr]
    field_simp
  rw [← hangle]
  exact irrational_cos_rat_mul_pi hden


/-! ## The Godsil-bridge no-PST classification

The negative side of the unweighted-path endpoint-PST classification
(`P_{n+1}` on `≥ 4` vertices has **no** endpoint PST) rests on two exact
spectral inputs:

* **(i) the explicit eigenvalue set** — every Chebyshev value
  `pathEigenvalue (n+1) k = 2cos((k+1)π/(n+2))` is a genuine eigenvalue of
  `Path n` (`pathEigenvalue_mem_range`), via the tridiagonal-determinant
  identity `charpoly(A) = U_{n+1}(X/2)` (`PathChebyshev`) and Mathlib's
  `roots_charpoly_eq_eigenvalues`; and

* **(ii) endpoint full support** — every eigenvalue lies in the eigenvalue
  support of the endpoint `0` (`path_endpoint_fullSupport`).  Classically this is
  read off the explicit eigenvector `ψ_k(1) = sin(kπ/(n+1)) ≠ 0`; here it is
  obtained **spectrum-free** through a general
  **controllability / Krylov bridge**: the endpoint is a *cyclic vector* for the
  path adjacency matrix (its Krylov matrix is upper-triangular with unit diagonal,
  `path_krylov_det = 1`), and cyclicity forces every eigenvector coordinate at the
  endpoint to be nonzero (`eigU_ne_zero_of_krylov_det_ne_zero`), i.e. full support.

Feeding these into the downstream Godsil forward bridge
`Graphplay.PST.isGodsilPSTReady_of_isPST_of_isSymm_of_fullSupport` (PST + real
symmetry + full support ⇒ the support eigenvalues form an arithmetic progression)
and contradicting the Niven obstruction
`Graphplay.PST.Cospectrality.pathEigenvalue_not_arithmeticProgression` (the path
eigenvalues admit no arithmetic progression for `n+1 ≥ 5`) gives the no-PST
direction. -/

attribute [local instance] Classical.propDecidable

/-- `Path n` adjacency = pathGraph adjacency matrix. -/
theorem Path_adj_eq_pathGraph (n : ℕ) :
    (Path n).adj = (SimpleGraph.pathGraph (n+1)).adjMatrix ℂ := by
  ext k l
  rw [SimpleGraph.adjMatrix_apply, Path]
  simp only
  by_cases h : k.val + 1 = l.val ∨ l.val + 1 = k.val
  · rw [ite_eq_left h, ite_eq_left (by rw [SimpleGraph.pathGraph_adj]; exact h)]
  · rw [ite_eq_right h, ite_eq_right (by rw [SimpleGraph.pathGraph_adj]; exact h)]

/-- `Path n` adjacency is symmetric (`Aᵀ = A`): the defining disjunction
`k+1=l ∨ l+1=k` is symmetric in `k, l`. -/
theorem Path_adj_isSymm (n : ℕ) : (Path n).adj.IsSymm := by
  refine Matrix.IsSymm.ext (fun k l => ?_)
  show (if (l.val + 1 = k.val ∨ k.val + 1 = l.val) then (1:ℂ) else 0)
      = (if (k.val + 1 = l.val ∨ l.val + 1 = k.val) then (1:ℂ) else 0)
  by_cases h : k.val + 1 = l.val ∨ l.val + 1 = k.val
  · rw [ite_eq_left h, ite_eq_left (Or.symm h)]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (Or.symm hc))]

/-- The characteristic polynomial of `Path n` is the scaled Chebyshev poly. -/
theorem Path_charpoly_eq_cheby (n : ℕ) :
    (Path n).adj.charpoly = PathChebyshev.chebyScaled (n+1) := by
  rw [Path_adj_eq_pathGraph, show (SimpleGraph.pathGraph (n + 1)).adjMatrix ℂ =
    @SimpleGraph.adjMatrix ℂ _ (SimpleGraph.pathGraph (n + 1)) (Classical.decRel _) _ _ by congr]
  exact PathChebyshev.charpoly_pathGraph_eq_cheby (n+1)

/-- The roots of `Path n`'s charpoly equal the `ofReal`-cast eigenvalue multiset. -/
theorem Path_roots_eq_eigenvalues (n : ℕ) :
    (Path n).adj.charpoly.roots
      = Multiset.map (RCLike.ofReal ∘ (Path n).herm.eigenvalues) Finset.univ.val :=
  (Path n).herm.roots_charpoly_eq_eigenvalues

/-- The path `Path n` has simple spectrum. -/
theorem Path_eigenvalues_injective (n : ℕ) :
    Function.Injective (Path n).herm.eigenvalues := by
  apply injective_eigenvalues_of_charpoly_roots_nodup
  rw [Path_charpoly_eq_cheby]
  exact PathChebyshev.chebyScaled_roots_nodup (n + 1)

/-- **Parallel vertices need not be cospectral.**  In `P₃` an endpoint and the
centre are parallel (the spectrum is simple) but not cospectral: their return
amplitudes at time `π/√2` are `0` and `-1`.  In particular they are not
strongly cospectral. -/
theorem path_P3_isParallel_not_isCospectral :
    IsParallel (Path 2) 0 1 ∧ ¬ IsCospectral (Path 2) 0 1 := by
  refine ⟨isParallel_of_simple_spectrum (Path 2) (Path_eigenvalues_injective 2) 0 1, ?_⟩
  intro hcosp
  have h := hcosp.evolve_diag_eq (Real.pi / Real.sqrt 2)
  rw [path_P3_evolve_diag.1, path_P3_evolve_diag.2] at h
  norm_num at h

/-- An endpoint and the centre of `P₃` are not strongly cospectral. -/
theorem path_P3_not_isStronglyCospectral :
    ¬ IsStronglyCospectral (Path 2) 0 1 :=
  fun h => path_P3_isParallel_not_isCospectral.2 h.1

/-- Each explicit cosine value `pathEigenvalue (n+1) k` (k : Fin (n+1)) is a
genuine eigenvalue of `Path n`: it lies in the range of `eigenvalues`. -/
theorem pathEigenvalue_mem_range (n : ℕ) (k : Fin (n+1)) :
    pathEigenvalue (n+1) k ∈ Set.range (Path n).herm.eigenvalues := by
  -- The real value pathEigenvalue (n+1) k = 2cos((k+1)π/(n+2)) is a root of cheby,
  -- hence (ofReal of) it is in the charpoly roots, hence = ofReal (eigenvalues i).
  set θ : ℝ := pathEigenvalue (n+1) k with hθ
  have hroot : (PathChebyshev.chebyScaled (n+1)).eval ((θ : ℝ) : ℂ) = 0 := by
    rw [hθ, pathEigenvalue]
    exact PathChebyshev.chebyScaled_eval_root (n+1) k.val (by exact k.isLt)
  -- So (θ : ℂ) is a root of charpoly.
  have hmem : ((θ : ℝ) : ℂ) ∈ (Path n).adj.charpoly.roots := by
    rw [Path_charpoly_eq_cheby, Polynomial.mem_roots (PathChebyshev.chebyScaled_ne_zero (n+1))]
    rw [Polynomial.IsRoot.def]; exact hroot
  -- charpoly roots = map (ofReal ∘ eigenvalues) univ
  rw [Path_roots_eq_eigenvalues] at hmem
  rw [Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  simp only [Function.comp_apply] at hi
  -- ofReal θ = ofReal (eigenvalues i) ⟹ θ = eigenvalues i
  have hθeq : θ = (Path n).herm.eigenvalues i := by
    have h2 : (((Path n).herm.eigenvalues i : ℝ) : ℂ) = ((θ : ℝ) : ℂ) := hi
    exact (by exact_mod_cast h2 : (Path n).herm.eigenvalues i = θ).symm
  exact ⟨i, hθeq.symm⟩

/-! ## Controllability bridge to full eigenvalue support

For a Hermitian graph on `Fin N`, if the standard basis vector `e_u` is a
**cyclic vector** for the adjacency matrix `A` — i.e. the Krylov matrix
`K` with columns `A^0 e_u, A^1 e_u, …, A^{N-1} e_u` is nonsingular — then
`u` has **full eigenvalue support**: every eigenvector has a nonzero
`u`-coordinate (`eigU G u i ≠ 0` for all `i`).

The argument is pure finite linear algebra: `A = U D Uᴴ`, so the eigen-coordinate
of `A^k e_u` is `(Uᴴ A^k e_u)_i = λ_i^k · conj(U_{u,i})`.  If `U_{u,i₀} = 0`,
row `i₀` of `Uᴴ K` vanishes, so `det(Uᴴ K) = 0`; since `U` is unitary
(`det Uᴴ ≠ 0`), `det K = 0` — contradicting cyclicity. -/

open Graphplay.PST

/-- The **Krylov matrix** of `G` at vertex `u` on `Fin N`: the `(row, k)` entry
is `((G.adj)^k) row u`, i.e. column `k` is `(G.adj)^k *ᵥ e_u`. -/
noncomputable def krylovMatrix {N : ℕ} (G : WeightedGraph (Fin N)) (u : Fin N) :
    Matrix (Fin N) (Fin N) ℂ :=
  fun row k => (G.adj ^ (k.val)) row u

/-- Spectral theorem in elementary product form: `A = U D Uᴴ`. -/
theorem adj_eq_conj_diag {N : ℕ} (G : WeightedGraph (Fin N)) :
    G.adj = (eigU G) * (Matrix.diagonal (fun i => (G.herm.eigenvalues i : ℂ)))
        * (eigU G)ᴴ := by
  have h := G.herm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  rw [eigU, ← Matrix.star_eq_conjTranspose,
    show (fun i => (G.herm.eigenvalues i : ℂ)) = RCLike.ofReal ∘ G.herm.eigenvalues by ext i; simp]
  exact h

/-- `Uᴴ A = D Uᴴ`. -/
theorem conjT_eigU_mul_adj {N : ℕ} (G : WeightedGraph (Fin N)) :
    (eigU G)ᴴ * G.adj
      = (Matrix.diagonal (fun i => (G.herm.eigenvalues i : ℂ))) * (eigU G)ᴴ := by
  conv_lhs => rw [adj_eq_conj_diag G]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, conjTranspose_mul_eigU, Matrix.one_mul]

/-- `Uᴴ A^k = D^k Uᴴ`. -/
theorem conjT_eigU_mul_adj_pow {N : ℕ} (G : WeightedGraph (Fin N)) (k : ℕ) :
    (eigU G)ᴴ * G.adj ^ k
      = (Matrix.diagonal (fun i => (G.herm.eigenvalues i : ℂ))) ^ k * (eigU G)ᴴ := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, conjT_eigU_mul_adj,
      ← Matrix.mul_assoc, ← pow_succ]

theorem conjT_eigU_mul_krylov {N : ℕ} (G : WeightedGraph (Fin N)) (u : Fin N)
    (i k : Fin N) :
    ((eigU G)ᴴ * krylovMatrix G u) i k
      = ((G.herm.eigenvalues i : ℂ)) ^ (k.val) * star (eigU G u i) := by
  -- The (i,k) entry of Uᴴ K is ∑_row (Uᴴ)_{i,row} (A^{k} )_{row,u} = (Uᴴ A^{k})_{i,u}.
  have hentry : ((eigU G)ᴴ * krylovMatrix G u) i k
      = ((eigU G)ᴴ * G.adj ^ (k.val)) i u := by
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun row _ => ?_)
    rfl
  rw [hentry, conjT_eigU_mul_adj_pow]
  -- (D^k Uᴴ)_{i,u} = (D^k)_{i,i} (Uᴴ)_{i,u} = λ_i^k conj(U_{u,i}).
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_pow, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, Pi.pow_apply]
  · intro j _ hj
    rw [Matrix.diagonal_pow, Matrix.diagonal_apply_ne _ (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h


/-- **Controllability ⇒ no zero eigenvector-coordinate.**  If the Krylov matrix
`K` at `u` is nonsingular (`det K ≠ 0`), then `eigU G u i ≠ 0` for every
eigenindex `i`.  (Contrapositive: a zero coordinate makes row `i` of `Uᴴ K`
vanish, forcing `det K = 0`.) -/
theorem eigU_ne_zero_of_krylov_det_ne_zero {N : ℕ} (G : WeightedGraph (Fin N))
    (u : Fin N) (hdet : (krylovMatrix G u).det ≠ 0) (i : Fin N) :
    eigU G u i ≠ 0 := by
  intro h0
  -- row i of Uᴴ K is zero (every entry is λ_i^k · conj(U_{u,i}) = λ_i^k · 0 = 0).
  have hrow : ∀ k, ((eigU G)ᴴ * krylovMatrix G u) i k = 0 := by
    intro k
    rw [conjT_eigU_mul_krylov]
    rw [h0]; simp
  -- so det (Uᴴ K) = 0.
  have hdetz : ((eigU G)ᴴ * krylovMatrix G u).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero i hrow
  -- det (Uᴴ K) = det Uᴴ · det K, and det Uᴴ ≠ 0 (U unitary).
  rw [Matrix.det_mul] at hdetz
  have hUdet : ((eigU G)ᴴ).det ≠ 0 := by
    have hu : IsUnit ((eigU G)ᴴ) := by
      rw [Matrix.isUnit_conjTranspose]; exact eigU_isUnit G
    exact (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
  rcases mul_eq_zero.mp hdetz with h | h
  · exact hUdet h
  · exact hdet h

/-- **Full eigenvalue support from controllability.**  If the Krylov matrix at `u`
is nonsingular, then every eigenvalue lies in the eigenvalue support of `u`:
`eigenProjDiagLocal G λ u ≠ 0` for all `λ` in the spectrum. -/
theorem fullSupport_of_krylov_det_ne_zero {N : ℕ} (G : WeightedGraph (Fin N))
    (u : Fin N) (hdet : (krylovMatrix G u).det ≠ 0)
    (lam : ℝ) (hlam : lam ∈ Finset.univ.image G.herm.eigenvalues) :
    lam ∈ EigenvalueSupport G u := by
  rw [Finset.mem_image] at hlam
  obtain ⟨i, _, hi⟩ := hlam
  exact ⟨i, hi, eigU_ne_zero_of_krylov_det_ne_zero G u hdet i⟩


/-! ## Path endpoint is a cyclic vector (Krylov nonsingularity) -/

/-- The standard basis column vector `e_0` in `Fin (n+1) → ℂ`. -/
private noncomputable def e0 (n : ℕ) : Fin (n+1) → ℂ := fun j => if j = (0 : Fin (n+1)) then 1 else 0

/-- The Krylov vector `v_k = (Path n).adj ^ k *ᵥ e_0`; its `i`-th coordinate is the
`(i, 0)`-entry of the `k`-th adjacency power. -/
private noncomputable def kvec (n k : ℕ) : Fin (n+1) → ℂ :=
  fun i => ((Path n).adj ^ k) i (0 : Fin (n+1))

/-- One step of the path quantum walk on `e_0`: `(A *ᵥ v)_i = v_{i-1} + v_{i+1}`
(boundary terms dropped).  Concretely, `(A *ᵥ v) i = ∑_j A_{i,j} v_j` and on the
path `A_{i,j} = 1` iff `|i-j| = 1`. -/
private theorem path_adj_mulVec_apply (n : ℕ) (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    ((Path n).adj *ᵥ v) i
      = (∑ j : Fin (n+1), (if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then v j else 0)) := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hadj : (Path n).adj i j = if (i.val + 1 = j.val ∨ j.val + 1 = i.val) then (1:ℂ) else 0 := rfl
  rw [hadj]
  by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
  · rw [ite_eq_left h, ite_eq_left h, one_mul]
  · rw [ite_eq_right h, ite_eq_right h, zero_mul]

/-- `kvec n (k+1) = (Path n).adj *ᵥ kvec n k`. -/
private theorem kvec_succ (n k : ℕ) :
    kvec n (k+1) = (Path n).adj *ᵥ kvec n k := by
  funext i
  show ((Path n).adj ^ (k+1)) i (0 : Fin (n+1)) = _
  rw [pow_succ']
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rfl

/-- **Claim A (upper-triangular structure).**  `kvec n k i = 0` whenever `i.val > k`:
in `k` steps the path walk from the endpoint `0` cannot reach a vertex at distance
`> k`. -/
private theorem kvec_eq_zero_of_gt (n : ℕ) : ∀ (k : ℕ) (i : Fin (n+1)), k < i.val → kvec n k i = 0 := by
  intro k
  induction k with
  | zero =>
    intro i hi
    show ((Path n).adj ^ 0) i (0 : Fin (n+1)) = 0
    rw [pow_zero, Matrix.one_apply]
    rw [ite_eq_right (by intro h; rw [h] at hi; exact absurd hi (by simp))]
  | succ m ih =>
    intro i hi
    rw [kvec_succ, path_adj_mulVec_apply]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h : i.val + 1 = j.val ∨ j.val + 1 = i.val
    · rw [ite_eq_left h]
      apply ih
      -- j is a neighbor of i, and i.val > m+1, so j.val > m.
      omega
    · rw [ite_eq_right h]


/-- **Claim B (unit leading coordinate).**  `kvec n k ⟨k, _⟩ = 1` for `k ≤ n`:
the unique shortest walk from endpoint `0` reaching distance `k` in `k` steps
contributes a `1`.  Together with Claim A this makes the Krylov matrix
lower-triangular with unit diagonal. -/
private theorem kvec_diag (n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ n), kvec n k ⟨k, by omega⟩ = 1 := by
  intro k
  induction k with
  | zero =>
    intro _
    show ((Path n).adj ^ 0) ⟨0, by omega⟩ (0 : Fin (n+1)) = 1
    rw [pow_zero, Matrix.one_apply, ite_eq_left (by rfl)]
  | succ m ih =>
    intro hk
    rw [kvec_succ, path_adj_mulVec_apply]
    -- the only nonzero summand is j = ⟨m, _⟩ (the predecessor); it equals 1.
    rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (n+1))]
    · -- value at j = ⟨m,_⟩: neighbor of i = ⟨m+1,_⟩, and kvec n m ⟨m⟩ = 1.
      rw [ite_eq_left (Or.inr rfl)]
      exact ih (by omega)
    · -- every other j gives a zero summand.
      intro j _ hj
      by_cases h : (m+1) + 1 = j.val ∨ j.val + 1 = (m+1)
      · rw [ite_eq_left h]
        -- a neighbor j ≠ ⟨m⟩ of ⟨m+1⟩ must have j.val = m+2 > m, so kvec = 0.
        apply kvec_eq_zero_of_gt
        -- j.val = m+2 (since j.val = m would be ⟨m⟩, excluded; j.val+1=m+1 ⇒ j.val=m)
        have hjm : j.val ≠ m := by
          intro hc; apply hj; apply Fin.ext; exact hc
        omega
      · rw [ite_eq_right h]
    · intro hc; exact absurd (Finset.mem_univ _) hc


/-- The Krylov matrix of `Path n` at the endpoint `0` is **upper-triangular with
unit diagonal**: `K_{i,j} = (A^j)_{i,0} = 0` for `i > j` (Claim A) and `K_{i,i} = 1`
(Claim B). -/
private theorem path_krylov_blockTriangular (n : ℕ) :
    (krylovMatrix (Path n) (0 : Fin (n+1))).BlockTriangular id := by
  intro i j hij
  -- hij : (id j) < (id i), i.e. j < i, i.e. j.val < i.val. Entry below diagonal.
  show ((Path n).adj ^ (j.val)) i (0 : Fin (n+1)) = 0
  have : kvec n (j.val) i = 0 := by
    apply kvec_eq_zero_of_gt
    -- j < i ⇒ j.val < i.val.
    exact (Fin.lt_def.mp hij)
  exact this

/-- The diagonal entries of the Krylov matrix of `Path n` at `0` are all `1`. -/
private theorem path_krylov_diag (n : ℕ) (i : Fin (n+1)) :
    krylovMatrix (Path n) (0 : Fin (n+1)) i i = 1 := by
  show ((Path n).adj ^ (i.val)) i (0 : Fin (n+1)) = 1
  have := kvec_diag n i.val (by omega)
  -- kvec n i.val ⟨i.val, _⟩ = 1, and ⟨i.val, _⟩ = i.
  have hcast : (⟨i.val, by omega⟩ : Fin (n+1)) = i := Fin.ext rfl
  rw [hcast] at this
  exact this

/-- **Path endpoint Krylov nonsingularity.**  `det (krylovMatrix (Path n) 0) = 1 ≠ 0`:
the endpoint `0` is a cyclic vector for the path adjacency matrix.  (Upper-triangular
with unit diagonal ⇒ determinant is the product of the diagonal entries `= 1`.) -/
theorem path_krylov_det (n : ℕ) :
    (krylovMatrix (Path n) (0 : Fin (n+1))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (path_krylov_blockTriangular n)]
  rw [Finset.prod_eq_one]
  intro i _
  exact path_krylov_diag n i

/-- **Endpoint full eigenvalue support of `Path n`.**  Every eigenvalue of `Path n`
lies in the eigenvalue support of the endpoint `0`.  This is the second mission
input: the explicit Chebyshev eigenvector `ψ_k(j) = sin(jkπ/(n+1))` is nonzero at the
endpoint (`ψ_k(1) = sin(kπ/(n+1)) ≠ 0`), here obtained spectrum-free via the
controllability bridge (`fullSupport_of_krylov_det_ne_zero`) and the cyclicity of the
endpoint (`path_krylov_det`). -/
theorem path_endpoint_fullSupport (n : ℕ)
    (lam : ℝ) (hlam : lam ∈ Finset.univ.image (Path n).herm.eigenvalues) :
    lam ∈ EigenvalueSupport (Path n) (0 : Fin (n+1)) := by
  apply fullSupport_of_krylov_det_ne_zero (Path n) (0 : Fin (n+1)) _ lam hlam
  rw [path_krylov_det]; exact one_ne_zero


/-! ## No endpoint PST for long paths (assembly) -/

/-- **No endpoint PST at positive time, for `n ≥ 4`.** -/
theorem path_no_PST_pos_of_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∀ τ : ℝ, 0 < τ → ¬ IsPST (Path n) (0 : Fin (n+1)) (Fin.last n) τ := by
  intro τ hτ hpst
  have hsymm : (Path n).adj.IsSymm := Path_adj_isSymm n
  have hfull : ∀ lam ∈ Finset.univ.image (Path n).herm.eigenvalues,
      lam ∈ EigenvalueSupport (Path n) (0 : Fin (n+1)) := path_endpoint_fullSupport n
  have hready : PST.IsGodsilPSTReady (Path n) (0 : Fin (n+1)) (Fin.last n) :=
    isGodsilPSTReady_of_isPST_of_isSymm_of_fullSupport (Path n) hsymm hτ hfull hpst
  obtain ⟨a, b, kof, ha, halign, _⟩ := hready
  apply pathEigenvalue_not_arithmeticProgression (n+1) (by omega)
  refine ⟨a, b, ha, fun k => ?_⟩
  have hmem : pathEigenvalue (n+1) k ∈ Finset.univ.image (Path n).herm.eigenvalues := by
    obtain ⟨i, hi⟩ := pathEigenvalue_mem_range n k
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
  exact ⟨kof (pathEigenvalue (n+1) k), halign _ hmem⟩

/-- `IsPST` at `τ` and at `-τ` coincide for the symmetric path endpoints (the
amplitude modulus is time-reversal invariant): `‖U(-τ)₀ₙ‖ = ‖U(τ)₀ₙ‖`. -/
theorem path_isPST_neg_iff (n : ℕ) (τ : ℝ) :
    IsPST (Path n) (0 : Fin (n+1)) (Fin.last n) (-τ)
      ↔ IsPST (Path n) (0 : Fin (n+1)) (Fin.last n) τ := by
  unfold IsPST
  have hsymm : (Path n).adj.IsSymm := Path_adj_isSymm n
  -- U(-τ) = (U τ)ᴴ, so U(-τ)₀ₙ = conj(U(τ)ₙ₀); symmetry gives U(τ)ₙ₀ = U(τ)₀ₙ.
  have hconj : (Path n).evolve (-τ) (0 : Fin (n+1)) (Fin.last n)
      = star ((Path n).evolve τ (Fin.last n) (0 : Fin (n+1))) := by
    rw [← (Path n).evolve_conjTranspose τ]
    rw [Matrix.conjTranspose_apply]
  rw [hconj, norm_star, evolve_symm_of_isSymm (Path n) hsymm τ (0 : Fin (n+1)) (Fin.last n)]

/-- **No endpoint PST for paths on at least four vertices, at any time (`n ≥ 3`).** -/
theorem path_no_PST_of_ge_three (n : ℕ) (hn : 3 ≤ n) :
    ∀ τ : ℝ, ¬ IsPST (Path n) (0 : Fin (n+1)) (Fin.last n) τ := by
  intro τ hpst
  rcases lt_trichotomy τ 0 with hneg | hzero | hpos
  · -- τ < 0: reduce to -τ > 0.
    have hpos : (0 : ℝ) < -τ := by linarith
    exact path_no_PST_pos_of_ge_three n hn (-τ) hpos ((path_isPST_neg_iff n τ).mpr hpst)
  · -- τ = 0: U(0) = I, off-diagonal entry is 0 (endpoints distinct), so ‖·‖ = 0 ≠ 1.
    subst hzero
    rw [show (0:ℝ) = (0:ℝ) from rfl] at hpst
    unfold IsPST at hpst
    rw [(Path n).evolve_zero, Matrix.one_apply,
      ite_eq_right (by intro h; have := Fin.val_eq_of_eq h; simp [Fin.last] at this; omega)] at hpst
    rw [norm_zero] at hpst
    exact zero_ne_one hpst
  · exact path_no_PST_pos_of_ge_three n hn τ hpos hpst

/-- **`P₄` has no endpoint PST.**

The `4×4` path Hamiltonian has spectrum `{±φ, ±1/φ}` with `φ = (1+√5)/2`; the
ratio `φ/(1/φ) = φ² = φ + 1` is irrational, so the eigenvalues are *not*
rationally commensurable.  By the Godsil ratio condition this rules out PST at
every time `τ` (numerically the endpoint amplitude maxes out near `0.986 < 1`).

`Path 3` (`n = 3`) is covered by `path_no_PST_of_ge_three`,
which assembles the explicit eigenvalue set, endpoint full support (via the
controllability/Krylov bridge), the Godsil forward bridge, and the Niven
no-arithmetic-progression obstruction `pathEigenvalue_not_arithmeticProgression`
(at `n+1 = 4`, the golden-ratio spectrum).

Reference: arXiv:quant-ph/0309131; Godsil–Kirkland–Severini–Smith
(arXiv:1201.4822). -/
theorem path_P4_no_PST :
    ∀ τ : ℝ, ¬ IsPST (Path 3) (0 : Fin 4) (Fin.last 3) τ :=
  path_no_PST_of_ge_three 3 (by norm_num)

/-- **Negative side of Christandl–Datta–Ekert–Landahl (2004).**  For `n ≥ 4`
(the path `P_{n+1}` on at least five vertices) there is *no* endpoint-to-
endpoint PST at any time `τ`.

Reference: arXiv:quant-ph/0309131; Godsil–Kirkland–Severini–Smith
(arXiv:1201.4822); Coutinho thesis (2014) §2.4.

The CDEL classification is that *uniformly coupled* endpoint PST holds for chains of exactly `2` or `3`
vertices — i.e. for `n ∈ {1, 2}` (`P₂ = K₂` at `τ = π/2`, proven as
`Graphplay.StdLib.HypercubeProduct.isPST_K2`; and `P₃` at `τ = π/√2`, proven
here as `path_P3_isPST`).  **`P₄` (`n = 3`) has no endpoint PST** — its
golden-ratio spectrum `{±φ, ±1/φ}` is not rationally commensurable
(`path_P4_no_PST`).  Hence the no-PST regime is `n ≥ 3`.

This theorem covers the `n ≥ 4` part of that regime; the `n = 3` (`P₄`) endpoint
is handled separately by `path_P4_no_PST`.

The proof is `path_no_PST_of_ge_three`, via the Godsil bridge: endpoint full
support (controllability/Krylov) +
the Godsil forward direction + the Niven no-arithmetic-progression obstruction.
-/
theorem path_no_PST_endpoint_endpoint
    (n : ℕ) (hn : 4 ≤ n) :
    ∀ τ : ℝ, ¬ IsPST (Path n) (0 : Fin (n + 1)) (Fin.last n) τ :=
  path_no_PST_of_ge_three n (by omega)

/-! ## The full unweighted-path endpoint-PST biconditional (assembled here)

Both halves of the Christandl–Datta–Ekert–Landahl / Coutinho endpoint-PST
classification are available:

* **backward** (`n ∈ {1,2}` ⇒ PST) — `path_PST_endpoint_endpoint`, the explicit
  `K₂`/`P₃` diagonalize-and-exponentiate;
* **forward** (`n ≥ 3` ⇒ no PST) — `path_no_PST_of_ge_three`, the assembled
  Godsil bridge (endpoint full support via the controllability/Krylov determinant
  + the Godsil forward direction + the Niven no-arithmetic-progression
  obstruction `pathEigenvalue_not_arithmeticProgression`).

The biconditional is stated here rather than in `Graphplay.PST.GodsilRatio`
because the Niven obstruction `pathEigenvalue_not_arithmeticProgression` lives
downstream in `Graphplay.PST.Cospectrality`, which imports `GodsilRatio`; this
file imports both. -/

/-- **`IsPST` is an adjacency-only invariant.**  Two `WeightedGraph`s with equal
adjacency matrices have identical quantum-walk evolution, hence identical PST.
Used to transport the `Path n`/`pathGraph (n+1)` endpoint classification across
the two equivalent unweighted-path models. -/
theorem isPST_congr_adj {N : ℕ} {G H : WeightedGraph (Fin N)} (hadj : G.adj = H.adj)
    (u v : Fin N) (τ : ℝ) : IsPST G u v τ ↔ IsPST H u v τ := by
  unfold IsPST WeightedGraph.evolve
  rw [hadj]

/-! ### `IsPST` transports along any graph isomorphism

The continuous-time quantum walk is *natural* in the vertex set: if a vertex
relabelling `e : W ≃ V` carries `H.adj` to `G.adj` entrywise
(`H.adj a b = G.adj (e a) (e b)`, i.e. `H` is the `e`-relabelling of `G`), then
the whole propagator `exp(-iτ A)` transports — `H.evolve τ a b = G.evolve τ (e a)
(e b)` — because conjugation by the permutation matrix is a *continuous algebra
automorphism* of the matrix algebra, and `NormedSpace.exp` commutes with every
continuous ring homomorphism (`NormedSpace.map_exp`).  Consequently PST is a
graph-isomorphism invariant.  This is the reusable "transfer along iso" lemma
that lets PST results proven on one model (e.g. an iterated-product hypercube)
be carried to any isomorphic model. -/
section TransferAlongEquiv

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Exponential commutes with reindexing by an equivalence:
`exp (M.submatrix e e) = (exp M).submatrix e e`.  Here `M.submatrix e e` is the
`e`-relabelling, equal to the (continuous) algebra automorphism
`reindexAlgEquiv ℂ ℂ e.symm` applied to `M`, so `NormedSpace.map_exp` applies. -/
theorem exp_submatrix_equiv {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (e : W ≃ V) (M : Matrix V V ℂ) :
    NormedSpace.exp (M.submatrix e e) = (NormedSpace.exp M).submatrix e e := by
  have hcont : Continuous (Matrix.reindexAlgEquiv ℂ ℂ e.symm) :=
    LinearMap.continuous_of_finiteDimensional (Matrix.reindexAlgEquiv ℂ ℂ e.symm).toLinearMap
  have hsm : ∀ X : Matrix V V ℂ, X.submatrix e e = (Matrix.reindexAlgEquiv ℂ ℂ e.symm) X := by
    intro X; simp only [Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Equiv.symm_symm]
  rw [hsm M, hsm (NormedSpace.exp M)]
  exact (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℂ ℂ e.symm) hcont M).symm

/-- **Evolution transports along a graph isomorphism (entrywise).**  If
`e : W ≃ V` relabels `H` to `G` (`H.adj a b = G.adj (e a) (e b)`), then
`H.evolve τ a b = G.evolve τ (e a) (e b)`. -/
theorem evolve_transfer_equiv {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W) (e : W ≃ V)
    (hadj : ∀ a b, H.adj a b = G.adj (e a) (e b)) (τ : ℝ) (a b : W) :
    H.evolve τ a b = G.evolve τ (e a) (e b) := by
  unfold WeightedGraph.evolve
  have hscale : (-(Complex.I * (τ : ℂ)) • H.adj)
      = (-(Complex.I * (τ : ℂ)) • G.adj).submatrix e e := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hadj a b]
  rw [hscale, exp_submatrix_equiv, Matrix.submatrix_apply]

/-- **PST transports along a graph isomorphism.**  If `e : W ≃ V` relabels `H`
to `G`, then `IsPST H a b τ ↔ IsPST G (e a) (e b) τ`. -/
theorem isPST_transfer_equiv {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] (G : WeightedGraph V) (H : WeightedGraph W) (e : W ≃ V)
    (hadj : ∀ a b, H.adj a b = G.adj (e a) (e b)) (a b : W) (τ : ℝ) :
    IsPST H a b τ ↔ IsPST G (e a) (e b) τ := by
  unfold IsPST
  rw [evolve_transfer_equiv G H e hadj τ a b]

end TransferAlongEquiv

/-- **Unweighted-path endpoint PST classification — `Path n` form (CLOSED).**  The
unweighted path `Path n` on `n + 1` vertices admits endpoint-to-endpoint PST at
*some* time iff `n ∈ {1, 2}` (i.e. `P₂ = K₂` or `P₃`).

Backward via `path_PST_endpoint_endpoint` (the explicit `K₂`/`P₃` exponential);
forward via `path_no_PST_of_ge_three` (the Godsil-bridge + Niven obstruction).

Reference: Christandl–Datta–Ekert–Landahl, arXiv:quant-ph/0309131, Thm 1;
Coutinho thesis (2014) §2.4. -/
theorem isPST_exists_Path_iff (n : ℕ) (hn : 1 ≤ n) :
    (∃ τ : ℝ, IsPST (Path n) (0 : Fin (n + 1)) (Fin.last n) τ) ↔ (n = 1 ∨ n = 2) := by
  constructor
  · rintro ⟨τ, hpst⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    -- `n ≥ 1`, `n ≠ 1`, `n ≠ 2` ⇒ `n ≥ 3`, so no PST.
    exact path_no_PST_of_ge_three n (by omega) τ hpst
  · intro hn'
    exact ⟨pathPSTTime n, path_PST_endpoint_endpoint n hn'⟩

/-- **Unweighted-path endpoint PST classification — `pathGraph n` form (CLOSED).**
The genuine `SimpleGraph.pathGraph n` (promoted to a `WeightedGraph` on `Fin n`)
admits endpoint-to-endpoint PST between `pathLeft` (`= 0`) and `pathRight`
(`= n - 1`) at some time iff `n ∈ {2, 3}`.

This is the relocated and now-**closed** statement of the former
`Graphplay.PST.isPST_exists_path_iff`: `pathGraph n` and `Path (n-1)` have
equal adjacency (both are the 0/1 nearest-neighbour matrix on `Fin n`), their
endpoints `pathLeft`/`pathRight` coincide with `0`/`Fin.last (n-1)`, and the
classification then transports across `isPST_congr_adj` from `isPST_exists_Path_iff`.

Reference: Christandl–Datta–Ekert–Landahl, arXiv:quant-ph/0309131, Thm 1;
Coutinho thesis (2014) §2.4; Godsil–Kirkland–Severini–Smith, arXiv:1201.4822. -/
theorem isPST_exists_pathGraph_iff (n : ℕ) (hn : 2 ≤ n) :
    (∃ τ : ℝ, IsPST (PST.pathGraph n) (PST.pathLeft (by omega)) (PST.pathRight (by omega)) τ)
      ↔ (n = 2 ∨ n = 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  -- adjacency equality `pathGraph (m+1) = Path m`, endpoint identifications.
  have hadj : (PST.pathGraph (m + 1)).adj = (Path m).adj := by
    rw [Path_adj_eq_pathGraph]
    ext i j
    simp [PST.pathGraph, SimpleGraph.toWeighted, SimpleGraph.adjMatrix_apply]
  have hL : (PST.pathLeft (n := m + 1) (by omega) : Fin (m + 1)) = (0 : Fin (m + 1)) := rfl
  have hR : (PST.pathRight (n := m + 1) (by omega) : Fin (m + 1)) = Fin.last m := rfl
  rw [hL, hR]
  -- transport the existential through `isPST_congr_adj`, then apply the `Path m`
  -- classification (`m + 1 = 2 ∨ m + 1 = 3 ↔ m = 1 ∨ m = 2`).
  have htrans : (∃ τ : ℝ, IsPST (PST.pathGraph (m + 1)) (0 : Fin (m + 1)) (Fin.last m) τ)
      ↔ (∃ τ : ℝ, IsPST (Path m) (0 : Fin (m + 1)) (Fin.last m) τ) :=
    exists_congr (fun τ => isPST_congr_adj hadj _ _ τ)
  rw [htrans, isPST_exists_Path_iff m (by omega)]
  omega

/-! ## Engineered weighted paths (Christandl–Landahl–Werner couplings) -/

/-- An **engineered weighted path** on `Fin (n + 1)` with edge weights
`J : Fin n → ℝ`.  Edge `k --- k+1` carries weight `J k`; all other entries
are zero. -/
noncomputable def WeightedPath (n : ℕ) (J : Fin n → ℝ) :
    WeightedGraph (Fin (n + 1)) where
  adj := fun k l =>
    if h : k.val + 1 = l.val then
      ((J ⟨k.val, by
          have : k.val < n + 1 := k.isLt
          omega⟩ : ℝ) : ℂ)
    else if h' : l.val + 1 = k.val then
      ((J ⟨l.val, by
          have : l.val < n + 1 := l.isLt
          omega⟩ : ℝ) : ℂ)
    else 0
  herm := by
    -- Real-symmetric ⇒ Hermitian: the entry at `(k,l)` and `(l,k)` are equal
    -- real numbers (`J⟨·⟩` or `0`), and `star` fixes real values.
    refine Matrix.IsHermitian.ext (fun k l => ?_)
    by_cases h1 : k.val + 1 = l.val
    · -- `k+1 = l`: both entries equal `J⟨k⟩`.
      have hne : ¬ l.val + 1 = k.val := by omega
      rw [dite_eq_left h1, dite_eq_right hne, dite_eq_left h1]; simp
    · by_cases h2 : l.val + 1 = k.val
      · -- `l+1 = k`: both entries equal `J⟨l⟩`.
        rw [dite_eq_left h2, dite_eq_right h1, dite_eq_left h2]; simp
      · -- neither: both entries are `0`.
        rw [dite_eq_right h2, dite_eq_right h1, dite_eq_right h1, dite_eq_right h2]; simp
  loopless := by
    intro v
    -- `v.val + 1 = v.val` is impossible; `v.val + 1 = v.val` likewise.
    simp

/-- The **Christandl–Landahl–Werner couplings**:
`J_k = √(k · (n + 1 - k))` for `1 ≤ k ≤ n`.  Equivalently, in the `Fin n`
parameterization used by `WeightedPath`, `J ⟨k, _⟩ = √((k+1)(n-k))`. -/
noncomputable def CLWCouplings (n : ℕ) : Fin n → ℝ :=
  fun k => Real.sqrt ((k.val + 1 : ℝ) * ((n : ℝ) - k.val))

/-- The **Christandl–Landahl–Werner engineered path** on `Fin (n + 1)`:
the weighted path with edge weights `J_k = √(k(n - k + 1))`. -/
noncomputable def CLWPath (n : ℕ) : WeightedGraph (Fin (n + 1)) :=
  WeightedPath n (CLWCouplings n)

/-- Symmetric adjacency of `WeightedPath n J`. -/
theorem WeightedPath_adj_isSymm (n : ℕ) (J : Fin n → ℝ) :
    (WeightedPath n J).adj.IsSymm := by
  ext k l
  rw [Matrix.transpose_apply]
  unfold WeightedPath
  dsimp only
  by_cases h1 : l.val + 1 = k.val
  · have h2 : ¬ k.val + 1 = l.val := by omega
    rw [dite_eq_left h1, dite_eq_right h2, dite_eq_left h1]
  · by_cases h2 : k.val + 1 = l.val
    · rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h2]
    · rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right h2, dite_eq_right h1]

/-! ### `CLWPath` PST via the Hamming-weight equitable partition

Following Christandl–Landahl–Werner (2005), we partition the Boolean hypercube
`Hypercube n` on `Fin (2^n)` into the `n + 1` Hamming-weight shells
`hammingWeight n : Fin (2^n) → Fin (n + 1)`.  A vertex of weight `k` has `k`
neighbors in shell `k - 1` (flipping a `true` bit) and `n - k` neighbors in
shell `k + 1` (flipping a `false` bit).  By the equitable-partition handshake
identity `|C_k| · (n - k) = |C_{k+1}| · (k + 1)`, the symmetric quotient
`(hammingPartition n).symmQuotient` equals `(CLWPath n).adj` without any binomial
identities, and antipodal hypercube PST (`hypercube_PST_xorFlip`) descends
to endpoint PST on `CLWPath n` via `EquitablePartition.quotientPST_of_cellUniformPST`. -/

/-- Hamming weight of `x : Fin (2 ^ n)` (distance from `hypercubeOrigin n`),
packaged as a cell index in `Fin (n + 1)`. -/
def hammingWeight (n : ℕ) (x : Fin (2 ^ n)) : Fin (n + 1) :=
  ⟨hammingDist n x (hypercubeOrigin n),
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Fintype.card_fin n))⟩

private theorem hammingWeight_val_eq_card_true (n : ℕ) (x : Fin (2 ^ n)) :
    (hammingWeight n x).val =
      (Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = true)).card := by
  unfold hammingWeight hammingDist bitOf hypercubeOrigin
  dsimp only
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [Nat.zero_testBit]
  cases x.val.testBit i.val <;> simp

private def bitFlip (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n) : Fin (2 ^ n) :=
  ⟨x.val ^^^ 2 ^ i.val,
    Nat.xor_lt_two_pow x.isLt (Nat.pow_lt_pow_right (by norm_num) i.isLt)⟩

private theorem bitFlip_testBit (n : ℕ) (x : Fin (2 ^ n)) (i j : Fin n) :
    (bitFlip n x i).val.testBit j.val =
      if j = i then !(x.val.testBit i.val) else x.val.testBit j.val := by
  dsimp only [bitFlip]
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hji : j = i
  · subst hji
    cases x.val.testBit j.val <;> simp
  · have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    cases x.val.testBit j.val <;> simp [hji, hne]

private theorem hammingDist_bitFlip (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n) :
    hammingDist n x (bitFlip n x i) = 1 := by
  unfold hammingDist bitOf
  have hfilt :
      Finset.univ.filter (fun r : Fin n =>
        x.val.testBit r.val ≠ (bitFlip n x i).val.testBit r.val) = {i} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bitFlip_testBit]
    by_cases hri : r = i
    · subst hri; cases x.val.testBit r.val <;> simp
    · simp [hri]
  rw [hfilt, Finset.card_singleton]

private theorem bitFlip_injective (n : ℕ) (x : Fin (2 ^ n)) :
    Function.Injective (bitFlip n x) := by
  intro i₁ i₂ heq
  by_contra hne
  have h1 : (bitFlip n x i₁).val.testBit i₁.val = (bitFlip n x i₂).val.testBit i₁.val :=
    congrArg (fun z : Fin (2 ^ n) => z.val.testBit i₁.val) heq
  rw [bitFlip_testBit, bitFlip_testBit, ite_eq_left rfl, ite_eq_right hne] at h1
  cases x.val.testBit i₁.val <;> simp at h1

private theorem exists_bitFlip_of_hammingDist_eq_one (n : ℕ) (x z : Fin (2 ^ n))
    (h : hammingDist n x z = 1) : ∃ i : Fin n, bitFlip n x i = z := by
  unfold hammingDist bitOf at h
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
  refine ⟨i, Fin.ext (Nat.eq_of_testBit_eq (fun r => ?_))⟩
  by_cases hr : r < n
  · let jr : Fin n := ⟨r, hr⟩
    have hmem : jr ∈ Finset.univ.filter (fun j : Fin n =>
        x.val.testBit j.val ≠ z.val.testBit j.val) ↔ jr = i := by
      rw [hi, Finset.mem_singleton]
    change (bitFlip n x i).val.testBit jr.val = z.val.testBit jr.val
    rw [bitFlip_testBit]
    by_cases hjr : jr = i
    · have hne : x.val.testBit jr.val ≠ z.val.testBit jr.val :=
        (Finset.mem_filter.mp (hmem.mpr hjr)).2
      rw [ite_eq_left hjr, ← hjr]
      cases hbx : x.val.testBit jr.val <;> cases hbz : z.val.testBit jr.val <;> simp_all
    · have heq : x.val.testBit jr.val = z.val.testBit jr.val := by
        by_contra hne
        exact hjr (hmem.mp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      rw [ite_eq_right hjr, heq]
  · push Not at hr
    have hpow : 2 ^ n ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
    rw [Nat.testBit_lt_two_pow ((bitFlip n x i).isLt.trans_le hpow),
      Nat.testBit_lt_two_pow (z.isLt.trans_le hpow)]

private theorem hammingWeight_bitFlip_of_true (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n)
    (hi : x.val.testBit i.val = true) :
    1 ≤ (hammingWeight n x).val ∧
      (hammingWeight n (bitFlip n x i)).val = (hammingWeight n x).val - 1 := by
  rw [hammingWeight_val_eq_card_true, hammingWeight_val_eq_card_true]
  set S := Finset.univ.filter (fun j : Fin n => x.val.testBit j.val = true)
  have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  refine ⟨Finset.card_pos.mpr ⟨i, himem⟩, ?_⟩
  have hS : Finset.univ.filter (fun j : Fin n => (bitFlip n x i).val.testBit j.val = true) =
      S.erase i := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, bitFlip_testBit]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [hS, Finset.card_erase_of_mem himem]

private theorem hammingWeight_bitFlip_of_false (n : ℕ) (x : Fin (2 ^ n)) (i : Fin n)
    (hi : x.val.testBit i.val = false) :
    (hammingWeight n (bitFlip n x i)).val = (hammingWeight n x).val + 1 := by
  rw [hammingWeight_val_eq_card_true, hammingWeight_val_eq_card_true]
  set S := Finset.univ.filter (fun j : Fin n => x.val.testBit j.val = true)
  have hinot : i ∉ S := by simp [S, hi]
  have hS : Finset.univ.filter (fun j : Fin n => (bitFlip n x i).val.testBit j.val = true) =
      insert i S := by
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, bitFlip_testBit]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  rw [hS, Finset.card_insert_of_notMem hinot]

private theorem hamming_branching_eq (n : ℕ) (x : Fin (2 ^ n)) (j : Fin (n + 1)) :
    (∑ z : Fin (2 ^ n), if hammingWeight n z = j then (Hypercube n).adj x z else 0) =
      if (hammingWeight n x).val + 1 = j.val then ((n - (hammingWeight n x).val : ℕ) : ℂ)
      else if j.val + 1 = (hammingWeight n x).val then ((hammingWeight n x).val : ℂ)
      else 0 := by
  have hsum :
      (∑ z : Fin (2 ^ n), if hammingWeight n z = j then (Hypercube n).adj x z else 0) =
        ((Finset.univ.filter (fun z : Fin (2 ^ n) =>
          hammingDist n x z = 1 ∧ hammingWeight n z = j)).card : ℂ) := by
    have hterm : ∀ z : Fin (2 ^ n),
        (if hammingWeight n z = j then (Hypercube n).adj x z else 0) =
          if hammingDist n x z = 1 ∧ hammingWeight n z = j then (1 : ℂ) else 0 := by
      intro z
      unfold Hypercube
      dsimp only
      by_cases hz : hammingWeight n z = j <;> by_cases hd : hammingDist n x z = 1 <;>
        simp [hz, hd]
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hbij :
      (Finset.univ.filter (fun i : Fin n => hammingWeight n (bitFlip n x i) = j)).card =
        (Finset.univ.filter (fun z : Fin (2 ^ n) =>
          hammingDist n x z = 1 ∧ hammingWeight n z = j)).card := by
    refine Finset.card_nbij (bitFlip n x) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hammingDist_bitFlip n x i, hi.2⟩
    · intro i₁ _ i₂ _ h12
      exact bitFlip_injective n x h12
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_filter] at hz
      obtain ⟨i, rfl⟩ := exists_bitFlip_of_hammingDist_eq_one n x z hz.2.1
      exact ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hz.2.2⟩), rfl⟩
  rw [← hbij]
  set k := (hammingWeight n x).val
  set S_t := Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = true)
  set S_f := Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = false)
  have hcard_true : S_t.card = k := (hammingWeight_val_eq_card_true n x).symm
  have hcard_false : S_f.card = n - k := by
    have hdisj : Disjoint S_t S_f := by
      rw [Finset.disjoint_left]
      intro i ht hf
      have h1 := (Finset.mem_filter.mp ht).2
      have h2 := (Finset.mem_filter.mp hf).2
      rw [h1] at h2
      exact Bool.noConfusion h2
    have hunion : S_t ∪ S_f = Finset.univ := by
      ext i
      simp only [S_t, S_f, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x.val.testBit i.val <;> simp
    have htot : S_t.card + S_f.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  by_cases hup : k + 1 = j.val
  · rw [ite_eq_left hup]
    have hfilt : Finset.univ.filter (fun i : Fin n => hammingWeight n (bitFlip n x i) = j) = S_f := by
      ext i
      simp only [S_f, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heq
        by_contra hb'
        have hb : x.val.testBit i.val = true := by simpa using hb'
        have ⟨h1, hm⟩ := hammingWeight_bitFlip_of_true n x i hb
        have hv : (hammingWeight n (bitFlip n x i)).val = j.val := congrArg Fin.val heq
        omega
      · intro hb
        apply Fin.ext
        rw [hammingWeight_bitFlip_of_false n x i hb]
        exact hup
    rw [hfilt, hcard_false]
  · rw [ite_eq_right hup]
    by_cases hdn : j.val + 1 = k
    · rw [ite_eq_left hdn]
      have hfilt : Finset.univ.filter (fun i : Fin n => hammingWeight n (bitFlip n x i) = j) = S_t := by
        ext i
        simp only [S_t, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro heq
          by_contra hb'
          have hb : x.val.testBit i.val = false := by simpa using hb'
          have hm := hammingWeight_bitFlip_of_false n x i hb
          have hv : (hammingWeight n (bitFlip n x i)).val = j.val := congrArg Fin.val heq
          omega
        · intro hb
          apply Fin.ext
          have ⟨h1, hm⟩ := hammingWeight_bitFlip_of_true n x i hb
          omega
      rw [hfilt, hcard_true]
    · rw [ite_eq_right hdn]
      have hempty : Finset.univ.filter (fun i : Fin n => hammingWeight n (bitFlip n x i) = j) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _ heq
        have hv : (hammingWeight n (bitFlip n x i)).val = j.val := congrArg Fin.val heq
        cases hb : x.val.testBit i.val
        · have hm := hammingWeight_bitFlip_of_false n x i hb; omega
        · have ⟨h1, hm⟩ := hammingWeight_bitFlip_of_true n x i hb; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- The **Hamming-weight equitable partition** of `Hypercube n` into `n + 1` shells. -/
noncomputable def hammingPartition (n : ℕ) : EquitablePartition (Hypercube n) (Fin (n + 1)) where
  cells := hammingWeight n
  uniform := by
    intro i j x y hx hy
    rw [hamming_branching_eq, hamming_branching_eq, hx, hy]

private def hammingWitness (n : ℕ) (k : Fin (n + 1)) : Fin (2 ^ n) :=
  ⟨2 ^ k.val - 1, by
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    have hpow : 2 ^ k.val ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hk
    have hpos : 0 < 2 ^ k.val := Nat.two_pow_pos k.val
    omega⟩

private theorem hammingWeight_witness (n : ℕ) (k : Fin (n + 1)) :
    hammingWeight n (hammingWitness n k) = k := by
  apply Fin.ext
  rw [hammingWeight_val_eq_card_true]
  symm
  calc k.val = (Finset.univ : Finset (Fin k.val)).card := by rw [Finset.card_univ, Fintype.card_fin]
    _ = (Finset.univ.filter (fun i : Fin n =>
          (hammingWitness n k).val.testBit i.val = true)).card := by
        refine Finset.card_nbij
          (fun m : Fin k.val =>
            (⟨m.val, Nat.lt_of_lt_of_le m.isLt (Nat.le_of_lt_succ k.isLt)⟩ : Fin n))
          ?_ ?_ ?_
        · intro m _
          simp [hammingWitness, Nat.testBit_two_pow_sub_one, m.isLt]
        · intro m₁ _ m₂ _ heq
          have hval := congrArg Fin.val heq
          exact Fin.ext hval
        · intro i hi
          rw [Finset.mem_coe, Finset.mem_filter] at hi
          have hlt : i.val < k.val := by
            simpa [hammingWitness, Nat.testBit_two_pow_sub_one] using hi.2
          exact ⟨⟨i.val, hlt⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩

theorem hammingPartition_cellCard_pos (n : ℕ) (k : Fin (n + 1)) :
    0 < (hammingPartition n).cellCard k := by
  have hw : (hammingPartition n).cells (hammingWitness n k) = k := hammingWeight_witness n k
  rw [← hw]
  exact (hammingPartition n).cellCard_cells_pos (hammingWitness n k)

theorem hammingPartition_cellCard_ne_zero (n : ℕ) (k : Fin (n + 1)) :
    (hammingPartition n).cellCard k ≠ 0 :=
  ne_of_gt (hammingPartition_cellCard_pos n k)

private theorem hammingPartition_quotient_apply (n : ℕ) (i j : Fin (n + 1)) :
    (hammingPartition n).quotient i j =
      if i.val + 1 = j.val then ((n - i.val : ℕ) : ℂ)
      else if j.val + 1 = i.val then (i.val : ℂ)
      else 0 := by
  have hw : (hammingPartition n).cells (hammingWitness n i) = i := hammingWeight_witness n i
  rw [(hammingPartition n).quotient_apply i j (hammingWitness n i) hw]
  unfold EquitablePartition.branching
  change (∑ z : Fin (2 ^ n), if hammingWeight n z = j
    then (Hypercube n).adj (hammingWitness n i) z else 0) = _
  rw [hamming_branching_eq, hammingWeight_witness]

/-- **Symmetric quotient identity:** the normalized quotient of `Hypercube n`
by Hamming weight equals `(CLWPath n).adj`. -/
theorem hammingPartition_symmQuotient (n : ℕ) :
    (hammingPartition n).symmQuotient = (CLWPath n).adj := by
  have hup : ∀ (a b : Fin (n + 1)) (hab : a.val + 1 = b.val),
      (hammingPartition n).symmQuotient a b =
        ((CLWCouplings n ⟨a.val, by omega⟩ : ℝ) : ℂ) := by
    intro a b hab
    have ha_le : a.val ≤ n := by omega
    have hhand := (hammingPartition n).quotient_handshake a b
    have hqa : (hammingPartition n).quotient a b = ((n - a.val : ℕ) : ℂ) := by
      rw [hammingPartition_quotient_apply, ite_eq_left hab]
    have hqb : (hammingPartition n).quotient b a = (b.val : ℂ) := by
      have hne : ¬ b.val + 1 = a.val := by omega
      rw [hammingPartition_quotient_apply, ite_eq_right hne, ite_eq_left hab]
    rw [hqa, hqb, Complex.star_def, map_mul, Complex.conj_ofReal, map_natCast] at hhand
    have hhandR : (hammingPartition n).cellCard a * ((n - a.val : ℕ) : ℝ) =
        (hammingPartition n).cellCard b * (b.val : ℝ) := by
      exact_mod_cast hhand
    have hsub : ((n - a.val : ℕ) : ℝ) = (n : ℝ) - a.val := Nat.cast_sub ha_le
    have hbR : (b.val : ℝ) = (a.val : ℝ) + 1 := by exact_mod_cast hab.symm
    rw [hsub, hbR] at hhandR
    set ca := (hammingPartition n).cellCard a
    set cb := (hammingPartition n).cellCard b
    have hca_pos : 0 < ca := hammingPartition_cellCard_pos n a
    have hcb_pos : 0 < cb := hammingPartition_cellCard_pos n b
    have hlhs_nn : 0 ≤ Real.sqrt ca * ((n : ℝ) - a.val) / Real.sqrt cb := by
      have hna : 0 ≤ (n : ℝ) - a.val := by
        have : (a.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha_le
        linarith
      positivity
    have hreal_eq : Real.sqrt ca * ((n : ℝ) - a.val) / Real.sqrt cb =
        CLWCouplings n ⟨a.val, by omega⟩ := by
      unfold CLWCouplings
      dsimp only
      rw [← Real.sqrt_sq hlhs_nn]
      congr 1
      rw [div_pow, mul_pow, Real.sq_sqrt hca_pos.le, Real.sq_sqrt hcb_pos.le,
        div_eq_iff (ne_of_gt hcb_pos)]
      linear_combination ((n : ℝ) - a.val) * hhandR
    unfold EquitablePartition.symmQuotient
    rw [hqa, ← hreal_eq]
    have hcast : ((n - a.val : ℕ) : ℂ) = (((n : ℝ) - a.val : ℝ) : ℂ) := by
      rw [← hsub, Complex.ofReal_natCast]
    rw [hcast]
    push_cast
    ring
  ext i j
  unfold CLWPath WeightedPath
  dsimp only
  by_cases h1 : i.val + 1 = j.val
  · rw [dite_eq_left h1, hup i j h1]
  · rw [dite_eq_right h1]
    by_cases h2 : j.val + 1 = i.val
    · rw [dite_eq_left h2]
      have hsym := (hammingPartition n).symmQuotient_isHermitian.apply i j
      rw [hup j i h2, Complex.star_def, Complex.conj_ofReal] at hsym
      exact hsym.symm
    · rw [dite_eq_right h2]
      unfold EquitablePartition.symmQuotient
      rw [hammingPartition_quotient_apply, ite_eq_right h1, ite_eq_right h2, mul_zero, zero_div]

private theorem hammingWeight_eq_zero_iff (n : ℕ) (x : Fin (2 ^ n)) :
    hammingWeight n x = 0 ↔ x = hypercubeOrigin n := by
  constructor
  · intro hx
    have hcard : (Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = true)).card = 0 := by
      rw [← hammingWeight_val_eq_card_true]; exact congrArg Fin.val hx
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    rw [show (hypercubeOrigin n).val = 0 from rfl, Nat.zero_testBit]
    by_cases hr : r < n
    · cases hb : x.val.testBit r
      · rfl
      · exfalso; exact hcard (Finset.mem_univ (⟨r, hr⟩ : Fin n)) hb
    · push Not at hr
      exact Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hr))
  · rintro rfl
    have hw : hypercubeOrigin n = hammingWitness n 0 := Fin.ext rfl
    rw [hw]
    exact hammingWeight_witness n 0

private theorem hammingWeight_eq_last_iff (n : ℕ) (x : Fin (2 ^ n)) :
    hammingWeight n x = Fin.last n ↔ x = hypercubeAntipode n := by
  constructor
  · intro hx
    have hcard :
        (Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = true)).card =
          Fintype.card (Fin n) := by
      rw [Fintype.card_fin, ← hammingWeight_val_eq_card_true]
      simpa [Fin.last] using congrArg Fin.val hx
    have huniv := (Finset.card_eq_iff_eq_univ _).mp hcard
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro r
    rw [show (hypercubeAntipode n).val = 2 ^ n - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < n
    · simp only [hr, decide_true]
      have hmem : (⟨r, hr⟩ : Fin n) ∈
          Finset.univ.filter (fun i : Fin n => x.val.testBit i.val = true) := by
        rw [huniv]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hmem).2
    · simp only [hr, decide_false]
      push Not at hr
      exact Nat.testBit_lt_two_pow (x.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) hr))
  · rintro rfl
    have hw : hypercubeAntipode n = hammingWitness n (Fin.last n) := Fin.ext rfl
    rw [hw]
    exact hammingWeight_witness n (Fin.last n)

/-- **Christandl–Landahl–Werner (2005) engineered-path PST.**
The engineered weighted path `CLWPath n` with couplings `J_k = √((k+1)(n-k))`
exhibits perfect state transfer between its endpoints `0` and `Fin.last n` at
time `τ = π / 2` for every `n : ℕ`. -/
theorem isPST_CLWPath (n : ℕ) :
    IsPST (CLWPath n) (0 : Fin (n + 1)) (Fin.last n) (Real.pi / 2) := by
  have hcard0 : (hammingPartition n).cellCard 0 = 1 := by
    unfold EquitablePartition.cellCard
    have hfilt : Finset.univ.filter (fun w : Fin (2 ^ n) => (hammingPartition n).cells w = 0) =
        {hypercubeOrigin n} := by
      ext w; simp [hammingPartition, hammingWeight_eq_zero_iff]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hcardL : (hammingPartition n).cellCard (Fin.last n) = 1 := by
    unfold EquitablePartition.cellCard
    have hfilt : Finset.univ.filter (fun w : Fin (2 ^ n) =>
        (hammingPartition n).cells w = Fin.last n) = {hypercubeAntipode n} := by
      ext w; simp [hammingPartition, hammingWeight_eq_last_iff]
    rw [hfilt, Finset.card_singleton, Nat.cast_one]
  have hcell : IsCellUniformPST (Hypercube n) (hammingPartition n) 0 (Fin.last n) (Real.pi / 2) := by
    unfold IsCellUniformPST
    rw [hcard0, hcardL, Real.sqrt_one, Complex.ofReal_one, mul_one, div_one]
    have hsum :
        (∑ x : Fin (2 ^ n), ∑ y : Fin (2 ^ n),
            if (hammingPartition n).cells x = 0 ∧ (hammingPartition n).cells y = Fin.last n
            then (Hypercube n).evolve (Real.pi / 2) y x else 0) =
          (Hypercube n).evolve (Real.pi / 2) (hypercubeAntipode n) (hypercubeOrigin n) := by
      rw [Finset.sum_eq_single (hypercubeOrigin n)]
      · rw [Finset.sum_eq_single (hypercubeAntipode n)]
        · have hc0 : (hammingPartition n).cells (hypercubeOrigin n) = 0 :=
            (hammingWeight_eq_zero_iff n _).mpr rfl
          have hcL : (hammingPartition n).cells (hypercubeAntipode n) = Fin.last n :=
            (hammingWeight_eq_last_iff n _).mpr rfl
          rw [ite_eq_left ⟨hc0, hcL⟩]
        · intro y _ hy
          rw [ite_eq_right (fun h => hy ((hammingWeight_eq_last_iff n y).mp h.2))]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro x _ hx
        refine Finset.sum_eq_zero (fun y _ => ?_)
        rw [ite_eq_right (fun h => hx ((hammingWeight_eq_zero_iff n x).mp h.1))]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hflip : xorFlip n (hypercubeAntipode n) = hypercubeOrigin n :=
      Fin.ext (Nat.xor_self (2 ^ n - 1))
    rw [← hflip]
    exact hypercube_PST_xorFlip n (hypercubeAntipode n)
  have hquot := (hammingPartition n).quotientPST_of_cellUniformPST
    (hammingPartition_cellCard_ne_zero n) hcell
  rw [hammingPartition_symmQuotient n] at hquot
  have hrev : IsPST (CLWPath n) (Fin.last n) 0 (Real.pi / 2) := hquot
  unfold IsPST at hrev ⊢
  rwa [evolve_symm_of_isSymm (CLWPath n) (WeightedPath_adj_isSymm n (CLWCouplings n))
    (Real.pi / 2) 0 (Fin.last n)] at hrev

/-! ## Convenience aliases -/

/-! ## Computable rational companions

These are the same 0/1 (or rational-weighted) adjacency matrices as `Path`
and `WeightedPath`, but valued in `ℚ` rather than `ℂ`, so that they are
fully `#eval`-able.  They can be lifted to `ℂ` via `Matrix.map (algebraMap ℚ ℂ)`
when needed.
-/

/-- Computable companion to `Path n`: the 0/1 adjacency matrix of the
unweighted path on `Fin (n + 1)`, valued in `ℚ`. -/
def Path.adjMatrixℚ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun k l =>
    if (k.val + 1 = l.val) ∨ (l.val + 1 = k.val) then (1 : ℚ) else 0

/-- Computable companion to `WeightedPath n J`: the engineered weighted
adjacency matrix on `Fin (n + 1)` with rational weights `J : Fin n → ℚ`. -/
def WeightedPath.adjMatrixℚ (n : ℕ) (J : Fin n → ℚ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  fun k l =>
    if h : k.val + 1 = l.val then
      J ⟨k.val, by have : k.val < n + 1 := k.isLt; omega⟩
    else if h' : l.val + 1 = k.val then
      J ⟨l.val, by have : l.val < n + 1 := l.isLt; omega⟩
    else 0

/-- Smoke test: `Path 4` has a `1` between vertex 0 and vertex 1. -/
example : (Path.adjMatrixℚ 4) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by decide

/-- Smoke test: `Path 4` is loopless (zero diagonal). -/
example : Matrix.trace (Path.adjMatrixℚ 4) = 0 := by
  simp [Matrix.trace, Matrix.diag, Path.adjMatrixℚ]


/-- The path on two vertices (`P_2 = K_2` in graph-theory notation), the single
edge, the smallest graph of all that exhibits endpoint-to-endpoint PST (at
`τ = π/2`). -/
noncomputable def P2 : WeightedGraph (Fin 2) := Path 1

/-- The path on three vertices (`P_3` in graph-theory notation), the
smallest *unweighted multi-edge* graph that exhibits endpoint-to-endpoint PST. -/
noncomputable def P3 : WeightedGraph (Fin 3) := Path 2

/-- The path on four vertices (`P_4`).  Unlike `P₃`, `P₄` has **no**
endpoint-to-endpoint PST (golden-ratio spectrum `{±φ, ±1/φ}` is not rationally
commensurable; see `P4_no_PST`). -/
noncomputable def P4 : WeightedGraph (Fin 4) := Path 3

/-- **PST on `P_2 = K_2`** at `τ = π/2`. -/
theorem P2_PST : IsPST P2 (0 : Fin 2) (Fin.last 1) (Real.pi / 2) :=
  path_P2_isPST

/-- PST on `P_3` at `τ = π / √2`. -/
theorem P3_PST : IsPST P3 (0 : Fin 3) (Fin.last 2) (Real.pi / Real.sqrt 2) :=
  path_PST_endpoint_endpoint 2 (Or.inr rfl)

/-- **No PST on `P_4`** at any time `τ`.  The golden-ratio spectrum
`{±φ, ±1/φ}` is not rationally commensurable (`path_P4_no_PST`). -/
theorem P4_no_PST : ∀ τ : ℝ, ¬ IsPST P4 (0 : Fin 4) (Fin.last 3) τ :=
  path_P4_no_PST

end StdLib
end Graphplay
