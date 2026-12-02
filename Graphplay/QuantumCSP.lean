/-
Graphplay/QuantumCSP.lean

Tower 3.5: **Quantum CSP / non-local game semantics**.

This file sits between `Graphplay.QuantumGraph` (operator-system quantum
graphs) and `Graphplay.Frontier.NonCommutativeCoherent`
(Mancinska-Roberson quantum homomorphisms).  Its purpose is to expose
the *non-local-game* / *Tsirelson-correlation* face of quantum graph
parameters: this is the bridge by which the Tower-3 numerics
(`quantumChromaticNumber`, `lovaszTheta`) connect to
quantum-information-theoretic complexity (Tsirelson's bound, CHSH
separation,MIP* = RE, Connes-embedding).

The headline references are:

* Mancinska-Roberson, "Quantum homomorphisms" (arXiv:1212.1724) — χ_q
  via the (V,k)-coloring game.
* Cubitt-Mancinska-Roberson-Severini-Stahlke-Winter,
  arXiv:1311.6850 — the operator-system formulation.
* Tsirelson, "Quantum generalizations of Bell's inequality" (1980) —
  the `2√2` bound on CHSH and the `(2 + √2)/4 > 3/4` quantum-vs-classical
  CHSH separation, proved unconditionally here.

Canonical types: `RelStructure` (Relational.lean), `QuantumGraph`
(QuantumGraph.lean).  The game-based quantum chromatic number
`quantumChromaticNumber` is defined in this file.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Graphplay.QuantumGraph
import Graphplay.Relational
import Graphplay.LovaszTheta

universe u v w

open scoped ComplexOrder Matrix Kronecker

namespace Graphplay

/-! ## 0. Tsirelson's operator bound, optimal realization, and supremum embedding

We prove Tsirelson's `2√2` C\*-algebra bound for involutions (`chshOp_norm_le`,
`CHSHRealization.le_two_sqrt_two`), construct Tsirelson's explicit 2-qubit Pauli
realization achieving `2√2` in the Bell state (`TsirelsonOptimal.realization`),
and prove the bound for commuting self-adjoint contractions on a finite-dimensional
space in quadratic-form shape (`tsirelson_quadForm_le`), which is the form that
applies to arbitrary POVM strategies.
-/

section TsirelsonOperator

variable {E : Type*} [CStarAlgebra E] [Nontrivial E]

/-- The CHSH operator `C = A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁` in a C\*-algebra. -/
noncomputable def chshOp (A₀ A₁ B₀ B₁ : E) : E :=
  A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁

omit [Nontrivial E] in
/-- **The key Tsirelson identity** `C² = 4·1 + [A₀,A₁]·[B₁,B₀]`, valid whenever
the four observables are involutions (`A² = 1`) and Alice's commute with Bob's. -/
theorem chshOp_sq (A₀ A₁ B₀ B₁ : E)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    chshOp A₀ A₁ B₀ B₁ * chshOp A₀ A₁ B₀ B₁
      = (4 : E) + (A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁) := by
  set P := B₀ + B₁ with hP
  set M := B₀ - B₁ with hM
  have hCfac : chshOp A₀ A₁ B₀ B₁ = A₀ * P + A₁ * M := by
    simp only [chshOp, hP, hM, mul_add, mul_sub]; abel
  have cP0 : P * A₀ = A₀ * P := by simp only [hP, add_mul, mul_add, ← h00, ← h01]
  have cM1 : M * A₁ = A₁ * M := by simp only [hM, sub_mul, mul_sub, ← h10, ← h11]
  have cP1 : P * A₁ = A₁ * P := by simp only [hP, add_mul, mul_add, ← h10, ← h11]
  have cM0 : M * A₀ = A₀ * M := by simp only [hM, sub_mul, mul_sub, ← h00, ← h01]
  have t1 : (A₀ * P) * (A₀ * P) = P * P := by
    rw [mul_assoc, ← mul_assoc P, cP0, ← mul_assoc, ← mul_assoc, hA₀, one_mul]
  have t4 : (A₁ * M) * (A₁ * M) = M * M := by
    rw [mul_assoc, ← mul_assoc M, cM1, ← mul_assoc, ← mul_assoc, hA₁, one_mul]
  have t2 : (A₀ * P) * (A₁ * M) = (A₀ * A₁) * (P * M) := by
    rw [mul_assoc, ← mul_assoc P, cP1]; noncomm_ring
  have t3 : (A₁ * M) * (A₀ * P) = (A₁ * A₀) * (M * P) := by
    rw [mul_assoc, ← mul_assoc M, cM0]; noncomm_ring
  have hPPMM : P * P + M * M = (4 : E) := by
    simp only [hP, hM, add_mul, mul_add, sub_mul, mul_sub]
    rw [hB₀, hB₁]; noncomm_ring; simp
  have hPM : P * M = B₁ * B₀ - B₀ * B₁ := by
    simp only [hP, hM, add_mul, mul_sub]; rw [hB₀, hB₁]; abel
  have hMP : M * P = B₀ * B₁ - B₁ * B₀ := by
    simp only [hP, hM, sub_mul, mul_add]; rw [hB₀, hB₁]; abel
  rw [hCfac]
  have expand : (A₀ * P + A₁ * M) * (A₀ * P + A₁ * M)
      = (A₀ * P) * (A₀ * P) + (A₀ * P) * (A₁ * M)
        + (A₁ * M) * (A₀ * P) + (A₁ * M) * (A₁ * M) := by noncomm_ring
  rw [expand, t1, t2, t3, t4, hPM, hMP, ← hPPMM]
  noncomm_ring

/-- An **observable** (a self-adjoint involution / `±1`-valued measurement) has
operator norm `1`. -/
theorem norm_eq_one_of_involution {A : E} (hsa : IsSelfAdjoint A) (hinv : A * A = 1) :
    ‖A‖ = 1 := by
  have h2 : ‖A‖ ^ 2 = 1 := by
    rw [← hsa.norm_mul_self, hinv]; simp
  nlinarith [h2, norm_nonneg A]

omit [Nontrivial E] in
/-- The commutator of two norm-`1` elements has norm `≤ 2`. -/
theorem norm_commutator_le_two {A A' : E} (hA : ‖A‖ = 1) (hA' : ‖A'‖ = 1) :
    ‖A * A' - A' * A‖ ≤ 2 := by
  calc ‖A * A' - A' * A‖ ≤ ‖A * A'‖ + ‖A' * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖A'‖ + ‖A'‖ * ‖A‖ := by gcongr <;> exact norm_mul_le _ _
    _ = 2 := by rw [hA, hA']; norm_num

/-- **Tsirelson's bound (operator-norm form).**  For Alice/Bob observables that
are commuting self-adjoint involutions, the CHSH operator
`C = A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁` satisfies `‖C‖ ≤ 2√2`. -/
theorem chshOp_norm_le (A₀ A₁ B₀ B₁ : E)
    (hsA₀ : IsSelfAdjoint A₀) (hsA₁ : IsSelfAdjoint A₁)
    (hsB₀ : IsSelfAdjoint B₀) (hsB₁ : IsSelfAdjoint B₁)
    (hA₀ : A₀ * A₀ = 1) (hA₁ : A₁ * A₁ = 1)
    (hB₀ : B₀ * B₀ = 1) (hB₁ : B₁ * B₁ = 1)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    ‖chshOp A₀ A₁ B₀ B₁‖ ≤ 2 * Real.sqrt 2 := by
  set C := chshOp A₀ A₁ B₀ B₁ with hC
  have hCsa : IsSelfAdjoint C := by
    have saAB : ∀ {A B : E}, IsSelfAdjoint A → IsSelfAdjoint B → A * B = B * A →
        IsSelfAdjoint (A * B) := by
      intro A B hA hB hAB
      unfold IsSelfAdjoint at *
      rw [star_mul, hA, hB, ← hAB]
    have s00 := saAB hsA₀ hsB₀ h00
    have s01 := saAB hsA₀ hsB₁ h01
    have s10 := saAB hsA₁ hsB₀ h10
    have s11 := saAB hsA₁ hsB₁ h11
    simpa only [hC, chshOp] using ((s00.add s01).add s10).sub s11
  have nA₀ : ‖A₀‖ = 1 := norm_eq_one_of_involution hsA₀ hA₀
  have nA₁ : ‖A₁‖ = 1 := norm_eq_one_of_involution hsA₁ hA₁
  have nB₀ : ‖B₀‖ = 1 := norm_eq_one_of_involution hsB₀ hB₀
  have nB₁ : ‖B₁‖ = 1 := norm_eq_one_of_involution hsB₁ hB₁
  have hsq : ‖C‖ ^ 2 ≤ 8 := by
    rw [← hCsa.norm_mul_self, hC,
        chshOp_sq A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ h00 h01 h10 h11]
    calc ‖(4 : E) + (A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁)‖
        ≤ ‖(4 : E)‖ + ‖(A₀ * A₁ - A₁ * A₀) * (B₁ * B₀ - B₀ * B₁)‖ := norm_add_le _ _
      _ ≤ 4 + ‖A₀ * A₁ - A₁ * A₀‖ * ‖B₁ * B₀ - B₀ * B₁‖ := by
          gcongr
          · have h4 : (4 : E) = 1 + 1 + 1 + 1 := by norm_num
            rw [h4]
            calc ‖(1 : E) + 1 + 1 + 1‖ ≤ ‖(1:E) + 1 + 1‖ + ‖(1:E)‖ := norm_add_le _ _
              _ ≤ (‖(1:E) + 1‖ + ‖(1:E)‖) + ‖(1:E)‖ := by gcongr; exact norm_add_le _ _
              _ ≤ ((‖(1:E)‖ + ‖(1:E)‖) + ‖(1:E)‖) + ‖(1:E)‖ := by
                    gcongr; exact norm_add_le _ _
              _ = 4 := by rw [CStarRing.norm_one]; norm_num
          · exact norm_mul_le _ _
      _ ≤ 4 + 2 * 2 := by
          gcongr
          · exact norm_commutator_le_two nA₀ nA₁
          · exact norm_commutator_le_two nB₁ nB₀
      _ = 8 := by norm_num
  have h8 : (8 : ℝ) = (2 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  rw [h8] at hsq
  nlinarith [hsq, norm_nonneg C, Real.sqrt_nonneg 2]

/-- A **CHSH operator realization** of a real number `v`: a C\*-algebra with four
commuting self-adjoint `±1`-involution observables and a *state functional*
`φ : E → ℝ` (`φ x ≤ ‖x‖`) with `v = φ C`. -/
structure CHSHRealization (v : ℝ) where
  /-- The C\*-algebra carrying the observables. -/
  {E : Type}
  [cstar : CStarAlgebra E]
  [ntriv : Nontrivial E]
  /-- Alice's two observables. -/
  A₀ : E
  A₁ : E
  /-- Bob's two observables. -/
  B₀ : E
  B₁ : E
  hsA₀ : IsSelfAdjoint A₀
  hsA₁ : IsSelfAdjoint A₁
  hsB₀ : IsSelfAdjoint B₀
  hsB₁ : IsSelfAdjoint B₁
  hA₀ : A₀ * A₀ = 1
  hA₁ : A₁ * A₁ = 1
  hB₀ : B₀ * B₀ = 1
  hB₁ : B₁ * B₁ = 1
  h00 : A₀ * B₀ = B₀ * A₀
  h01 : A₀ * B₁ = B₁ * A₀
  h10 : A₁ * B₀ = B₀ * A₁
  h11 : A₁ * B₁ = B₁ * A₁
  /-- A norm-contractive functional (not assumed linear or positive). -/
  φ : E → ℝ
  /-- The functional is bounded by the operator norm. -/
  φ_le_norm : ∀ x, φ x ≤ ‖x‖
  /-- `v` is the state's value on the CHSH operator. -/
  realizes : v = φ (chshOp A₀ A₁ B₀ B₁)

/-- **Tsirelson's bound.**  Any quantum-realized CHSH value satisfies `v ≤ 2√2`. -/
theorem CHSHRealization.le_two_sqrt_two {v : ℝ} (h : CHSHRealization v) :
    v ≤ 2 * Real.sqrt 2 := by
  let := h.cstar
  let := h.ntriv
  calc v = h.φ (chshOp h.A₀ h.A₁ h.B₀ h.B₁) := h.realizes
    _ ≤ ‖chshOp h.A₀ h.A₁ h.B₀ h.B₁‖ := h.φ_le_norm _
    _ ≤ 2 * Real.sqrt 2 :=
        chshOp_norm_le h.A₀ h.A₁ h.B₀ h.B₁ h.hsA₀ h.hsA₁ h.hsB₀ h.hsB₁
          h.hA₀ h.hA₁ h.hB₀ h.hB₁ h.h00 h.h01 h.h10 h.h11

end TsirelsonOperator

section KroneckerSub

variable {m n : Type*}

/-- The Kronecker product distributes over subtraction in the second factor. -/
theorem kronecker_sub (A : Matrix m m ℂ) (B C : Matrix n n ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, mul_sub]

/-- The Kronecker product distributes over subtraction in the first factor. -/
theorem sub_kronecker (A B : Matrix m m ℂ) (C : Matrix n n ℂ) :
    (A - B) ⊗ₖ C = A ⊗ₖ C - B ⊗ₖ C := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.kroneckerMap_apply, sub_mul]

end KroneckerSub

section TsirelsonOptimal

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

namespace TsirelsonOptimal

/-- Two-qubit index type: the first factor is Alice's qubit, the second Bob's. -/
abbrev Qubit2 : Type := Fin 2 × Fin 2

/-- One-qubit complex matrices. -/
abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- Two-qubit complex matrices, the carrier of the optimal realization. -/
abbrev M4 : Type := Matrix Qubit2 Qubit2 ℂ

/-- Pauli `X` (bit flip). -/
def pX : M2 := !![0, 1; 1, 0]

/-- Pauli `Z` (phase flip). -/
def pZ : M2 := !![1, 0; 0, -1]

/-- `√2` as a complex scalar. -/
noncomputable def c : ℂ := (Real.sqrt 2 : ℝ)

theorem c_mul_c : c * c = 2 := by
  unfold c
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem c_ne_zero : c ≠ 0 := by
  unfold c
  rw [Ne, Complex.ofReal_eq_zero]
  positivity

theorem star_c : star c = c := by
  unfold c
  rw [Complex.star_def, Complex.conj_ofReal]

theorem c_inv_sq : c⁻¹ * c⁻¹ * 2 = 1 := by
  rw [← c_mul_c, show c⁻¹ * c⁻¹ * (c * c) = (c⁻¹ * c) * (c⁻¹ * c) by ring,
    inv_mul_cancel₀ c_ne_zero, one_mul]

theorem two_c_inv : 2 * c⁻¹ * 2 = 2 * c := by
  have h : (2 * c⁻¹ * 2) * c = (2 * c) * c := by
    rw [show (2 * c⁻¹ * 2) * c = 2 * (c⁻¹ * c) * 2 by ring, inv_mul_cancel₀ c_ne_zero,
      show (2 * c) * c = 2 * (c * c) by ring, c_mul_c]
    ring
  exact mul_right_cancel₀ c_ne_zero h

theorem pX_mul_pX : pX * pX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pZ_mul_pZ : pZ * pZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pZ, Matrix.mul_apply, Fin.sum_univ_two]

/-- `X` and `Z` anticommute. -/
theorem pX_anticomm_pZ : pX * pZ + pZ * pX = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pX, pZ]

theorem pX_selfAdjoint : pXᴴ = pX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pX, Matrix.conjTranspose_apply]

theorem pZ_selfAdjoint : pZᴴ = pZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pZ, Matrix.conjTranspose_apply]

/-- Alice's first observable, `X ⊗ 1`. -/
noncomputable def A0 : M4 := pX ⊗ₖ 1
/-- Alice's second observable, `Z ⊗ 1`. -/
noncomputable def A1 : M4 := pZ ⊗ₖ 1
/-- Bob's first observable, `1 ⊗ (X + Z)/√2`. -/
noncomputable def B0 : M4 := c⁻¹ • ((1 : M2) ⊗ₖ (pX + pZ))
/-- Bob's second observable, `1 ⊗ (X − Z)/√2`. -/
noncomputable def B1 : M4 := c⁻¹ • ((1 : M2) ⊗ₖ (pX - pZ))

theorem kron_comm (A B : M2) :
    (A ⊗ₖ (1 : M2)) * ((1 : M2) ⊗ₖ B) = ((1 : M2) ⊗ₖ B) * (A ⊗ₖ (1 : M2)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, one_mul, mul_one]

theorem hA0_inv : A0 * A0 = 1 := by
  rw [A0, ← Matrix.mul_kronecker_mul, pX_mul_pX, one_mul, Matrix.one_kronecker_one]

theorem hA1_inv : A1 * A1 = 1 := by
  rw [A1, ← Matrix.mul_kronecker_mul, pZ_mul_pZ, one_mul, Matrix.one_kronecker_one]

theorem sumsq : (pX + pZ) * (pX + pZ) = (2 : ℂ) • 1 := by
  calc (pX + pZ) * (pX + pZ) = pX * pX + (pX * pZ + pZ * pX) + pZ * pZ := by noncomm_ring
    _ = (2 : ℂ) • 1 := by rw [pX_anticomm_pZ, pX_mul_pX, pZ_mul_pZ]; module

theorem diffsq : (pX - pZ) * (pX - pZ) = (2 : ℂ) • 1 := by
  calc (pX - pZ) * (pX - pZ) = pX * pX - (pX * pZ + pZ * pX) + pZ * pZ := by noncomm_ring
    _ = (2 : ℂ) • 1 := by rw [pX_anticomm_pZ, pX_mul_pX, pZ_mul_pZ]; module

theorem hB0_inv : B0 * B0 = 1 := by
  rw [B0, smul_mul_smul_comm, ← Matrix.mul_kronecker_mul, one_mul, sumsq,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, c_inv_sq]
  exact one_smul _ _

theorem hB1_inv : B1 * B1 = 1 := by
  rw [B1, smul_mul_smul_comm, ← Matrix.mul_kronecker_mul, one_mul, diffsq,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, c_inv_sq]
  exact one_smul _ _

theorem hsA0 : IsSelfAdjoint A0 := by
  show star A0 = A0
  rw [A0, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, pX_selfAdjoint,
    Matrix.conjTranspose_one]

theorem hsA1 : IsSelfAdjoint A1 := by
  show star A1 = A1
  rw [A1, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, pZ_selfAdjoint,
    Matrix.conjTranspose_one]

theorem hsB0 : IsSelfAdjoint B0 := by
  show star B0 = B0
  rw [B0, star_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_add, pX_selfAdjoint, pZ_selfAdjoint, Matrix.conjTranspose_one,
    star_inv₀, star_c]

theorem hsB1 : IsSelfAdjoint B1 := by
  show star B1 = B1
  rw [B1, star_smul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_sub, pX_selfAdjoint, pZ_selfAdjoint, Matrix.conjTranspose_one,
    star_inv₀, star_c]

theorem h00 : A0 * B0 = B0 * A0 := by
  rw [A0, B0, mul_smul_comm, smul_mul_assoc, kron_comm]

theorem h01 : A0 * B1 = B1 * A0 := by
  rw [A0, B1, mul_smul_comm, smul_mul_assoc, kron_comm]

theorem h10 : A1 * B0 = B0 * A1 := by
  rw [A1, B0, mul_smul_comm, smul_mul_assoc, kron_comm]

theorem h11 : A1 * B1 = B1 * A1 := by
  rw [A1, B1, mul_smul_comm, smul_mul_assoc, kron_comm]

/-- The Bell state `(|00⟩ + |11⟩)/√2` as a plain function. -/
noncomputable def bellFun : Qubit2 → ℂ := fun p => if p.1 = p.2 then c⁻¹ else 0

/-- The Bell state as a vector of `EuclideanSpace ℂ Qubit2`. -/
noncomputable def bell : EuclideanSpace ℂ Qubit2 := toLp 2 bellFun

theorem norm_bell : ‖bell‖ = 1 := by
  rw [bell, EuclideanSpace.norm_eq]
  have hc : ‖c⁻¹‖ = (Real.sqrt 2)⁻¹ := by
    rw [norm_inv]
    unfold c
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [show ∑ i : Qubit2, ‖(toLp 2 bellFun : EuclideanSpace ℂ Qubit2) i‖ ^ 2
      = ∑ i : Qubit2, ‖bellFun i‖ ^ 2 from rfl]
  rw [Fintype.sum_prod_type]
  simp only [bellFun, Fin.sum_univ_two]
  norm_num [hc]

/-- The vector state `x ↦ Re⟨ψ, x ψ⟩` of the Bell state. -/
noncomputable def phi : M4 → ℝ := fun x => RCLike.re (inner ℂ bell (toLp 2 (x *ᵥ bellFun)))

theorem phi_le_norm (x : M4) : phi x ≤ ‖x‖ := by
  have h1 : phi x ≤ ‖bell‖ * ‖(toLp 2 (x *ᵥ bellFun) : EuclideanSpace ℂ Qubit2)‖ :=
    re_inner_le_norm _ _
  have h2 : ‖(toLp 2 (x *ᵥ bellFun) : EuclideanSpace ℂ Qubit2)‖ ≤ ‖x‖ * ‖bell‖ := by
    simpa [bell] using Matrix.l2_opNorm_mulVec x bell
  calc phi x ≤ ‖bell‖ * ‖(toLp 2 (x *ᵥ bellFun) : EuclideanSpace ℂ Qubit2)‖ := h1
    _ ≤ ‖bell‖ * (‖x‖ * ‖bell‖) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖x‖ := by rw [norm_bell]; ring

/-- The CHSH operator of the optimal strategy collapses to `√2·(X⊗X + Z⊗Z)`. -/
theorem chsh_matrix :
    chshOp A0 A1 B0 B1 = (2 * c⁻¹) • (pX ⊗ₖ pX + pZ ⊗ₖ pZ) := by
  have e00 : A0 * B0 = c⁻¹ • (pX ⊗ₖ (pX + pZ)) := by
    rw [A0, B0, mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have e01 : A0 * B1 = c⁻¹ • (pX ⊗ₖ (pX - pZ)) := by
    rw [A0, B1, mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have e10 : A1 * B0 = c⁻¹ • (pZ ⊗ₖ (pX + pZ)) := by
    rw [A1, B0, mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have e11 : A1 * B1 = c⁻¹ • (pZ ⊗ₖ (pX - pZ)) := by
    rw [A1, B1, mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  change A0 * B0 + A0 * B1 + A1 * B0 - A1 * B1 = _
  rw [e00, e01, e10, e11,
    Matrix.kronecker_add, kronecker_sub, Matrix.kronecker_add, kronecker_sub]
  module

theorem XX_mulVec : (pX ⊗ₖ pX) *ᵥ bellFun = bellFun := by
  funext p
  obtain ⟨i, k⟩ := p
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, pX, bellFun]

theorem ZZ_mulVec : (pZ ⊗ₖ pZ) *ᵥ bellFun = bellFun := by
  funext p
  obtain ⟨i, k⟩ := p
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply, pZ, bellFun]

theorem chsh_mulVec : (chshOp A0 A1 B0 B1) *ᵥ bellFun = (2 * c) • bellFun := by
  rw [chsh_matrix, Matrix.smul_mulVec, Matrix.add_mulVec, XX_mulVec, ZZ_mulVec]
  rw [(two_smul ℂ bellFun).symm, smul_smul, two_c_inv]

/-- **The optimal CHSH expectation is exactly `2√2`.** -/
theorem phi_chsh : phi (chshOp A0 A1 B0 B1) = 2 * Real.sqrt 2 := by
  unfold phi
  rw [chsh_mulVec]
  rw [show (toLp 2 ((2 * c) • bellFun) : EuclideanSpace ℂ Qubit2) = (2 * c) • bell from rfl,
    inner_smul_right, inner_self_eq_norm_sq_to_K, norm_bell]
  unfold c
  norm_num

/-- **Tsirelson's optimal CHSH realization** (Tsirelson 1980): the Pauli strategy
on `ℂ² ⊗ ℂ²` in the Bell state achieves the CHSH value `2√2` exactly. -/
noncomputable def realization : CHSHRealization (2 * Real.sqrt 2) where
  E := M4
  cstar := Matrix.instCStarAlgebra
  ntriv := inferInstance
  A₀ := A0
  A₁ := A1
  B₀ := B0
  B₁ := B1
  hsA₀ := hsA0
  hsA₁ := hsA1
  hsB₀ := hsB0
  hsB₁ := hsB1
  hA₀ := hA0_inv
  hA₁ := hA1_inv
  hB₀ := hB0_inv
  hB₁ := hB1_inv
  h00 := h00
  h01 := h01
  h10 := h10
  h11 := h11
  φ := phi
  φ_le_norm := phi_le_norm
  realizes := phi_chsh.symm

end TsirelsonOptimal

end TsirelsonOptimal

/-- `2 < 2√2`: the optimal quantum CHSH correlator strictly beats the classical bound `2`. -/
theorem two_lt_two_mul_sqrt_two : (2 : ℝ) < 2 * Real.sqrt 2 := by
  have h : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Quadratic forms and Tsirelson's bound for commuting contractions -/

section QuadForm

variable {n : Type*} [Fintype n]

/-- The quadratic form `⟨ψ, M ψ⟩` of a square matrix in a vector. -/
noncomputable def quadForm (ψ : n → ℂ) (M : Matrix n n ℂ) : ℂ :=
  star ψ ⬝ᵥ (M *ᵥ ψ)

theorem quadForm_add (ψ : n → ℂ) (M N : Matrix n n ℂ) :
    quadForm ψ (M + N) = quadForm ψ M + quadForm ψ N := by
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add]

theorem quadForm_sub (ψ : n → ℂ) (M N : Matrix n n ℂ) :
    quadForm ψ (M - N) = quadForm ψ M - quadForm ψ N := by
  simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]

theorem quadForm_neg (ψ : n → ℂ) (M : Matrix n n ℂ) :
    quadForm ψ (-M) = -quadForm ψ M := by
  simp only [quadForm, Matrix.neg_mulVec, dotProduct_neg]

theorem quadForm_smul (ψ : n → ℂ) (α : ℂ) (M : Matrix n n ℂ) :
    quadForm ψ (α • M) = α * quadForm ψ M := by
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem quadForm_zero (ψ : n → ℂ) : quadForm ψ 0 = 0 := by
  simp only [quadForm, Matrix.zero_mulVec, dotProduct_zero]

theorem quadForm_sum {ι : Type*} (ψ : n → ℂ) (s : Finset ι) (M : ι → Matrix n n ℂ) :
    quadForm ψ (∑ i ∈ s, M i) = ∑ i ∈ s, quadForm ψ (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, quadForm_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, quadForm_add, ih]

/-- The quadratic form of the identity is the squared norm of the vector. -/
theorem quadForm_one [DecidableEq n] (ψ : n → ℂ) :
    quadForm ψ 1 = ((∑ i, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [quadForm, Matrix.one_mulVec, dotProduct, Pi.star_apply, RCLike.star_def]
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- A positive semidefinite matrix has a nonnegative quadratic form. -/
theorem quadForm_re_nonneg {M : Matrix n n ℂ} (hM : M.PosSemidef) (ψ : n → ℂ) :
    0 ≤ (quadForm ψ M).re :=
  hM.re_dotProduct_nonneg ψ

/-- Reindexing a matrix along an equivalence reindexes the vector of its quadratic form. -/
theorem quadForm_submatrix_equiv {m : Type*} [Fintype m] (e : m ≃ n) (ψ : n → ℂ)
    (M : Matrix m m ℂ) :
    quadForm ψ (M.submatrix e.symm e.symm) = quadForm (ψ ∘ e) M := by
  simp only [quadForm, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Pi.star_apply,
    Function.comp_apply]
  have hin : ∀ p : m, ∑ k, M p (e.symm k) * ψ k = ∑ p', M p p' * ψ (e p') := fun p =>
    (Fintype.sum_equiv e (fun p' => M p p' * ψ (e p')) (fun k => M p (e.symm k) * ψ k)
      fun p' => by simp only [Equiv.symm_apply_apply]).symm
  exact (Fintype.sum_equiv e (fun p => star (ψ (e p)) * ∑ p', M p p' * ψ (e p'))
    (fun i => star (ψ i) * ∑ k, M (e.symm i) (e.symm k) * ψ k)
    fun p => by simp only [Equiv.symm_apply_apply, hin]).symm

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- The product of two commuting positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_mul_of_commute [DecidableEq n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : A * B = B * A) : (A * B).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (Commute.mul_nonneg hA.nonneg hB.nonneg h)

/-- **Sum-of-squares certificate for Tsirelson's bound.**  With `c² = 2` and Alice's
matrices commuting with Bob's, `8 − 2c·C` is a sum of two squares plus twice the four
defects `1 − X²`. -/
theorem chsh_sos_identity [DecidableEq n] (A₀ A₁ B₀ B₁ : Matrix n n ℂ) (c : ℂ)
    (hc : c * c = 2)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) :
    (c • A₀ - (B₀ + B₁)) * (c • A₀ - (B₀ + B₁))
        + (c • A₁ - (B₀ - B₁)) * (c • A₁ - (B₀ - B₁))
        + (((1 - A₀ * A₀) + (1 - A₁ * A₁) + ((1 - B₀ * B₀) + (1 - B₁ * B₁)))
          + ((1 - A₀ * A₀) + (1 - A₁ * A₁) + ((1 - B₀ * B₀) + (1 - B₁ * B₁))))
      = (8 : ℂ) • (1 : Matrix n n ℂ)
          - (2 * c) • (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by
  simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_sub, smul_add, ← h00, ← h01, ← h10, ← h11, hc]
  module

/-- **Tsirelson's bound for commuting contractions.**  If `A₀, A₁, B₀, B₁` are Hermitian
matrices with `X² ≤ 1` and each `A_x` commutes with each `B_y`, then the CHSH operator
`C = A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁` satisfies `⟨ψ, C ψ⟩ ≤ 2√2 · ‖ψ‖²` for every vector `ψ`. -/
theorem tsirelson_quadForm_le [DecidableEq n] (A₀ A₁ B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀ᴴ = A₀) (hA₁ : A₁ᴴ = A₁) (hB₀ : B₀ᴴ = B₀) (hB₁ : B₁ᴴ = B₁)
    (cA₀ : (1 - A₀ * A₀).PosSemidef) (cA₁ : (1 - A₁ * A₁).PosSemidef)
    (cB₀ : (1 - B₀ * B₀).PosSemidef) (cB₁ : (1 - B₁ * B₁).PosSemidef)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) (ψ : n → ℂ) :
    (quadForm ψ (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).re
      ≤ 2 * Real.sqrt 2 * ∑ i, ‖ψ i‖ ^ 2 := by
  have hY : ∀ A P : Matrix n n ℂ, Aᴴ = A → Pᴴ = P →
      ((TsirelsonOptimal.c • A - P) * (TsirelsonOptimal.c • A - P)).PosSemidef := by
    intro A P hA hP
    have hH : (TsirelsonOptimal.c • A - P)ᴴ = TsirelsonOptimal.c • A - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA, hP, TsirelsonOptimal.star_c]
    have h := Matrix.posSemidef_conjTranspose_mul_self (TsirelsonOptimal.c • A - P)
    rwa [hH] at h
  have hP : (B₀ + B₁)ᴴ = B₀ + B₁ := by rw [Matrix.conjTranspose_add, hB₀, hB₁]
  have hM : (B₀ - B₁)ᴴ = B₀ - B₁ := by rw [Matrix.conjTranspose_sub, hB₀, hB₁]
  have hW := (cA₀.add cA₁).add (cB₀.add cB₁)
  have key := quadForm_re_nonneg (((hY A₀ _ hA₀ hP).add (hY A₁ _ hA₁ hM)).add (hW.add hW)) ψ
  have h8 : (8 : ℂ) = ((8 : ℝ) : ℂ) := by norm_num
  have h2 : 2 * TsirelsonOptimal.c = ((2 * Real.sqrt 2 : ℝ) : ℂ) := by
    unfold TsirelsonOptimal.c
    push_cast
    ring
  rw [chsh_sos_identity A₀ A₁ B₀ B₁ _ TsirelsonOptimal.c_mul_c h00 h01 h10 h11, quadForm_sub,
    quadForm_smul, quadForm_smul, quadForm_one, h8, h2, Complex.sub_re] at key
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at key
  have hs0 : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  set q := (quadForm ψ (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).re
  set N := ∑ i, ‖ψ i‖ ^ 2
  have hmul : Real.sqrt 2 * (2 * Real.sqrt 2 * q) ≤ Real.sqrt 2 * (8 * N) :=
    mul_le_mul_of_nonneg_left (by linarith) hs0
  have he : Real.sqrt 2 * (2 * Real.sqrt 2 * q) = 4 * q := by
    rw [show Real.sqrt 2 * (2 * Real.sqrt 2 * q) = 2 * (Real.sqrt 2 * Real.sqrt 2) * q by ring,
      hs]
    ring
  rw [he] at hmul
  linarith

/-- **Two-sided Tsirelson bound for commuting contractions**:
`|⟨ψ, C ψ⟩| ≤ 2√2 · ‖ψ‖²`. -/
theorem tsirelson_abs_quadForm_le [DecidableEq n] (A₀ A₁ B₀ B₁ : Matrix n n ℂ)
    (hA₀ : A₀ᴴ = A₀) (hA₁ : A₁ᴴ = A₁) (hB₀ : B₀ᴴ = B₀) (hB₁ : B₁ᴴ = B₁)
    (cA₀ : (1 - A₀ * A₀).PosSemidef) (cA₁ : (1 - A₁ * A₁).PosSemidef)
    (cB₀ : (1 - B₀ * B₀).PosSemidef) (cB₁ : (1 - B₁ * B₁).PosSemidef)
    (h00 : A₀ * B₀ = B₀ * A₀) (h01 : A₀ * B₁ = B₁ * A₀)
    (h10 : A₁ * B₀ = B₀ * A₁) (h11 : A₁ * B₁ = B₁ * A₁) (ψ : n → ℂ) :
    |(quadForm ψ (A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁)).re|
      ≤ 2 * Real.sqrt 2 * ∑ i, ‖ψ i‖ ^ 2 := by
  have hup := tsirelson_quadForm_le A₀ A₁ B₀ B₁ hA₀ hA₁ hB₀ hB₁ cA₀ cA₁ cB₀ cB₁
    h00 h01 h10 h11 ψ
  have hlo := tsirelson_quadForm_le (-A₀) (-A₁) B₀ B₁
    (by rw [Matrix.conjTranspose_neg, hA₀]) (by rw [Matrix.conjTranspose_neg, hA₁]) hB₀ hB₁
    (by rwa [neg_mul_neg]) (by rwa [neg_mul_neg]) cB₀ cB₁
    (by rw [neg_mul, mul_neg, h00]) (by rw [neg_mul, mul_neg, h01])
    (by rw [neg_mul, mul_neg, h10]) (by rw [neg_mul, mul_neg, h11]) ψ
  have hneg : -A₀ * B₀ + -A₀ * B₁ + -A₁ * B₀ - -A₁ * B₁
      = -(A₀ * B₀ + A₀ * B₁ + A₁ * B₀ - A₁ * B₁) := by
    simp only [neg_mul]
    abel
  rw [hneg, quadForm_neg, Complex.neg_re] at hlo
  rw [abs_le]
  exact ⟨by linarith, hup⟩

end QuadForm

/-! ## 1. Non-local games as a structure

A two-player one-round non-local game is parametrized by

* a *question set* `V` (we use the vertex set of an underlying graph),
* an *answer set* `O`,
* a *verifier predicate* `verifier : V × V → O × O → Bool` that decides
  whether the pair of answers is winning for the pair of questions.
-/

/-- A 2-player non-local game with question alphabet `V` and answer
alphabet `O`, defined by a Boolean verifier under the uniform distribution on `V × V`. -/
structure NonLocalGame (V O : Type*) [Fintype V] [Fintype O] where
  /-- Winning predicate: `true` iff `(a, b)` is accepted for `(v, w)`. -/
  verifier : V × V → O × O → Bool

namespace NonLocalGame

variable {V O : Type*} [Fintype V] [Fintype O]

/-! ### Classical (deterministic / random) strategies -/

/-- A *deterministic* classical strategy: each player has a function `V → O`. -/
structure ClassicalStrategy (V O : Type*) where
  alice : V → O
  bob   : V → O

/-- Fintype instance on classical strategies with finite question/answer alphabets. -/
instance instFintypeClassicalStrategy {V O : Type*} [Fintype V] [Fintype O]
    [DecidableEq V] : Fintype (ClassicalStrategy V O) :=
  Fintype.ofEquiv ((V → O) × (V → O))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun σ => (σ.alice, σ.bob)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The winning probability of a classical (deterministic) strategy
under the uniform question distribution. -/
noncomputable def classicalWin (G : NonLocalGame V O)
    (σ : ClassicalStrategy V O) : ℝ :=
  ((Finset.univ.filter (fun p : V × V =>
      G.verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ)
    / ((Fintype.card V : ℝ) * (Fintype.card V : ℝ))

/-- The **classical value** of a non-local game: the supremum of the
winning probability over deterministic classical strategies. -/
noncomputable def ClassicalValue (G : NonLocalGame V O) : ℝ :=
  ⨆ σ : ClassicalStrategy V O, classicalWin G σ

/-! ### Tsirelson / tensor-product quantum strategies -/

/-- A POVM on `Fin n`: a family of Hermitian PSD matrices summing to `1`. -/
structure POVM (n : ℕ) (O : Type*) [Fintype O] where
  effect : O → Matrix (Fin n) (Fin n) ℂ
  herm : ∀ a, (effect a).IsHermitian
  posSemidef : ∀ a, (effect a).PosSemidef
  sum_eq_one : ∑ a, effect a = 1

/-- A Tsirelson-quantum (a.k.a. `q`-correlation) strategy: shared unit state
on `Fin (n_A * n_B)`, local POVMs indexed by `V` for each player. -/
structure QuantumStrategy (V O : Type*) [Fintype V] [Fintype O] where
  nA : ℕ
  nB : ℕ
  /-- Shared state as a unit vector in `ℂ^{n_A * n_B}`. -/
  state : Fin (nA * nB) → ℂ
  state_unit : ∑ i, ‖state i‖ ^ 2 = 1
  alicePOVM : V → POVM nA O
  bobPOVM   : V → POVM nB O

/-- The Tsirelson correlation `⟨ψ| E_v^a ⊗ F_w^b |ψ⟩` produced by a quantum strategy. -/
noncomputable def QuantumStrategy.correlation
    (S : QuantumStrategy V O) (v w : V) (a b : O) : ℝ :=
  ((∑ i : Fin S.nA, ∑ j : Fin S.nB, ∑ i' : Fin S.nA, ∑ j' : Fin S.nB,
      (starRingEnd ℂ) (S.state (finProdFinEquiv (i, j)))
        * ((S.alicePOVM v).effect a i i')
        * ((S.bobPOVM w).effect b j j')
        * (S.state (finProdFinEquiv (i', j')))).re)

/-- The shared state of a quantum strategy as a vector on the product index. -/
def QuantumStrategy.psi (S : QuantumStrategy V O) : Fin S.nA × Fin S.nB → ℂ :=
  S.state ∘ finProdFinEquiv

theorem QuantumStrategy.sum_norm_psi (S : QuantumStrategy V O) :
    ∑ p, ‖S.psi p‖ ^ 2 = 1 := by
  rw [← S.state_unit]
  exact Equiv.sum_comp finProdFinEquiv (fun k => ‖S.state k‖ ^ 2)

/-- A Tsirelson correlation is the quadratic form of `E_v^a ⊗ F_w^b` in the shared state. -/
theorem QuantumStrategy.correlation_eq_quadForm
    (S : QuantumStrategy V O) (v w : V) (a b : O) :
    S.correlation v w a b
      = (quadForm S.psi ((S.alicePOVM v).effect a ⊗ₖ (S.bobPOVM w).effect b)).re := by
  unfold QuantumStrategy.correlation quadForm
  congr 1
  simp only [dotProduct, Matrix.mulVec]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [Matrix.kroneckerMap_apply, Pi.star_apply, RCLike.star_def, QuantumStrategy.psi,
    Function.comp_apply]
  ring

/-- Every Tsirelson correlation is nonnegative (`E_v^a ⊗ F_w^b` is PSD). -/
theorem QuantumStrategy.correlation_nonneg
    (S : QuantumStrategy V O) (v w : V) (a b : O) :
    0 ≤ S.correlation v w a b := by
  rw [S.correlation_eq_quadForm]
  exact quadForm_re_nonneg
    (((S.alicePOVM v).posSemidef a).kronecker ((S.bobPOVM w).posSemidef b)) _

/-- For any question pair `(v, w)`, the Tsirelson correlations over `O × O` sum to `1`. -/
theorem QuantumStrategy.sum_correlation_eq_one
    (S : QuantumStrategy V O) (v w : V) :
    (∑ q : O × O, S.correlation v w q.1 q.2) = 1 := by
  unfold QuantumStrategy.correlation
  rw [← Complex.re_sum]
  let ψ : Fin S.nA × Fin S.nB → ℂ := fun p => S.state (finProdFinEquiv p)
  have hpack : ∀ q : O × O,
      (∑ i : Fin S.nA, ∑ j : Fin S.nB, ∑ i' : Fin S.nA, ∑ j' : Fin S.nB,
        (starRingEnd ℂ) (S.state (finProdFinEquiv (i, j)))
          * ((S.alicePOVM v).effect q.1 i i')
          * ((S.bobPOVM w).effect q.2 j j')
          * (S.state (finProdFinEquiv (i', j'))))
        = ∑ p : Fin S.nA × Fin S.nB, ∑ p' : Fin S.nA × Fin S.nB,
            (starRingEnd ℂ) (ψ p) * ψ p' *
              ((S.alicePOVM v).effect q.1 p.1 p'.1 * (S.bobPOVM w).effect q.2 p.2 p'.2) := by
    intro q
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i' _ => ?_
    refine Finset.sum_congr rfl fun j' _ => ?_
    dsimp only [ψ]
    ring
  simp_rw [hpack]
  have hswap1 : (∑ q : O × O, ∑ p : Fin S.nA × Fin S.nB, ∑ p' : Fin S.nA × Fin S.nB,
        (starRingEnd ℂ) (ψ p) * ψ p' *
          ((S.alicePOVM v).effect q.1 p.1 p'.1 * (S.bobPOVM w).effect q.2 p.2 p'.2))
      = ∑ p : Fin S.nA × Fin S.nB, ∑ p' : Fin S.nA × Fin S.nB, ∑ q : O × O,
          (starRingEnd ℂ) (ψ p) * ψ p' *
            ((S.alicePOVM v).effect q.1 p.1 p'.1 * (S.bobPOVM w).effect q.2 p.2 p'.2) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    exact Finset.sum_comm
  rw [hswap1]
  have hinner_q : ∀ p p' : Fin S.nA × Fin S.nB,
      (∑ q : O × O, (starRingEnd ℂ) (ψ p) * ψ p' *
        ((S.alicePOVM v).effect q.1 p.1 p'.1 * (S.bobPOVM w).effect q.2 p.2 p'.2))
        = if p = p' then (starRingEnd ℂ) (ψ p) * ψ p else 0 := by
    intro p p'
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hE : (∑ a : O, (S.alicePOVM v).effect a p.1 p'.1) =
        (1 : Matrix (Fin S.nA) (Fin S.nA) ℂ) p.1 p'.1 := by
      rw [← Matrix.sum_apply, (S.alicePOVM v).sum_eq_one]
    have hF : (∑ b : O, (S.bobPOVM w).effect b p.2 p'.2) =
        (1 : Matrix (Fin S.nB) (Fin S.nB) ℂ) p.2 p'.2 := by
      rw [← Matrix.sum_apply, (S.bobPOVM w).sum_eq_one]
    rw [hE, hF]
    simp only [Matrix.one_apply]
    by_cases h1 : p.1 = p'.1
    · by_cases h2 : p.2 = p'.2
      · have hp : p = p' := Prod.ext h1 h2
        subst hp; simp
      · have hp : p ≠ p' := fun h => h2 (congrArg Prod.snd h)
        simp [h1, h2, hp]
    · have hp : p ≠ p' := fun h => h1 (congrArg Prod.fst h)
      simp [h1, hp]
  simp_rw [hinner_q]
  have hdiag : ∀ p : Fin S.nA × Fin S.nB,
      (∑ p' : Fin S.nA × Fin S.nB, if p = p' then (starRingEnd ℂ) (ψ p) * ψ p else 0)
        = (starRingEnd ℂ) (ψ p) * ψ p := by
    intro p
    rw [Finset.sum_ite_eq Finset.univ p (fun _ => (starRingEnd ℂ) (ψ p) * ψ p)]
    simp
  simp_rw [hdiag]
  rw [Complex.re_sum]
  have hnorm : ∀ p : Fin S.nA × Fin S.nB,
      ((starRingEnd ℂ) (ψ p) * ψ p).re = ‖S.state (finProdFinEquiv p)‖ ^ 2 := by
    intro p
    dsimp only [ψ]
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm]
  rw [Equiv.sum_comp finProdFinEquiv (fun k => ‖S.state k‖ ^ 2)]
  exact S.state_unit

/-- The winning probability of a Tsirelson-quantum strategy. -/
noncomputable def quantumWin (G : NonLocalGame V O) (S : QuantumStrategy V O) :
    ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) *
    ∑ p : V × V, ∑ q : O × O,
      if G.verifier p q then S.correlation p.1 p.2 q.1 q.2 else 0

/-- A uniformly averaged verifier-weighted sum of nonnegative correlations that sum to `1`
on every question pair is at most `1`. -/
private theorem win_le_one_aux (G : NonLocalGame V O) (corr : V → V → O → O → ℝ)
    (hnn : ∀ v w a b, 0 ≤ corr v w a b)
    (hsum : ∀ v w, ∑ q : O × O, corr v w q.1 q.2 = 1) :
    (1 / ((Fintype.card V : ℝ) ^ 2)) *
      ∑ p : V × V, ∑ q : O × O,
        (if G.verifier p q then corr p.1 p.2 q.1 q.2 else 0) ≤ 1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · have hcard : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : 0 < Fintype.card V := Fintype.card_pos
      positivity
    have hper_p : ∀ p : V × V,
        (∑ q : O × O, if G.verifier p q then corr p.1 p.2 q.1 q.2 else 0) ≤ 1 := by
      intro p
      calc (∑ q : O × O, if G.verifier p q then corr p.1 p.2 q.1 q.2 else 0)
          ≤ ∑ q : O × O, corr p.1 p.2 q.1 q.2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            by_cases hv : G.verifier p q
            · simp [hv]
            · simp [hv, hnn p.1 p.2 q.1 q.2]
        _ = 1 := hsum p.1 p.2
    have hsum_le : (∑ p : V × V, ∑ q : O × O,
        if G.verifier p q then corr p.1 p.2 q.1 q.2 else 0)
          ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc _ ≤ ∑ _p : V × V, (1 : ℝ) := Finset.sum_le_sum fun p _ => hper_p p
        _ = (Fintype.card V : ℝ) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_prod, sq]
    calc (1 / (Fintype.card V : ℝ) ^ 2) * _
        ≤ (1 / (Fintype.card V : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hcard)

/-- A uniformly averaged verifier-weighted sum of nonnegative correlations is nonnegative. -/
private theorem win_nonneg_aux (G : NonLocalGame V O) (corr : V → V → O → O → ℝ)
    (hnn : ∀ v w a b, 0 ≤ corr v w a b) :
    0 ≤ (1 / ((Fintype.card V : ℝ) ^ 2)) *
      ∑ p : V × V, ∑ q : O × O,
        (if G.verifier p q then corr p.1 p.2 q.1 q.2 else 0) := by
  refine mul_nonneg (by positivity) ?_
  refine Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => ?_
  split_ifs
  · exact hnn _ _ _ _
  · exact le_rfl

/-- Every quantum winning probability is at most `1`. -/
theorem quantumWin_le_one (G : NonLocalGame V O) (S : QuantumStrategy V O) :
    quantumWin G S ≤ 1 :=
  win_le_one_aux G S.correlation S.correlation_nonneg S.sum_correlation_eq_one

/-- Enlarging the set of accepted answers can only increase the winning probability. -/
theorem quantumWin_mono {G₁ G₂ : NonLocalGame V O}
    (h : ∀ p q, G₁.verifier p q = true → G₂.verifier p q = true) (S : QuantumStrategy V O) :
    quantumWin G₁ S ≤ quantumWin G₂ S := by
  unfold quantumWin
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
  by_cases h1 : G₁.verifier p q = true
  · simp [h1, h p q h1]
  · by_cases h2 : G₂.verifier p q = true
    · simp [h1, h2, S.correlation_nonneg p.1 p.2 q.1 q.2]
    · simp [h1, h2]

/-- The range of `quantumWin G` is bounded above by `1`. -/
theorem quantumWin_bddAbove (G : NonLocalGame V O) :
    BddAbove (Set.range (quantumWin G)) :=
  ⟨1, by rintro _ ⟨S, rfl⟩; exact quantumWin_le_one G S⟩

/-- The **quantum value** (Tsirelson, tensor-product) of a non-local game. -/
noncomputable def QuantumValue (G : NonLocalGame V O) : ℝ :=
  ⨆ S : QuantumStrategy V O, quantumWin G S

/-- The quantum value of a game is at most `1`. -/
theorem QuantumValue_le_one (G : NonLocalGame V O) : QuantumValue G ≤ 1 := by
  rcases isEmpty_or_nonempty (QuantumStrategy V O) with h | h
  · simp [QuantumValue]
  · exact ciSup_le (quantumWin_le_one G)

/-- Enlarging the set of accepted answers can only increase the quantum value. -/
theorem QuantumValue_mono {G₁ G₂ : NonLocalGame V O}
    (h : ∀ p q, G₁.verifier p q = true → G₂.verifier p q = true) :
    QuantumValue G₁ ≤ QuantumValue G₂ :=
  ciSup_mono (quantumWin_bddAbove G₂) (quantumWin_mono h)

/-! ### Commuting-operator value -/

/-- A commuting-operator strategy: single Hilbert space of dimension `n`,
shared state, POVMs for both players whose effects pairwise commute. -/
structure CommutingOperatorStrategy (V O : Type*) [Fintype V] [Fintype O] where
  n : ℕ
  state : Fin n → ℂ
  state_unit : ∑ i, ‖state i‖ ^ 2 = 1
  alicePOVM : V → POVM n O
  bobPOVM   : V → POVM n O
  commute : ∀ v w a b,
    (alicePOVM v).effect a * (bobPOVM w).effect b
      = (bobPOVM w).effect b * (alicePOVM v).effect a

/-- The correlation produced by a commuting-operator strategy. -/
noncomputable def CommutingOperatorStrategy.correlation
    (S : CommutingOperatorStrategy V O) (v w : V) (a b : O) : ℝ :=
  ((∑ i : Fin S.n, ∑ j : Fin S.n, ∑ k : Fin S.n,
      (starRingEnd ℂ) (S.state i)
        * ((S.alicePOVM v).effect a i j)
        * ((S.bobPOVM w).effect b j k)
        * (S.state k)).re)

/-- The winning probability of a commuting-operator strategy. -/
noncomputable def commutingWin (G : NonLocalGame V O)
    (S : CommutingOperatorStrategy V O) : ℝ :=
  (1 / ((Fintype.card V : ℝ) ^ 2)) *
    ∑ p : V × V, ∑ q : O × O,
      if G.verifier p q then S.correlation p.1 p.2 q.1 q.2 else 0

/-- The **commuting-operator value** `ω^{co}` of a non-local game. -/
noncomputable def CommutingOperatorValue (G : NonLocalGame V O) : ℝ :=
  ⨆ S : CommutingOperatorStrategy V O, commutingWin G S

/-- A commuting-operator correlation is the quadratic form of `E_v^a · F_w^b` in the state. -/
theorem CommutingOperatorStrategy.correlation_eq_quadForm
    (T : CommutingOperatorStrategy V O) (v w : V) (a b : O) :
    T.correlation v w a b
      = (quadForm T.state ((T.alicePOVM v).effect a * (T.bobPOVM w).effect b)).re := by
  unfold CommutingOperatorStrategy.correlation quadForm
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Pi.star_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Every commuting-operator correlation is nonnegative: the product of two commuting
positive semidefinite effects is positive semidefinite. -/
theorem CommutingOperatorStrategy.correlation_nonneg
    (T : CommutingOperatorStrategy V O) (v w : V) (a b : O) :
    0 ≤ T.correlation v w a b := by
  rw [T.correlation_eq_quadForm]
  exact quadForm_re_nonneg
    (posSemidef_mul_of_commute ((T.alicePOVM v).posSemidef a) ((T.bobPOVM w).posSemidef b)
      (T.commute v w a b)) _

/-- For any question pair, the commuting-operator correlations over `O × O` sum to `1`. -/
theorem CommutingOperatorStrategy.sum_correlation_eq_one
    (T : CommutingOperatorStrategy V O) (v w : V) :
    (∑ q : O × O, T.correlation v w q.1 q.2) = 1 := by
  have hM : (∑ q : O × O, (T.alicePOVM v).effect q.1 * (T.bobPOVM w).effect q.2) = 1 := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum, (T.alicePOVM v).sum_eq_one, (T.bobPOVM w).sum_eq_one, one_mul]
  simp_rw [T.correlation_eq_quadForm]
  rw [← Complex.re_sum, ← quadForm_sum, hM, quadForm_one, Complex.ofReal_re]
  exact T.state_unit

/-- Every commuting-operator winning probability is at most `1`. -/
theorem commutingWin_le_one (G : NonLocalGame V O) (T : CommutingOperatorStrategy V O) :
    commutingWin G T ≤ 1 :=
  win_le_one_aux G T.correlation T.correlation_nonneg T.sum_correlation_eq_one

/-- Every commuting-operator winning probability is nonnegative. -/
theorem commutingWin_nonneg (G : NonLocalGame V O) (T : CommutingOperatorStrategy V O) :
    0 ≤ commutingWin G T :=
  win_nonneg_aux G T.correlation T.correlation_nonneg

/-- The range of `commutingWin G` is bounded above by `1`. -/
theorem commutingWin_bddAbove (G : NonLocalGame V O) :
    BddAbove (Set.range (commutingWin G)) :=
  ⟨1, by rintro _ ⟨T, rfl⟩; exact commutingWin_le_one G T⟩

/-- Alice's POVM `E^a` acting on the product space as `E^a ⊗ 1`. -/
noncomputable def POVM.liftLeft {nA : ℕ} (P : POVM nA O) (nB : ℕ) : POVM (nA * nB) O where
  effect a := (P.effect a ⊗ₖ (1 : Matrix (Fin nB) (Fin nB) ℂ)).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm
  herm a := ((P.posSemidef a).kronecker Matrix.PosSemidef.one).isHermitian.submatrix _
  posSemidef a := ((P.posSemidef a).kronecker Matrix.PosSemidef.one).submatrix _
  sum_eq_one := by
    have h : ∑ a, (P.effect a ⊗ₖ (1 : Matrix (Fin nB) (Fin nB) ℂ)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm
        = ((∑ a, P.effect a) ⊗ₖ (1 : Matrix (Fin nB) (Fin nB) ℂ)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Finset.sum_mul]
    rw [h, P.sum_eq_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- Bob's POVM `F^b` acting on the product space as `1 ⊗ F^b`. -/
noncomputable def POVM.liftRight {nB : ℕ} (P : POVM nB O) (nA : ℕ) : POVM (nA * nB) O where
  effect b := ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ P.effect b).submatrix
    finProdFinEquiv.symm finProdFinEquiv.symm
  herm b := (Matrix.PosSemidef.one.kronecker (P.posSemidef b)).isHermitian.submatrix _
  posSemidef b := (Matrix.PosSemidef.one.kronecker (P.posSemidef b)).submatrix _
  sum_eq_one := by
    have h : ∑ b, ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ P.effect b).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm
        = ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ (∑ b, P.effect b)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
        Finset.mul_sum]
    rw [h, P.sum_eq_one, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

/-- The lifted effects multiply to the reindexed Kronecker product `E^a ⊗ F^b`. -/
theorem POVM.liftLeft_mul_liftRight {nA nB : ℕ} (P : POVM nA O) (Q : POVM nB O) (a b : O) :
    (P.liftLeft nB).effect a * (Q.liftRight nA).effect b
      = (P.effect a ⊗ₖ Q.effect b).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  show (P.effect a ⊗ₖ (1 : Matrix (Fin nB) (Fin nB) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm
      * ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Q.effect b).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

theorem POVM.liftRight_mul_liftLeft {nA nB : ℕ} (P : POVM nA O) (Q : POVM nB O) (a b : O) :
    (Q.liftRight nA).effect b * (P.liftLeft nB).effect a
      = (P.effect a ⊗ₖ Q.effect b).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by
  show ((1 : Matrix (Fin nA) (Fin nA) ℂ) ⊗ₖ Q.effect b).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm
      * (P.effect a ⊗ₖ (1 : Matrix (Fin nB) (Fin nB) ℂ)).submatrix
        finProdFinEquiv.symm finProdFinEquiv.symm = _
  rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- **Tensor-product strategies are commuting-operator strategies**: on `ℂ^{n_A · n_B}`
Alice measures `E_v^a ⊗ 1` and Bob measures `1 ⊗ F_w^b`, in the same shared state. -/
noncomputable def QuantumStrategy.toCommuting (S : QuantumStrategy V O) :
    CommutingOperatorStrategy V O where
  n := S.nA * S.nB
  state := S.state
  state_unit := S.state_unit
  alicePOVM v := (S.alicePOVM v).liftLeft S.nB
  bobPOVM w := (S.bobPOVM w).liftRight S.nA
  commute v w a b := by
    rw [POVM.liftLeft_mul_liftRight, POVM.liftRight_mul_liftLeft]

/-- The commuting-operator strategy of a tensor-product strategy has the same correlations. -/
theorem QuantumStrategy.toCommuting_correlation
    (S : QuantumStrategy V O) (v w : V) (a b : O) :
    S.toCommuting.correlation v w a b = S.correlation v w a b := by
  rw [CommutingOperatorStrategy.correlation_eq_quadForm, S.correlation_eq_quadForm]
  show (quadForm S.state (((S.alicePOVM v).liftLeft S.nB).effect a
      * ((S.bobPOVM w).liftRight S.nA).effect b)).re = _
  rw [POVM.liftLeft_mul_liftRight, quadForm_submatrix_equiv]
  rfl

/-- The commuting-operator strategy of a tensor-product strategy wins with the same
probability. -/
theorem commutingWin_toCommuting (G : NonLocalGame V O) (S : QuantumStrategy V O) :
    commutingWin G S.toCommuting = quantumWin G S := by
  unfold commutingWin quantumWin
  simp only [S.toCommuting_correlation]

/-- **`ω^* ≤ ω^{co}`**: the tensor-product quantum value of a non-local game is at most its
commuting-operator value. -/
theorem QuantumValue_le_CommutingOperatorValue (G : NonLocalGame V O) :
    QuantumValue G ≤ CommutingOperatorValue G := by
  rcases isEmpty_or_nonempty (QuantumStrategy V O) with h | h
  · rw [QuantumValue, Real.iSup_of_isEmpty]
    exact Real.iSup_nonneg (commutingWin_nonneg G)
  · refine ciSup_le fun S => ?_
    rw [← commutingWin_toCommuting G S]
    exact le_ciSup (commutingWin_bddAbove G) S.toCommuting

/-- The 1-dimensional quantum strategy realizing a classical strategy: both
local Hilbert spaces are `Fin 1`, the shared state is `1`, and each local POVM
is the deterministic `0/1` matrix indicator `if a = alice v then 1 else 0`. -/
noncomputable def classicalToQuantum (σ : ClassicalStrategy V O) :
    QuantumStrategy V O := by
  classical
  exact
  { nA := 1
    nB := 1
    state := fun _ => 1
    state_unit := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp
    alicePOVM := fun v =>
      { effect := fun a => if a = σ.alice v then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
        herm := fun a => by
          by_cases ha : a = σ.alice v <;>
            simp [ha, Matrix.isHermitian_one]
        posSemidef := fun a => by
          by_cases ha : a = σ.alice v <;>
            simp [ha, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
        sum_eq_one := by
          rw [Finset.sum_ite_eq' Finset.univ (σ.alice v)
            (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))]
          simp }
    bobPOVM := fun w =>
      { effect := fun b => if b = σ.bob w then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0
        herm := fun b => by
          by_cases hb : b = σ.bob w <;>
            simp [hb, Matrix.isHermitian_one]
        posSemidef := fun b => by
          by_cases hb : b = σ.bob w <;>
            simp [hb, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
        sum_eq_one := by
          rw [Finset.sum_ite_eq' Finset.univ (σ.bob w)
            (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))]
          simp } }

/-- The correlation of the embedded classical strategy is the joint
indicator `⟦a = alice v ∧ b = bob w⟧`. -/
theorem classicalToQuantum_correlation [DecidableEq O]
    (σ : ClassicalStrategy V O) (v w : V) (a b : O) :
    (classicalToQuantum σ).correlation v w a b
      = if a = σ.alice v ∧ b = σ.bob w then 1 else 0 := by
  unfold QuantumStrategy.correlation classicalToQuantum
  simp only [Fin.sum_univ_one]
  by_cases ha : a = σ.alice v <;> by_cases hb : b = σ.bob w <;>
    simp [ha, hb]

/-- The win of the embedded classical strategy equals the classical win. -/
theorem quantumWin_classicalToQuantum (G : NonLocalGame V O)
    (σ : ClassicalStrategy V O) :
    quantumWin G (classicalToQuantum σ) = classicalWin G σ := by
  classical
  unfold quantumWin classicalWin
  have hinner : ∀ p : V × V,
      (∑ q : O × O, if G.verifier p q
          then (classicalToQuantum σ).correlation p.1 p.2 q.1 q.2 else 0)
        = (if G.verifier p (σ.alice p.1, σ.bob p.2) then (1 : ℝ) else 0) := by
    intro p
    have hstep : (∑ q : O × O, if G.verifier p q
            then (classicalToQuantum σ).correlation p.1 p.2 q.1 q.2 else 0)
        = ∑ q : O × O, if q = (σ.alice p.1, σ.bob p.2)
            then (if G.verifier p q then (1 : ℝ) else 0) else 0 := by
      refine Finset.sum_congr rfl ?_
      intro q _
      rw [classicalToQuantum_correlation]
      by_cases hcond : q = (σ.alice p.1, σ.bob p.2)
      · subst hcond
        by_cases hv : G.verifier p (σ.alice p.1, σ.bob p.2) <;> simp [hv]
      · have hcond' : ¬ (q.1 = σ.alice p.1 ∧ q.2 = σ.bob p.2) := by
          rintro ⟨e1, e2⟩; exact hcond (Prod.ext e1 e2)
        simp [hcond, hcond']
    rw [hstep, Finset.sum_ite_eq' Finset.univ (σ.alice p.1, σ.bob p.2)]
    simp
  have hsum : (∑ p : V × V, ∑ q : O × O, if G.verifier p q
        then (classicalToQuantum σ).correlation p.1 p.2 q.1 q.2 else 0)
      = ((Finset.univ.filter (fun p : V × V =>
          G.verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ) := by
    simp_rw [hinner]
    rw [Finset.sum_boole]
  rw [hsum, sq]
  ring

/-- Classical strategies embed into quantum strategies, hence `ω(G) ≤ ω^*(G)`. -/
theorem ClassicalValue_le_QuantumValue (G : NonLocalGame V O) :
    ClassicalValue G ≤ QuantumValue G := by
  classical
  have hdom : ∀ σ : ClassicalStrategy V O,
      classicalWin G σ ≤ QuantumValue G := by
    intro σ
    rw [← quantumWin_classicalToQuantum G σ]
    exact le_ciSup (quantumWin_bddAbove G) (classicalToQuantum σ)
  by_cases hne : Nonempty (ClassicalStrategy V O)
  · exact ciSup_le hdom
  · rw [not_nonempty_iff] at hne
    simp only [ClassicalValue, Real.iSup_of_isEmpty]
    have hVO : IsEmpty (V → O) := by
      constructor; intro f; exact hne.false ⟨f, f⟩
    have hVne : Nonempty V := by
      by_contra hV; rw [not_nonempty_iff] at hV
      exact hVO.false (fun v => (hV.false v).elim)
    have hOe : IsEmpty O := by
      constructor; intro a
      exact hVO.false (fun _ => a)
    have : IsEmpty (QuantumStrategy V O) := by
      constructor
      intro S
      obtain ⟨v⟩ := hVne
      have h01 : (0 : Matrix (Fin S.nA) (Fin S.nA) ℂ) = 1 := by
        have := (S.alicePOVM v).sum_eq_one
        rwa [Finset.univ_eq_empty (α := O), Finset.sum_empty] at this
      have hnA : S.nA = 0 := by
        by_contra hpos
        have hp : 0 < S.nA := Nat.pos_of_ne_zero hpos
        have : (0 : ℂ) = 1 := by
          have := congrArg (fun M => M ⟨0, hp⟩ ⟨0, hp⟩) h01
          simp at this
        exact one_ne_zero this.symm
      have hstate := S.state_unit
      have hempty : IsEmpty (Fin (S.nA * S.nB)) := by
        rw [hnA, Nat.zero_mul]; exact Fin.isEmpty
      rw [Finset.univ_eq_empty (α := Fin (S.nA * S.nB)), Finset.sum_empty] at hstate
      exact zero_ne_one hstate
    simp [QuantumValue]

end NonLocalGame

/-! ## 2. The graph-coloring non-local game -/

open NonLocalGame

/-- The Mancinska-Roberson `(G, k)`-coloring game. -/
def GraphColoringGame {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    NonLocalGame V (Fin k) where
  verifier := fun (v, w) (a, b) =>
    if v = w then decide (a = b)
    else if G.Adj v w then decide (a ≠ b)
    else true

/-- A classical strategy wins **every** question pair of the coloring game iff
its `classicalWin` is `1` (when `V` is nonempty). -/
theorem GraphColoringGame.classicalWin_eq_one_iff
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (σ : ClassicalStrategy V (Fin k)) :
    classicalWin (GraphColoringGame G k) σ = 1
      ↔ ∀ p : V × V, (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2) := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  unfold classicalWin
  rw [div_eq_one_iff_eq (ne_of_gt hcard)]
  constructor
  · intro h
    have hle : (Finset.univ.filter (fun p : V × V =>
        (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))).card
          = Fintype.card (V × V) := by
      have : ((Finset.univ.filter (fun p : V × V =>
          (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ)
            = (Fintype.card (V × V) : ℝ) := by
        rw [h]; push_cast [Fintype.card_prod]; ring
      exact_mod_cast this
    have hfull : (Finset.univ.filter (fun p : V × V =>
        (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hle]
    intro p
    have : p ∈ (Finset.univ.filter (fun p : V × V =>
        (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))) := by
      rw [hfull]; exact Finset.mem_univ p
    simpa using (Finset.mem_filter.mp this).2
  · intro h
    have hfull : (Finset.univ.filter (fun p : V × V =>
        (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))) = Finset.univ := by
      apply Finset.filter_true_of_mem
      intro p _; exact h p
    rw [hfull, Finset.card_univ, Fintype.card_prod]
    push_cast; ring

/-- **Classical coloring game value = 1 iff χ(G) ≤ k.**  (Mancinska-Roberson Prop 2.) -/
theorem GraphColoringGame.classical_value_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ClassicalValue (GraphColoringGame G k) = 1 ↔ G.Colorable k := by
  have hub : ∀ σ : ClassicalStrategy V (Fin k),
      classicalWin (GraphColoringGame G k) σ ≤ 1 := by
    intro σ
    unfold classicalWin
    rw [div_le_one (by
      have : 0 < Fintype.card V := Fintype.card_pos
      positivity)]
    calc ((Finset.univ.filter (fun p : V × V =>
            (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ)
        ≤ (Fintype.card (V × V) : ℝ) := by
          exact_mod_cast Finset.card_filter_le _ _
      _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
          push_cast [Fintype.card_prod]; ring
  have hbdd : BddAbove (Set.range (classicalWin (GraphColoringGame G k))) :=
    ⟨1, by rintro _ ⟨σ, rfl⟩; exact hub σ⟩
  constructor
  · intro hval
    have : Nonempty (ClassicalStrategy V (Fin k)) := by
      by_contra hempty
      rw [not_nonempty_iff] at hempty
      simp only [ClassicalValue, Real.iSup_of_isEmpty] at hval
      norm_num at hval
    obtain ⟨σ, hσ⟩ :=
      exists_eq_ciSup_of_finite (f := classicalWin (GraphColoringGame G k))
    rw [← ClassicalValue, hval] at hσ
    have hwin := (classicalWin_eq_one_iff G k σ).mp hσ
    refine ⟨SimpleGraph.Coloring.mk σ.alice ?_⟩
    intro v w hvw
    have hdiag : σ.alice w = σ.bob w := by
      have := hwin (w, w)
      simp only [GraphColoringGame, ite_true, decide_eq_true_eq] at this
      exact this
    have hadj := hwin (v, w)
    have hne : v ≠ w := G.ne_of_adj hvw
    simp only [GraphColoringGame, ite_eq_right hne, ite_eq_left hvw, decide_eq_true_eq] at hadj
    rw [hdiag]; exact hadj
  · rintro ⟨c⟩
    set σ : ClassicalStrategy V (Fin k) := { alice := c, bob := c }
    have : Nonempty (ClassicalStrategy V (Fin k)) := ⟨σ⟩
    have hσ : classicalWin (GraphColoringGame G k) σ = 1 := by
      rw [classicalWin_eq_one_iff]
      intro p
      simp only [GraphColoringGame, σ]
      by_cases hvw : p.1 = p.2
      · simp [hvw]
      · simp only [ite_eq_right hvw]
        by_cases hadj : G.Adj p.1 p.2
        · simp only [ite_eq_left hadj, decide_eq_true_eq]
          exact c.valid hadj
        · simp [ite_eq_right hadj]
    apply le_antisymm (ciSup_le hub)
    rw [← hσ]; exact le_ciSup hbdd σ

/-! ## 3. Quantum value and the quantum chromatic number -/

/-- A proper `k`-coloring wins the coloring game perfectly, so the quantum value of the
`(G, k)`-coloring game is `1` whenever `G` is `k`-colorable. -/
theorem GraphColoringGame.quantumValue_eq_one_of_colorable
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hcol : G.Colorable k) :
    QuantumValue (GraphColoringGame G k) = 1 := by
  refine le_antisymm (QuantumValue_le_one _) ?_
  rw [← (GraphColoringGame.classical_value_eq_one G k).mpr hcol]
  exact ClassicalValue_le_QuantumValue _

/-- Adding edges adds constraints: every answer pair accepted by the coloring game of `H`
is accepted by the coloring game of any subgraph `G ≤ H`. -/
theorem GraphColoringGame.verifier_of_le
    {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (k : ℕ)
    (p : V × V) (q : Fin k × Fin k) :
    (GraphColoringGame H k).verifier p q = true → (GraphColoringGame G k).verifier p q = true := by
  obtain ⟨v, w⟩ := p
  obtain ⟨a, b⟩ := q
  simp only [GraphColoringGame]
  by_cases hvw : v = w
  · simp [hvw]
  · by_cases hG : G.Adj v w
    · simp [hvw, hG, hGH hG]
    · simp [hvw, hG]

/-- **The quantum value of the coloring game is antitone in the graph**: for `G ≤ H`,
`ω^*(H, k) ≤ ω^*(G, k)`. -/
theorem GraphColoringGame.quantumValue_anti
    {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) (k : ℕ) :
    QuantumValue (GraphColoringGame H k) ≤ QuantumValue (GraphColoringGame G k) :=
  QuantumValue_mono (GraphColoringGame.verifier_of_le hGH k)

/-- The **quantum chromatic number** `χ_q(G)` (Cameron–Montanaro–Newman–Severini–Winter;
Mancinska–Roberson): the least `k` for which the `(G, k)`-coloring game has quantum
value `1`. -/
noncomputable def quantumChromaticNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sInf {k : ℕ | QuantumValue (GraphColoringGame G k) = 1}

/-- **`χ_q(G) ≤ χ(G)`**: the quantum chromatic number is at most the chromatic number. -/
theorem quantumChromaticNumber_le_chromaticNumber
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    quantumChromaticNumber G ≤ G.chromaticNumber.toNat :=
  Nat.sInf_le
    (GraphColoringGame.quantumValue_eq_one_of_colorable G G.colorable_chromaticNumber_of_fintype)

/-- The coloring game with `χ_q(G)` colors has quantum value `1`. -/
theorem quantumValue_quantumChromaticNumber
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    QuantumValue (GraphColoringGame G (quantumChromaticNumber G)) = 1 :=
  Nat.sInf_mem (s := {k : ℕ | QuantumValue (GraphColoringGame G k) = 1})
    ⟨_, GraphColoringGame.quantumValue_eq_one_of_colorable G
      G.colorable_chromaticNumber_of_fintype⟩

/-- **`χ_q` is monotone in the graph**: `G ≤ H` implies `χ_q(G) ≤ χ_q(H)`. -/
theorem quantumChromaticNumber_mono
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (hGH : G ≤ H) :
    quantumChromaticNumber G ≤ quantumChromaticNumber H := by
  refine Nat.sInf_le (le_antisymm (QuantumValue_le_one _) ?_)
  rw [← quantumValue_quantumChromaticNumber H]
  exact GraphColoringGame.quantumValue_anti hGH _

/-! ## 4. Quantum equitable partitions induce quantum strategies -/

/-- A *phantom symmetry witness* on `G`: a perfect `QuantumStrategy` for the
`(G, k)`-coloring game on a graph `G` with no classical `k`-coloring. -/
structure PhantomSymmetry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) where
  /-- The perfect Tsirelson-quantum strategy realized by the phantom symmetry. -/
  strategy : NonLocalGame.QuantumStrategy V (Fin k)
  /-- It wins the `(G, k)`-coloring game with probability `1`. -/
  strategy_perfect : NonLocalGame.quantumWin (GraphColoringGame G k) strategy = 1
  /-- `G` itself is not classically `k`-colorable. -/
  no_classical_coloring : ¬ G.Colorable k

/-- **Phantom symmetry → quantum advantage.** -/
theorem phantomSymmetry_to_quantumStrategy
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : PhantomSymmetry G k) :
    QuantumValue (GraphColoringGame G k) = 1
      ∧ ClassicalValue (GraphColoringGame G k) < 1 := by
  classical
  refine ⟨?_, ?_⟩
  · refine le_antisymm (QuantumValue_le_one _) ?_
    rw [← P.strategy_perfect]
    exact le_ciSup (quantumWin_bddAbove _) P.strategy
  · have hne1 : ClassicalValue (GraphColoringGame G k) ≠ 1 := by
      intro hval
      exact P.no_classical_coloring
        ((GraphColoringGame.classical_value_eq_one G k).mp hval)
    have hub : ∀ σ : ClassicalStrategy V (Fin k),
        classicalWin (GraphColoringGame G k) σ ≤ 1 := by
      intro σ
      unfold classicalWin
      rw [div_le_one (by
        have : 0 < Fintype.card V := Fintype.card_pos
        positivity)]
      calc ((Finset.univ.filter (fun p : V × V =>
              (GraphColoringGame G k).verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ)
          ≤ (Fintype.card (V × V) : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (Fintype.card V : ℝ) * (Fintype.card V : ℝ) := by
            push_cast [Fintype.card_prod]; ring
    have hle1 : ClassicalValue (GraphColoringGame G k) ≤ 1 := by
      by_cases hCne : Nonempty (ClassicalStrategy V (Fin k))
      · exact ciSup_le hub
      · rw [not_nonempty_iff] at hCne
        simp only [ClassicalValue, Real.iSup_of_isEmpty]
        norm_num
    exact lt_of_le_of_ne hle1 hne1

/-! ## 5. The CHSH game and unconditional quantum-vs-classical separation

CHSH is the canonical two-player XOR game: questions `x, y ∈ Fin 2`, answers
`a, b ∈ Fin 2`, win condition `(a + b) % 2 = (x * y) % 2`.

* Classically, `ClassicalValue CHSHGame = 3 / 4` (`CHSH_classical_value`).
* Quantumly, we build the concrete 2-qubit `CHSHQuantumStrategy` from
  `TsirelsonOptimal`'s Bell state and Pauli projective measurements `(1 ± A_x)/2`,
  `(1 ± B_y)/2`, proving unconditionally that
  `quantumWin CHSHGame CHSHQuantumStrategy = (2 + √2) / 4`
  (`CHSH_quantumWin_optimal`), hence `(2 + √2) / 4 ≤ QuantumValue CHSHGame` and
  **`ClassicalValue CHSHGame < QuantumValue CHSHGame`** (`CHSH_classical_lt_quantum`).
* Every strategy, of any local dimensions and with arbitrary POVMs, satisfies
  `|8·win − 4| ≤ 2√2` (`CHSH_correlator_bound`), so
  `QuantumValue CHSHGame = (2 + √2) / 4` (`CHSH_quantum_value`).
-/

/-- The CHSH non-local game.  Questions `x, y ∈ {0, 1}`, answers
`a, b ∈ {0, 1}`, win condition `a XOR b = x AND y`. -/
def CHSHGame : NonLocalGame (Fin 2) (Fin 2) where
  verifier := fun (x, y) (a, b) =>
    decide ((a.val + b.val) % 2 = (x.val * y.val) % 2)

/-- The win count of any deterministic strategy in the CHSH game is at most
`3` out of the `4` question pairs. -/
theorem CHSH_win_count_le_three (σ : ClassicalStrategy (Fin 2) (Fin 2)) :
    (Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        CHSHGame.verifier p (σ.alice p.1, σ.bob p.2))).card ≤ 3 := by
  have key : ∀ a0 a1 b0 b1 : Fin 2,
      (Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        CHSHGame.verifier p
          ((fun i : Fin 2 => if i = 0 then a0 else a1) p.1,
           (fun j : Fin 2 => if j = 0 then b0 else b1) p.2))).card ≤ 3 := by
    decide
  have ha : σ.alice = fun i : Fin 2 => if i = 0 then σ.alice 0 else σ.alice 1 := by
    funext i; fin_cases i <;> simp
  have hb : σ.bob = fun j : Fin 2 => if j = 0 then σ.bob 0 else σ.bob 1 := by
    funext j; fin_cases j <;> simp
  have := key (σ.alice 0) (σ.alice 1) (σ.bob 0) (σ.bob 1)
  rwa [← ha, ← hb] at this

/-- An explicit CHSH strategy winning `3` of the `4` pairs: both players answer `0`. -/
theorem CHSH_exists_win_three :
    (Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        CHSHGame.verifier p
          (({alice := fun _ => 0, bob := fun _ => 0} :
            ClassicalStrategy (Fin 2) (Fin 2)).alice p.1,
           ({alice := fun _ => 0, bob := fun _ => 0} :
            ClassicalStrategy (Fin 2) (Fin 2)).bob p.2))).card = 3 := by
  decide

/-- **CHSH classical bound.**  `ω(CHSH) = 3/4`. -/
theorem CHSH_classical_value : ClassicalValue CHSHGame = 3 / 4 := by
  have hcard : (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) = 4 := by
    simp [Fintype.card_fin]; norm_num
  have hub : ∀ σ : ClassicalStrategy (Fin 2) (Fin 2), classicalWin CHSHGame σ ≤ 3 / 4 := by
    intro σ
    unfold classicalWin
    rw [hcard]
    have hle : ((Finset.univ.filter (fun p : Fin 2 × Fin 2 =>
        CHSHGame.verifier p (σ.alice p.1, σ.bob p.2))).card : ℝ) ≤ 3 := by
      exact_mod_cast CHSH_win_count_le_three σ
    gcongr
  set σ₀ : ClassicalStrategy (Fin 2) (Fin 2) := {alice := fun _ => 0, bob := fun _ => 0}
  have hwit : classicalWin CHSHGame σ₀ = 3 / 4 := by
    unfold classicalWin
    rw [hcard, CHSH_exists_win_three]
    norm_num
  have : Nonempty (ClassicalStrategy (Fin 2) (Fin 2)) := ⟨σ₀⟩
  have hbdd : BddAbove (Set.range (classicalWin CHSHGame)) :=
    ⟨3 / 4, by rintro _ ⟨σ, rfl⟩; exact hub σ⟩
  apply le_antisymm
  · exact ciSup_le hub
  · rw [← hwit]
    exact le_ciSup hbdd σ₀

/-- The CHSH winning probability in terms of the sixteen correlations: the accepted
answers are the agreeing pairs, except on the question pair `(1, 1)` where they are the
disagreeing pairs. -/
theorem CHSH_quantumWin_eq (S : QuantumStrategy (Fin 2) (Fin 2)) :
    quantumWin CHSHGame S = (1 / 4) *
      ((S.correlation 0 0 0 0 + S.correlation 0 0 1 1)
        + (S.correlation 0 1 0 0 + S.correlation 0 1 1 1)
        + ((S.correlation 1 0 0 0 + S.correlation 1 0 1 1)
          + (S.correlation 1 1 0 1 + S.correlation 1 1 1 0))) := by
  unfold quantumWin
  have hcard : (Fintype.card (Fin 2) : ℝ) ^ 2 = 4 := by
    rw [Fintype.card_fin]; norm_num
  have h00 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 0) q
      then S.correlation 0 0 q.1 q.2 else 0) = S.correlation 0 0 0 0 + S.correlation 0 0 1 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have h01 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 1) q
      then S.correlation 0 1 q.1 q.2 else 0) = S.correlation 0 1 0 0 + S.correlation 0 1 1 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have h10 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 0) q
      then S.correlation 1 0 q.1 q.2 else 0) = S.correlation 1 0 0 0 + S.correlation 1 0 1 1 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have h11 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 1) q
      then S.correlation 1 1 q.1 q.2 else 0) = S.correlation 1 1 0 1 + S.correlation 1 1 1 0 := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  rw [hcard, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [h00, h01, h10, h11]

/-! ### Tsirelson's bound for arbitrary strategies

For a strategy with two-outcome POVMs `{E_x^0, E_x^1}`, `{F_y^0, F_y^1}` the observables
`A_x = (E_x^0 − E_x^1) ⊗ 1` and `B_y = 1 ⊗ (F_y^0 − F_y^1)` are commuting Hermitian
contractions, and the CHSH operator built from them has expectation `8·win − 4` in the
shared state.  `tsirelson_abs_quadForm_le` then bounds every strategy of every dimension. -/

namespace NonLocalGame

/-- For a two-outcome POVM, the observable `E⁰ − E¹` is a contraction: `1 − (E⁰ − E¹)²`
is positive semidefinite. -/
theorem POVM.one_sub_sq_posSemidef {n : ℕ} (P : POVM n (Fin 2)) :
    (1 - (P.effect 0 - P.effect 1) * (P.effect 0 - P.effect 1)).PosSemidef := by
  have hs : P.effect 0 + P.effect 1 = 1 := by
    have := P.sum_eq_one
    rwa [Fin.sum_univ_two] at this
  have hE1 : P.effect 1 = 1 - P.effect 0 := eq_sub_of_add_eq' hs
  have t0 := (P.posSemidef 1).conjTranspose_mul_mul_same (P.effect 0)
  have t1 := (P.posSemidef 0).conjTranspose_mul_mul_same (P.effect 1)
  rw [(P.herm 0).eq] at t0
  rw [(P.herm 1).eq] at t1
  have key : 1 - (P.effect 0 - P.effect 1) * (P.effect 0 - P.effect 1)
      = (P.effect 0 * P.effect 1 * P.effect 0 + P.effect 1 * P.effect 0 * P.effect 1)
        + (P.effect 0 * P.effect 1 * P.effect 0 + P.effect 1 * P.effect 0 * P.effect 1)
        + ((P.effect 0 * P.effect 1 * P.effect 0 + P.effect 1 * P.effect 0 * P.effect 1)
          + (P.effect 0 * P.effect 1 * P.effect 0 + P.effect 1 * P.effect 0 * P.effect 1)) := by
    rw [hE1]
    noncomm_ring
  rw [key]
  exact ((t0.add t1).add (t0.add t1)).add ((t0.add t1).add (t0.add t1))

/-- Alice's observable `E_x^0 − E_x^1` acting on the product space. -/
noncomputable def QuantumStrategy.aliceObs {V : Type*} [Fintype V]
    (S : QuantumStrategy V (Fin 2)) (x : V) :
    Matrix (Fin S.nA × Fin S.nB) (Fin S.nA × Fin S.nB) ℂ :=
  ((S.alicePOVM x).effect 0 - (S.alicePOVM x).effect 1) ⊗ₖ 1

/-- Bob's observable `F_y^0 − F_y^1` acting on the product space. -/
noncomputable def QuantumStrategy.bobObs {V : Type*} [Fintype V]
    (S : QuantumStrategy V (Fin 2)) (y : V) :
    Matrix (Fin S.nA × Fin S.nB) (Fin S.nA × Fin S.nB) ℂ :=
  1 ⊗ₖ ((S.bobPOVM y).effect 0 - (S.bobPOVM y).effect 1)

section StrategyObservables

variable {V : Type*} [Fintype V] (S : QuantumStrategy V (Fin 2))

theorem QuantumStrategy.aliceObs_conjTranspose (x : V) : (S.aliceObs x)ᴴ = S.aliceObs x := by
  rw [QuantumStrategy.aliceObs, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
    ((S.alicePOVM x).herm 0).eq, ((S.alicePOVM x).herm 1).eq, Matrix.conjTranspose_one]

theorem QuantumStrategy.bobObs_conjTranspose (y : V) : (S.bobObs y)ᴴ = S.bobObs y := by
  rw [QuantumStrategy.bobObs, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_sub,
    ((S.bobPOVM y).herm 0).eq, ((S.bobPOVM y).herm 1).eq, Matrix.conjTranspose_one]

theorem QuantumStrategy.aliceObs_contraction (x : V) :
    (1 - S.aliceObs x * S.aliceObs x).PosSemidef := by
  have h : 1 - S.aliceObs x * S.aliceObs x
      = (1 - ((S.alicePOVM x).effect 0 - (S.alicePOVM x).effect 1)
          * ((S.alicePOVM x).effect 0 - (S.alicePOVM x).effect 1)) ⊗ₖ 1 := by
    rw [QuantumStrategy.aliceObs, ← Matrix.mul_kronecker_mul, mul_one, sub_kronecker,
      Matrix.one_kronecker_one]
  rw [h]
  exact (S.alicePOVM x).one_sub_sq_posSemidef.kronecker Matrix.PosSemidef.one

theorem QuantumStrategy.bobObs_contraction (y : V) :
    (1 - S.bobObs y * S.bobObs y).PosSemidef := by
  have h : 1 - S.bobObs y * S.bobObs y
      = 1 ⊗ₖ (1 - ((S.bobPOVM y).effect 0 - (S.bobPOVM y).effect 1)
          * ((S.bobPOVM y).effect 0 - (S.bobPOVM y).effect 1)) := by
    rw [QuantumStrategy.bobObs, ← Matrix.mul_kronecker_mul, mul_one, kronecker_sub,
      Matrix.one_kronecker_one]
  rw [h]
  exact Matrix.PosSemidef.one.kronecker (S.bobPOVM y).one_sub_sq_posSemidef

theorem QuantumStrategy.aliceObs_mul_bobObs (x y : V) :
    S.aliceObs x * S.bobObs y
      = ((S.alicePOVM x).effect 0 - (S.alicePOVM x).effect 1)
          ⊗ₖ ((S.bobPOVM y).effect 0 - (S.bobPOVM y).effect 1) := by
  rw [QuantumStrategy.aliceObs, QuantumStrategy.bobObs, ← Matrix.mul_kronecker_mul, mul_one,
    one_mul]

/-- Alice's observables commute with Bob's. -/
theorem QuantumStrategy.aliceObs_commute_bobObs (x y : V) :
    S.aliceObs x * S.bobObs y = S.bobObs y * S.aliceObs x := by
  rw [S.aliceObs_mul_bobObs, QuantumStrategy.aliceObs, QuantumStrategy.bobObs,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- The expectation of `A_x B_y` in the shared state is the correlator
`p(0,0) − p(0,1) − p(1,0) + p(1,1)`. -/
theorem QuantumStrategy.quadForm_aliceObs_mul_bobObs (x y : V) :
    (quadForm S.psi (S.aliceObs x * S.bobObs y)).re
      = S.correlation x y 0 0 - S.correlation x y 0 1
        - (S.correlation x y 1 0 - S.correlation x y 1 1) := by
  rw [S.aliceObs_mul_bobObs, sub_kronecker, kronecker_sub, kronecker_sub, quadForm_sub,
    quadForm_sub, quadForm_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
    S.correlation_eq_quadForm, S.correlation_eq_quadForm, S.correlation_eq_quadForm,
    S.correlation_eq_quadForm]

end StrategyObservables

end NonLocalGame

/-- **The CHSH correlator of a strategy** is the expectation of the CHSH operator of its
observables: `8·win − 4 = ⟨ψ, (A₀B₀ + A₀B₁ + A₁B₀ − A₁B₁) ψ⟩`. -/
theorem CHSH_correlator_eq (S : QuantumStrategy (Fin 2) (Fin 2)) :
    8 * quantumWin CHSHGame S - 4
      = (quadForm S.psi (S.aliceObs 0 * S.bobObs 0 + S.aliceObs 0 * S.bobObs 1
          + S.aliceObs 1 * S.bobObs 0 - S.aliceObs 1 * S.bobObs 1)).re := by
  have hs : ∀ x y : Fin 2, S.correlation x y 0 0 + S.correlation x y 0 1
      + (S.correlation x y 1 0 + S.correlation x y 1 1) = 1 := by
    intro x y
    have := S.sum_correlation_eq_one x y
    rw [Fintype.sum_prod_type] at this
    simpa only [Fin.sum_univ_two] using this
  rw [quadForm_sub, quadForm_add, quadForm_add, Complex.sub_re, Complex.add_re, Complex.add_re,
    S.quadForm_aliceObs_mul_bobObs, S.quadForm_aliceObs_mul_bobObs,
    S.quadForm_aliceObs_mul_bobObs, S.quadForm_aliceObs_mul_bobObs, CHSH_quantumWin_eq]
  linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1]

/-- **Tsirelson's bound on the CHSH correlator**: `|8·win(S) − 4| ≤ 2√2` for every
tensor-product quantum strategy `S`, of any local dimensions and with arbitrary POVMs. -/
theorem CHSH_correlator_bound (S : QuantumStrategy (Fin 2) (Fin 2)) :
    |8 * quantumWin CHSHGame S - 4| ≤ 2 * Real.sqrt 2 := by
  have h := tsirelson_abs_quadForm_le (S.aliceObs 0) (S.aliceObs 1) (S.bobObs 0) (S.bobObs 1)
    (S.aliceObs_conjTranspose 0) (S.aliceObs_conjTranspose 1)
    (S.bobObs_conjTranspose 0) (S.bobObs_conjTranspose 1)
    (S.aliceObs_contraction 0) (S.aliceObs_contraction 1)
    (S.bobObs_contraction 0) (S.bobObs_contraction 1)
    (S.aliceObs_commute_bobObs 0 0) (S.aliceObs_commute_bobObs 0 1)
    (S.aliceObs_commute_bobObs 1 0) (S.aliceObs_commute_bobObs 1 1) S.psi
  rwa [S.sum_norm_psi, mul_one, ← CHSH_correlator_eq] at h

/-- **Tsirelson's bound on the CHSH winning probability**: every quantum strategy wins
with probability at most `(2 + √2) / 4 = cos²(π/8)`. -/
theorem CHSH_quantumWin_le (S : QuantumStrategy (Fin 2) (Fin 2)) :
    quantumWin CHSHGame S ≤ (2 + Real.sqrt 2) / 4 := by
  have h := (abs_le.mp (CHSH_correlator_bound S)).2
  linarith

section CHSHQuantumSeparation

open scoped Matrix.Norms.L2Operator

/-- Binary sign `+1` (`0`) / `-1` (`1`) for `Fin 2` measurement outcomes. -/
def binarySign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

/-- Projective 2-outcome POVM `E_a = (1 ± M) / 2` associated to a `2 × 2`
Hermitian involution `M`. -/
noncomputable def involutionPOVM (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Mᴴ = M) (hsq : M * M = 1) : POVM 2 (Fin 2) where
  effect a := (2⁻¹ : ℂ) • (1 + binarySign a • M)
  herm a := by
    show ((2⁻¹ : ℂ) • (1 + binarySign a • M))ᴴ = (2⁻¹ : ℂ) • (1 + binarySign a • M)
    have hsgn : star (binarySign a) = binarySign a := by
      fin_cases a <;> simp [binarySign]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hH, hsgn, star_inv₀]
    norm_num
  posSemidef a := by
    let P : Matrix (Fin 2) (Fin 2) ℂ := (2⁻¹ : ℂ) • (1 + binarySign a • M)
    have hPH : Pᴴ = P := by
      have hsgn : star (binarySign a) = binarySign a := by
        fin_cases a <;> simp [binarySign]
      dsimp [P]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
        Matrix.conjTranspose_smul, hH, hsgn, star_inv₀]
      norm_num
    have hsgn2 : binarySign a * binarySign a = 1 := by
      fin_cases a <;> simp [binarySign]
    have hP2 : Pᴴ * P = P := by
      rw [hPH]
      dsimp [P]
      rw [smul_mul_smul_comm]
      have hexp : (1 + binarySign a • M) * (1 + binarySign a • M) =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + binarySign a • M +
            binarySign a • M + (binarySign a * binarySign a) • (M * M) := by
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
          mul_smul_comm, smul_add, smul_smul]
        abel
      rw [hexp, hsgn2, hsq, one_smul]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      calc (2⁻¹ : ℂ) * 2⁻¹ *
            ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + binarySign a * M i j +
              binarySign a * M i j + (1 : Matrix (Fin 2) (Fin 2) ℂ) i j)
          = ((2⁻¹ : ℂ) * 2⁻¹ * 2) *
              ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + binarySign a * M i j) := by ring
        _ = (2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + binarySign a * M i j) := by
            rw [show (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ by norm_num]
    have hpsd : (Pᴴ * P).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self P
    rw [hP2] at hpsd
    exact hpsd
  sum_eq_one := by
    rw [Fin.sum_univ_two]
    have h0 : binarySign 0 = 1 := rfl
    have h1 : binarySign 1 = -1 := rfl
    rw [h0, h1]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    calc (2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + 1 * M i j) +
          (2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + (-1) * M i j)
        = ((2⁻¹ : ℂ) * 2) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by ring
      _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := by
          rw [show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_mul]

private theorem involutionPOVM_kron_same (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hAH : Aᴴ = A) (hAsq : A * A = 1) (hBH : Bᴴ = B) (hBsq : B * B = 1) :
    (involutionPOVM A hAH hAsq).effect 0 ⊗ₖ (involutionPOVM B hBH hBsq).effect 0 +
      (involutionPOVM A hAH hAsq).effect 1 ⊗ₖ (involutionPOVM B hBH hBsq).effect 1 =
      (2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) + (A ⊗ₖ B)) := by
  rw [← Matrix.one_kronecker_one]
  ext p q
  have h0 : binarySign 0 = 1 := rfl
  have h1 : binarySign 1 = -1 := rfl
  simp only [involutionPOVM, h0, h1, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  calc ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 + 1 * A p.1 q.1)) *
        ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 + 1 * B p.2 q.2)) +
      ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 + (-1) * A p.1 q.1)) *
        ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 + (-1) * B p.2 q.2))
      = ((2⁻¹ : ℂ) * 2⁻¹ * 2) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 +
            A p.1 q.1 * B p.2 q.2) := by ring
    _ = (2⁻¹ : ℂ) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 +
            A p.1 q.1 * B p.2 q.2) := by
        rw [show (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ by norm_num]

private theorem involutionPOVM_kron_diff (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hAH : Aᴴ = A) (hAsq : A * A = 1) (hBH : Bᴴ = B) (hBsq : B * B = 1) :
    (involutionPOVM A hAH hAsq).effect 0 ⊗ₖ (involutionPOVM B hBH hBsq).effect 1 +
      (involutionPOVM A hAH hAsq).effect 1 ⊗ₖ (involutionPOVM B hBH hBsq).effect 0 =
      (2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) - (A ⊗ₖ B)) := by
  rw [← Matrix.one_kronecker_one]
  ext p q
  have h0 : binarySign 0 = 1 := rfl
  have h1 : binarySign 1 = -1 := rfl
  simp only [involutionPOVM, h0, h1, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, smul_eq_mul]
  calc ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 + 1 * A p.1 q.1)) *
        ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 + (-1) * B p.2 q.2)) +
      ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 + (-1) * A p.1 q.1)) *
        ((2⁻¹ : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 + 1 * B p.2 q.2))
      = ((2⁻¹ : ℂ) * 2⁻¹ * 2) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 -
            A p.1 q.1 * B p.2 q.2) := by ring
    _ = (2⁻¹ : ℂ) *
          ((1 : Matrix (Fin 2) (Fin 2) ℂ) p.1 q.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) p.2 q.2 -
            A p.1 q.1 * B p.2 q.2) := by
        rw [show (2⁻¹ : ℂ) * 2⁻¹ * 2 = 2⁻¹ by norm_num]

/-- Alice's single-qubit CHSH observables (`X` on `0`, `Z` on `1`). -/
def chshAliceObs (x : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if x = 0 then TsirelsonOptimal.pX else TsirelsonOptimal.pZ

/-- Bob's single-qubit CHSH observables (`(X+Z)/√2` on `0`, `(X-Z)/√2` on `1`). -/
noncomputable def chshBobObs (y : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if y = 0 then TsirelsonOptimal.c⁻¹ • (TsirelsonOptimal.pX + TsirelsonOptimal.pZ)
  else TsirelsonOptimal.c⁻¹ • (TsirelsonOptimal.pX - TsirelsonOptimal.pZ)

private theorem chshAliceObs_herm (x : Fin 2) : (chshAliceObs x)ᴴ = chshAliceObs x := by
  fin_cases x <;>
    simp [chshAliceObs, TsirelsonOptimal.pX_selfAdjoint, TsirelsonOptimal.pZ_selfAdjoint]

private theorem chshAliceObs_sq (x : Fin 2) : chshAliceObs x * chshAliceObs x = 1 := by
  fin_cases x <;>
    simp [chshAliceObs, TsirelsonOptimal.pX_mul_pX, TsirelsonOptimal.pZ_mul_pZ]

private theorem chshBobObs_herm (y : Fin 2) : (chshBobObs y)ᴴ = chshBobObs y := by
  fin_cases y
  · dsimp [chshBobObs]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      TsirelsonOptimal.pX_selfAdjoint, TsirelsonOptimal.pZ_selfAdjoint,
      star_inv₀, TsirelsonOptimal.star_c]
  · dsimp [chshBobObs]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      TsirelsonOptimal.pX_selfAdjoint, TsirelsonOptimal.pZ_selfAdjoint,
      star_inv₀, TsirelsonOptimal.star_c]

private theorem chshBobObs_sq (y : Fin 2) : chshBobObs y * chshBobObs y = 1 := by
  fin_cases y
  · dsimp [chshBobObs]
    rw [smul_mul_smul_comm, TsirelsonOptimal.sumsq, smul_smul,
      TsirelsonOptimal.c_inv_sq, one_smul]
  · dsimp [chshBobObs]
    rw [smul_mul_smul_comm, TsirelsonOptimal.diffsq, smul_smul,
      TsirelsonOptimal.c_inv_sq, one_smul]

/-- **Concrete 2-qubit Tsirelson strategy for `CHSHGame`**: shared Bell state
`(|00⟩ + |11⟩)/√2` on `ℂ² ⊗ ℂ²` (`nA = nB = 2`), with projective measurements
`(1 ± A_x)/2` and `(1 ± B_y)/2`. -/
noncomputable def CHSHQuantumStrategy : QuantumStrategy (Fin 2) (Fin 2) where
  nA := 2
  nB := 2
  state := fun k => TsirelsonOptimal.bellFun (finProdFinEquiv.symm k)
  state_unit := by
    rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => ‖TsirelsonOptimal.bellFun p‖ ^ 2)]
    have hc : ‖TsirelsonOptimal.c⁻¹‖ = (Real.sqrt 2)⁻¹ := by
      rw [norm_inv]
      unfold TsirelsonOptimal.c
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
    rw [Fintype.sum_prod_type]
    simp only [TsirelsonOptimal.bellFun, Fin.sum_univ_two]
    norm_num [hc]
  alicePOVM x := involutionPOVM (chshAliceObs x) (chshAliceObs_herm x) (chshAliceObs_sq x)
  bobPOVM y := involutionPOVM (chshBobObs y) (chshBobObs_herm y) (chshBobObs_sq y)

/-- Pure-matrix Bell expectation functional `⟨bellFun, M *ᵥ bellFun⟩`. -/
private noncomputable def bellQuad (M : TsirelsonOptimal.M4) : ℂ :=
  ∑ p : Fin 2 × Fin 2,
    (starRingEnd ℂ) (TsirelsonOptimal.bellFun p) * ((M *ᵥ TsirelsonOptimal.bellFun) p)

private theorem bellQuad_add (M N : TsirelsonOptimal.M4) :
    bellQuad (M + N) = bellQuad M + bellQuad N := by
  simp only [bellQuad, Matrix.add_mulVec, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem bellQuad_smul (α : ℂ) (M : TsirelsonOptimal.M4) :
    bellQuad (α • M) = α * bellQuad M := by
  simp only [bellQuad, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

private theorem bellQuad_one : bellQuad (1 : TsirelsonOptimal.M4) = 1 := by
  simp only [bellQuad, Matrix.one_mulVec]
  rw [Fintype.sum_prod_type]
  have h00 : TsirelsonOptimal.bellFun (0, 0) = TsirelsonOptimal.c⁻¹ := by
    simp [TsirelsonOptimal.bellFun]
  have h01 : TsirelsonOptimal.bellFun (0, 1) = 0 := by
    simp [TsirelsonOptimal.bellFun]
  have h10 : TsirelsonOptimal.bellFun (1, 0) = 0 := by
    simp [TsirelsonOptimal.bellFun]
  have h11 : TsirelsonOptimal.bellFun (1, 1) = TsirelsonOptimal.c⁻¹ := by
    simp [TsirelsonOptimal.bellFun]
  have hconj : (starRingEnd ℂ) TsirelsonOptimal.c = TsirelsonOptimal.c :=
    TsirelsonOptimal.star_c
  simp only [Fin.sum_univ_two, h00, h01, h10, h11, map_inv₀, map_zero, zero_mul,
    add_zero, zero_add, hconj]
  calc TsirelsonOptimal.c⁻¹ * TsirelsonOptimal.c⁻¹ +
        TsirelsonOptimal.c⁻¹ * TsirelsonOptimal.c⁻¹
      = TsirelsonOptimal.c⁻¹ * TsirelsonOptimal.c⁻¹ * 2 := by ring
    _ = 1 := TsirelsonOptimal.c_inv_sq

private theorem bellQuad_chsh :
    bellQuad (chshOp TsirelsonOptimal.A0 TsirelsonOptimal.A1
      TsirelsonOptimal.B0 TsirelsonOptimal.B1) = 2 * TsirelsonOptimal.c := by
  unfold bellQuad
  rw [TsirelsonOptimal.chsh_mulVec]
  have h1 : ∀ p : Fin 2 × Fin 2,
      (starRingEnd ℂ) (TsirelsonOptimal.bellFun p) *
        (((2 * TsirelsonOptimal.c) • TsirelsonOptimal.bellFun) p)
        = (2 * TsirelsonOptimal.c) *
            ((starRingEnd ℂ) (TsirelsonOptimal.bellFun p) *
              ((1 : TsirelsonOptimal.M4) *ᵥ TsirelsonOptimal.bellFun) p) := by
    intro p
    simp only [Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  simp_rw [h1, ← Finset.mul_sum]
  change (2 * TsirelsonOptimal.c) * bellQuad 1 = _
  rw [bellQuad_one, mul_one]

private theorem CHSHQuantumStrategy_correlation_eq (x y a b : Fin 2) :
    CHSHQuantumStrategy.correlation x y a b =
      (bellQuad (((CHSHQuantumStrategy.alicePOVM x).effect a) ⊗ₖ
        ((CHSHQuantumStrategy.bobPOVM y).effect b))).re := by
  unfold QuantumStrategy.correlation bellQuad
  congr 1
  simp only [CHSHQuantumStrategy]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  simp only [Matrix.kroneckerMap_apply]
  change (starRingEnd ℂ) (TsirelsonOptimal.bellFun
        (finProdFinEquiv.symm (finProdFinEquiv ((i, j) : Fin 2 × Fin 2)))) * _ * _ *
      TsirelsonOptimal.bellFun
        (finProdFinEquiv.symm (finProdFinEquiv ((i', j') : Fin 2 × Fin 2))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  ring

/-- The two agreeing answer pairs measure `(1 + A_x ⊗ B_y) / 2` in the Bell state. -/
private theorem CHSHQuantumStrategy_correlation_same (x y : Fin 2) :
    CHSHQuantumStrategy.correlation x y 0 0 + CHSHQuantumStrategy.correlation x y 1 1 =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
        (chshAliceObs x ⊗ₖ chshBobObs y)))).re := by
  rw [CHSHQuantumStrategy_correlation_eq, CHSHQuantumStrategy_correlation_eq,
    ← Complex.add_re, ← bellQuad_add]
  exact congrArg (fun M => (bellQuad M).re)
    (involutionPOVM_kron_same (chshAliceObs x) (chshBobObs y) (chshAliceObs_herm x)
      (chshAliceObs_sq x) (chshBobObs_herm y) (chshBobObs_sq y))

/-- The two disagreeing answer pairs measure `(1 - A_x ⊗ B_y) / 2` in the Bell state. -/
private theorem CHSHQuantumStrategy_correlation_diff (x y : Fin 2) :
    CHSHQuantumStrategy.correlation x y 0 1 + CHSHQuantumStrategy.correlation x y 1 0 =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) -
        (chshAliceObs x ⊗ₖ chshBobObs y)))).re := by
  rw [CHSHQuantumStrategy_correlation_eq, CHSHQuantumStrategy_correlation_eq,
    ← Complex.add_re, ← bellQuad_add]
  exact congrArg (fun M => (bellQuad M).re)
    (involutionPOVM_kron_diff (chshAliceObs x) (chshBobObs y) (chshAliceObs_herm x)
      (chshAliceObs_sq x) (chshBobObs_herm y) (chshBobObs_sq y))

/-- **Exact quantum winning probability of `CHSHQuantumStrategy`**:
`quantumWin CHSHGame CHSHQuantumStrategy = (2 + √2) / 4`. -/
theorem CHSH_quantumWin_optimal :
    quantumWin CHSHGame CHSHQuantumStrategy = (2 + Real.sqrt 2) / 4 := by
  have hAB00 : chshAliceObs 0 ⊗ₖ chshBobObs 0 =
      TsirelsonOptimal.A0 * TsirelsonOptimal.B0 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A0, TsirelsonOptimal.B0]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hAB01 : chshAliceObs 0 ⊗ₖ chshBobObs 1 =
      TsirelsonOptimal.A0 * TsirelsonOptimal.B1 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A0, TsirelsonOptimal.B1]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hAB10 : chshAliceObs 1 ⊗ₖ chshBobObs 0 =
      TsirelsonOptimal.A1 * TsirelsonOptimal.B0 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A1, TsirelsonOptimal.B0]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hAB11 : chshAliceObs 1 ⊗ₖ chshBobObs 1 =
      TsirelsonOptimal.A1 * TsirelsonOptimal.B1 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A1, TsirelsonOptimal.B1]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  rw [CHSH_quantumWin_eq, CHSHQuantumStrategy_correlation_same,
    CHSHQuantumStrategy_correlation_same, CHSHQuantumStrategy_correlation_same,
    CHSHQuantumStrategy_correlation_diff, hAB00, hAB01, hAB10, hAB11]
  have hsum_op :
      (2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) + TsirelsonOptimal.A0 * TsirelsonOptimal.B0) +
        (2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) + TsirelsonOptimal.A0 * TsirelsonOptimal.B1) +
        ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) + TsirelsonOptimal.A1 * TsirelsonOptimal.B0) +
          (2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) - TsirelsonOptimal.A1 * TsirelsonOptimal.B1))
      = (2 : ℂ) • (1 : TsirelsonOptimal.M4) +
          (2⁻¹ : ℂ) • chshOp TsirelsonOptimal.A0 TsirelsonOptimal.A1
            TsirelsonOptimal.B0 TsirelsonOptimal.B1 := by
    ext p q
    simp only [chshOp, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    calc (2⁻¹ : ℂ) * ((1 : TsirelsonOptimal.M4) p q +
            (TsirelsonOptimal.A0 * TsirelsonOptimal.B0) p q) +
          (2⁻¹ : ℂ) * ((1 : TsirelsonOptimal.M4) p q +
            (TsirelsonOptimal.A0 * TsirelsonOptimal.B1) p q) +
          ((2⁻¹ : ℂ) * ((1 : TsirelsonOptimal.M4) p q +
            (TsirelsonOptimal.A1 * TsirelsonOptimal.B0) p q) +
            (2⁻¹ : ℂ) * ((1 : TsirelsonOptimal.M4) p q -
              (TsirelsonOptimal.A1 * TsirelsonOptimal.B1) p q))
        = ((2⁻¹ : ℂ) * 4) * (1 : TsirelsonOptimal.M4) p q +
            (2⁻¹ : ℂ) * ((TsirelsonOptimal.A0 * TsirelsonOptimal.B0) p q +
              (TsirelsonOptimal.A0 * TsirelsonOptimal.B1) p q +
              (TsirelsonOptimal.A1 * TsirelsonOptimal.B0) p q -
              (TsirelsonOptimal.A1 * TsirelsonOptimal.B1) p q) := by ring
      _ = 2 * (1 : TsirelsonOptimal.M4) p q +
            (2⁻¹ : ℂ) * ((TsirelsonOptimal.A0 * TsirelsonOptimal.B0) p q +
              (TsirelsonOptimal.A0 * TsirelsonOptimal.B1) p q +
              (TsirelsonOptimal.A1 * TsirelsonOptimal.B0) p q -
              (TsirelsonOptimal.A1 * TsirelsonOptimal.B1) p q) := by
          rw [show (2⁻¹ : ℂ) * 4 = 2 by norm_num]
  have htot :
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
          TsirelsonOptimal.A0 * TsirelsonOptimal.B0))).re +
        (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
          TsirelsonOptimal.A0 * TsirelsonOptimal.B1))).re +
        ((bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
            TsirelsonOptimal.A1 * TsirelsonOptimal.B0))).re +
          (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) -
            TsirelsonOptimal.A1 * TsirelsonOptimal.B1))).re)
      = 2 + Real.sqrt 2 := by
    rw [← Complex.add_re, ← Complex.add_re, ← Complex.add_re,
      ← bellQuad_add, ← bellQuad_add, ← bellQuad_add, hsum_op,
      bellQuad_add, bellQuad_smul, bellQuad_smul, bellQuad_one, bellQuad_chsh]
    have hval : (2 : ℂ) * 1 + (2⁻¹ : ℂ) * (2 * TsirelsonOptimal.c) =
        2 + TsirelsonOptimal.c := by
      calc (2 : ℂ) * 1 + (2⁻¹ : ℂ) * (2 * TsirelsonOptimal.c)
          = 2 + ((2⁻¹ : ℂ) * 2) * TsirelsonOptimal.c := by ring
        _ = 2 + TsirelsonOptimal.c := by
            rw [show (2⁻¹ : ℂ) * 2 = 1 by norm_num, one_mul]
    rw [hval]
    unfold TsirelsonOptimal.c
    simp
  rw [htot]
  linarith

/-- **Unconditional Tsirelson lower bound on `QuantumValue CHSHGame`**:
`(2 + √2) / 4 ≤ ω*(CHSH)`. -/
theorem CHSH_quantumValue_ge :
    (2 + Real.sqrt 2) / 4 ≤ QuantumValue CHSHGame := by
  rw [← CHSH_quantumWin_optimal]
  exact le_ciSup (quantumWin_bddAbove CHSHGame) CHSHQuantumStrategy

/-- **Unconditional quantum-vs-classical CHSH separation** (Bell 1964 / CHSH 1969 /
Tsirelson 1980): `ClassicalValue CHSHGame = 3/4 < (2 + √2)/4 ≤ QuantumValue CHSHGame`. -/
theorem CHSH_classical_lt_quantum :
    ClassicalValue CHSHGame < QuantumValue CHSHGame := by
  rw [CHSH_classical_value]
  have hstrict : (3 / 4 : ℝ) < (2 + Real.sqrt 2) / 4 := by
    linarith [two_lt_two_mul_sqrt_two]
  exact lt_of_lt_of_le hstrict CHSH_quantumValue_ge

/-- **Concrete unconditional non-local game separation**: there exists a finite
non-local game (`CHSHGame`) whose quantum value strictly exceeds its classical value. -/
theorem exists_classical_lt_quantum :
    ∃ (V O : Type) (_ : Fintype V) (_ : Fintype O) (G : NonLocalGame V O),
      ClassicalValue G < QuantumValue G :=
  ⟨Fin 2, Fin 2, inferInstance, inferInstance, CHSHGame, CHSH_classical_lt_quantum⟩

end CHSHQuantumSeparation

/-- **Tsirelson's theorem for the CHSH game**: `ω^*(CHSH) = (2 + √2) / 4 = cos²(π/8)`.
The upper bound is `CHSH_quantumWin_le`; it is attained by `CHSHQuantumStrategy`. -/
theorem CHSH_quantum_value : QuantumValue CHSHGame = (2 + Real.sqrt 2) / 4 := by
  have hne : Nonempty (QuantumStrategy (Fin 2) (Fin 2)) := ⟨CHSHQuantumStrategy⟩
  exact le_antisymm (ciSup_le CHSH_quantumWin_le) CHSH_quantumValue_ge

/-! ## 6. Commuting-operator value of CHSH -/

section CommutingCHSH

variable (T : CommutingOperatorStrategy (Fin 2) (Fin 2))

/-- Observable `E_x^0 - E_x^1` for a commuting-operator strategy. -/
noncomputable def commAliceObs (x : Fin 2) :
    Matrix (Fin T.n) (Fin T.n) ℂ :=
  (T.alicePOVM x).effect 0 - (T.alicePOVM x).effect 1

noncomputable def commBobObs (y : Fin 2) :
    Matrix (Fin T.n) (Fin T.n) ℂ :=
  (T.bobPOVM y).effect 0 - (T.bobPOVM y).effect 1

private theorem commObs_herm (P : POVM n (Fin 2)) :
    (P.effect 0 - P.effect 1)ᴴ = P.effect 0 - P.effect 1 := by
  rw [Matrix.conjTranspose_sub, (P.herm 0).eq, (P.herm 1).eq]

private theorem commObs_comm (x y : Fin 2) :
    commAliceObs T x * commBobObs T y = commBobObs T y * commAliceObs T x := by
  unfold commAliceObs commBobObs
  simp only [mul_sub, sub_mul]
  rw [T.commute x y 0 0, T.commute x y 0 1, T.commute x y 1 0, T.commute x y 1 1,
    sub_sub_sub_comm]

/-- The quadratic form of `A_x B_y` in `T.state` equals the correlator
`p(0,0) - p(0,1) - p(1,0) + p(1,1)`. -/
private theorem commQuadForm_eq (x y : Fin 2) :
    (quadForm T.state (commAliceObs T x * commBobObs T y)).re
      = T.correlation x y 0 0 - T.correlation x y 0 1
        - (T.correlation x y 1 0 - T.correlation x y 1 1) := by
  have expand : commAliceObs T x * commBobObs T y
      = (T.alicePOVM x).effect 0 * (T.bobPOVM y).effect 0
        - (T.alicePOVM x).effect 0 * (T.bobPOVM y).effect 1
        - ((T.alicePOVM x).effect 1 * (T.bobPOVM y).effect 0
          - (T.alicePOVM x).effect 1 * (T.bobPOVM y).effect 1) := by
    unfold commAliceObs commBobObs; simp only [mul_sub, sub_mul]; abel
  rw [expand, quadForm_sub, quadForm_sub, quadForm_sub, Complex.sub_re, Complex.sub_re,
    Complex.sub_re, T.correlation_eq_quadForm, T.correlation_eq_quadForm,
    T.correlation_eq_quadForm, T.correlation_eq_quadForm]

/-- The CHSH winning probability for a commuting-operator strategy, expanded by verifier. -/
private theorem commCHSH_win_eq :
    commutingWin CHSHGame T = (1 / 4) *
      ((T.correlation 0 0 0 0 + T.correlation 0 0 1 1)
        + (T.correlation 0 1 0 0 + T.correlation 0 1 1 1)
        + ((T.correlation 1 0 0 0 + T.correlation 1 0 1 1)
          + (T.correlation 1 1 0 1 + T.correlation 1 1 1 0))) := by
  unfold commutingWin
  have hcard : (Fintype.card (Fin 2) : ℝ) ^ 2 = 4 := by
    rw [Fintype.card_fin]; norm_num
  rw [hcard, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  have h00 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 0) q
      then T.correlation 0 0 q.1 q.2 else 0) = T.correlation 0 0 0 0 + T.correlation 0 0 1 1 := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, CHSHGame]
  have h01 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 1) q
      then T.correlation 0 1 q.1 q.2 else 0) = T.correlation 0 1 0 0 + T.correlation 0 1 1 1 := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, CHSHGame]
  have h10 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 0) q
      then T.correlation 1 0 q.1 q.2 else 0) = T.correlation 1 0 0 0 + T.correlation 1 0 1 1 := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, CHSHGame]
  have h11 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 1) q
      then T.correlation 1 1 q.1 q.2 else 0) = T.correlation 1 1 0 1 + T.correlation 1 1 1 0 := by
    rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, CHSHGame]
  rw [h00, h01, h10, h11]

/-- The CHSH correlator `8 · win − 4` for a commuting-operator strategy. -/
private theorem commCHSH_correlator_eq :
    8 * commutingWin CHSHGame T - 4
      = (quadForm T.state (commAliceObs T 0 * commBobObs T 0
          + commAliceObs T 0 * commBobObs T 1
          + commAliceObs T 1 * commBobObs T 0
          - commAliceObs T 1 * commBobObs T 1)).re := by
  have hs : ∀ x y : Fin 2, T.correlation x y 0 0 + T.correlation x y 0 1
      + (T.correlation x y 1 0 + T.correlation x y 1 1) = 1 := by
    intro x y
    have := T.sum_correlation_eq_one x y
    rw [Fintype.sum_prod_type] at this
    simpa only [Fin.sum_univ_two] using this
  rw [quadForm_sub, quadForm_add, quadForm_add, Complex.sub_re, Complex.add_re, Complex.add_re,
    commQuadForm_eq T, commQuadForm_eq T, commQuadForm_eq T, commQuadForm_eq T, commCHSH_win_eq]
  linarith [hs 0 0, hs 0 1, hs 1 0, hs 1 1]

end CommutingCHSH

/-- **Tsirelson's bound on the commuting-operator CHSH winning probability**: every
commuting-operator strategy wins with probability at most `(2 + √2) / 4`, by the same
sum-of-squares identity that bounds tensor-product strategies.  The only hypothesis
used from `CommutingOperatorStrategy` is commutativity of Alice's and Bob's effects;
the SOS identity `tsirelson_abs_quadForm_le` handles Hermitian contractions directly. -/
theorem CHSH_commutingWin_le (T : CommutingOperatorStrategy (Fin 2) (Fin 2)) :
    commutingWin CHSHGame T ≤ (2 + Real.sqrt 2) / 4 := by
  have h := tsirelson_abs_quadForm_le
    (commAliceObs T 0) (commAliceObs T 1) (commBobObs T 0) (commBobObs T 1)
    (commObs_herm (T.alicePOVM 0)) (commObs_herm (T.alicePOVM 1))
    (commObs_herm (T.bobPOVM 0)) (commObs_herm (T.bobPOVM 1))
    (T.alicePOVM 0).one_sub_sq_posSemidef (T.alicePOVM 1).one_sub_sq_posSemidef
    (T.bobPOVM 0).one_sub_sq_posSemidef (T.bobPOVM 1).one_sub_sq_posSemidef
    (commObs_comm T 0 0) (commObs_comm T 0 1)
    (commObs_comm T 1 0) (commObs_comm T 1 1) T.state
  rw [T.state_unit, mul_one, ← commCHSH_correlator_eq] at h
  linarith [abs_le.mp h]

/-- **Tsirelson's theorem for the commuting-operator value of CHSH**:
`ω^{co}(CHSH) = (2 + √2) / 4`.  The lower bound comes from
`QuantumValue_le_CommutingOperatorValue` and the attainment `CHSH_quantum_value`;
the upper bound is the same `tsirelson_abs_quadForm_le` SOS identity, which uses
only the commutation of Alice's and Bob's effects. -/
theorem CHSH_commutingOperator_value :
    CommutingOperatorValue CHSHGame = (2 + Real.sqrt 2) / 4 := by
  have : Nonempty (CommutingOperatorStrategy (Fin 2) (Fin 2)) :=
    ⟨CHSHQuantumStrategy.toCommuting⟩
  refine le_antisymm ?_ ?_
  · exact ciSup_le (fun T => CHSH_commutingWin_le T)
  · calc (2 + Real.sqrt 2) / 4 = QuantumValue CHSHGame := CHSH_quantum_value.symm
      _ ≤ CommutingOperatorValue CHSHGame := QuantumValue_le_CommutingOperatorValue CHSHGame

/-! ## 7. The quantum Lovász sandwich (Cameron–Montanaro–Newman–Severini–Winter 2007)

`ϑ(G) ≤ χ_q(Ḡ)` (`lovaszTheta_le_quantumChromaticNumber_compl`); with `α(G) ≤ ϑ(G)` and
`χ_q(G) ≤ χ(G)` this is the sandwich `α(G) ≤ ϑ(G) ≤ χ_q(Ḡ) ≤ χ(Ḡ)`.  Consequences are
the clique bound `ω(G) ≤ χ_q(G)` and `χ_q(K_k) = k`.

Since `χ_q` asks for quantum value `1`, which need not be attained, the CMNSW argument runs
on near-optimal strategies.  For a commuting-operator strategy with Alice's vectors
`x_v^a = E_v^a ψ` and scaled loss `δ = |V|² (1 - win)`, the real Gram matrix of
`y_v^a = c x_v^a - ψ` is `c (c M - J)` with `M_vw = ∑ₐ ⟨x_v^a, x_w^a⟩`
(`CMNSW.witness_gram_re`).  Winning the diagonal questions makes Alice's and Bob's vectors
close, and winning the edges of `Ḡ` then makes `M` small off the edges of `G`
(`CMNSW.abs_gram_le`).  Pairing with a feasible point of the `ϑ(G)` SDP gives
`∑ X ≤ c + c |V|² (δ + t/2 + δ/t)` for every `t > 0` (`CMNSW.objective_le`), and letting
`δ, t → 0` gives `ϑ(G) ≤ c`.  Only the POVM structure of the effects is used, so the
commuting-operator value is bounded as well
(`lovaszTheta_le_of_commutingOperatorValue_eq_one`).
-/

section QuantumSandwich

open Matrix

namespace CMNSW

variable {n : Type*} [Fintype n]

/-- Real part of the Hermitian inner product `⟨x, y⟩ = star x ⬝ᵥ y`. -/
noncomputable def ipR (x y : n → ℂ) : ℝ := (star x ⬝ᵥ y).re

theorem ipR_comm (x y : n → ℂ) : ipR x y = ipR y x := by
  simp only [ipR, dotProduct, Pi.star_apply, Complex.re_sum, RCLike.star_def, Complex.mul_re,
    Complex.conj_re, Complex.conj_im]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem ipR_add_left (x y z : n → ℂ) : ipR (x + y) z = ipR x z + ipR y z := by
  simp [ipR, add_dotProduct]

theorem ipR_add_right (x y z : n → ℂ) : ipR x (y + z) = ipR x y + ipR x z := by
  simp [ipR, dotProduct_add]

theorem ipR_sub_left (x y z : n → ℂ) : ipR (x - y) z = ipR x z - ipR y z := by
  simp [ipR, sub_dotProduct]

theorem ipR_sub_right (x y z : n → ℂ) : ipR x (y - z) = ipR x y - ipR x z := by
  simp [ipR, dotProduct_sub]

theorem ipR_smul_left (r : ℝ) (x y : n → ℂ) : ipR ((r : ℂ) • x) y = r * ipR x y := by
  simp [ipR, star_smul, smul_dotProduct]

theorem ipR_smul_right (r : ℝ) (x y : n → ℂ) : ipR x ((r : ℂ) • y) = r * ipR x y := by
  simp [ipR, dotProduct_smul]

theorem ipR_sum_left {ι : Type*} (s : Finset ι) (x : ι → n → ℂ) (y : n → ℂ) :
    ipR (∑ i ∈ s, x i) y = ∑ i ∈ s, ipR (x i) y := by
  simp [ipR, star_sum, sum_dotProduct, Complex.re_sum]

theorem ipR_sum_right {ι : Type*} (s : Finset ι) (x : n → ℂ) (y : ι → n → ℂ) :
    ipR x (∑ i ∈ s, y i) = ∑ i ∈ s, ipR x (y i) := by
  simp [ipR, dotProduct_sum, Complex.re_sum]

theorem ipR_self (x : n → ℂ) : ipR x x = ∑ i, ‖x i‖ ^ 2 := by
  simp only [ipR, dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem ipR_self_nonneg (x : n → ℂ) : 0 ≤ ipR x x := by
  rw [ipR_self]; positivity

/-- **Weighted AM–GM for the real inner product**: `|⟨x, y⟩| ≤ (t‖x‖² + ‖y‖²/t)/2`. -/
theorem abs_ipR_le (x y : n → ℂ) {t : ℝ} (ht : 0 < t) :
    |ipR x y| ≤ (t * ipR x x + ipR y y / t) / 2 := by
  have hexp : ∀ s : ℝ, ipR ((t : ℂ) • x + (s : ℂ) • y) ((t : ℂ) • x + (s : ℂ) • y)
      = t ^ 2 * ipR x x + 2 * t * s * ipR x y + s ^ 2 * ipR y y := by
    intro s
    simp only [ipR_add_left, ipR_add_right, ipR_smul_left, ipR_smul_right, ipR_comm y x]
    ring
  have h1 := ipR_self_nonneg ((t : ℂ) • x + ((1 : ℝ) : ℂ) • y)
  have h2 := ipR_self_nonneg ((t : ℂ) • x + ((-1 : ℝ) : ℂ) • y)
  rw [hexp] at h1 h2
  have e : (t * ipR x x + ipR y y / t) / 2 = (t ^ 2 * ipR x x + ipR y y) / (2 * t) := by
    field_simp
  rw [e, le_div_iff₀ (by positivity)]
  cases abs_cases (ipR x y) <;> nlinarith

/-- For a Hermitian `E`, `⟨ψ, E u⟩ = ⟨E ψ, u⟩`. -/
theorem star_dotProduct_mulVec_of_herm {E : Matrix n n ℂ} (hE : Eᴴ = E) (ψ u : n → ℂ) :
    star ψ ⬝ᵥ (E *ᵥ u) = star (E *ᵥ ψ) ⬝ᵥ u := by
  rw [dotProduct_mulVec, star_mulVec, hE]

variable [DecidableEq n]

/-- An effect `0 ≤ E ≤ 1` satisfies `E² ≤ E`: `E - E² = E(1-E)E + (1-E)E(1-E)`. -/
theorem effect_sub_sq_posSemidef {E : Matrix n n ℂ} (hE : E.PosSemidef)
    (h1E : (1 - E).PosSemidef) : (E - E * E).PosSemidef := by
  have hH : Eᴴ = E := hE.isHermitian.eq
  have t0 := h1E.conjTranspose_mul_mul_same E
  have t1 := hE.conjTranspose_mul_mul_same (1 - E)
  rw [hH] at t0
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH] at t1
  have key : E - E * E = E * (1 - E) * E + (1 - E) * E * (1 - E) := by noncomm_ring
  rw [key]; exact t0.add t1

/-- **Contraction**: for an effect `E`, `‖E ψ‖² ≤ ⟨ψ, E ψ⟩`. -/
theorem ipR_mulVec_self_le {E : Matrix n n ℂ} (hE : E.PosSemidef)
    (h1E : (1 - E).PosSemidef) (ψ : n → ℂ) :
    ipR (E *ᵥ ψ) (E *ᵥ ψ) ≤ ipR ψ (E *ᵥ ψ) := by
  have h := quadForm_re_nonneg (effect_sub_sq_posSemidef hE h1E) ψ
  have h2 : star ψ ⬝ᵥ ((E * E) *ᵥ ψ) = star (E *ᵥ ψ) ⬝ᵥ (E *ᵥ ψ) := by
    rw [← mulVec_mulVec, star_dotProduct_mulVec_of_herm hE.isHermitian.eq]
  rw [quadForm_sub, Complex.sub_re, quadForm, quadForm, h2] at h
  unfold ipR; linarith

end CMNSW

namespace NonLocalGame

variable {n : ℕ} {O : Type*} [Fintype O]

theorem POVM.sum_mulVec (P : POVM n O) (ψ : Fin n → ℂ) : ∑ a, P.effect a *ᵥ ψ = ψ := by
  rw [← Matrix.sum_mulVec, P.sum_eq_one, one_mulVec]

theorem POVM.one_sub_posSemidef [DecidableEq O] (P : POVM n O) (a : O) :
    (1 - P.effect a).PosSemidef := by
  have h := P.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h
  rw [← h, add_sub_cancel_left]
  exact Matrix.posSemidef_sum _ fun b _ => P.posSemidef b

theorem POVM.ipR_effect_le [DecidableEq O] (P : POVM n O) (a : O) (ψ : Fin n → ℂ) :
    CMNSW.ipR (P.effect a *ᵥ ψ) (P.effect a *ᵥ ψ) ≤ CMNSW.ipR ψ (P.effect a *ᵥ ψ) :=
  CMNSW.ipR_mulVec_self_le (P.posSemidef a) (P.one_sub_posSemidef a) ψ

/-- `∑ₐ ‖Eₐ ψ‖² ≤ ‖ψ‖²` for any POVM. -/
theorem POVM.sum_ipR_effect_le [DecidableEq O] (P : POVM n O) (ψ : Fin n → ℂ) :
    ∑ a, CMNSW.ipR (P.effect a *ᵥ ψ) (P.effect a *ᵥ ψ) ≤ CMNSW.ipR ψ ψ := by
  calc ∑ a, CMNSW.ipR (P.effect a *ᵥ ψ) (P.effect a *ᵥ ψ)
      ≤ ∑ a, CMNSW.ipR ψ (P.effect a *ᵥ ψ) :=
        Finset.sum_le_sum fun a _ => P.ipR_effect_le a ψ
    _ = CMNSW.ipR ψ ψ := by rw [← CMNSW.ipR_sum_right, P.sum_mulVec]

variable {V : Type*} [Fintype V]

theorem CommutingOperatorStrategy.ipR_state (T : CommutingOperatorStrategy V O) :
    CMNSW.ipR T.state T.state = 1 := by
  rw [CMNSW.ipR_self, T.state_unit]

/-- A commuting-operator correlation is the real inner product `⟨E_v^a ψ, F_w^b ψ⟩`. -/
theorem CommutingOperatorStrategy.correlation_eq_ipR (T : CommutingOperatorStrategy V O)
    (v w : V) (a b : O) :
    T.correlation v w a b = CMNSW.ipR ((T.alicePOVM v).effect a *ᵥ T.state)
      ((T.bobPOVM w).effect b *ᵥ T.state) := by
  rw [T.correlation_eq_quadForm, quadForm, ← mulVec_mulVec,
    CMNSW.star_dotProduct_mulVec_of_herm ((T.alicePOVM v).herm a).eq]
  rfl

/-- The total losing mass on any single question pair is at most `|V|²` times the
loss `1 - win` of a commuting-operator strategy. -/
theorem CommutingOperatorStrategy.sum_loss_le [Nonempty V] (G : NonLocalGame V O)
    (T : CommutingOperatorStrategy V O) (p : V × V) :
    ∑ q : O × O, (if G.verifier p q then 0 else T.correlation p.1 p.2 q.1 q.2)
      ≤ (Fintype.card V : ℝ) ^ 2 * (1 - commutingWin G T) := by
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  have hsplit : ∀ p : V × V, ∀ q : O × O,
      (if G.verifier p q then 0 else T.correlation p.1 p.2 q.1 q.2)
        = T.correlation p.1 p.2 q.1 q.2
          - (if G.verifier p q then T.correlation p.1 p.2 q.1 q.2 else 0) := by
    intro p q; split_ifs <;> ring
  have htot : ∑ p : V × V, ∑ q : O × O,
      (if G.verifier p q then 0 else T.correlation p.1 p.2 q.1 q.2)
        = (Fintype.card V : ℝ) ^ 2 * (1 - commutingWin G T) := by
    simp_rw [hsplit, Finset.sum_sub_distrib, T.sum_correlation_eq_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, nsmul_eq_mul, commutingWin]
    push_cast
    field_simp
  rw [← htot]
  refine Finset.single_le_sum (f := fun p : V × V => ∑ q : O × O,
      (if G.verifier p q then 0 else T.correlation p.1 p.2 q.1 q.2))
    (fun p _ => Finset.sum_nonneg fun q _ => ?_) (Finset.mem_univ p)
  split_ifs
  · exact le_rfl
  · exact T.correlation_nonneg _ _ _ _

end NonLocalGame

namespace CMNSW

open NonLocalGame

/-- A sum over answer pairs of the diagonal terms. -/
theorem sum_prod_ite_eq {c : ℕ} (f : Fin c → Fin c → ℝ) :
    ∑ q : Fin c × Fin c, (if q.1 = q.2 then f q.1 q.2 else 0) = ∑ a, f a a := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => by simp

/-- The entries of a unit-trace PSD matrix are bounded by `1` in absolute value. -/
theorem abs_apply_le_one {V : Type*} [Fintype V] [DecidableEq V] {X : Matrix V V ℝ}
    (hX : X.PosSemidef) (htr : ∑ i, X i i = 1) (i j : V) : |X i j| ≤ 1 := by
  have hdiag_nn : ∀ k, 0 ≤ X k k := fun k => hX.diag_nonneg
  have hdiag_le : ∀ k, X k k ≤ 1 := fun k => by
    rw [← htr]
    exact Finset.single_le_sum (f := fun k => X k k) (fun k _ => hdiag_nn k) (Finset.mem_univ k)
  have he : ∀ a b : V, (Pi.single a (1 : ℝ)) ⬝ᵥ (X *ᵥ Pi.single b 1) = X a b := by
    intro a b
    rw [single_dotProduct, one_mul]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsq := posSemidef_bilinForm_sq_le hX (Pi.single i 1) (Pi.single j 1)
  simp only [he] at hsq
  have h1 : X i j ^ 2 ≤ 1 :=
    hsq.trans ((mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag_nn j) zero_le_one).trans
      (le_of_eq (one_mul 1)))
  exact (sq_le_one_iff_abs_le_one _).mp h1

/-- The real part of a complex PSD matrix is a real PSD matrix. -/
theorem re_posSemidef {V : Type*} [Fintype V] {H : Matrix V V ℂ} (hH : H.PosSemidef) :
    (Matrix.of fun v w => (H v w).re).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z => ?_
  · ext v w
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial]
    rw [← hH.isHermitian.apply v w, Complex.star_def, Complex.conj_re]
  · have h := hH.re_dotProduct_nonneg (fun v => (z v : ℂ))
    convert h using 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      RCLike.star_def, Complex.conj_ofReal, RCLike.re_to_complex, Complex.re_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {c : ℕ} (T : CommutingOperatorStrategy V (Fin c))

/-- Alice's post-measurement vectors `E_v^a ψ`. -/
noncomputable def aVec (v : V) (a : Fin c) : Fin T.n → ℂ := (T.alicePOVM v).effect a *ᵥ T.state

/-- Bob's post-measurement vectors `F_v^a ψ`. -/
noncomputable def bVec (v : V) (a : Fin c) : Fin T.n → ℂ := (T.bobPOVM v).effect a *ᵥ T.state

/-- The scaled loss `δ = |V|² (1 - win)` of a strategy for the `(Ḡ, c)`-coloring game. -/
noncomputable def scaledLoss : ℝ :=
  (Fintype.card V : ℝ) ^ 2 * (1 - commutingWin (GraphColoringGame Gᶜ c) T)

/-- The Gram matrix `M v w = ∑ₐ ⟨E_v^a ψ, E_w^a ψ⟩` of Alice's vectors. -/
noncomputable def gram (v w : V) : ℝ := ∑ a, ipR (aVec T v a) (aVec T w a)

theorem scaledLoss_nonneg : 0 ≤ scaledLoss G T := by
  have := commutingWin_le_one (GraphColoringGame Gᶜ c) T
  unfold scaledLoss; have : 0 ≤ 1 - commutingWin (GraphColoringGame Gᶜ c) T := by linarith
  positivity

omit [DecidableEq V] in
theorem sum_aVec (v : V) : ∑ a, aVec T v a = T.state := (T.alicePOVM v).sum_mulVec _

omit [DecidableEq V] in
theorem sum_ipR_aVec_le (v : V) : ∑ a, ipR (aVec T v a) (aVec T v a) ≤ 1 :=
  T.ipR_state ▸ (T.alicePOVM v).sum_ipR_effect_le T.state

omit [DecidableEq V] in
theorem sum_ipR_bVec_le (v : V) : ∑ a, ipR (bVec T v a) (bVec T v a) ≤ 1 :=
  T.ipR_state ▸ (T.bobPOVM v).sum_ipR_effect_le T.state

variable [Nonempty V]

/-- On a diagonal question `(v, v)` the players agree up to the loss. -/
theorem one_sub_le_sum_ipR_diag (v : V) :
    1 - scaledLoss G T ≤ ∑ a, ipR (aVec T v a) (bVec T v a) := by
  have h := T.sum_loss_le (GraphColoringGame Gᶜ c) (v, v)
  have hsum := T.sum_correlation_eq_one v v
  have hver : ∀ q : Fin c × Fin c,
      (if (GraphColoringGame Gᶜ c).verifier (v, v) q then 0 else T.correlation v v q.1 q.2)
        = T.correlation v v q.1 q.2
          - (if q.1 = q.2 then T.correlation v v q.1 q.2 else 0) := by
    rintro ⟨a, b⟩
    by_cases hab : a = b <;> simp [GraphColoringGame, hab]
  simp_rw [hver, Finset.sum_sub_distrib, hsum, sum_prod_ite_eq] at h
  have hc : ∀ a, ipR (aVec T v a) (bVec T v a) = T.correlation v v a a :=
    fun a => (T.correlation_eq_ipR v v a a).symm
  simp_rw [hc]
  unfold scaledLoss; linarith

/-- On a question `(v, w)` with `v ≁ w` in `G` (an edge of `Ḡ`), equal answers have
total probability at most the loss. -/
theorem sum_correlation_offdiag_le {v w : V} (hvw : v ≠ w) (hadj : ¬ G.Adj v w) :
    ∑ a, T.correlation v w a a ≤ scaledLoss G T := by
  have h := T.sum_loss_le (GraphColoringGame Gᶜ c) (v, w)
  have hver : ∀ q : Fin c × Fin c,
      (if (GraphColoringGame Gᶜ c).verifier (v, w) q then 0 else T.correlation v w q.1 q.2)
        = (if q.1 = q.2 then T.correlation v w q.1 q.2 else 0) := by
    rintro ⟨a, b⟩
    by_cases hab : a = b <;> simp [GraphColoringGame, hab, hvw, hadj]
  simp_rw [hver, sum_prod_ite_eq] at h
  exact h

/-- Alice's and Bob's vectors are `2δ`-close in total squared norm. -/
theorem sum_ipR_sub_le (v : V) :
    ∑ a, ipR (aVec T v a - bVec T v a) (aVec T v a - bVec T v a) ≤ 2 * scaledLoss G T := by
  have hexp : ∀ a, ipR (aVec T v a - bVec T v a) (aVec T v a - bVec T v a)
      = ipR (aVec T v a) (aVec T v a) - 2 * ipR (aVec T v a) (bVec T v a)
        + ipR (bVec T v a) (bVec T v a) := by
    intro a
    simp only [ipR_sub_left, ipR_sub_right, ipR_comm (bVec T v a) (aVec T v a)]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [sum_ipR_aVec_le T v, sum_ipR_bVec_le T v, one_sub_le_sum_ipR_diag G T v]

/-- **Approximate orthogonality**: off the edges of `G`, Alice's vector families at `v`
and `w` have Gram entry at most `δ + t/2 + δ/t` in absolute value. -/
theorem abs_gram_le {v w : V} (hvw : v ≠ w) (hadj : ¬ G.Adj v w) {t : ℝ} (ht : 0 < t) :
    |gram T v w| ≤ scaledLoss G T + t / 2 + scaledLoss G T / t := by
  set δ := scaledLoss G T
  have hsplit : gram T v w = ∑ a, T.correlation v w a a
      + ∑ a, ipR (aVec T v a) (aVec T w a - bVec T w a) := by
    rw [gram, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [T.correlation_eq_ipR, ipR_sub_right]
    simp only [aVec, bVec]; ring
  have hc0 : 0 ≤ ∑ a, T.correlation v w a a :=
    Finset.sum_nonneg fun a _ => T.correlation_nonneg _ _ _ _
  have hc1 := sum_correlation_offdiag_le G T hvw hadj
  have hd : |∑ a, ipR (aVec T v a) (aVec T w a - bVec T w a)| ≤ (t * 1 + 2 * δ / t) / 2 := by
    calc |∑ a, ipR (aVec T v a) (aVec T w a - bVec T w a)|
        ≤ ∑ a, |ipR (aVec T v a) (aVec T w a - bVec T w a)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (t * ipR (aVec T v a) (aVec T v a)
            + ipR (aVec T w a - bVec T w a) (aVec T w a - bVec T w a) / t) / 2 :=
          Finset.sum_le_sum fun a _ => abs_ipR_le _ _ ht
      _ = (t * ∑ a, ipR (aVec T v a) (aVec T v a)
            + (∑ a, ipR (aVec T w a - bVec T w a) (aVec T w a - bVec T w a)) / t) / 2 := by
          simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      _ ≤ (t * 1 + 2 * δ / t) / 2 := by
          gcongr
          · exact sum_ipR_aVec_le T v
          · exact sum_ipR_sub_le G T w
  rw [hsplit]
  calc |∑ a, T.correlation v w a a + ∑ a, ipR (aVec T v a) (aVec T w a - bVec T w a)|
      ≤ |∑ a, T.correlation v w a a| + |∑ a, ipR (aVec T v a) (aVec T w a - bVec T w a)| :=
        abs_add_le _ _
    _ ≤ δ + (t * 1 + 2 * δ / t) / 2 := by
        rw [abs_of_nonneg hc0]; exact add_le_add hc1 hd
    _ = δ + t / 2 + δ / t := by ring

omit [Nonempty V] in
/-- The CMNSW vectors `y_v^a = c · E_v^a ψ - ψ`. -/
noncomputable def yVec (v : V) (a : Fin c) : Fin T.n → ℂ := ((c : ℝ) : ℂ) • aVec T v a - T.state

/-- The matrix whose columns stack the vectors `(y_v^a)_a`; its Gram matrix is the
CMNSW witness. -/
noncomputable def witness : Matrix (Fin c × Fin T.n) V ℂ := Matrix.of fun q v => yVec T v q.1 q.2

omit [Nonempty V] [DecidableEq V] in
/-- The real Gram matrix of the CMNSW vectors is `c · (c · M - J)`. -/
theorem witness_gram_re (v w : V) :
    (((witness T)ᴴ * witness T) v w).re = c * (c * gram T v w - 1) := by
  have h1 : (((witness T)ᴴ * witness T) v w).re = ∑ a, ipR (yVec T v a) (yVec T w a) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [ipR, dotProduct, witness, Matrix.conjTranspose_apply, Complex.re_sum]
  have h2 : ∀ a, ipR (yVec T v a) (yVec T w a)
      = c ^ 2 * ipR (aVec T v a) (aVec T w a) - c * ipR (aVec T v a) T.state
        - c * ipR T.state (aVec T w a) + ipR T.state T.state := by
    intro a
    simp only [yVec, ipR_sub_left, ipR_sub_right, ipR_smul_left, ipR_smul_right]
    ring
  have hl : ∑ a, ipR (aVec T v a) T.state = 1 := by
    rw [← ipR_sum_left, sum_aVec, T.ipR_state]
  have hr : ∑ a, ipR T.state (aVec T w a) = 1 := by
    rw [← ipR_sum_right, sum_aVec, T.ipR_state]
  rw [h1]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hl, hr,
    T.ipR_state, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  unfold gram
  ring

/-- **CMNSW bound for one strategy.**  For any commuting-operator strategy for the
`(Ḡ, c)`-coloring game with scaled loss `δ`, every feasible point of the `ϑ(G)` SDP has
objective at most `c + c |V|² (δ + t/2 + δ/t)`, for every `t > 0`. -/
theorem objective_le (hc : 0 < c) {X : Matrix V V ℝ} (hX : lovaszThetaFeasible G X)
    {t : ℝ} (ht : 0 < t) :
    ∑ v, ∑ w, X v w ≤ c + c * (Fintype.card V : ℝ) ^ 2 *
      (scaledLoss G T + t / 2 + scaledLoss G T / t) := by
  obtain ⟨_, hPSD, htr, hedge⟩ := hX
  set ε := scaledLoss G T + t / 2 + scaledLoss G T / t with hεdef
  have hε : 0 ≤ ε := by have := scaledLoss_nonneg G T; positivity
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hnn := posSemidef_sum_mul_nonneg hPSD
    (re_posSemidef (Matrix.posSemidef_conjTranspose_mul_self (witness T)))
  simp only [witness_gram_re, Matrix.of_apply] at hnn
  have e : ∑ v, ∑ w, X v w * (c * (c * gram T w v - 1))
      = c * (c * ∑ v, ∑ w, X v w * gram T w v - ∑ v, ∑ w, X v w) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  rw [e] at hnn
  have hkey : ∑ v, ∑ w, X v w ≤ c * ∑ v, ∑ w, X v w * gram T w v := by
    have := (mul_nonneg_iff_of_pos_left hcR).mp hnn
    linarith
  have hterm : ∀ v w, X v w * gram T w v ≤ (if v = w then X v v else 0) + ε := by
    intro v w
    by_cases hvw : v = w
    · subst hvw
      rw [ite_eq_left rfl]
      have hg : gram T v v ≤ 1 := sum_ipR_aVec_le T v
      nlinarith [hPSD.diag_nonneg (i := v)]
    · rw [ite_eq_right hvw, zero_add]
      by_cases hadj : G.Adj v w
      · rw [hedge v w hadj, zero_mul]; exact hε
      · have h1 := abs_apply_le_one hPSD htr v w
        have h2 := abs_gram_le G T (Ne.symm hvw) (fun h => hadj h.symm) ht
        calc X v w * gram T w v ≤ |X v w * gram T w v| := le_abs_self _
          _ = |X v w| * |gram T w v| := abs_mul _ _
          _ ≤ 1 * ε := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
          _ = ε := one_mul _
  have hsum : ∑ v, ∑ w, X v w * gram T w v ≤ 1 + (Fintype.card V : ℝ) ^ 2 * ε := by
    calc ∑ v, ∑ w, X v w * gram T w v
        ≤ ∑ v, ∑ w, ((if v = w then X v v else 0) + ε) :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => hterm v w
      _ = 1 + (Fintype.card V : ℝ) ^ 2 * ε := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
            htr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  calc ∑ v, ∑ w, X v w ≤ c * ∑ v, ∑ w, X v w * gram T w v := hkey
    _ ≤ c * (1 + (Fintype.card V : ℝ) ^ 2 * ε) := mul_le_mul_of_nonneg_left hsum hcR.le
    _ = c + c * (Fintype.card V : ℝ) ^ 2 * ε := by ring

end CMNSW

/-- A real number bounded by `c + K (t² + t/2 + t)` for every `t > 0` is at most `c`. -/
private theorem le_of_forall_pos_le_add_poly {s c K : ℝ} (hK : 0 ≤ K)
    (h : ∀ t > 0, s ≤ c + K * (t ^ 2 + t / 2 + t)) : s ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set t := min 1 (ε / (3 * K + 1))
  have ht : 0 < t := lt_min one_pos (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t * (3 * K + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsq : K * t ^ 2 ≤ K * t := mul_le_mul_of_nonneg_left (by nlinarith) hK
  have := h t ht
  nlinarith [mul_nonneg hK ht.le]

/-- On an empty vertex type the Lovász number is `0`. -/
theorem lovaszTheta_eq_zero_of_isEmpty {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : lovaszTheta G = 0 := by
  have hempty : { v : ℝ | ∃ X : Matrix V V ℝ,
      lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro v ⟨X, ⟨_, _, htr, _⟩, _⟩
    simp at htr
  unfold lovaszTheta
  rw [hempty, Real.sSup_empty]

/-- The commuting-operator value of a game is at most `1`. -/
theorem NonLocalGame.CommutingOperatorValue_le_one {V O : Type*} [Fintype V] [Fintype O]
    (G : NonLocalGame V O) : CommutingOperatorValue G ≤ 1 := by
  rcases isEmpty_or_nonempty (CommutingOperatorStrategy V O) with h | h
  · simp [CommutingOperatorValue]
  · exact ciSup_le (commutingWin_le_one G)

/-- A strategy with `0` answers forces an empty question set: a POVM indexed by `Fin 0`
sums to `0 = 1`, which kills the unit state. -/
theorem NonLocalGame.CommutingOperatorStrategy.pos_of_nonempty {V : Type*} [Fintype V]
    [Nonempty V] {c : ℕ} (T : CommutingOperatorStrategy V (Fin c)) : 0 < c := by
  rcases Nat.eq_zero_or_pos c with rfl | h
  · obtain ⟨v⟩ := ‹Nonempty V›
    have h01 : (1 : Matrix (Fin T.n) (Fin T.n) ℂ) = 0 := by
      rw [← (T.alicePOVM v).sum_eq_one]; simp
    have hψ : T.state = 0 := by rw [← one_mulVec T.state, h01, zero_mulVec]
    have hu := T.state_unit
    simp [hψ] at hu
  · exact h

/-- **The commuting-operator quantum Lovász sandwich** (Cameron–Montanaro–Newman–
Severini–Winter): if the `(Ḡ, c)`-coloring game has commuting-operator value `1`, then
`ϑ(G) ≤ c`.  The value need not be attained: the CMNSW witness is built from
near-optimal strategies and the error vanishes in the limit. -/
theorem lovaszTheta_le_of_commutingOperatorValue_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (h : CommutingOperatorValue (GraphColoringGame Gᶜ c) = 1) :
    lovaszTheta G ≤ c := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lovaszTheta_eq_zero_of_isEmpty]; positivity
  have hne : Nonempty (CommutingOperatorStrategy V (Fin c)) := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    rw [CommutingOperatorValue, Real.iSup_of_isEmpty] at h
    exact zero_ne_one h
  have hc := (Classical.choice hne).pos_of_nonempty
  have hN : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
    have : 0 < Fintype.card V := Fintype.card_pos
    positivity
  obtain ⟨X₀, hX₀⟩ := lovaszThetaFeasible_nonempty G
  refine csSup_le ⟨_, X₀, hX₀, rfl⟩ ?_
  rintro s ⟨X, hX, rfl⟩
  refine le_of_forall_pos_le_add_poly (K := c * (Fintype.card V : ℝ) ^ 2) (by positivity)
    fun t ht => ?_
  obtain ⟨T, hT⟩ : ∃ T, 1 - t ^ 2 / (Fintype.card V : ℝ) ^ 2
      < commutingWin (GraphColoringGame Gᶜ c) T := by
    refine exists_lt_of_lt_ciSup ?_
    rw [← CommutingOperatorValue, h]
    have : 0 < t ^ 2 / (Fintype.card V : ℝ) ^ 2 := by positivity
    linarith
  have hδ : CMNSW.scaledLoss G T ≤ t ^ 2 := by
    unfold CMNSW.scaledLoss
    have h1 : 1 - commutingWin (GraphColoringGame Gᶜ c) T < t ^ 2 / (Fintype.card V : ℝ) ^ 2 := by
      linarith
    have h2 := (lt_div_iff₀ hN).mp h1
    linarith
  have hδt : CMNSW.scaledLoss G T / t ≤ t := by
    rw [div_le_iff₀ ht]; nlinarith
  calc ∑ v, ∑ w, X v w
      ≤ c + c * (Fintype.card V : ℝ) ^ 2 *
          (CMNSW.scaledLoss G T + t / 2 + CMNSW.scaledLoss G T / t) :=
        CMNSW.objective_le G T hc hX ht
    _ ≤ c + c * (Fintype.card V : ℝ) ^ 2 * (t ^ 2 + t / 2 + t) := by
        gcongr

/-- **Tensor-product quantum Lovász sandwich**: `ω^*(Ḡ, c) = 1` implies `ϑ(G) ≤ c`. -/
theorem lovaszTheta_le_of_quantumValue_eq_one
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : ℕ) (h : QuantumValue (GraphColoringGame Gᶜ c) = 1) :
    lovaszTheta G ≤ c :=
  lovaszTheta_le_of_commutingOperatorValue_eq_one G c
    (le_antisymm (NonLocalGame.CommutingOperatorValue_le_one _)
      (h ▸ QuantumValue_le_CommutingOperatorValue _))

/-- **`ϑ(G) ≤ χ_q(Ḡ)`** (Cameron–Montanaro–Newman–Severini–Winter 2007). -/
theorem lovaszTheta_le_quantumChromaticNumber_compl
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G ≤ quantumChromaticNumber Gᶜ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lovaszTheta_eq_zero_of_isEmpty]; positivity
  · exact lovaszTheta_le_of_quantumValue_eq_one G _ (quantumValue_quantumChromaticNumber Gᶜ)

/-- `χ_q` depends only on the graph, not on the chosen decidability instance. -/
theorem quantumChromaticNumber_congr {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G = H) :
    quantumChromaticNumber G = quantumChromaticNumber H := by
  subst h; congr!

/-- **The clique bound `ω(G) ≤ χ_q(G)`**, through `ω(G) = α(Ḡ) ≤ ϑ(Ḡ) ≤ χ_q(G)`. -/
theorem cliqueNum_le_quantumChromaticNumber
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.cliqueNum ≤ quantumChromaticNumber G := by
  have h1 := alpha_le_lovaszTheta Gᶜ
  have h2 := lovaszTheta_le_quantumChromaticNumber_compl Gᶜ
  have h3 : independenceNumber Gᶜ = G.cliqueNum := by rw [independenceNumber, compl_compl]
  rw [h3] at h1
  rw [quantumChromaticNumber_congr (compl_compl G)] at h2
  exact_mod_cast h1.trans h2

/-- **`χ_q(K_k) = k`**: the complete graph has no quantum advantage in coloring. -/
theorem quantumChromaticNumber_top (k : ℕ) :
    quantumChromaticNumber (⊤ : SimpleGraph (Fin k)) = k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · unfold quantumChromaticNumber
    rw [Nat.sInf_eq_zero]
    right
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : QuantumValue (GraphColoringGame (⊤ : SimpleGraph (Fin 0)) m) ≤ 0 :=
      Real.iSup_le (fun S => by simp [quantumWin]) le_rfl
    linarith
  · have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine le_antisymm ?_ ?_
    · have := quantumChromaticNumber_le_chromaticNumber (⊤ : SimpleGraph (Fin k))
      rwa [SimpleGraph.chromaticNumber_top, Fintype.card_fin, ENat.toNat_natCast] at this
    · have := cliqueNum_le_quantumChromaticNumber (⊤ : SimpleGraph (Fin k))
      rwa [SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card, Fintype.card_fin] at this

end QuantumSandwich

/-! ## 8. Open problems and conjectures -/


/-- **Open conjecture (Tsirelson dimension witnesses for graph coloring).** -/
def TsirelsonDimensionWitnessConjecture : Prop :=
  ∃ B : ℕ → ℕ → ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
      (∃ S : QuantumStrategy V (Fin k), quantumWin (GraphColoringGame G k) S = 1) →
      ∃ S : QuantumStrategy V (Fin k),
        S.nA ≤ B (Fintype.card V) k ∧ S.nB ≤ B (Fintype.card V) k ∧
        quantumWin (GraphColoringGame G k) S = 1

/-- **Open conjecture (synchronous Tsirelson equality for coloring games).** -/
def SynchronousTsirelsonConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    QuantumValue (GraphColoringGame G k) = 1 →
      ∃ S : QuantumStrategy V (Fin k),
        S.nA = S.nB ∧ quantumWin (GraphColoringGame G k) S = 1

end Graphplay
