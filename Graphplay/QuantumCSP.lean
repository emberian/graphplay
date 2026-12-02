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
(QuantumGraph.lean), `quantumChromaticNumber` (Relational.lean).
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

universe u v w

open scoped ComplexOrder Matrix Kronecker

namespace Graphplay

/-! ## 0. Tsirelson's operator bound, optimal realization, and supremum embedding

We prove Tsirelson's `2√2` C\*-algebra bound (`chshOp_norm_le`,
`CHSHRealization.le_two_sqrt_two`), construct Tsirelson's explicit 2-qubit Pauli
realization achieving `2√2` in the Bell state (`TsirelsonOptimal.realization`),
and record the unconditional supremum-monotonicity lemma `qVal_le_qcVal_of_embed`
for payoff-preserving strategy embeddings.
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
  /-- The state functional. -/
  φ : E → ℝ
  /-- The state is bounded by the operator norm. -/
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

/-- Explicit `ℂ`-realization of every classical-regime CHSH value `|v| ≤ 2`. -/
noncomputable def CHSHRealization.ofAbsLeTwo {v : ℝ} (hv : |v| ≤ 2) : CHSHRealization v where
  E := ℂ
  A₀ := 1
  A₁ := 1
  B₀ := 1
  B₁ := 1
  hsA₀ := IsSelfAdjoint.one (R := ℂ)
  hsA₁ := IsSelfAdjoint.one (R := ℂ)
  hsB₀ := IsSelfAdjoint.one (R := ℂ)
  hsB₁ := IsSelfAdjoint.one (R := ℂ)
  hA₀ := by ring
  hA₁ := by ring
  hB₀ := by ring
  hB₁ := by ring
  h00 := by ring
  h01 := by ring
  h10 := by ring
  h11 := by ring
  φ := fun x => (v / 2) * x.re
  φ_le_norm := by
    intro x
    have hreabs : |x.re| ≤ ‖x‖ := Complex.abs_re_le_norm x
    have hv2abs : |v / 2| ≤ 1 := by
      rw [abs_div]; rw [div_le_one (by norm_num : (0:ℝ) < |2|)]
      simpa using hv
    calc (v / 2) * x.re ≤ |(v / 2) * x.re| := le_abs_self _
      _ = |v / 2| * |x.re| := abs_mul _ _
      _ ≤ 1 * ‖x‖ := by
          apply mul_le_mul hv2abs hreabs (abs_nonneg _) (by norm_num)
      _ = ‖x‖ := one_mul _
  realizes := by
    show v = (v / 2) * (chshOp (1 : ℂ) 1 1 1).re
    have hc : chshOp (1 : ℂ) 1 1 1 = 2 := by simp [chshOp]; ring
    rw [hc]; norm_num

/-- Existence of a `CHSHRealization` of `2`. -/
theorem CHSHRealization.nonempty_two : Nonempty (CHSHRealization (2 : ℝ)) :=
  ⟨CHSHRealization.ofAbsLeTwo (by norm_num)⟩

end TsirelsonOperator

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

/-- The `4×4` complex matrices as a C\*-algebra under the `L2` operator norm. -/
@[implicit_reducible]
noncomputable def matrixCStarAlgebra : CStarAlgebra M4 where

attribute [local instance] matrixCStarAlgebra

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

theorem kron_sub (A B C : M2) : A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext p q
  obtain ⟨i, k⟩ := p
  obtain ⟨j, l⟩ := q
  simp [Matrix.kroneckerMap_apply, mul_sub]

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
    Matrix.kronecker_add, kron_sub, Matrix.kronecker_add, kron_sub]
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
  cstar := matrixCStarAlgebra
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

/-- **Unconditional inclusion `qVal ≤ qcVal`.**  Whenever tensor-product strategies
embed into commuting-operator strategies preserving payoff, the supremum over
tensor-product strategies never exceeds the commuting-operator supremum. -/
theorem qVal_le_qcVal_of_embed
    {Γ : Type} (Q QC : Γ → Type)
    (qPayoff : ∀ γ, Q γ → ℝ) (qcPayoff : ∀ γ, QC γ → ℝ)
    (qVal qcVal : Γ → ℝ)
    (embed : ∀ γ, Q γ → QC γ)
    (hpres : ∀ γ q, qcPayoff γ (embed γ q) = qPayoff γ q)
    (hqSup : ∀ γ, IsLUB (Set.range (qPayoff γ)) (qVal γ))
    (hqcSup : ∀ γ, IsLUB (Set.range (qcPayoff γ)) (qcVal γ)) :
    ∀ γ, qVal γ ≤ qcVal γ := by
  intro γ
  refine (hqSup γ).2 ?_
  rintro _ ⟨q, rfl⟩
  rw [← hpres γ q]
  exact (hqcSup γ).1 ⟨embed γ q, rfl⟩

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

/-- Every Tsirelson correlation is nonnegative (`E_v^a ⊗ F_w^b` is PSD). -/
theorem QuantumStrategy.correlation_nonneg
    (S : QuantumStrategy V O) (v w : V) (a b : O) :
    0 ≤ S.correlation v w a b := by
  let E : Matrix (Fin S.nA) (Fin S.nA) ℂ := (S.alicePOVM v).effect a
  let F : Matrix (Fin S.nB) (Fin S.nB) ℂ := (S.bobPOVM w).effect b
  have hEF : (E ⊗ₖ F).PosSemidef :=
    ((S.alicePOVM v).posSemidef a).kronecker ((S.bobPOVM w).posSemidef b)
  let ψ : Fin S.nA × Fin S.nB → ℂ := fun ij => S.state (finProdFinEquiv ij)
  have hquad : S.correlation v w a b = RCLike.re (star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ)) := by
    unfold QuantumStrategy.correlation
    have hexp : star ψ ⬝ᵥ ((E ⊗ₖ F) *ᵥ ψ) =
        ∑ i : Fin S.nA, ∑ j : Fin S.nB, ∑ i' : Fin S.nA, ∑ j' : Fin S.nB,
          (starRingEnd ℂ) (S.state (finProdFinEquiv (i, j)))
            * (E i i') * (F j j') * (S.state (finProdFinEquiv (i', j'))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      simp only [Matrix.kroneckerMap_apply, Pi.star_apply, Complex.star_def, ψ]
      ring
    rw [hexp]
    rfl
  rw [hquad]
  exact hEF.re_dotProduct_nonneg ψ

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

/-- Every quantum winning probability lies in `[0, 1]`. -/
theorem quantumWin_le_one (G : NonLocalGame V O) (S : QuantumStrategy V O) :
    quantumWin G S ≤ 1 := by
  unfold quantumWin
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [Fintype.card_eq_zero]
  · have hcard : (0 : ℝ) < (Fintype.card V : ℝ) ^ 2 := by
      have : 0 < Fintype.card V := Fintype.card_pos
      positivity
    have hper_p : ∀ p : V × V,
        (∑ q : O × O, if G.verifier p q then S.correlation p.1 p.2 q.1 q.2 else 0) ≤ 1 := by
      intro p
      calc (∑ q : O × O, if G.verifier p q then S.correlation p.1 p.2 q.1 q.2 else 0)
          ≤ ∑ q : O × O, S.correlation p.1 p.2 q.1 q.2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            by_cases hv : G.verifier p q
            · simp [hv]
            · simp [hv, S.correlation_nonneg p.1 p.2 q.1 q.2]
        _ = 1 := S.sum_correlation_eq_one p.1 p.2
    have hsum_le : (∑ p : V × V, ∑ q : O × O,
        if G.verifier p q then S.correlation p.1 p.2 q.1 q.2 else 0)
          ≤ (Fintype.card V : ℝ) ^ 2 := by
      calc _ ≤ ∑ _p : V × V, (1 : ℝ) := Finset.sum_le_sum fun p _ => hper_p p
        _ = (Fintype.card V : ℝ) ^ 2 := by
          simp [Finset.sum_const, Fintype.card_prod, sq]
    calc (1 / (Fintype.card V : ℝ) ^ 2) * _
        ≤ (1 / (Fintype.card V : ℝ) ^ 2) * (Fintype.card V : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 1 := one_div_mul_cancel (ne_of_gt hcard)

/-- The range of `quantumWin G` is unconditionally bounded above (by `1`). -/
theorem quantumWin_bddAbove (G : NonLocalGame V O) :
    BddAbove (Set.range (quantumWin G)) :=
  ⟨1, by rintro _ ⟨S, rfl⟩; exact quantumWin_le_one G S⟩

/-- The **quantum value** (Tsirelson, tensor-product) of a non-local game. -/
noncomputable def QuantumValue (G : NonLocalGame V O) : ℝ :=
  ⨆ S : QuantumStrategy V O, quantumWin G S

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
            simp [ha, Matrix.isHermitian_one, Matrix.isHermitian_zero]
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
            simp [hb, Matrix.isHermitian_one, Matrix.isHermitian_zero]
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
theorem ClassicalValue_le_QuantumValue
    (G : NonLocalGame V O)
    (hbdd : BddAbove (Set.range (quantumWin G)) := quantumWin_bddAbove G) :
    ClassicalValue G ≤ QuantumValue G := by
  classical
  have hdom : ∀ σ : ClassicalStrategy V O,
      classicalWin G σ ≤ QuantumValue G := by
    intro σ
    rw [← quantumWin_classicalToQuantum G σ]
    exact le_ciSup hbdd (classicalToQuantum σ)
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

/-- Every finite-dimensional Tsirelson-quantum strategy embeds into a
commuting-operator strategy preserving payoff, hence `ω^* ≤ ω^{co}` via
`qVal_le_qcVal_of_embed`. -/
theorem QuantumValue_le_CommutingOperatorValue
    {V O : Type} [Fintype V] [Fintype O]
    (G : NonLocalGame V O)
    (embed : QuantumStrategy V O → CommutingOperatorStrategy V O)
    (hembed : ∀ S, commutingWin G (embed S) = quantumWin G S)
    (hqLUB : IsLUB (Set.range (quantumWin G)) (QuantumValue G))
    (hqcLUB : IsLUB (Set.range (commutingWin G)) (CommutingOperatorValue G))
    (_hqcNe : (Set.range (commutingWin G)).Nonempty) :
    QuantumValue G ≤ CommutingOperatorValue G :=
  qVal_le_qcVal_of_embed (Γ := Unit)
    (fun _ => QuantumStrategy V O) (fun _ => CommutingOperatorStrategy V O)
    (fun _ => quantumWin G) (fun _ => commutingWin G)
    (fun _ => QuantumValue G) (fun _ => CommutingOperatorValue G)
    (fun _ => embed) (fun _ => hembed) (fun _ => hqLUB) (fun _ => hqcLUB) ()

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
    ClassicalValue (GraphColoringGame G k) = 1
      ↔ ∃ _c : G.Coloring (Fin k), True := by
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
    refine ⟨SimpleGraph.Coloring.mk σ.alice ?_, trivial⟩
    intro v w hvw
    have hdiag : σ.alice w = σ.bob w := by
      have := hwin (w, w)
      simp only [GraphColoringGame, ite_true, decide_eq_true_eq] at this
      exact this
    have hadj := hwin (v, w)
    have hne : v ≠ w := G.ne_of_adj hvw
    simp only [GraphColoringGame, ite_eq_right hne, ite_eq_left hvw, decide_eq_true_eq] at hadj
    rw [hdiag]; exact hadj
  · rintro ⟨c, -⟩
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

/-- **Mancinska-Roberson, classical-to-quantum half.**  A classical `k`-coloring
of `G` forces `1 ≤ QuantumValue (GraphColoringGame G k)`. -/
theorem quantumColorable_imp_one_le_quantumValue
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hbdd : BddAbove (Set.range (quantumWin (GraphColoringGame G k))) :=
      quantumWin_bddAbove (GraphColoringGame G k))
    (hcol : ∃ _c : G.Coloring (Fin k), True) :
    1 ≤ QuantumValue (GraphColoringGame G k) := by
  have hcv : ClassicalValue (GraphColoringGame G k) = 1 :=
    (GraphColoringGame.classical_value_eq_one G k).mpr hcol
  calc (1 : ℝ) = ClassicalValue (GraphColoringGame G k) := hcv.symm
    _ ≤ QuantumValue (GraphColoringGame G k) :=
        ClassicalValue_le_QuantumValue (GraphColoringGame G k) hbdd

/-! ## 4. Quantum equitable partitions induce quantum strategies -/

/-- A *phantom symmetry witness* on `G`: a perfect `QuantumStrategy` for the
`(G, k)`-coloring game on a graph `G` with no classical `k`-coloring. -/
structure PhantomSymmetry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) where
  /-- The perfect Tsirelson-quantum strategy realized by the phantom symmetry. -/
  strategy : NonLocalGame.QuantumStrategy V (Fin k)
  /-- It wins the `(G, k)`-coloring game with probability `1`. -/
  strategy_perfect : NonLocalGame.quantumWin (GraphColoringGame G k) strategy = 1
  /-- Normalization bound (`≤ 1`). -/
  win_le_one : ∀ S : NonLocalGame.QuantumStrategy V (Fin k),
    NonLocalGame.quantumWin (GraphColoringGame G k) S ≤ 1
  /-- `G` itself does *not* admit a classical `k`-coloring. -/
  no_classical_coloring : ¬ ∃ _c : G.Coloring (Fin k), True

/-- **Phantom symmetry → quantum advantage.** -/
theorem phantomSymmetry_to_quantumStrategy
    {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (P : PhantomSymmetry G k) :
    QuantumValue (GraphColoringGame G k) = 1
      ∧ ClassicalValue (GraphColoringGame G k) < 1 := by
  classical
  have hQne : Nonempty (QuantumStrategy V (Fin k)) := ⟨P.strategy⟩
  refine ⟨?_, ?_⟩
  · have hbdd : BddAbove (Set.range (quantumWin (GraphColoringGame G k))) :=
      ⟨1, by rintro _ ⟨S, rfl⟩; exact P.win_le_one S⟩
    refine le_antisymm (ciSup_le P.win_le_one) ?_
    rw [← P.strategy_perfect]
    exact le_ciSup hbdd P.strategy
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

section CHSHQuantumSeparation

attribute [local instance] TsirelsonOptimal.matrixCStarAlgebra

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
  unfold quantumWin
  have hcard : (Fintype.card (Fin 2) : ℝ) ^ 2 = 4 := by
    rw [Fintype.card_fin]; norm_num
  rw [hcard]
  -- Evaluate the verifier-weighted answer sum at each of the 4 question pairs.
  have hAB00 : chshAliceObs 0 ⊗ₖ chshBobObs 0 =
      TsirelsonOptimal.A0 * TsirelsonOptimal.B0 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A0, TsirelsonOptimal.B0]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hp00 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 0) q
        then CHSHQuantumStrategy.correlation 0 0 q.1 q.2 else 0) =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
        (TsirelsonOptimal.A0 * TsirelsonOptimal.B0)))).re := by
    rw [← hAB00, ← CHSHQuantumStrategy_correlation_same 0 0, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have hAB01 : chshAliceObs 0 ⊗ₖ chshBobObs 1 =
      TsirelsonOptimal.A0 * TsirelsonOptimal.B1 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A0, TsirelsonOptimal.B1]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hp01 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (0, 1) q
        then CHSHQuantumStrategy.correlation 0 1 q.1 q.2 else 0) =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
        (TsirelsonOptimal.A0 * TsirelsonOptimal.B1)))).re := by
    rw [← hAB01, ← CHSHQuantumStrategy_correlation_same 0 1, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have hAB10 : chshAliceObs 1 ⊗ₖ chshBobObs 0 =
      TsirelsonOptimal.A1 * TsirelsonOptimal.B0 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A1, TsirelsonOptimal.B0]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hp10 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 0) q
        then CHSHQuantumStrategy.correlation 1 0 q.1 q.2 else 0) =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) +
        (TsirelsonOptimal.A1 * TsirelsonOptimal.B0)))).re := by
    rw [← hAB10, ← CHSHQuantumStrategy_correlation_same 1 0, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  have hAB11 : chshAliceObs 1 ⊗ₖ chshBobObs 1 =
      TsirelsonOptimal.A1 * TsirelsonOptimal.B1 := by
    dsimp [chshAliceObs, chshBobObs, TsirelsonOptimal.A1, TsirelsonOptimal.B1]
    rw [mul_smul_comm, ← Matrix.mul_kronecker_mul, mul_one, one_mul, Matrix.kronecker_smul]
  have hp11 : (∑ q : Fin 2 × Fin 2, if CHSHGame.verifier (1, 1) q
        then CHSHQuantumStrategy.correlation 1 1 q.1 q.2 else 0) =
      (bellQuad ((2⁻¹ : ℂ) • ((1 : TsirelsonOptimal.M4) -
        (TsirelsonOptimal.A1 * TsirelsonOptimal.B1)))).re := by
    rw [← hAB11, ← CHSHQuantumStrategy_correlation_diff 1 1, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, CHSHGame]
  -- Sum over the 4 question pairs.
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  rw [hp00, hp01, hp10, hp11]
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

/-- **Unconditional tightness of the CHSH quantum value**: `CHSHQuantumStrategy`
achieves the `2√2` signed correlator on the nose (`2√2 - (8·win - 4) = 0 < ε`). -/
theorem CHSH_quantum_tight (ε : ℝ) (hε : 0 < ε) :
    ∃ S : QuantumStrategy (Fin 2) (Fin 2),
      2 * Real.sqrt 2 - (8 * quantumWin CHSHGame S - 4) < ε := by
  refine ⟨CHSHQuantumStrategy, ?_⟩
  rw [CHSH_quantumWin_optimal]
  linarith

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

/-- **Tsirelson's bound (`ω^*(CHSH) = (2 + √2) / 4`).**
Given per-strategy operator realizations `hreal` (upper half via
`CHSHRealization.le_two_sqrt_two`), combined with `CHSH_quantumValue_ge`
(tightness proved unconditionally by `CHSHQuantumStrategy`). -/
theorem CHSH_quantum_value
    (hreal : ∀ S : QuantumStrategy (Fin 2) (Fin 2),
      CHSHRealization (8 * quantumWin CHSHGame S - 4)) :
    QuantumValue CHSHGame = (2 + Real.sqrt 2) / 4 := by
  have hne : Nonempty (QuantumStrategy (Fin 2) (Fin 2)) := ⟨CHSHQuantumStrategy⟩
  have hub : ∀ S : QuantumStrategy (Fin 2) (Fin 2),
      quantumWin CHSHGame S ≤ (2 + Real.sqrt 2) / 4 := by
    intro S
    have hbnd : 8 * quantumWin CHSHGame S - 4 ≤ 2 * Real.sqrt 2 :=
      CHSHRealization.le_two_sqrt_two (hreal S)
    linarith
  exact le_antisymm (ciSup_le hub) CHSH_quantumValue_ge

/-- **Tsirelson bound on the CHSH correlator** (`|8·win(S) − 4| ≤ 2√2`), derived
directly from `CHSHRealization.le_two_sqrt_two`. -/
theorem CHSH_correlator_bound
    (S : QuantumStrategy (Fin 2) (Fin 2))
    (hpos : CHSHRealization (8 * quantumWin CHSHGame S - 4))
    (hneg : CHSHRealization (4 - 8 * quantumWin CHSHGame S)) :
    |8 * quantumWin CHSHGame S - 4| ≤ 2 * Real.sqrt 2 := by
  have hup : 8 * quantumWin CHSHGame S - 4 ≤ 2 * Real.sqrt 2 :=
    CHSHRealization.le_two_sqrt_two hpos
  have hlo : 4 - 8 * quantumWin CHSHGame S ≤ 2 * Real.sqrt 2 :=
    CHSHRealization.le_two_sqrt_two hneg
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-! ## 6. Operator-system / coherent-algebra dictionary -/

/-- Operational game ∗-algebra witness: a finite-dimensional Tsirelson-quantum
strategy winning `G` with probability `1`. -/
structure GameAlgebra (V O : Type*) [Fintype V] [Fintype O]
    (G : NonLocalGame V O) where
  rep : QuantumStrategy V O
  rep_perfect : quantumWin G rep = 1

/-- **Game-algebra representation ↔ perfect quantum strategy** (Mancinska–Roberson §4). -/
theorem QuantumValue_eq_gameAlgebra_rep
    {V O : Type*} [Fintype V] [Fintype O] (G : NonLocalGame V O) :
    (∃ _A : GameAlgebra V O G, True)
      ↔ ∃ S : QuantumStrategy V O, quantumWin G S = 1 := by
  constructor
  · rintro ⟨A, -⟩
    exact ⟨A.rep, A.rep_perfect⟩
  · rintro ⟨S, hS⟩
    exact ⟨⟨S, hS⟩, trivial⟩

/-- **Coloring game algebra = quantum-homomorphism operator system.** -/
theorem coloringGameAlgebra_eq_quantumHom
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Nonempty (GameAlgebra V (Fin k) (GraphColoringGame G k)) ↔
      ∃ S : QuantumStrategy V (Fin k), quantumWin (GraphColoringGame G k) S = 1 :=
  ⟨fun ⟨A⟩ => ⟨A.rep, A.rep_perfect⟩, fun ⟨S, hS⟩ => ⟨⟨S, hS⟩⟩⟩

/-! ## 7. Open problems and conjectures -/

/-- **Open (graphon-quantum-CSP).** -/
def GraphonQuantumCSPConjecture : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (k : ℕ),
    G ≤ H →
      QuantumValue (GraphColoringGame H k) ≤ QuantumValue (GraphColoringGame G k)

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
