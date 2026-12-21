/-
# Graphplay.Information.Entropy

Finite-dimensional quantum entropy on Mathlib's Hermitian continuous functional
calculus.

* `vonNeumannEntropy ρ = Tr (cfc eta2 ρ)`, the base-2 von Neumann entropy, with
  `0 ≤ S(ρ) ≤ log₂ |n|`, `S(1/|n|) = log₂ |n|`, `S(|ψ⟩⟨ψ|) = 0`, invariance under
  isometric conjugation, additivity on Kronecker products and concavity.
* `quantumRelEntropy ρ σ`, the Umegaki relative entropy in `EReal`, with Klein's
  inequality `0 ≤ D(ρ ‖ σ)` and its equality case `D(ρ ‖ σ) = 0 ↔ ρ = σ`.
* `pinch Pr ρ = ∑ k, Pr k * ρ * Pr k` for an orthogonal projective measurement,
  and the entropy increase `S(ρ) ≤ S(pinch Pr ρ)`.
-/

import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.Data.EReal.BigOperators
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder
open Classical

namespace Graphplay
namespace Information

section QuantumEntropy

/-- Single-eigenvalue entropy contribution `-x log₂ x = negMulLog x / log 2` in bits. -/
noncomputable def eta2 (x : ℝ) : ℝ := Real.negMulLog x / Real.log 2

@[fun_prop] theorem continuous_eta2 : Continuous eta2 := by unfold eta2; fun_prop

@[simp] theorem eta2_zero : eta2 0 = 0 := by simp [eta2]
@[simp] theorem eta2_one : eta2 1 = 0 := by simp [eta2]

theorem eta2_eq (x : ℝ) : eta2 x = x * (-Real.logb 2 x) := by
  unfold eta2 Real.negMulLog Real.logb
  ring

theorem eta2_mul (x y : ℝ) : eta2 (x * y) = y * eta2 x + x * eta2 y := by
  unfold eta2
  rw [Real.negMulLog_mul]
  ring

theorem eta2_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ eta2 x :=
  div_nonneg (Real.negMulLog_nonneg hx0 hx1) (Real.log_nonneg (by norm_num))

theorem eta2_eq_zero_iff {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    eta2 x = 0 ↔ x = 0 ∨ x = 1 := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [eta2, div_eq_zero_iff]
  refine ⟨fun h => ?_, fun h => by rcases h with rfl | rfl <;> simp⟩
  have hneg := h.resolve_right h2.ne'
  have hmul : x * Real.log x = 0 := by simpa [Real.negMulLog] using hneg
  rcases mul_eq_zero.mp hmul with hx | hlog
  · exact Or.inl hx
  · rcases hx0.eq_or_lt with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr (Real.eq_one_of_pos_of_log_eq_zero hpos hlog)

/-- Binary Shannon entropy `h₂(p) = -p log₂ p - (1 - p) log₂ (1 - p)` in bits. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ := eta2 p + eta2 (1 - p)

@[simp] theorem binaryEntropy_zero : binaryEntropy 0 = 0 := by simp [binaryEntropy]
@[simp] theorem binaryEntropy_one : binaryEntropy 1 = 0 := by simp [binaryEntropy]

theorem binaryEntropy_symm (p : ℝ) : binaryEntropy (1 - p) = binaryEntropy p := by
  unfold binaryEntropy
  ring_nf

@[simp] theorem binaryEntropy_half : binaryEntropy (1 / 2) = 1 := by
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hhalf : eta2 (1 / 2) = 1 / 2 := by
    unfold eta2 Real.negMulLog
    rw [one_div, Real.log_inv]
    field_simp [h2]
  unfold binaryEntropy
  norm_num [hhalf]

theorem binaryEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ binaryEntropy p :=
  add_nonneg (eta2_nonneg hp0 hp1) (eta2_nonneg (sub_nonneg.mpr hp1) (by linarith))

/-- Scalar Klein remainder in bits: `x (log₂ x - log₂ y) - (x - y) / log 2`. -/
noncomputable def kleinRemainder (x y : ℝ) : ℝ :=
  x * (Real.logb 2 x - Real.logb 2 y) - (x - y) / Real.log 2

theorem kleinRemainder_self (x : ℝ) : kleinRemainder x x = 0 := by
  simp [kleinRemainder]

theorem kleinRemainder_pos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : x ≠ 0 → y ≠ 0) (hne : x ≠ y) : 0 < kleinRemainder x y := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa [kleinRemainder, neg_div] using div_pos (lt_of_le_of_ne hy hne) h2
  · have hpy := lt_of_le_of_ne hy (Ne.symm (hs h.ne'))
    have ht := Real.self_sub_one_lt_mul_log (div_nonneg hx hy)
      (show x / y ≠ 1 by rwa [ne_eq, div_eq_one_iff_eq hpy.ne'])
    have hh := mul_lt_mul_of_pos_right ht hpy
    rw [Real.log_div h.ne' hpy.ne'] at hh
    field_simp [hpy.ne'] at hh
    unfold kleinRemainder Real.logb
    field_simp [h2.ne']
    nlinarith

theorem binaryEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p ≤ 1 := by
  have hrem1 : 0 ≤ kleinRemainder p (1 / 2) := by
    by_cases hp : p = 1 / 2
    · rw [hp, kleinRemainder_self]
    · exact (kleinRemainder_pos hp0 (by norm_num) (fun _ => by norm_num) hp).le
  have hrem2 : 0 ≤ kleinRemainder (1 - p) (1 / 2) := by
    by_cases hp : 1 - p = 1 / 2
    · rw [hp, kleinRemainder_self]
    · exact (kleinRemainder_pos (sub_nonneg.mpr hp1) (by norm_num) (fun _ => by norm_num) hp).le
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  have hid : 1 - binaryEntropy p = kleinRemainder p (1 / 2) + kleinRemainder (1 - p) (1 / 2) := by
    unfold binaryEntropy kleinRemainder
    rw [eta2_eq, eta2_eq, hlog_half]
    ring
  linarith

theorem binaryEntropy_eq_one_iff {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropy p = 1 ↔ p = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ binaryEntropy_half⟩
  by_contra hne
  have hrem1 : 0 < kleinRemainder p (1 / 2) :=
    kleinRemainder_pos hp0 (by norm_num) (fun _ => by norm_num) hne
  have hrem2 : 0 ≤ kleinRemainder (1 - p) (1 / 2) := by
    by_cases hp : 1 - p = 1 / 2
    · rw [hp, kleinRemainder_self]
    · exact (kleinRemainder_pos (sub_nonneg.mpr hp1) (by norm_num) (fun _ => by norm_num) hp).le
  have hlog_half : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num)]
  have hid : 1 - binaryEntropy p = kleinRemainder p (1 / 2) + kleinRemainder (1 - p) (1 / 2) := by
    unfold binaryEntropy kleinRemainder
    rw [eta2_eq, eta2_eq, hlog_half]
    ring
  linarith

/-- Finite probability mass function on `α`. -/
structure ProbDist (α : Type*) [Fintype α] where
  pmf : α → ℝ
  nonneg : ∀ a, 0 ≤ pmf a
  sum_eq_one : ∑ a, pmf a = 1

namespace ProbDist

variable {α : Type*} [Fintype α]

@[ext] theorem ext {p q : ProbDist α} (h : ∀ a, p.pmf a = q.pmf a) : p = q := by
  cases p; cases q; congr; funext a; exact h a

theorem exists_pos (p : ProbDist α) : ∃ a : α, 0 < p.pmf a := by
  by_contra! h
  have hz := Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) => (h a).antisymm (p.nonneg a)
  exact one_ne_zero (p.sum_eq_one.symm.trans hz)

theorem le_one (p : ProbDist α) (a : α) : p.pmf a ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => p.nonneg b) (Finset.mem_univ a)

/-- Uniform probability distribution on a nonempty finite type `α`. -/
noncomputable def uniform (α : Type*) [Fintype α] [Nonempty α] : ProbDist α where
  pmf _ := (Fintype.card α : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by simp [Fintype.card_ne_zero]

end ProbDist

/-- Base-2 Shannon entropy `H(p) = ∑_a eta2 (p_a)` of a finite probability distribution. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : ProbDist α) : ℝ :=
  ∑ a : α, eta2 (p.pmf a)

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] (p : ProbDist α) :
    0 ≤ shannonEntropy p :=
  Finset.sum_nonneg fun a _ => eta2_nonneg (p.nonneg a) (p.le_one a)

theorem shannonEntropy_le_logb_card {α : Type*} [Fintype α] (p : ProbDist α) :
    shannonEntropy p ≤ Real.logb 2 (Fintype.card α) := by
  obtain ⟨a₀, _⟩ := p.exists_pos
  have : Nonempty α := ⟨a₀⟩
  have hn : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  set u : ℝ := (Fintype.card α : ℝ)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr hn
  have hsum_rem : 0 ≤ ∑ a : α, kleinRemainder (p.pmf a) u := by
    refine Finset.sum_nonneg fun a _ => ?_
    by_cases ha : p.pmf a = u
    · rw [ha, kleinRemainder_self]
    · exact (kleinRemainder_pos (p.nonneg a) hu_pos.le (fun _ => hu_pos.ne') ha).le
  have hid : ∑ a : α, kleinRemainder (p.pmf a) u =
      Real.logb 2 (Fintype.card α) - shannonEntropy p := by
    have hlog_u : Real.logb 2 u = -Real.logb 2 (Fintype.card α) := Real.logb_inv 2 _
    have hterm : ∀ a : α, kleinRemainder (p.pmf a) u =
        -eta2 (p.pmf a) + p.pmf a * Real.logb 2 (Fintype.card α) -
          (p.pmf a - u) / Real.log 2 := by
      intro a
      unfold kleinRemainder
      rw [eta2_eq, hlog_u]
      ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, p.sum_eq_one]
    have hsum_u : ∑ _a : α, u = 1 := (ProbDist.uniform α).sum_eq_one
    rw [hsum_u, sub_self, zero_div, sub_zero, one_mul]
    unfold shannonEntropy
    ring
  linarith

/-- Predicate characterizing a quantum density matrix `ρ : Matrix n n ℂ`:
positive semidefinite and unit trace. -/
def IsDensityMatrix {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Bundled finite-dimensional quantum density operator. -/
structure DensityOp (n : Type*) [Fintype n] [DecidableEq n] where
  mat : Matrix n n ℂ
  posSemidef : mat.PosSemidef
  trace_eq_one : mat.trace = 1

namespace DensityOp

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

@[ext] theorem ext {ρ σ : DensityOp n} (h : ρ.mat = σ.mat) : ρ = σ := by
  cases ρ; cases σ; congr

def ofIsDensityMatrix {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) : DensityOp n :=
  ⟨ρ, hρ.1, hρ.2⟩

theorem isDensityMatrix (ρ : DensityOp n) : IsDensityMatrix ρ.mat :=
  ⟨ρ.posSemidef, ρ.trace_eq_one⟩

theorem isHermitian (ρ : DensityOp n) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

@[simp] theorem trace_re (ρ : DensityOp n) : ρ.mat.trace.re = 1 := by
  rw [ρ.trace_eq_one]; rfl

/-- Spectral distribution of eigenvalues of `ρ`, counting multiplicity. -/
noncomputable def spectralDist (ρ : DensityOp n) : ProbDist n where
  pmf := ρ.isHermitian.eigenvalues
  nonneg := ρ.posSemidef.eigenvalues_nonneg
  sum_eq_one := by
    have h := ρ.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
    change (∑ i, (ρ.isHermitian.eigenvalues i : ℂ)) = 1 at h
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re h

/-- Finite convex combination `∑ a, p_a • ρ_a` of density operators. -/
noncomputable def convexSum {α : Type*} [Fintype α] (p : ProbDist α)
    (ρ : α → DensityOp n) : DensityOp n where
  mat := ∑ a, p.pmf a • (ρ a).mat
  posSemidef := Matrix.posSemidef_sum Finset.univ fun a _ => (ρ a).posSemidef.smul (p.nonneg a)
  trace_eq_one := by
    rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, trace_eq_one, Complex.real_smul, mul_one, ← Complex.ofReal_sum,
      p.sum_eq_one, Complex.ofReal_one]

/-- Isometric conjugation `V ρ Vᴴ` (`Vᴴ * V = 1`). -/
noncomputable def conjIsometry (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) (ρ : DensityOp n) :
    DensityOp m where
  mat := V * ρ.mat * Vᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same V
  trace_eq_one := by
    rw [Matrix.trace_mul_comm (V * ρ.mat) Vᴴ, ← Matrix.mul_assoc, hV, Matrix.one_mul, ρ.trace_eq_one]

/-- Diagonal density operator associated with a classical probability distribution. -/
noncomputable def diagState (p : ProbDist n) : DensityOp n where
  mat := Matrix.diagonal (fun i => (p.pmf i : ℂ))
  posSemidef := Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.mpr (p.nonneg i)
  trace_eq_one := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]

end DensityOp

/-- The trace of the real continuous functional calculus on a Hermitian matrix sums
`f` over all eigenvalues with multiplicity. -/
theorem trace_cfc_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i : n, (f (hA.eigenvalues i) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Function.comp_def]

/-- **Base-2 von Neumann entropy** `S(ρ) = Re Tr(cfc eta2 ρ)` (`= -Tr(ρ log₂ ρ)` in bits),
defined natively via Mathlib's continuous functional calculus. -/
noncomputable def vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : Matrix n n ℂ) : ℝ :=
  (cfc eta2 ρ).trace.re

/-- Spectral sum formula `S(ρ) = ∑_i negMulLog (λ_i) / log 2` for Hermitian `ρ`. -/
theorem vonNeumannEntropy_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy ρ = ∑ i : n, eta2 (hρ.eigenvalues i) := by
  simp [vonNeumannEntropy, trace_cfc_eq_sum_eigenvalues hρ, Complex.re_sum]

/-- Diagonal entries determine `(cfc f (diagonal d)).trace.re` with multiplicity. -/
theorem trace_cfc_diagonal_re {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) (f : ℝ → ℝ) :
    (cfc f (Matrix.diagonal (fun i => (d i : ℂ)))).trace.re = ∑ i : n, f (d i) := by
  let A := Matrix.diagonal (fun i => (d i : ℂ))
  have hA : A.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  have hr := hA.roots_charpoly_eq_eigenvalues
  rw [show A.charpoly = _ from Matrix.charpoly_diagonal _, Polynomial.roots_prod] at hr
  · have hr' : Finset.univ.val.map (fun i => (d i : ℂ)) =
        Finset.univ.val.map (fun i => (hA.eigenvalues i : ℂ)) := by simpa using hr
    have hm := congrArg (fun s : Multiset ℂ => (s.map (fun z => f z.re)).sum) hr'
    rw [trace_cfc_eq_sum_eigenvalues hA]
    simp only [Complex.re_sum, Complex.ofReal_re]
    simpa only [Finset.sum_eq_multiset_sum, Multiset.map_map, Function.comp_def,
      Complex.ofReal_re] using hm.symm
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

@[simp] theorem vonNeumannEntropy_diagonal_real {n : Type*} [Fintype n] [DecidableEq n]
    (d : n → ℝ) :
    vonNeumannEntropy (Matrix.diagonal (fun i => (d i : ℂ))) = ∑ i : n, eta2 (d i) :=
  trace_cfc_diagonal_re d eta2

@[simp] theorem vonNeumannEntropy_diagState {n : Type*} [Fintype n] [DecidableEq n]
    (p : ProbDist n) :
    vonNeumannEntropy (DensityOp.diagState p).mat = shannonEntropy p :=
  trace_cfc_diagonal_re p.pmf eta2

/-- Non-unital ℝ-star-algebra homomorphism `A ↦ V * A * Vᴴ` for an isometry `Vᴴ * V = 1`. -/
def isometryConjugation {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    Matrix n n ℂ →⋆ₙₐ[ℝ] Matrix m m ℂ where
  toFun A := V * A * Vᴴ
  map_zero' := by simp
  map_add' A B := by change V * (A + B) * Vᴴ = _; rw [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by simp [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV]
  map_smul' r A := by simp
  map_star' A := by simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

/-- Isometric covariance of `cfc f` whenever `f 0 = 0`. -/
theorem cfc_conj_isometry {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1)
    (f : ℝ → ℝ) (hf : ContinuousOn f (quasispectrum ℝ A)) (hf0 : f 0 = 0) :
    cfc f (V * A * Vᴴ) = V * cfc f A * Vᴴ := by
  let φ := isometryConjugation V hV
  have hVAV : (V * A * Vᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hcont : Continuous φ := by
    change Continuous (fun X : Matrix n n ℂ => V * X * Vᴴ)
    fun_prop
  have h := φ.map_cfcₙ f A hf hf0 hcont hA.isSelfAdjoint hVAV.isSelfAdjoint
  have hf' := hf.mono (NonUnitalAlgHom.quasispectrum_apply_subset' (R := ℝ) ℝ φ A)
  rw [cfcₙ_eq_cfc hf hf0, cfcₙ_eq_cfc hf' hf0] at h
  exact h.symm

/-- **Isometric Conjugation Invariance of von Neumann Entropy**:
for any Hermitian `A` and any isometry `V` (`Vᴴ * V = 1`), `S(V A Vᴴ) = S(A)`. -/
theorem vonNeumannEntropy_conj_isometry {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsHermitian)
    (V : Matrix m n ℂ) (hV : Vᴴ * V = 1) :
    vonNeumannEntropy (V * A * Vᴴ) = vonNeumannEntropy A := by
  unfold vonNeumannEntropy
  rw [cfc_conj_isometry hA V hV eta2 continuous_eta2.continuousOn eta2_zero,
    Matrix.trace_mul_cycle, hV, Matrix.one_mul]

/-- **Unitary Conjugation Invariance of von Neumann Entropy** (`U * Uᴴ = 1`). -/
theorem vonNeumannEntropy_conj_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    vonNeumannEntropy (U * A * Uᴴ) = vonNeumannEntropy A :=
  vonNeumannEntropy_conj_isometry hA U (mul_eq_one_comm.mp hU)

/-- Nonnegativity `0 ≤ S(ρ)` for every density matrix `ρ`. -/
theorem vonNeumannEntropy_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    0 ≤ vonNeumannEntropy ρ := by
  let D := DensityOp.ofIsDensityMatrix hρ
  rw [vonNeumannEntropy_eq_sum_eigenvalues hρ.1.isHermitian]
  exact shannonEntropy_nonneg D.spectralDist

/-- Dimension upper bound `S(ρ) ≤ log₂ |n|` for every density matrix `ρ`. -/
theorem vonNeumannEntropy_le_logb_card {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ Real.logb 2 (Fintype.card n) := by
  let D := DensityOp.ofIsDensityMatrix hρ
  rw [vonNeumannEntropy_eq_sum_eigenvalues hρ.1.isHermitian]
  exact shannonEntropy_le_logb_card D.spectralDist

/-- Exact entropy `log₂ |n|` on the maximally mixed state `(|n| : ℂ)⁻¹ • 1`. -/
theorem vonNeumannEntropy_maxMixed (n : Type*) [Fintype n] [DecidableEq n] [Nonempty n] :
    vonNeumannEntropy ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) =
      Real.logb 2 (Fintype.card n) := by
  have hdiag : ((Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ)) =
      Matrix.diagonal (fun _ : n => (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [hdiag, vonNeumannEntropy_diagonal_real]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, eta2_eq, Real.logb_inv, neg_neg]
  have hn : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hn]

/-- Every normalized pure state `vecMulVec ψ (star ψ)` (`∑ i, ‖ψ i‖² = 1`) has zero
von Neumann entropy. -/
theorem vonNeumannEntropy_pure {n : Type*} [Fintype n] [DecidableEq n]
    (ψ : n → ℂ) (hψ : ∑ i : n, ‖ψ i‖ ^ 2 = 1) :
    vonNeumannEntropy (Matrix.vecMulVec ψ (star ψ)) = 0 := by
  let V : Matrix n Unit ℂ := fun i _ => ψ i
  have hV : Vᴴ * V = 1 := by
    ext ⟨⟩ ⟨⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq]
    change (∑ i : n, star (ψ i) * ψ i) = 1
    have hterm : ∀ i : n, star (ψ i) * ψ i = ((‖ψ i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  have heq : Matrix.vecMulVec ψ (star ψ) = V * (1 : Matrix Unit Unit ℂ) * Vᴴ := by
    ext i j
    rw [Matrix.mul_one, Matrix.mul_apply, Fintype.sum_unique]
    rfl
  have h1 : (1 : Matrix Unit Unit ℂ).IsHermitian := Matrix.isHermitian_one
  rw [heq, vonNeumannEntropy_conj_isometry h1 V hV]
  have hd : (1 : Matrix Unit Unit ℂ) = Matrix.diagonal (fun _ : Unit => ((1 : ℝ) : ℂ)) := by
    ext ⟨⟩ ⟨⟩; simp
  rw [hd, vonNeumannEntropy_diagonal_real]
  simp

/-- Diagonalization formula for `vonNeumannEntropy`: if `ρ = V * diagonal d * Vᴴ`
for real `d` and isometric `V` (`Vᴴ * V = 1`), then `S(ρ) = ∑ i, eta2 (d i)`. -/
theorem vonNeumannEntropy_of_isometry_diagonal {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (d : m → ℝ) (V : Matrix n m ℂ) (hV : Vᴴ * V = 1) :
    vonNeumannEntropy (V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ) =
      ∑ i : m, eta2 (d i) := by
  have hd : (Matrix.diagonal (fun i => (d i : ℂ))).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal _)
  rw [vonNeumannEntropy_conj_isometry hd V hV, vonNeumannEntropy_diagonal_real]

/-- A rank-two state with spectrum `{p, 1 - p}` has entropy `binaryEntropy p`. -/
theorem vonNeumannEntropy_of_isometry_diagonal_two {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ) (V : Matrix n (Fin 2) ℂ) (hV : Vᴴ * V = 1) :
    vonNeumannEntropy (V * Matrix.diagonal (fun i => ((![p, 1 - p] i : ℝ) : ℂ)) * Vᴴ) =
      binaryEntropy p := by
  rw [vonNeumannEntropy_of_isometry_diagonal _ V hV, Fin.sum_univ_two]
  rfl

/-- Additivity of von Neumann entropy under Kronecker tensor products of density matrices:
`S(ρ ⊗ₖ σ) = S(ρ) + S(σ)`. -/
theorem vonNeumannEntropy_kronecker {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {ρ : Matrix n n ℂ} {σ : Matrix m m ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    vonNeumannEntropy (ρ ⊗ₖ σ) = vonNeumannEntropy ρ + vonNeumannEntropy σ := by
  let Dρ := DensityOp.ofIsDensityMatrix hρ
  let Dσ := DensityOp.ofIsDensityMatrix hσ
  let d := Dρ.spectralDist
  let e := Dσ.spectralDist
  let U : Matrix n n ℂ := Dρ.isHermitian.eigenvectorUnitary
  let V : Matrix m m ℂ := Dσ.isHermitian.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hV : Vᴴ * V = 1 := Unitary.coe_star_mul_self _
  have hUV : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
      Matrix.one_kronecker_one]
  have hspecρ : ρ = U * Matrix.diagonal (fun i => (d.pmf i : ℂ)) * Uᴴ :=
    Dρ.isHermitian.spectral_theorem
  have hspecσ : σ = V * Matrix.diagonal (fun j => (e.pmf j : ℂ)) * Vᴴ :=
    Dσ.isHermitian.spectral_theorem
  have hprod : ρ ⊗ₖ σ =
      (U ⊗ₖ V) * Matrix.diagonal (fun p : n × m => ((d.pmf p.1 * e.pmf p.2 : ℝ) : ℂ)) *
        (U ⊗ₖ V)ᴴ := by
    conv_lhs => rw [hspecρ, hspecσ]
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
      simp [Prod.ext_iff, hi, hj]
  rw [hprod, vonNeumannEntropy_of_isometry_diagonal _ (U ⊗ₖ V) hUV,
    Fintype.sum_prod_type]
  simp only [eta2_mul, Finset.sum_add_distrib, ← Finset.sum_mul, e.sum_eq_one, one_mul,
    ← Finset.mul_sum, d.sum_eq_one, vonNeumannEntropy_eq_sum_eigenvalues hρ.1.isHermitian,
    vonNeumannEntropy_eq_sum_eigenvalues hσ.1.isHermitian]
  rfl

/-! ### Spectral invariances -/

/-- `eta2` is subadditive on nonnegative reals. -/
theorem eta2_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : eta2 (a + b) ≤ eta2 a + eta2 b := by
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have key : Real.negMulLog (a + b) ≤ Real.negMulLog a + Real.negMulLog b := by
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    rcases hb.eq_or_lt with rfl | hb'
    · simp
    have h1 := Real.log_le_log ha' (by linarith : a ≤ a + b)
    have h3 := Real.log_le_log hb' (by linarith : b ≤ a + b)
    simp only [Real.negMulLog]
    nlinarith [mul_le_mul_of_nonneg_left h1 ha'.le, mul_le_mul_of_nonneg_left h3 hb'.le]
  unfold eta2
  rw [← add_div]
  exact div_le_div_of_nonneg_right key h2.le

theorem eta2_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    eta2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, eta2 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [eta2]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (eta2_add_le (hf a (Finset.mem_insert_self a s)) (Finset.sum_nonneg h2)).trans
      (by gcongr; exact ih h2)

/-- A positive semidefinite matrix is at least as mixed as its trace: `η(Tr A) ≤ S(A)`. -/
theorem eta2_trace_le_vonNeumannEntropy {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) : eta2 A.trace.re ≤ vonNeumannEntropy A := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues hA.isHermitian]
  have ht : A.trace.re = ∑ i, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]
    simp
  rw [ht]
  exact eta2_sum_le _ _ fun i _ => hA.eigenvalues_nonneg i

/-- The entropy of a Hermitian matrix as a sum over the roots of its characteristic
polynomial. -/
theorem vonNeumannEntropy_eq_sum_roots {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    vonNeumannEntropy A = (A.charpoly.roots.map fun z : ℂ => eta2 z.re).sum := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues hA, hA.roots_charpoly_eq_eigenvalues,
    Multiset.map_map]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun i _ => ?_)
  simp

/-- The entropy of a Hermitian matrix is invariant under transposition. -/
theorem vonNeumannEntropy_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    vonNeumannEntropy Aᵀ = vonNeumannEntropy A := by
  rw [vonNeumannEntropy_eq_sum_roots hA, vonNeumannEntropy_eq_sum_roots hA.transpose,
    Matrix.charpoly_transpose]

/-- The entropy of a Hermitian matrix is invariant under relabelling of the basis. -/
theorem vonNeumannEntropy_reindex {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : n ≃ m) :
    vonNeumannEntropy (Matrix.reindex e e A) = vonNeumannEntropy A := by
  rw [vonNeumannEntropy_eq_sum_roots hA,
    vonNeumannEntropy_eq_sum_roots (A := Matrix.reindex e e A) (hA.submatrix e.symm),
    Matrix.charpoly_reindex]

/-- `Mᴴ M` and `M Mᴴ` have the same entropy: their nonzero spectra coincide. -/
theorem vonNeumannEntropy_conjTranspose_mul_self {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (M : Matrix m n ℂ) :
    vonNeumannEntropy (Mᴴ * M) = vonNeumannEntropy (M * Mᴴ) := by
  have h1 : (Mᴴ * M).IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self M).isHermitian
  have h2 : (M * Mᴴ).IsHermitian := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
  have hne : ∀ (k : ℕ) (p : Polynomial ℂ), p.Monic → Polynomial.X ^ k * p ≠ 0 := fun k p hp =>
    mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp.ne_zero
  have hr := congrArg Polynomial.roots (Matrix.charpoly_mul_comm' M Mᴴ)
  rw [Polynomial.roots_mul (hne _ _ (Matrix.charpoly_monic _)),
    Polynomial.roots_mul (hne _ _ (Matrix.charpoly_monic _)), Polynomial.roots_X_pow,
    Polynomial.roots_X_pow] at hr
  have hs := congrArg (fun s : Multiset ℂ => (s.map fun z : ℂ => eta2 z.re).sum) hr
  have h0 : eta2 0 = 0 := by simp [eta2]
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_singleton, Multiset.sum_singleton, Complex.zero_re, h0, smul_zero,
    zero_add] at hs
  rw [vonNeumannEntropy_eq_sum_roots h1, vonNeumannEntropy_eq_sum_roots h2]
  exact hs.symm

/-- The entropy of a block-diagonal matrix is the sum of the entropies of its blocks. -/
theorem vonNeumannEntropy_blockDiagonal {m o : Type*} [Fintype m] [DecidableEq m]
    [Fintype o] [DecidableEq o] (T : o → Matrix m m ℂ) (hT : ∀ i, (T i).IsHermitian) :
    vonNeumannEntropy (Matrix.blockDiagonal T) = ∑ i, vonNeumannEntropy (T i) := by
  let U : o → Matrix m m ℂ := fun i => ((hT i).eigenvectorUnitary : Matrix m m ℂ)
  have hU : ∀ i, (U i)ᴴ * U i = 1 := fun i => Unitary.coe_star_mul_self _
  have hspec : ∀ i, T i =
      U i * Matrix.diagonal (fun k => (((hT i).eigenvalues k : ℝ) : ℂ)) * (U i)ᴴ :=
    fun i => (hT i).spectral_theorem
  have hB : Matrix.blockDiagonal T = Matrix.blockDiagonal U *
      Matrix.blockDiagonal (fun i => Matrix.diagonal
        (fun k => (((hT i).eigenvalues k : ℝ) : ℂ))) * (Matrix.blockDiagonal U)ᴴ := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    exact congrArg _ (funext hspec)
  have hUU : (Matrix.blockDiagonal U)ᴴ * Matrix.blockDiagonal U = 1 := by
    rw [Matrix.blockDiagonal_conjTranspose, ← Matrix.blockDiagonal_mul]
    simp_rw [hU]
    exact Matrix.blockDiagonal_one
  rw [hB, Matrix.blockDiagonal_diagonal,
    vonNeumannEntropy_of_isometry_diagonal (fun p : m × o => (hT p.2).eigenvalues p.1) _ hUU,
    Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun i _ => (vonNeumannEntropy_eq_sum_eigenvalues (hT i)).symm

/-! ### Umegaki Relative Entropy, Strict Klein's Inequality & Concavity -/

/-- Support domination `supp(ρ) ⊆ supp(σ)` expressed contravariantly via kernels. -/
def HasDominatedSupport {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) : Prop :=
  ∀ v : n → ℂ, σ.mat *ᵥ v = 0 → ρ.mat *ᵥ v = 0

/-- Finite real Umegaki relative entropy expression `-S(ρ) - Re Tr(ρ log₂ σ)` in bits. -/
noncomputable def quantumRelEntropyReal {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) : ℝ :=
  -vonNeumannEntropy ρ.mat - (ρ.mat * cfc (Real.logb 2) σ.mat).trace.re

/-- Extended-real Umegaki relative entropy `D(ρ ‖ σ) ∈ EReal` (`= ⊤` off dominated support). -/
noncomputable def quantumRelEntropy {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) : EReal :=
  if HasDominatedSupport ρ σ then (quantumRelEntropyReal ρ σ : EReal) else ⊤

/-- Unitary transition matrix between the eigenbases of `ρ` and `σ`. -/
noncomputable def eigenbasisTransition {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) : unitary (Matrix n n ℂ) :=
  star ρ.isHermitian.eigenvectorUnitary * σ.isHermitian.eigenvectorUnitary

/-- Doubly-stochastic transition probability matrix `|⟨u_i, v_j⟩|²`. -/
noncomputable def eigenbasisOverlap {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) : Matrix n n ℝ :=
  fun i j => Complex.normSq ((eigenbasisTransition ρ σ : Matrix n n ℂ) i j)

theorem eigenbasisOverlap_doublyStochastic {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) :
    eigenbasisOverlap ρ σ ∈ doublyStochastic ℝ n := by
  let T : Matrix n n ℂ := eigenbasisTransition ρ σ
  have hr : T * Tᴴ = 1 := Unitary.coe_mul_star_self _
  have hc : Tᴴ * T = 1 := Unitary.coe_star_mul_self _
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => Complex.normSq_nonneg _, fun i => ?_, fun j => ?_⟩
  · change ∑ j, Complex.normSq (T i j) = 1
    have h := congrArg (fun A : Matrix n n ℂ => (A i i).re) hr
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj,
      Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h
  · change ∑ i, Complex.normSq (T i j) = 1
    have h := congrArg (fun A : Matrix n n ℂ => (A j j).re) hc
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
      mul_comm ((starRingEnd ℂ) _) _, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
      Matrix.one_apply_eq, Complex.one_re] using h

theorem trace_mul_cfc_re {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) (f : ℝ → ℝ) :
    (ρ.mat * cfc f σ.mat).trace.re =
      ∑ i, ∑ j, eigenbasisOverlap ρ σ i j * ρ.spectralDist.pmf i * f (σ.spectralDist.pmf j) := by
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  let T := Uᴴ * V
  let D := Matrix.diagonal (fun i => (ρ.spectralDist.pmf i : ℂ))
  let E := Matrix.diagonal (fun j => (f (σ.spectralDist.pmf j) : ℂ))
  have hd : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
  have he : cfc f σ.mat = V * E * Vᴴ := σ.isHermitian.cfc_eq f
  have ht : (ρ.mat * cfc f σ.mat).trace = (D * T * E * Tᴴ).trace := by
    rw [hd, he, Matrix.mul_assoc U D Uᴴ, Matrix.mul_assoc U, Matrix.trace_mul_comm U]
    simp only [T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [ht]
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show (D * T * E) i j = (ρ.spectralDist.pmf i : ℂ) * T i j *
        (f (σ.spectralDist.pmf j) : ℂ) by rw [Matrix.mul_diagonal, Matrix.diagonal_mul],
    Matrix.conjTranspose_apply]
  change _ = Complex.normSq (T i j) * _ * _
  rw [show (ρ.spectralDist.pmf i : ℂ) * T i j * (f (σ.spectralDist.pmf j) : ℂ) * star (T i j) =
      (T i j * star (T i j)) * (ρ.spectralDist.pmf i : ℂ) * (f (σ.spectralDist.pmf j) : ℂ) by ring]
  simp only [RCLike.star_def, Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem trace_mul_log_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityOp n) :
    (ρ.mat * cfc (Real.logb 2) ρ.mat).trace.re = -vonNeumannEntropy ρ.mat := by
  have ht : eigenbasisTransition ρ ρ = 1 := Unitary.star_mul_self _
  rw [trace_mul_cfc_re, vonNeumannEntropy_eq_sum_eigenvalues ρ.isHermitian, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [eigenbasisOverlap, ht, Matrix.one_apply, eta2_eq, DensityOp.spectralDist,
    ite_mul, apply_ite]

theorem vonNeumannEntropy_eq_neg_trace_mul_logb {n : Type*} [Fintype n] [DecidableEq n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ = -(ρ * cfc (Real.logb 2) ρ).trace.re := by
  exact (neg_eq_iff_eq_neg.mpr (trace_mul_log_self (DensityOp.ofIsDensityMatrix hρ))).symm

private theorem eigenbasisTransition_mul_eigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) (i j : n) :
    (((ρ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ * ρ.mat) *
        (σ.isHermitian.eigenvectorUnitary : Matrix n n ℂ)) i j =
      (ρ.spectralDist.pmf i : ℂ) * (eigenbasisTransition ρ σ : Matrix n n ℂ) i j := by
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => (ρ.spectralDist.pmf i : ℂ))
  have hs : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  change (Uᴴ * ρ.mat * V) i j = _ * (Uᴴ * V) i j
  rw [hs, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.diagonal_mul]

theorem eigenbasisOverlap_eq_zero_of_not_supported {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ)
    (i j : n) (hi : ρ.spectralDist.pmf i ≠ 0) (hj : σ.spectralDist.pmf j = 0) :
    eigenbasisOverlap ρ σ i j = 0 := by
  let v := σ.isHermitian.eigenvectorBasis j
  have hz : σ.mat *ᵥ v.ofLp = 0 := by
    rw [σ.isHermitian.mulVec_eigenvectorBasis]
    change σ.spectralDist.pmf j • _ = _
    rw [hj, zero_smul]
  have h := hs _ hz
  let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
  let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
  have hc : (Uᴴ * ρ.mat * V).col j = 0 := by
    rw [Matrix.mul_assoc, Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col]
    change Uᴴ *ᵥ (ρ.mat *ᵥ v.ofLp) = 0
    rw [h, Matrix.mulVec_zero]
  have he := congrFun hc i
  change (Uᴴ * ρ.mat * V) i j = 0 at he
  rw [eigenbasisTransition_mul_eigenvalue] at he
  simp [eigenbasisOverlap, (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr hi)]

theorem relativeEntropy_eq_sum_remainder {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) :
    quantumRelEntropyReal ρ σ = ∑ i, ∑ j, eigenbasisOverlap ρ σ i j *
      kleinRemainder (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j) := by
  let w := eigenbasisOverlap ρ σ
  let x := ρ.spectralDist.pmf
  let y := σ.spectralDist.pmf
  have hw := eigenbasisOverlap_doublyStochastic ρ σ
  have row (f : n → ℝ) : (∑ i, ∑ j, w i j * f i) = ∑ i, f i := by
    simp only [← Finset.sum_mul, w, sum_row_of_mem_doublyStochastic hw, one_mul]
  have col (f : n → ℝ) : (∑ i, ∑ j, w i j * f j) = ∑ j, f j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, w, sum_col_of_mem_doublyStochastic hw, one_mul]
  rw [quantumRelEntropyReal, trace_mul_cfc_re, vonNeumannEntropy_eq_sum_eigenvalues ρ.isHermitian]
  change -(∑ i, eta2 (x i)) - (∑ i, ∑ j, w i j * x i * Real.logb 2 (y j)) =
    ∑ i, ∑ j, w i j * kleinRemainder (x i) (y j)
  have he (i j : n) : w i j * kleinRemainder (x i) (y j) =
      -(w i j * eta2 (x i)) - w i j * x i * Real.logb 2 (y j) -
      (w i j * x i - w i j * y j) / Real.log 2 := by
    rw [kleinRemainder, eta2_eq]; ring
  simp only [he, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_div, row, col]
  rw [show ∑ i, x i = 1 from ρ.spectralDist.sum_eq_one,
    show ∑ j, y j = 1 from σ.spectralDist.sum_eq_one]
  ring

private theorem weighted_klein_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) (i j : n) :
    0 ≤ eigenbasisOverlap ρ σ i j * kleinRemainder (ρ.spectralDist.pmf i) (σ.spectralDist.pmf j) := by
  by_cases hw : eigenbasisOverlap ρ σ i j = 0
  · simp [hw]
  by_cases he : ρ.spectralDist.pmf i = σ.spectralDist.pmf j
  · simp [he, kleinRemainder_self]
  exact mul_nonneg (Complex.normSq_nonneg _) (kleinRemainder_pos
    (ρ.spectralDist.nonneg i) (σ.spectralDist.nonneg j)
    (fun hi hj => hw (eigenbasisOverlap_eq_zero_of_not_supported ρ σ hs i j hi hj)) he).le

/-- **Klein's Inequality (real form)**: `0 ≤ quantumRelEntropyReal ρ σ` on dominated supports. -/
theorem quantumRelEntropyReal_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) (hs : HasDominatedSupport ρ σ) :
    0 ≤ quantumRelEntropyReal ρ σ := by
  rw [relativeEntropy_eq_sum_remainder]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => weighted_klein_nonneg ρ σ hs i j

/-- **Klein's Inequality (`EReal` form)**: `0 ≤ D(ρ ‖ σ)` for all density operators `ρ, σ`. -/
theorem quantumRelEntropy_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) :
    0 ≤ quantumRelEntropy ρ σ := by
  by_cases h : HasDominatedSupport ρ σ
  · simpa [quantumRelEntropy, h] using quantumRelEntropyReal_nonneg ρ σ h
  · simp [quantumRelEntropy, h]

@[simp] theorem quantumRelEntropyReal_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityOp n) : quantumRelEntropyReal ρ ρ = 0 := by
  rw [quantumRelEntropyReal, trace_mul_log_self, sub_self]

@[simp] theorem quantumRelEntropy_self {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : DensityOp n) : quantumRelEntropy ρ ρ = 0 := by
  simp [quantumRelEntropy, show HasDominatedSupport ρ ρ from fun _ h => h]

/-- **Strict Klein's Inequality**: `D(ρ ‖ σ) = 0 ↔ ρ = σ`. -/
theorem quantumRelEntropy_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (ρ σ : DensityOp n) :
    quantumRelEntropy ρ σ = 0 ↔ ρ = σ := by
  refine ⟨fun h => ?_, fun h => h ▸ quantumRelEntropy_self σ⟩
  by_cases hs : HasDominatedSupport ρ σ
  · have hz : quantumRelEntropyReal ρ σ = 0 := by simpa [quantumRelEntropy, hs] using h
    rw [relativeEntropy_eq_sum_remainder] at hz
    have hz' (i j : n) :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => weighted_klein_nonneg ρ σ hs i j)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => Finset.sum_nonneg fun j _ => weighted_klein_nonneg ρ σ hs i j)).mp
          hz i (Finset.mem_univ i)) j (Finset.mem_univ j)
    let U : Matrix n n ℂ := ρ.isHermitian.eigenvectorUnitary
    let V : Matrix n n ℂ := σ.isHermitian.eigenvectorUnitary
    let D := (DensityOp.diagState ρ.spectralDist).mat
    let E := (DensityOp.diagState σ.spectralDist).mat
    have hD : ρ.mat = U * D * Uᴴ := ρ.isHermitian.spectral_theorem
    have hE : σ.mat = V * E * Vᴴ := σ.isHermitian.spectral_theorem
    have he : D * (Uᴴ * V) = (Uᴴ * V) * E := by
      ext i j
      dsimp only [D, E, DensityOp.diagState]
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      change (ρ.spectralDist.pmf i : ℂ) * (Uᴴ * V) i j = (Uᴴ * V) i j * (σ.spectralDist.pmf j : ℂ)
      by_cases ht : (Uᴴ * V) i j = 0
      · simp [ht]
      have hw : eigenbasisOverlap ρ σ i j ≠ 0 := fun hw => ht (Complex.normSq_eq_zero.mp hw)
      have hl : ρ.spectralDist.pmf i = σ.spectralDist.pmf j := by
        by_contra hn
        have hp := kleinRemainder_pos (ρ.spectralDist.nonneg i) (σ.spectralDist.nonneg j)
          (fun hi hj => hw (eigenbasisOverlap_eq_zero_of_not_supported ρ σ hs i j hi hj)) hn
        exact hp.ne' ((mul_eq_zero.mp (hz' i j)).resolve_left hw)
      rw [hl, mul_comm]
    apply DensityOp.ext
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    have hv : V * Vᴴ = 1 := Unitary.coe_mul_star_self _
    calc ρ.mat = U * (D * (Uᴴ * V)) * Vᴴ := by rw [hD]; simp [Matrix.mul_assoc, hv]
      _ = U * ((Uᴴ * V) * E) * Vᴴ := by rw [he]
      _ = σ.mat := by rw [hE]; simp [← Matrix.mul_assoc, hu]
  · simp [quantumRelEntropy, hs] at h

/-- Characterization of maximal von Neumann entropy `S(ρ) = log₂ |n| ↔ ρ = (|n|)⁻¹ • 1`. -/
theorem vonNeumannEntropy_eq_logb_card_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {ρ : Matrix n n ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ = Real.logb 2 (Fintype.card n) ↔
      ρ = (Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
  refine ⟨fun hmax => ?_, fun heq => heq ▸ vonNeumannEntropy_maxMixed n⟩
  let Dρ := DensityOp.ofIsDensityMatrix hρ
  let τ : DensityOp n := DensityOp.diagState (ProbDist.uniform n)
  have hτ_mat : τ.mat = (Fintype.card n : ℂ)⁻¹ • (1 : Matrix n n ℂ) := by
    ext i j; by_cases h : i = j <;> simp [τ, DensityOp.diagState, ProbDist.uniform, h]
  have hsupp : HasDominatedSupport Dρ τ := by
    intro v hv
    rw [hτ_mat, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
    have hc : (Fintype.card n : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    rw [(smul_eq_zero.mp hv).resolve_left hc, Matrix.mulVec_zero]
  have hlogτ : cfc (Real.logb 2) τ.mat =
      ((-Real.logb 2 (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    have hd : τ.mat = Matrix.diagonal (fun _ : n => (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ)) := rfl
    let A := τ.mat
    have hA : A.IsHermitian := τ.isHermitian
    let U : Matrix n n ℂ := hA.eigenvectorUnitary
    have hu : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
    have hspec := hA.spectral_theorem
    have hev : ∀ i : n, hA.eigenvalues i = (Fintype.card n : ℝ)⁻¹ := by
      intro i
      have hmul := congrFun (hA.mulVec_eigenvectorBasis i)
      have hv_ne : (hA.eigenvectorBasis i).ofLp ≠ 0 := by
        intro hc
        have hn1 := hA.eigenvectorBasis.orthonormal.1 i
        have hn0 : ‖hA.eigenvectorBasis i‖ = 0 := by
          rw [norm_eq_zero]; ext j; exact congrFun hc j
        linarith
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hv_ne
      have hj_eq := hmul j
      change (τ.mat *ᵥ (hA.eigenvectorBasis i).ofLp) j =
        (hA.eigenvalues i : ℂ) * (hA.eigenvectorBasis i).ofLp j at hj_eq
      rw [hτ_mat, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hj_eq
      have hce : ((Fintype.card n : ℂ)⁻¹) = (hA.eigenvalues i : ℂ) :=
        mul_right_cancel₀ hj hj_eq
      have hre := congrArg Complex.re hce
      simpa using hre.symm
    rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
    have hdiag_eq : Matrix.diagonal (RCLike.ofReal ∘ Real.logb 2 ∘ hA.eigenvalues) =
        ((-Real.logb 2 (Fintype.card n) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Function.comp_def, hev, Real.logb_inv]
      · simp [hij]
    rw [hdiag_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    exact congrArg (((-Real.logb 2 (Fintype.card n) : ℝ) : ℂ) • ·) hu
  have hrel0 : quantumRelEntropy Dρ τ = 0 := by
    simp only [quantumRelEntropy, hsupp, ↓reduceIte, EReal.coe_eq_zero, quantumRelEntropyReal]
    rw [hlogτ, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Dρ.trace_eq_one,
      smul_eq_mul, mul_one, Complex.ofReal_re,
      show vonNeumannEntropy Dρ.mat = _ from hmax]
    ring
  have heq := (quantumRelEntropy_eq_zero_iff Dρ τ).mp hrel0
  exact (congrArg DensityOp.mat heq).trans hτ_mat

theorem hasDominatedSupport_convexSum {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (p : ProbDist α) (ρ : α → DensityOp n) {a : α} (ha : 0 < p.pmf a) :
    HasDominatedSupport (ρ a) (DensityOp.convexSum p ρ) := by
  intro v hv
  apply (ρ a).posSemidef.dotProduct_mulVec_zero_iff.mp
  have hz := congrArg (fun w => star v ⬝ᵥ w) hv
  simp only [DensityOp.convexSum, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, dotProduct_zero, Complex.real_smul] at hz
  have hn (i : α) : 0 ≤ (p.pmf i : ℂ) * (star v ⬝ᵥ (ρ i).mat *ᵥ v) :=
    mul_nonneg (by exact_mod_cast p.nonneg i) ((ρ i).posSemidef.dotProduct_mulVec_nonneg _)
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp
    hz a (Finset.mem_univ a))).resolve_left (Complex.ofReal_ne_zero.mpr ha.ne')

/-- Ensemble entropy gain (Holevo `χ`) equals mean Umegaki relative entropy to the average state. -/
theorem holevo_eq_sum_quantumRelEntropyReal {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (p : ProbDist α) (ρ : α → DensityOp n) :
    vonNeumannEntropy (DensityOp.convexSum p ρ).mat -
        ∑ a : α, p.pmf a * vonNeumannEntropy (ρ a).mat =
      ∑ a ∈ Finset.univ.filter (fun a : α => 0 < p.pmf a),
        p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) := by
  have hflt : ∑ a ∈ Finset.univ.filter (fun a : α => 0 < p.pmf a),
        p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) =
      ∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases (p.nonneg a).eq_or_lt with h | h
    · simp [← h]
    · simp [h]
  rw [hflt]
  have hmean : ∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) =
      -(∑ a : α, p.pmf a * vonNeumannEntropy (ρ a).mat) -
        ((DensityOp.convexSum p ρ).mat * cfc (Real.logb 2) (DensityOp.convexSum p ρ).mat).trace.re := by
    simp [quantumRelEntropyReal, DensityOp.convexSum, mul_sub, Finset.sum_mul, Complex.re_sum,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hmean, trace_mul_log_self]
  ring

/-- **Donald's Identity**: for any ensemble `(p, ρ)` and reference state `ω`
dominating the average state,
`∑_a p_a D(ρ_a ‖ ω) = ∑_a p_a D(ρ_a ‖ ρ̄) + D(ρ̄ ‖ ω)`. -/
theorem donald_identity_real {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (p : ProbDist α) (ρ : α → DensityOp n) (ω : DensityOp n) :
    ∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) ω =
      (∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ)) +
        quantumRelEntropyReal (DensityOp.convexSum p ρ) ω := by
  have hL : ∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) ω =
      -(∑ a : α, p.pmf a * vonNeumannEntropy (ρ a).mat) -
        ((DensityOp.convexSum p ρ).mat * cfc (Real.logb 2) ω.mat).trace.re := by
    simp [quantumRelEntropyReal, DensityOp.convexSum, mul_sub, Finset.sum_mul, Complex.re_sum,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  have hR : ∑ a : α, p.pmf a * quantumRelEntropyReal (ρ a) (DensityOp.convexSum p ρ) =
      -(∑ a : α, p.pmf a * vonNeumannEntropy (ρ a).mat) +
        vonNeumannEntropy (DensityOp.convexSum p ρ).mat := by
    simp only [quantumRelEntropyReal, mul_sub, Finset.sum_sub_distrib, mul_neg,
      Finset.sum_neg_distrib]
    have htr : (∑ a : α, p.pmf a *
        ((ρ a).mat * cfc (Real.logb 2) (DensityOp.convexSum p ρ).mat).trace.re) =
        ((DensityOp.convexSum p ρ).mat * cfc (Real.logb 2) (DensityOp.convexSum p ρ).mat).trace.re := by
      simp [DensityOp.convexSum, Finset.sum_mul, Complex.re_sum]
    rw [htr, trace_mul_log_self]
    ring
  rw [hL, hR, quantumRelEntropyReal]
  ring

/-- **Concavity of von Neumann Entropy**:
`∑_a p_a S(ρ_a) ≤ S(∑_a p_a • ρ_a)` for every finite ensemble of density matrices. -/
theorem vonNeumannEntropy_concave {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (p : ProbDist α) {ρ : α → Matrix n n ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a)) :
    (∑ a : α, p.pmf a * vonNeumannEntropy (ρ a)) ≤
      vonNeumannEntropy (∑ a : α, p.pmf a • ρ a) := by
  let D : α → DensityOp n := fun a => DensityOp.ofIsDensityMatrix (hρ a)
  change (∑ a : α, p.pmf a * vonNeumannEntropy (D a).mat) ≤
    vonNeumannEntropy (DensityOp.convexSum p D).mat
  rw [← sub_nonneg, holevo_eq_sum_quantumRelEntropyReal]
  exact Finset.sum_nonneg fun a ha => mul_nonneg (p.nonneg a)
    (quantumRelEntropyReal_nonneg _ _
      (hasDominatedSupport_convexSum p D (Finset.mem_filter.mp ha).2))

/-- **Equality case of concavity.**  If the entropy of a mixture equals the average
entropy, every component of positive weight equals the mixture. -/
theorem eq_convexSum_of_vonNeumannEntropy_concave_eq {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] (p : ProbDist α) {ρ : α → Matrix n n ℂ} (hρ : ∀ a, IsDensityMatrix (ρ a))
    (h : vonNeumannEntropy (∑ a : α, p.pmf a • ρ a) =
      ∑ a : α, p.pmf a * vonNeumannEntropy (ρ a)) {a : α} (ha : 0 < p.pmf a) :
    ρ a = ∑ b : α, p.pmf b • ρ b := by
  let D : α → DensityOp n := fun a => DensityOp.ofIsDensityMatrix (hρ a)
  have h' : vonNeumannEntropy (DensityOp.convexSum p D).mat -
      ∑ b : α, p.pmf b * vonNeumannEntropy (D b).mat = 0 := sub_eq_zero.mpr h
  rw [holevo_eq_sum_quantumRelEntropyReal] at h'
  have hnn : ∀ b ∈ Finset.univ.filter (fun b : α => 0 < p.pmf b),
      0 ≤ p.pmf b * quantumRelEntropyReal (D b) (DensityOp.convexSum p D) := fun b hb =>
    mul_nonneg (p.nonneg b) (quantumRelEntropyReal_nonneg _ _
      (hasDominatedSupport_convexSum p D (Finset.mem_filter.mp hb).2))
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h' a
    (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
  have hD : quantumRelEntropyReal (D a) (DensityOp.convexSum p D) = 0 :=
    (mul_eq_zero.mp hz).resolve_left ha.ne'
  have hE : quantumRelEntropy (D a) (DensityOp.convexSum p D) = 0 := by
    simp only [quantumRelEntropy, hasDominatedSupport_convexSum p D ha, ite_true, hD,
      EReal.coe_zero]
  exact congrArg DensityOp.mat ((quantumRelEntropy_eq_zero_iff _ _).mp hE)

/-! ### Projective Pinching & Cell-Dephasing Entropy Increase -/

/-- Projective pinching channel `𝒫_Pr(ρ) = ∑_{k : K} Pr_k ρ Pr_k`. -/
noncomputable def pinch {V K : Type*} [Fintype V] [Fintype K]
    (Pr : K → Matrix V V ℂ) (ρ : Matrix V V ℂ) : Matrix V V ℂ :=
  ∑ k : K, Pr k * ρ * Pr k

/-- Complete family of mutually orthogonal Hermitian projections summing to `1`. -/
structure IsProjectiveMeasurement {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    (Pr : K → Matrix V V ℂ) : Prop where
  hermitian : ∀ k : K, (Pr k).IsHermitian
  orthog : ∀ k l : K, Pr k * Pr l = if k = l then Pr k else 0
  sum_eq_one : ∑ k : K, Pr k = 1

theorem pinch_isDensityMatrix {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
    {Pr : K → Matrix V V ℂ} (hPr : IsProjectiveMeasurement Pr)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (pinch Pr ρ) := by
  refine ⟨Matrix.posSemidef_sum Finset.univ fun k _ => ?_, ?_⟩
  · have h := hρ.1.mul_mul_conjTranspose_same (Pr k)
    rwa [(hPr.hermitian k).eq] at h
  · unfold pinch
    rw [Matrix.trace_sum]
    have hcyc : ∀ k : K, (Pr k * ρ * Pr k).trace = ((Pr k * Pr k) * ρ).trace := fun k => by
      rw [Matrix.trace_mul_comm (Pr k * ρ) (Pr k), ← Matrix.mul_assoc]
    simp_rw [hcyc, hPr.orthog]
    simp only [↓reduceIte]
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hPr.sum_eq_one, Matrix.one_mul, hρ.2]

/-- **Projective Pinching Entropy Increase (`S(ρ) ≤ S(𝒫_Pr(ρ))`)**:
proved unconditionally via uniform `±1` phase-unitary twirling over `K → Bool`
combined with `vonNeumannEntropy_concave` and `vonNeumannEntropy_conj_unitary`. -/
theorem vonNeumannEntropy_le_pinch {V K : Type*} [Fintype V] [DecidableEq V]
    [Fintype K] [DecidableEq K] {Pr : K → Matrix V V ℂ} (hPr : IsProjectiveMeasurement Pr)
    {ρ : Matrix V V ℂ} (hρ : IsDensityMatrix ρ) :
    vonNeumannEntropy ρ ≤ vonNeumannEntropy (pinch Pr ρ) := by
  let sign (b : Bool) : ℂ := if b then -1 else 1
  have hsign_sq : ∀ b : Bool, sign b * star (sign b) = 1 := by
    intro b; cases b <;> simp [sign]
  let U (z : K → Bool) : Matrix V V ℂ := ∑ k : K, sign (z k) • Pr k
  have hU_unitary : ∀ z : K → Bool, U z * (U z)ᴴ = 1 := by
    intro z
    dsimp [U]
    rw [Matrix.conjTranspose_sum]
    simp_rw [Matrix.conjTranspose_smul, (hPr.hermitian _).eq]
    rw [Matrix.sum_mul]
    have hrow : ∀ k : K,
        (sign (z k) • Pr k) * (∑ l : K, star (sign (z l)) • Pr l) = Pr k := by
      intro k
      rw [Matrix.mul_sum, Finset.sum_eq_single k]
      · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsign_sq, one_smul,
          hPr.orthog k k, ite_eq_left rfl]
      · intro l _ hlk
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hPr.orthog k l, ite_eq_right hlk.symm,
          smul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp_rw [hrow]
    exact hPr.sum_eq_one
  let p := ProbDist.uniform (K → Bool)
  -- Off-diagonal sign cancellation `∑_{z : K → Bool} sign(z k) * star(sign(z l)) = 0` for `k ≠ l`:
  have horth_sign : ∀ (k l : K), k ≠ l →
      (∑ z : K → Bool, sign (z k) * star (sign (z l))) = 0 := by
    intro k l hkl
    let flip : (K → Bool) ≃ (K → Bool) :=
      { toFun := fun z m => if m = k then !z m else z m
        invFun := fun z m => if m = k then !z m else z m
        left_inv := fun z => by funext m; by_cases h : m = k <;> simp [h]
        right_inv := fun z => by funext m; by_cases h : m = k <;> simp [h] }
    have hS : ∀ S : ℂ, S = -S → S = 0 := fun S h => by
      have h2 : (2 : ℂ) * S = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    apply hS
    conv_lhs => rw [← Equiv.sum_comp flip (fun z => sign (z k) * star (sign (z l)))]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hfk : flip z k = !(z k) := by simp [flip]
    have hfl : flip z l = z l := by simp [flip, hkl.symm]
    rw [hfk, hfl]
    cases z k <;> cases z l <;> simp [sign]
  have htwirl : (∑ z : K → Bool, p.pmf z • (U z * ρ * (U z)ᴴ)) = pinch Pr ρ := by
    have hexp : ∀ z : K → Bool,
        U z * ρ * (U z)ᴴ =
          ∑ k : K, ∑ l : K, (sign (z k) * star (sign (z l))) • (Pr k * ρ * Pr l) := by
      intro z
      dsimp [U]
      rw [Matrix.conjTranspose_sum]
      simp_rw [Matrix.conjTranspose_smul, (hPr.hermitian _).eq]
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rfl
    simp_rw [hexp, Finset.smul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ k : K, ∑ z : K → Bool, ∑ l : K,
        p.pmf z • ((sign (z k) * star (sign (z l))) • (Pr k * ρ * Pr l))) =
        ∑ k : K, ∑ l : K,
          (∑ z : K → Bool, (p.pmf z : ℂ) * (sign (z k) * star (sign (z l)))) •
            (Pr k * ρ * Pr l) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun z _ => ?_
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    rw [hswap]
    unfold pinch
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single k]
    · have h1 : (∑ z : K → Bool, (p.pmf z : ℂ) * (sign (z k) * star (sign (z k)))) = 1 := by
        simp_rw [hsign_sq, mul_one, ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]
      rw [h1, one_smul]
    · intro l _ hlk
      have hc : (∑ z : K → Bool, (p.pmf z : ℂ) * (sign (z k) * star (sign (z l)))) = 0 := by
        have hp : ∀ z, p.pmf z = (Fintype.card (K → Bool) : ℝ)⁻¹ := fun _ => rfl
        simp_rw [hp, ← Finset.mul_sum, horth_sign k l hlk.symm, mul_zero]
      rw [hc, zero_smul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hUz_dm : ∀ z : K → Bool, IsDensityMatrix (U z * ρ * (U z)ᴴ) := fun z =>
    (DensityOp.conjIsometry (U z) (mul_eq_one_comm.mp (hU_unitary z))
      (DensityOp.ofIsDensityMatrix hρ)).isDensityMatrix
  have hconc := vonNeumannEntropy_concave p hUz_dm
  rw [htwirl] at hconc
  have hconst : (∑ z : K → Bool, p.pmf z * vonNeumannEntropy (U z * ρ * (U z)ᴴ)) =
      vonNeumannEntropy ρ := by
    simp_rw [vonNeumannEntropy_conj_unitary hρ.1.isHermitian _ (hU_unitary _),
      ← Finset.sum_mul, p.sum_eq_one, one_mul]
  rwa [hconst] at hconc

end QuantumEntropy

end Information
end Graphplay
