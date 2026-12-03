/-
# Graphplay.OperatorSystem.PPTSquared.Rectangular

**The rectangular projection criterion** (`openai/math` `f272`, Proposition 9.1 and
Corollary 9.3).

For `RectangularProjectionData Q Label D K`, index the labels `I = Q × Label` by
`Fin n` and `ℂ^D` by `Fin d`. With `c_{ij} = ⟨u_{q(i)}, u_{q(j)}⟩` the map

  `Ψ : M_n(ℂ) → M_d(ℂ)`, `Ψ(E_ij) = c_{ij} P_i P_j`

is the real Kraus map with operators `K_{(k,z)} = [u_{q(i)}(k) P_i(·, z)]_i`
(`psi`, `psi_single`).  Commutation of nonorthogonal measurements makes the Kraus
family and its transpose transpose invariant, so `Ψ` and its Hilbert–Schmidt
adjoint `Ψ†` are PPT (`psi_isPPTMap`, `psiAdj_isPPTMap`).

Nonseparability of `C = J(Ψ† ∘ Ψ)` (`not_isSeparable_choiMatrix`): the compression
`B_ij = C_{(i,i),(j,j)} = c_ij² tr(P_i P_j)` has `tr B = Q d` and
`1ᵀ B 1 = d ∑_{q,r} c_qr² ≥ d Q² / K`, while in any separable decomposition
`∑ A_ℓ ⊗ B_ℓ` the diagonal support of each factor is a family of labels with
pairwise positive trace overlap (`C_{(i,j),(i,j)} = tr(P_i P_j)`), so
`1ᵀ B 1 ≤ κ tr B` (`sum_re_kronecker_le`). This contradicts `κ K < Q`.

The square embedding (`exists_pptMap_pair_not_isSeparable`, Corollary 9.3) gives
PPT maps `Ξ₁ = Ad_U ∘ Ψ`, `Ξ₂ = Ψ† ∘ Ad_{U*}` on `M_n(ℂ)` with
`Ξ₂ ∘ Ξ₁ = Ψ† ∘ Ψ`.
-/

import Graphplay.OperatorSystem.PPTSquared.ProjectionData
import Graphplay.OperatorSystem.PPTSquared.Kraus
import Mathlib.Algebra.Order.Chebyshev

open scoped Matrix Kronecker ComplexOrder

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared

/-! ## The support inequality for a Kronecker product -/

section Support

variable {N : ℕ}

theorem star_single_dotProduct_mulVec_single (M : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    star (Pi.single a (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single b 1) = M a b := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]

theorem PosSemidef.apply_eq_zero_of_diag {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.PosSemidef)
    {j : Fin N} (hj : M j j = 0) (i : Fin N) : M i j = 0 ∧ M j i = 0 := by
  have h0 : star (Pi.single j (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single j 1) = 0 := by
    rw [star_single_dotProduct_mulVec_single, hj]
  have hker := hM.dotProduct_mulVec_zero_iff.mp h0
  have hij : M i j = 0 := by
    have := congrFun hker i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  refine ⟨hij, ?_⟩
  rw [← hM.1.apply, hij, star_zero]

theorem re_pair_le_of_kronecker {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (i j : Fin N) :
    (A i j * B i j).re + (A j i * B j i).re ≤ (A i i * B i i).re + (A j j * B j j).re := by
  by_cases hij : i = j
  · subst hij; rfl
  have hM := hA.kronecker hB
  set v : Fin N × Fin N → ℂ := Pi.single (i, i) 1 - Pi.single (j, j) 1
  have h := hM.dotProduct_mulVec_nonneg v
  have hne : (i, i) ≠ (j, j) := fun h => hij (Prod.mk.inj h).1
  have hv : star v ⬝ᵥ ((A ⊗ₖ B) *ᵥ v) =
      A i i * B i i - A i j * B i j - A j i * B j i + A j j * B j j := by
    have e : ∀ a b : Fin N × Fin N,
        star (Pi.single a (1 : ℂ)) ⬝ᵥ ((A ⊗ₖ B) *ᵥ Pi.single b 1) = (A ⊗ₖ B) a b := by
      intro a b
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    simp only [v, star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, e,
      Matrix.kroneckerMap_apply]
    ring
  rw [hv] at h
  have h' := (Complex.nonneg_iff.mp h).1
  simp only [Complex.add_re, Complex.sub_re] at h'
  linarith

/-- **Support inequality.** For a positive semidefinite Kronecker product `A ⊗ B`
whose diagonal products `A_ii B_ii` vanish off `S`,
`∑_{ij} Re (A_ij B_ij) ≤ |S| ∑_i Re (A_ii B_ii)`. -/
theorem sum_re_kronecker_le {A B : Matrix (Fin N) (Fin N) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (S : Finset (Fin N)) (hS : ∀ i, A i i * B i i ≠ 0 → i ∈ S) :
    ∑ i, ∑ j, (A i j * B i j).re ≤ S.card * ∑ i, (A i i * B i i).re := by
  set h : Fin N → Fin N → ℝ := fun i j => (A i j * B i j).re
  have hzero : ∀ i, i ∉ S → ∀ j, A i j * B i j = 0 ∧ A j i * B j i = 0 := by
    intro i hi j
    have hd : A i i * B i i = 0 := by
      by_contra hne; exact hi (hS i hne)
    rcases mul_eq_zero.mp hd with hAi | hBi
    · obtain ⟨h1, h2⟩ := PosSemidef.apply_eq_zero_of_diag hA hAi j
      exact ⟨by rw [h2, zero_mul], by rw [h1, zero_mul]⟩
    · obtain ⟨h1, h2⟩ := PosSemidef.apply_eq_zero_of_diag hB hBi j
      exact ⟨by rw [h2, mul_zero], by rw [h1, mul_zero]⟩
  have hrestrict : ∑ i, ∑ j, h i j = ∑ i ∈ S, ∑ j ∈ S, h i j := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      intro j _ hj
      simp only [h, (hzero j hj i).2, Complex.zero_re]
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => by simp only [h, (hzero i hi j).1, Complex.zero_re]
  have hdiag : ∑ i ∈ S, h i i = ∑ i, h i i := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro i _ hi
    simp only [h, (hzero i hi i).1, Complex.zero_re]
  have hpair : ∀ i j, h i j + h j i ≤ h i i + h j j := fun i j =>
    re_pair_le_of_kronecker hA hB i j
  have hsym : ∑ i ∈ S, ∑ j ∈ S, h j i = ∑ i ∈ S, ∑ j ∈ S, h i j := Finset.sum_comm
  have h2 : 2 * ∑ i ∈ S, ∑ j ∈ S, h i j ≤ 2 * (S.card * ∑ i ∈ S, h i i) := by
    calc 2 * ∑ i ∈ S, ∑ j ∈ S, h i j
        = ∑ i ∈ S, ∑ j ∈ S, (h i j + h j i) := by
          rw [two_mul]
          conv_lhs => arg 2; rw [← hsym]
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => (Finset.sum_add_distrib).symm
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (h i i + h j j) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = 2 * (S.card * ∑ i ∈ S, h i i) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          ring
  have := le_of_mul_le_mul_left h2 (by norm_num : (0 : ℝ) < 2)
  rw [hrestrict, ← hdiag]
  exact this

end Support

/-! ## Data on standard indices -/

namespace RectangularProjectionData

variable {Q Label D K : Type} [Fintype Q] [Fintype Label] [Fintype D] [DecidableEq D] [Fintype K]
variable (data : RectangularProjectionData Q Label D K)

/-- The number of labels. -/
abbrev nL (_data : RectangularProjectionData Q Label D K) : ℕ := Fintype.card (Q × Label)

/-- The dimension. -/
abbrev dD (_data : RectangularProjectionData Q Label D K) : ℕ := Fintype.card D

/-- The label at a standard index. -/
noncomputable def lab : Fin data.nL ≃ Q × Label := (Fintype.equivFin (Q × Label)).symm

/-- The coordinate at a standard index. -/
noncomputable def crd : Fin data.dD ≃ D := (Fintype.equivFin D).symm

/-- The projection of a label, on standard coordinates. -/
noncomputable def proj (i : Fin data.nL) : Matrix (Fin data.dD) (Fin data.dD) ℂ :=
  (data.P (data.lab i).1 (data.lab i).2).submatrix data.crd data.crd

/-- The vector inner product `c_ij`. -/
noncomputable def corr (i j : Fin data.nL) : ℝ :=
  ∑ k, data.u (data.lab i).1 k * data.u (data.lab j).1 k

/-- The blocks `H_ij = c_ij P_i P_j` of the Choi matrix of `Ψ`. -/
noncomputable def block (i j : Fin data.nL) : Matrix (Fin data.dD) (Fin data.dD) ℂ :=
  (data.corr i j : ℂ) • (data.proj i * data.proj j)

theorem proj_symm (i : Fin data.nL) (x y : Fin data.dD) : data.proj i x y = data.proj i y x := by
  have h := congrFun (congrFun (data.P_symm (data.lab i).1 (data.lab i).2) (data.crd y))
    (data.crd x)
  simpa [proj, Matrix.transpose_apply] using h

theorem proj_transpose (i : Fin data.nL) : (data.proj i)ᵀ = data.proj i := by
  ext x y; exact data.proj_symm i y x

theorem isRealMatrix_proj (i : Fin data.nL) : IsRealMatrix (data.proj i) := by
  intro x y
  exact Complex.conj_eq_iff_im.mpr (data.P_real _ _ _ _)

theorem proj_mul_proj (i j : Fin data.nL) :
    data.proj i * data.proj j =
      (data.P (data.lab i).1 (data.lab i).2 * data.P (data.lab j).1 (data.lab j).2).submatrix
        data.crd data.crd := by
  rw [proj, proj, Matrix.submatrix_mul_equiv]

theorem trace_submatrix_crd (M : Matrix D D ℂ) : (M.submatrix data.crd data.crd).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp data.crd (fun x => M x x)

theorem trace_proj_mul_proj (i j : Fin data.nL) :
    (data.proj i * data.proj j).trace =
      (data.P (data.lab i).1 (data.lab i).2 * data.P (data.lab j).1 (data.lab j).2).trace := by
  rw [proj_mul_proj, trace_submatrix_crd]

theorem proj_idem (i : Fin data.nL) : data.proj i * data.proj i = data.proj i := by
  rw [proj_mul_proj, data.P_idem]; rfl

theorem proj_comm {i j : Fin data.nL} (h : data.corr i j ≠ 0) :
    data.proj i * data.proj j = data.proj j * data.proj i := by
  rw [proj_mul_proj, proj_mul_proj, data.P_comm _ _ _ _ h]

theorem corr_comm (i j : Fin data.nL) : data.corr i j = data.corr j i := by
  simp only [corr, mul_comm]

theorem corr_self (i : Fin data.nL) : data.corr i i = 1 := by
  simp only [corr, ← sq, data.u_unit]

theorem block_comm (i j : Fin data.nL) : data.block i j = data.block j i := by
  by_cases h : data.corr i j = 0
  · rw [block, block, h, ← data.corr_comm, h]; simp
  · rw [block, block, data.proj_comm h, data.corr_comm]

theorem block_transpose (i j : Fin data.nL) : (data.block i j)ᵀ = data.block i j := by
  rw [block, Matrix.transpose_smul, Matrix.transpose_mul, proj_transpose, proj_transpose]
  by_cases h : data.corr i j = 0
  · simp [h]
  · rw [data.proj_comm h]

theorem block_self (i : Fin data.nL) : data.block i i = data.proj i := by
  rw [block, corr_self, proj_idem]; simp

/-! ## The Kraus form of `Ψ` -/

/-- The Kraus operators `K_{(k,z)}(x, i) = u_{q(i)}(k) P_i(x, z)` of `Ψ`. -/
noncomputable def kraus (r : K × Fin data.dD) : Matrix (Fin data.dD) (Fin data.nL) ℂ :=
  Matrix.of fun x i => (data.u (data.lab i).1 r.1 : ℂ) * data.proj i x r.2

theorem isRealMatrix_kraus (r : K × Fin data.dD) : IsRealMatrix (data.kraus r) := by
  intro x i
  simp only [kraus, Matrix.of_apply]
  rw [star_mul', data.isRealMatrix_proj i x r.2]
  simp

theorem sum_kraus_mul (x y : Fin data.dD) (i j : Fin data.nL) :
    ∑ r, data.kraus r x i * data.kraus r y j = data.block i j x y := by
  simp only [kraus, Matrix.of_apply, block, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    corr, Complex.ofReal_sum, Complex.ofReal_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => ?_
  rw [data.proj_symm j y z]
  ring

/-- The map `Ψ(E_ij) = c_ij P_i P_j`. -/
noncomputable def psi : Matrix (Fin data.nL) (Fin data.nL) ℂ →ₗ[ℂ] Matrix (Fin data.dD) (Fin data.dD) ℂ :=
  tkraus data.kraus

/-- The Hilbert–Schmidt adjoint `Ψ†`. -/
noncomputable def psiAdj :
    Matrix (Fin data.dD) (Fin data.dD) ℂ →ₗ[ℂ] Matrix (Fin data.nL) (Fin data.nL) ℂ :=
  tkraus fun r => (data.kraus r)ᵀ

theorem psi_single (i j : Fin data.nL) : data.psi (Matrix.single i j 1) = data.block i j := by
  ext x y
  rw [psi, tkraus_apply_apply]
  simp [Matrix.single_apply, ite_and, data.sum_kraus_mul]

theorem psiAdj_apply (A : Matrix (Fin data.dD) (Fin data.dD) ℂ) (a b : Fin data.nL) :
    data.psiAdj A a b = ∑ x, ∑ y, A x y * data.block a b x y := by
  rw [psiAdj, tkraus_apply_apply]
  simp only [Matrix.transpose_apply, data.sum_kraus_mul]

theorem tInv_kraus : TInv data.kraus := by
  refine tInv_of_sum_eq fun x y i j => ?_
  rw [data.sum_kraus_mul, data.sum_kraus_mul, data.block_comm]

theorem tInv_kraus_transpose : TInv fun r => (data.kraus r)ᵀ := by
  refine tInv_of_sum_eq fun a b i j => ?_
  simp only [Matrix.transpose_apply]
  rw [data.sum_kraus_mul, data.sum_kraus_mul]
  exact congrFun (congrFun (data.block_transpose a b) j) i

/-- `Ψ` is PPT. -/
theorem psi_isPPTMap : IsPPTMap data.psi :=
  isPPTMap_tkraus _ data.isRealMatrix_kraus data.tInv_kraus

/-- `Ψ†` is PPT. -/
theorem psiAdj_isPPTMap : IsPPTMap data.psiAdj :=
  isPPTMap_tkraus _ (fun r => (data.isRealMatrix_kraus r).transpose) data.tInv_kraus_transpose

/-! ## The Choi matrix of `Ψ† ∘ Ψ` -/

theorem choi_apply (i a j b : Fin data.nL) :
    choiMatrix (data.psiAdj ∘ₗ data.psi) (i, a) (j, b) =
      ∑ x, ∑ y, data.block i j x y * data.block a b x y := by
  show data.psiAdj (data.psi (Matrix.single i j 1)) a b = _
  rw [psi_single, psiAdj_apply]

theorem sum_mul_apply_eq_trace (M N : Matrix (Fin data.dD) (Fin data.dD) ℂ) :
    ∑ x, ∑ y, M x y * N x y = (M * Nᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

theorem choi_diag (i j : Fin data.nL) :
    choiMatrix (data.psiAdj ∘ₗ data.psi) (i, j) (i, j) = (data.proj i * data.proj j).trace := by
  rw [choi_apply, block_self, block_self, sum_mul_apply_eq_trace, proj_transpose]

theorem choi_compress (i j : Fin data.nL) :
    choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (j, j) =
      ((data.corr i j ^ 2 : ℝ) : ℂ) * (data.proj i * data.proj j).trace := by
  rw [choi_apply, sum_mul_apply_eq_trace]
  have hT : (data.block i j)ᵀ = (data.corr i j : ℂ) • (data.proj j * data.proj i) := by
    rw [block, Matrix.transpose_smul, Matrix.transpose_mul, proj_transpose, proj_transpose]
  have hidem : ∀ k (M : Matrix (Fin data.dD) (Fin data.dD) ℂ),
      data.proj k * (data.proj k * M) = data.proj k * M := fun k M => by
    rw [← Matrix.mul_assoc, proj_idem]
  have h : (data.proj i * data.proj j * (data.proj j * data.proj i)).trace =
      (data.proj i * data.proj j).trace := by
    simp only [Matrix.mul_assoc, hidem]
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, proj_idem, Matrix.trace_mul_comm]
  rw [hT, block, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, h]
  push_cast
  ring

/-! ## The two trace sums -/

theorem sum_trace_proj : ∑ i, (data.proj i).trace = ((Fintype.card Q * data.dD : ℕ) : ℂ) := by
  have h : ∀ i, (data.proj i).trace = (data.P (data.lab i).1 (data.lab i).2).trace := fun i =>
    data.trace_submatrix_crd _
  simp only [h]
  rw [Equiv.sum_comp data.lab (fun p => (data.P p.1 p.2).trace), Fintype.sum_prod_type]
  simp only [← Matrix.trace_sum, data.P_sum, Matrix.trace_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  push_cast
  ring

theorem sum_corr_sq_trace :
    ∑ i, ∑ j, ((data.corr i j ^ 2 : ℝ) : ℂ) * (data.proj i * data.proj j).trace =
      ((data.dD * ∑ q, ∑ r, (∑ k, data.u q k * data.u r k) ^ 2 : ℝ) : ℂ) := by
  set c : Q → Q → ℝ := fun q r => ∑ k, data.u q k * data.u r k with hc
  have hterm : ∀ i j, ((data.corr i j ^ 2 : ℝ) : ℂ) * (data.proj i * data.proj j).trace =
      ((c (data.lab i).1 (data.lab j).1 ^ 2 : ℝ) : ℂ) *
        (data.P (data.lab i).1 (data.lab i).2 * data.P (data.lab j).1 (data.lab j).2).trace := by
    intro i j
    rw [trace_proj_mul_proj]
    rfl
  simp only [hterm]
  have hinner : ∀ p : Q × Label, ∑ j, ((c p.1 (data.lab j).1 ^ 2 : ℝ) : ℂ) *
      (data.P p.1 p.2 * data.P (data.lab j).1 (data.lab j).2).trace =
      ∑ r, ∑ b, ((c p.1 r ^ 2 : ℝ) : ℂ) * (data.P p.1 p.2 * data.P r b).trace := by
    intro p
    rw [Equiv.sum_comp data.lab (fun p' => ((c p.1 p'.1 ^ 2 : ℝ) : ℂ) *
      (data.P p.1 p.2 * data.P p'.1 p'.2).trace), Fintype.sum_prod_type]
  rw [Equiv.sum_comp data.lab (fun p => ∑ j, ((c p.1 (data.lab j).1 ^ 2 : ℝ) : ℂ) *
    (data.P p.1 p.2 * data.P (data.lab j).1 (data.lab j).2).trace)]
  simp only [hinner, Fintype.sum_prod_type]
  have hpair : ∀ q r, ∑ a, ∑ b, (data.P q a * data.P r b).trace = (data.dD : ℂ) := by
    intro q r
    simp only [← Matrix.trace_sum, ← Matrix.mul_sum, data.P_sum, Matrix.mul_one,
      Matrix.trace_one]
  have h2 : ∀ q, ∑ a, ∑ r, ∑ b, ((c q r ^ 2 : ℝ) : ℂ) * (data.P q a * data.P r b).trace =
      ∑ r, ((c q r ^ 2 : ℝ) : ℂ) * data.dD := by
    intro q
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hpair q r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  simp only [h2]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [hc]
  push_cast
  ring

/-- Cauchy–Schwarz for the vector Gram matrix: `Q² ≤ K ∑_{q,r} c_qr²`. -/
theorem card_sq_le_card_mul_sum_corr_sq :
    (Fintype.card Q : ℝ) ^ 2 ≤ Fintype.card K * ∑ q, ∑ r, (∑ k, data.u q k * data.u r k) ^ 2 := by
  set T : K → K → ℝ := fun k l => ∑ q, data.u q k * data.u q l
  have hid : ∑ q, ∑ r, (∑ k, data.u q k * data.u r k) ^ 2 = ∑ k, ∑ l, T k l ^ 2 := by
    simp only [T, sq, Finset.sum_mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset Q)) (t := (Finset.univ : Finset K))]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => ?_
    ring
  have hdiag : ∑ k, T k k ^ 2 ≤ ∑ k, ∑ l, T k l ^ 2 :=
    Finset.sum_le_sum fun k _ =>
      Finset.single_le_sum (f := fun l => T k l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  have htr : ∑ k, T k k = Fintype.card Q := by
    simp only [T]
    rw [Finset.sum_comm]
    simp only [← sq, data.u_unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset K)) (f := fun k => T k k)
  rw [htr, Finset.card_univ] at hcs
  rw [hid]
  calc (Fintype.card Q : ℝ) ^ 2 ≤ Fintype.card K * ∑ k, T k k ^ 2 := by exact_mod_cast hcs
    _ ≤ Fintype.card K * ∑ k, ∑ l, T k l ^ 2 :=
        mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

/-! ## Nonseparability -/

theorem kappa_nonneg : 0 ≤ data.κ := by
  have h := data.card_le_κ ∅ (by simp)
  simpa using h

/-- **`f272` Proposition 9.1.** The Choi matrix of `Ψ† ∘ Ψ` is not separable. -/
theorem not_isSeparable_choiMatrix [Nonempty D] :
    ¬ IsSeparable (choiMatrix (data.psiAdj ∘ₗ data.psi)) := by
  rintro ⟨L, A, B, hA, hB, hC⟩
  have hCe : ∀ p q, choiMatrix (data.psiAdj ∘ₗ data.psi) p q = ∑ ℓ, A ℓ p.1 q.1 * B ℓ p.2 q.2 := by
    intro p q
    rw [hC, Matrix.sum_apply]
    rfl
  have hpos : ∀ ℓ i j, A ℓ i i * B ℓ i i ≠ 0 → A ℓ j j * B ℓ j j ≠ 0 →
      0 < (data.P (data.lab i).1 (data.lab i).2 *
        data.P (data.lab j).1 (data.lab j).2).trace := by
    intro ℓ i j hi hj
    have hAi : A ℓ i i ≠ 0 := left_ne_zero_of_mul hi
    have hBj : B ℓ j j ≠ 0 := right_ne_zero_of_mul hj
    have hterm : 0 < A ℓ i i * B ℓ j j :=
      mul_pos (lt_of_le_of_ne (hA ℓ).diag_nonneg (Ne.symm hAi))
        (lt_of_le_of_ne (hB ℓ).diag_nonneg (Ne.symm hBj))
    have hsum : 0 < choiMatrix (data.psiAdj ∘ₗ data.psi) (i, j) (i, j) := by
      rw [hCe]
      exact Finset.sum_pos' (fun ℓ' _ => mul_nonneg (hA ℓ').diag_nonneg (hB ℓ').diag_nonneg)
        ⟨ℓ, Finset.mem_univ _, hterm⟩
    rwa [choi_diag, trace_proj_mul_proj] at hsum
  have hℓ : ∀ ℓ, ∑ i, ∑ j, (A ℓ i j * B ℓ i j).re ≤ data.κ * ∑ i, (A ℓ i i * B ℓ i i).re := by
    intro ℓ
    set S := Finset.univ.filter fun i => A ℓ i i * B ℓ i i ≠ 0
    have hS : ∀ i, A ℓ i i * B ℓ i i ≠ 0 → i ∈ S := fun i h =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    have hpw : ∀ p ∈ S.map data.lab.toEmbedding, ∀ p' ∈ S.map data.lab.toEmbedding, p ≠ p' →
        0 < (data.P p.1 p.2 * data.P p'.1 p'.2).trace := by
      intro p hp p' hp' _
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hp'
      exact hpos ℓ i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hcard : (S.card : ℝ) ≤ data.κ := by
      have h := data.card_le_κ (S.map data.lab.toEmbedding) hpw
      rwa [Finset.card_map] at h
    have hdiag : 0 ≤ ∑ i, (A ℓ i i * B ℓ i i).re := Finset.sum_nonneg fun i _ =>
      (Complex.nonneg_iff.mp (mul_nonneg (hA ℓ).diag_nonneg (hB ℓ).diag_nonneg)).1
    exact (sum_re_kronecker_le (hA ℓ) (hB ℓ) S hS).trans
      (mul_le_mul_of_nonneg_right hcard hdiag)
  have hsum : ∑ i, ∑ j, (choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (j, j)).re ≤
      data.κ * ∑ i, (choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (i, i)).re := by
    simp only [hCe, Complex.re_sum]
    have e1 : ∑ i, ∑ j, ∑ ℓ, (A ℓ i j * B ℓ i j).re = ∑ ℓ, ∑ i, ∑ j, (A ℓ i j * B ℓ i j).re :=
      (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans Finset.sum_comm
    have e2 : ∑ i, ∑ ℓ, (A ℓ i i * B ℓ i i).re = ∑ ℓ, ∑ i, (A ℓ i i * B ℓ i i).re :=
      Finset.sum_comm
    rw [e1, e2, Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ _ => hℓ ℓ
  have hB1 : ∑ i, ∑ j, (choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (j, j)).re =
      data.dD * ∑ q, ∑ r, (∑ k, data.u q k * data.u r k) ^ 2 := by
    have h := congrArg Complex.re data.sum_corr_sq_trace
    simp only [Complex.re_sum, Complex.ofReal_re] at h
    simp only [choi_compress]
    exact h
  have htr : ∑ i, (choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (i, i)).re =
      (Fintype.card Q * data.dD : ℝ) := by
    have e : ∀ i, choiMatrix (data.psiAdj ∘ₗ data.psi) (i, i) (i, i) = (data.proj i).trace := by
      intro i
      rw [data.choi_diag i i, proj_idem]
    simp only [e, ← Complex.re_sum, data.sum_trace_proj]
    simp
  rw [hB1, htr] at hsum
  have hd : (0 : ℝ) < data.dD := by exact_mod_cast Fintype.card_pos
  have hcs := data.card_sq_le_card_mul_sum_corr_sq
  have hκ := data.κ_lt
  have hκ0 := data.kappa_nonneg
  have hK : (0 : ℝ) ≤ Fintype.card K := Nat.cast_nonneg _
  set s := ∑ q, ∑ r, (∑ k, data.u q k * data.u r k) ^ 2
  have hs : s ≤ data.κ * Fintype.card Q := by
    have h1 : data.dD * s ≤ data.dD * (data.κ * Fintype.card Q) := by nlinarith
    exact le_of_mul_le_mul_left h1 hd
  have hQ : (0 : ℝ) < Fintype.card Q := by nlinarith [mul_nonneg hκ0 hK]
  nlinarith [mul_le_mul_of_nonneg_left hs hK, mul_lt_mul_of_pos_right hκ hQ]

/-! ## The square embedding -/

/-- The real coordinate isometry `ℂ^d → ℂ^n` onto the first `d` coordinates. -/
noncomputable def embed : Matrix (Fin data.nL) (Fin data.dD) ℂ :=
  Matrix.of fun i x => if (i : ℕ) = x then 1 else 0

theorem isRealMatrix_one' : IsRealMatrix (1 : Matrix (Fin data.nL) (Fin data.nL) ℂ) := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem isRealMatrix_embed : IsRealMatrix data.embed := by
  intro i x; simp only [embed, Matrix.of_apply]; split_ifs <;> simp

theorem embed_transpose_mul_embed (hle : data.dD ≤ data.nL) :
    data.embedᵀ * data.embed = 1 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, embed, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single ⟨x, lt_of_lt_of_le x.2 hle⟩]
  · simp [Fin.ext_iff]
  · intro b _ hb
    have : (b : ℕ) ≠ x := fun h => hb (Fin.ext h)
    simp [this]
  · simp

/-- The first square map `Ξ₁ = Ad_U ∘ Ψ`. -/
noncomputable def xi₁ : Matrix (Fin data.nL) (Fin data.nL) ℂ →ₗ[ℂ] Matrix (Fin data.nL) (Fin data.nL) ℂ :=
  tkraus fun r => data.embed * data.kraus r * (1 : Matrix (Fin data.nL) (Fin data.nL) ℂ)

/-- The second square map `Ξ₂ = Ψ† ∘ Ad_{U*}`. -/
noncomputable def xi₂ : Matrix (Fin data.nL) (Fin data.nL) ℂ →ₗ[ℂ] Matrix (Fin data.nL) (Fin data.nL) ℂ :=
  tkraus fun r => (1 : Matrix (Fin data.nL) (Fin data.nL) ℂ) * (data.kraus r)ᵀ * data.embedᵀ

theorem xi₁_isPPTMap : IsPPTMap data.xi₁ :=
  isPPTMap_tkraus _
    (fun r => (data.isRealMatrix_embed.mul (data.isRealMatrix_kraus r)).mul data.isRealMatrix_one')
    (data.tInv_kraus.mul_mul data.embed (1 : Matrix (Fin data.nL) (Fin data.nL) ℂ))

theorem xi₂_isPPTMap : IsPPTMap data.xi₂ :=
  isPPTMap_tkraus _
    (fun r => (data.isRealMatrix_one'.mul (data.isRealMatrix_kraus r).transpose).mul
      data.isRealMatrix_embed.transpose)
    (data.tInv_kraus_transpose.mul_mul (1 : Matrix (Fin data.nL) (Fin data.nL) ℂ) data.embedᵀ)

theorem xi₂_comp_xi₁ (hle : data.dD ≤ data.nL) : data.xi₂ ∘ₗ data.xi₁ = data.psiAdj ∘ₗ data.psi := by
  rw [xi₂, xi₁, psiAdj, psi, tkraus_comp, tkraus_comp]
  congr 1
  funext p
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc data.embedᵀ, embed_transpose_mul_embed data hle, Matrix.one_mul]

theorem dD_le_nL : data.dD ≤ data.nL := by
  have h := data.card_le
  simpa [nL, dD, Fintype.card_prod] using h

include data in
/-- **`f272` Corollary 9.3.** Rectangular projection data give two PPT maps on a
common matrix algebra whose composition has a nonseparable Choi matrix. -/
theorem exists_pptMap_pair_not_isSeparable [Nonempty D] :
    ∃ (m : ℕ) (Ξ₁ Ξ₂ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
      IsPPTMap Ξ₁ ∧ IsPPTMap Ξ₂ ∧ ¬ IsSeparable (choiMatrix (Ξ₂ ∘ₗ Ξ₁)) := by
  refine ⟨data.nL, data.xi₁, data.xi₂, data.xi₁_isPPTMap, data.xi₂_isPPTMap, ?_⟩
  rw [data.xi₂_comp_xi₁ data.dD_le_nL]
  exact data.not_isSeparable_choiMatrix

end RectangularProjectionData

end PPTSquared
end OperatorSystem
end Graphplay
