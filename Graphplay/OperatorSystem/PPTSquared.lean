/-
# Graphplay.OperatorSystem.PPTSquared

**The tensor criterion for compositions of PPT maps in local dimension ten**
(`openai/math` `f272`, "Entanglement with zero distillable secret key in local
dimension ten", Proposition 6.1 and Lemma 7.1).

A family `Q r` of real `4 × 4` matrices whose map `L(A) = ∑ r, Q r A (Q r)ᵀ` is
transpose invariant gives two explicit PPT maps `Φ₁ Q`, `Φ₂ Q` on `M₁₀(ℂ)`:
the symmetric square `ℂ¹⁰ ≅ Sym²ℂ⁴` records the quadratic monomials of
`x ∈ ℂ⁴`, the exterior square `ℂ⁶ ≅ Λ²ℂ⁴` detects rank loss of `L(xx*)`, and
the Hodge pairing on `Λ²ℂ⁴` turns rank loss into product vectors in the kernel
of the composite Choi matrix `Z = J(Φ₂ ∘ Φ₁)`.

Main results, for a real symmetric family `Q`:

* `Φ₁_isPPTMap`, `Φ₂_isPPTMap`: both maps are PPT.
* `choi_mulVec_veronese_eq_zero_iff`: the product of Veronese vectors
  `x̂ ⊗ x̂'` lies in `ker Z` iff every `4 × 4` determinant
  `det [Q r x', Q s x', Q r' x, Q s' x]` vanishes.  In particular `x̂ ⊗ x̂ ∈ ker Z`
  whenever the vectors `Q r x` fail to span `ℂ⁴`.
* `not_isEntanglementBreaking_comp` (the tensor criterion): if the rank-loss
  directions `X` are not covered by the zero sets of two nonzero quadrics and
  `L` has a nonsingular output, then the range of `Z` contains no nonzero
  product vector (`eq_zero_of_prodVec_mem_range_choi`) and `Φ₂ ∘ Φ₁` is not
  entanglement breaking.

The integer pencil `f272M` of the paper is transpose invariant
(`f272M_symm`), so `f272Φ₁`, `f272Φ₂` are PPT maps on `M₁₀(ℂ)` with nonzero
composite Choi matrix (`f272_choiMatrix_ne_zero`), every rank-loss direction of
the pencil yields a product vector in its kernel (`f272_rankLoss_mem_ker`), and
`f272_not_isEntanglementBreaking_of_rankLoss` reduces the failure of
entanglement breaking for `f272Φ₂ ∘ f272Φ₁` to the point configuration of the
paper's Proposition 7.2: more than eighteen rank-loss directions of which every
nonzero quadric contains at most nine.
-/

import Graphplay.OperatorSystem.PPTSquared.Kraus
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Matrix Kronecker ComplexOrder

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared

/-! ## Symmetric and exterior squares of `ℂ⁴` -/

/-- The pairs `i < j` indexing the standard basis of `Λ²ℂ⁴`. -/
def ltPair : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The pairs `i ≤ j` indexing the monomial basis of `Sym²ℂ⁴`. -/
def lePair : Fin 10 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

/-- The Veronese vector of the ten quadratic monomials `x i * x j`, `i ≤ j`. -/
def veronese (x : Fin 4 → ℂ) : Fin 10 → ℂ := fun a => x (lePair a).1 * x (lePair a).2

/-- Plücker coordinates of `y ∧ w`. -/
def wedge (y w : Fin 4 → ℂ) : Fin 6 → ℂ :=
  fun a => y (ltPair a).1 * w (ltPair a).2 - y (ltPair a).2 * w (ltPair a).1

/-- The embedding `Sym²ℂ⁴ → ℂ⁴ ⊗ ℂ⁴` in the monomial basis. -/
def symU : Matrix (Fin 4 × Fin 4) (Fin 10) ℂ :=
  Matrix.of fun p a => if p = lePair a ∨ p = (lePair a).swap then 1 else 0

/-- The embedding `Λ²ℂ⁴ → ℂ⁴ ⊗ ℂ⁴`. -/
def altV : Matrix (Fin 4 × Fin 4) (Fin 6) ℂ :=
  Matrix.of fun p a => if p = ltPair a then 1 else if p = (ltPair a).swap then -1 else 0

/-- Signs of the complementary-pair duality on `Λ²ℂ⁴`. -/
def hodgeSign : Fin 6 → ℂ := ![1, -1, 1, 1, -1, 1]

/-- The Hodge duality `e_i ∧ e_j ↦ ε_{ijkl} e_k ∧ e_l` on `Λ²ℂ⁴`. -/
def hodge : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun a b => if (a : ℕ) + b = 5 then hodgeSign b else 0

/-- The coordinate inclusion `ℂ⁶ → ℂ¹⁰` onto the first six coordinates. -/
def incl : Matrix (Fin 10) (Fin 6) ℂ :=
  Matrix.of fun a b => if (a : ℕ) = b then 1 else 0

theorem symU_mulVec_veronese (x : Fin 4 → ℂ) : symU *ᵥ veronese x = prodVec x x := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp [symU, veronese, lePair, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  all_goals ring

theorem transpose_altV_mulVec_prodVec (y w : Fin 4 → ℂ) :
    altVᵀ *ᵥ prodVec y w = wedge y w := by
  ext a
  fin_cases a <;>
    simp [altV, wedge, ltPair, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_succ, sub_eq_add_neg]

/-- The Hodge pairing of two decomposable two-vectors is the `4 × 4` determinant. -/
theorem wedge_dotProduct_hodge (y w y' w' : Fin 4 → ℂ) :
    wedge y w ⬝ᵥ hodge *ᵥ wedge y' w' = (Matrix.of ![y, w, y', w']).det := by
  rw [Matrix.det_succ_row_zero]
  simp [dotProduct, Matrix.mulVec, hodge, hodgeSign, wedge, ltPair, Fin.sum_univ_succ,
    Matrix.det_fin_three, Fin.succAbove]
  ring

theorem transpose_incl_mul_incl : inclᵀ * incl = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [incl, Matrix.mul_apply, Fin.sum_univ_succ]

theorem transpose_incl_mul_incl_mul {k : Type*} (Y : Matrix (Fin 6) k ℂ) :
    inclᵀ * (incl * Y) = Y := by
  rw [← Matrix.mul_assoc, transpose_incl_mul_incl, Matrix.one_mul]

theorem isRealMatrix_symU : IsRealMatrix symU := by
  intro p a; simp only [symU, Matrix.of_apply]; split_ifs <;> simp

theorem isRealMatrix_altV : IsRealMatrix altV := by
  intro p a; simp only [altV, Matrix.of_apply]; split_ifs <;> simp

theorem isRealMatrix_hodge : IsRealMatrix hodge := by
  intro a b
  simp only [hodge, Matrix.of_apply]
  split_ifs
  · fin_cases b <;> simp [hodgeSign]
  · simp

theorem isRealMatrix_incl : IsRealMatrix incl := by
  intro a b; simp only [incl, Matrix.of_apply]; split_ifs <;> simp

/-! ## The two PPT maps of a real symmetric family -/

section Family

variable {ι : Type*} [Fintype ι] (Q : ι → Matrix (Fin 4) (Fin 4) ℂ)

/-- The rectangular Kraus operators `Vᵀ (Q r ⊗ Q s) U : Sym²ℂ⁴ → Λ²ℂ⁴` of the map `S`. -/
def krausT (p : ι × ι) : Matrix (Fin 6) (Fin 10) ℂ :=
  altVᵀ * (Q p.1 ⊗ₖ Q p.2) * symU

/-- Kraus operators of `Φ₁`. -/
def kraus₁ (p : ι × ι) : Matrix (Fin 10) (Fin 10) ℂ :=
  incl * altVᵀ * (Q p.1 ⊗ₖ Q p.2) * symU

/-- Kraus operators of `Φ₂`. -/
def kraus₂ (p : ι × ι) : Matrix (Fin 10) (Fin 10) ℂ :=
  symUᵀ * ((Q p.1)ᵀ ⊗ₖ (Q p.2)ᵀ) * (altV * hodge * inclᵀ)

/-- The first map `Φ₁(A) = E S(A) Eᵀ`, where `S(A) = Vᵀ (L ⊗ L)(U A Uᵀ) V`. -/
def Φ₁ : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ := tkraus (kraus₁ Q)

/-- The second map `Φ₂(B) = R†(Eᵀ B E)`, the adjoint of `R(A) = K S(A)ᵀ Kᵀ`. -/
def Φ₂ : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ := tkraus (kraus₂ Q)

variable {Q}

omit [Fintype ι] in
theorem isRealMatrix_kraus₁ (hreal : ∀ r, IsRealMatrix (Q r)) (p : ι × ι) :
    IsRealMatrix (kraus₁ Q p) :=
  (((isRealMatrix_incl.mul isRealMatrix_altV.transpose).mul
    ((hreal p.1).kronecker (hreal p.2))).mul isRealMatrix_symU)

omit [Fintype ι] in
theorem isRealMatrix_kraus₂ (hreal : ∀ r, IsRealMatrix (Q r)) (p : ι × ι) :
    IsRealMatrix (kraus₂ Q p) :=
  ((isRealMatrix_symU.transpose.mul
    ((hreal p.1).transpose.kronecker (hreal p.2).transpose)).mul
      ((isRealMatrix_altV.mul isRealMatrix_hodge).mul isRealMatrix_incl.transpose))

omit [Fintype ι] in
theorem isRealMatrix_kraus₂_mul_kraus₁ (hreal : ∀ r, IsRealMatrix (Q r)) (p p' : ι × ι) :
    IsRealMatrix (kraus₂ Q p * kraus₁ Q p') :=
  (isRealMatrix_kraus₂ hreal p).mul (isRealMatrix_kraus₁ hreal p')

theorem tInv_kraus₁
    (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i) :
    TInv (kraus₁ Q) :=
  (tInv_of_sum_eq hsymm).kronecker.mul_mul (incl * altVᵀ) symU

theorem tInv_kraus₂
    (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i) :
    TInv (kraus₂ Q) := by
  have h : TInv fun r => (Q r)ᵀ := by
    refine tInv_of_sum_eq fun x y i j => ?_
    simp only [Matrix.transpose_apply]
    rw [hsymm i j x y]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  exact h.kronecker.mul_mul symUᵀ (altV * hodge * inclᵀ)

/-- `Φ₁` is a PPT map. -/
theorem Φ₁_isPPTMap (hreal : ∀ r, IsRealMatrix (Q r))
    (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i) :
    IsPPTMap (Φ₁ Q) :=
  isPPTMap_tkraus _ (isRealMatrix_kraus₁ hreal) (tInv_kraus₁ hsymm)

/-- `Φ₂` is a PPT map. -/
theorem Φ₂_isPPTMap (hreal : ∀ r, IsRealMatrix (Q r))
    (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i) :
    IsPPTMap (Φ₂ Q) :=
  isPPTMap_tkraus _ (isRealMatrix_kraus₂ hreal) (tInv_kraus₂ hsymm)

/-- Input transposition is invisible to `Φ₁`: `Φ₁(Aᵀ) = Φ₁(A)`, matching the
form `E S(Aᵀ) Eᵀ` of the paper's (6.5). -/
theorem Φ₁_transpose
    (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i)
    (A : Matrix (Fin 10) (Fin 10) ℂ) : Φ₁ Q Aᵀ = Φ₁ Q A :=
  tInv_kraus₁ hsymm A

theorem Φ₂_comp_Φ₁ :
    Φ₂ Q ∘ₗ Φ₁ Q = tkraus fun p : (ι × ι) × (ι × ι) => kraus₂ Q p.1 * kraus₁ Q p.2 :=
  tkraus_comp _ _

omit [Fintype ι] in
theorem kraus₂_mul_kraus₁ (p p' : ι × ι) :
    kraus₂ Q p * kraus₁ Q p' = (krausT Q p)ᵀ * hodge * krausT Q p' := by
  simp only [kraus₁, kraus₂, krausT, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.kroneckerMap_transpose, Matrix.mul_assoc, transpose_incl_mul_incl_mul]

omit [Fintype ι] in
theorem krausT_mulVec_veronese (p : ι × ι) (x : Fin 4 → ℂ) :
    krausT Q p *ᵥ veronese x = wedge (Q p.1 *ᵥ x) (Q p.2 *ᵥ x) := by
  simp only [krausT, ← Matrix.mulVec_mulVec, symU_mulVec_veronese, kronecker_mulVec_prodVec,
    transpose_altV_mulVec_prodVec]

omit [Fintype ι] in
/-- The pairing of two Veronese vectors by a composite Kraus operator is a
`4 × 4` determinant of vectors `Q r x`. -/
theorem veronese_dotProduct_kraus (r s r' s' : ι) (x x' : Fin 4 → ℂ) :
    veronese x' ⬝ᵥ (kraus₂ Q (r, s) * kraus₁ Q (r', s')) *ᵥ veronese x
      = (Matrix.of ![Q r *ᵥ x', Q s *ᵥ x', Q r' *ᵥ x, Q s' *ᵥ x]).det := by
  have h1 : (kraus₂ Q (r, s) * kraus₁ Q (r', s')) *ᵥ veronese x
      = (krausT Q (r, s))ᵀ *ᵥ (hodge *ᵥ wedge (Q r' *ᵥ x) (Q s' *ᵥ x)) := by
    rw [kraus₂_mul_kraus₁, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      krausT_mulVec_veronese]
  rw [h1, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, krausT_mulVec_veronese]
  exact wedge_dotProduct_hodge _ _ _ _

/-- **Kernel products.** The product of conjugate Veronese vectors lies in the
kernel of `J(Φ₂ ∘ Φ₁)` exactly when all determinants of the vectors `Q r x`,
`Q r x'` vanish. -/
theorem choi_mulVec_veronese_eq_zero_iff (hreal : ∀ r, IsRealMatrix (Q r))
    (x x' : Fin 4 → ℂ) :
    choiMatrix (Φ₂ Q ∘ₗ Φ₁ Q) *ᵥ prodVec (star (veronese x)) (star (veronese x')) = 0 ↔
      ∀ r s r' s' : ι,
        (Matrix.of ![Q r *ᵥ x', Q s *ᵥ x', Q r' *ᵥ x, Q s' *ᵥ x]).det = 0 := by
  have key := choi_tkraus_mulVec_prodVec_eq_zero_iff
    (fun p : (ι × ι) × (ι × ι) => kraus₂ Q p.1 * kraus₁ Q p.2)
    (fun p => isRealMatrix_kraus₂_mul_kraus₁ hreal p.1 p.2) (veronese x) (veronese x')
  rw [Φ₂_comp_Φ₁, key]
  constructor
  · intro h r s r' s'
    have h' := h ((r, s), (r', s'))
    dsimp only at h'
    rw [← veronese_dotProduct_kraus]
    exact h'
  · rintro h ⟨⟨r, s⟩, ⟨r', s'⟩⟩
    dsimp only
    rw [veronese_dotProduct_kraus]
    exact h r s r' s'

theorem det_of_eq_zero_of_dotProduct_eq_zero {v : Fin 4 → Fin 4 → ℂ} {y : Fin 4 → ℂ}
    (hy : y ≠ 0) (h : ∀ i, v i ⬝ᵥ y = 0) : (Matrix.of v).det = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy, funext h⟩

/-- A direction `x` at which the vectors `Q r x` fail to span `ℂ⁴` gives the
product vector `x̂ ⊗ x̂` in the kernel of `J(Φ₂ ∘ Φ₁)`. -/
theorem choi_mulVec_veronese_eq_zero (hreal : ∀ r, IsRealMatrix (Q r)) {x : Fin 4 → ℂ}
    (hx : ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ r, (Q r *ᵥ x) ⬝ᵥ y = 0) :
    choiMatrix (Φ₂ Q ∘ₗ Φ₁ Q) *ᵥ prodVec (star (veronese x)) (star (veronese x)) = 0 := by
  obtain ⟨y, hy, hxy⟩ := hx
  refine (choi_mulVec_veronese_eq_zero_iff hreal x x).mpr fun r s r' s' => ?_
  refine det_of_eq_zero_of_dotProduct_eq_zero hy fun i => ?_
  fin_cases i <;> simp [hxy]

theorem star_prodVec_dotProduct_prodVec (u v p q : Fin 10 → ℂ) :
    star (prodVec u v) ⬝ᵥ prodVec (star p) (star q) = star (u ⬝ᵥ p) * star (v ⬝ᵥ q) := by
  simp only [dotProduct, Fintype.sum_prod_type, prodVec_apply, Pi.star_apply, star_sum,
    star_mul', Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

variable (hreal : ∀ r, IsRealMatrix (Q r))
  (hsymm : ∀ x y i j, ∑ r, Q r x i * Q r y j = ∑ r, Q r x j * Q r y i)

include hreal in
/-- A nonsingular output of `L` makes the composite Choi matrix nonzero. -/
theorem choiMatrix_comp_ne_zero
    (hpd : ∃ (y : Fin 4 → ℂ) (r s r' s' : ι),
      (Matrix.of ![Q r *ᵥ y, Q s *ᵥ y, Q r' *ᵥ y, Q s' *ᵥ y]).det ≠ 0) :
    choiMatrix (Φ₂ Q ∘ₗ Φ₁ Q) ≠ 0 := by
  obtain ⟨y, r, s, r', s', hdet⟩ := hpd
  intro hZ
  exact hdet ((choi_mulVec_veronese_eq_zero_iff hreal y y).mp (by rw [hZ]; simp) r s r' s')

include hreal in
/-- If the rank-loss directions `X` are not covered by the zero sets of two
nonzero quadrics, every product vector orthogonal to `ker J(Φ₂ ∘ Φ₁)` vanishes. -/
theorem eq_zero_of_prodVec_orthogonal_ker (X : Set (Fin 4 → ℂ))
    (hsing : ∀ x ∈ X, ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ r, (Q r *ᵥ x) ⬝ᵥ y = 0)
    (hquad : ∀ c d : Fin 10 → ℂ, c ≠ 0 → d ≠ 0 →
      ∃ x ∈ X, c ⬝ᵥ veronese x ≠ 0 ∧ d ⬝ᵥ veronese x ≠ 0)
    (u v : Fin 10 → ℂ)
    (huv : ∀ w, choiMatrix (Φ₂ Q ∘ₗ Φ₁ Q) *ᵥ w = 0 → star (prodVec u v) ⬝ᵥ w = 0) :
    u = 0 ∨ v = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨x, hx, hu, hv⟩ := hquad u v hne.1 hne.2
  have h := huv _ (choi_mulVec_veronese_eq_zero hreal (hsing x hx))
  rw [star_prodVec_dotProduct_prodVec] at h
  rcases mul_eq_zero.mp h with h | h
  · exact hu (star_eq_zero.mp h)
  · exact hv (star_eq_zero.mp h)

include hreal hsymm in
/-- **No product vector in the range.** Under the hypotheses of the tensor
criterion the range of `J(Φ₂ ∘ Φ₁)` contains no nonzero product vector. -/
theorem eq_zero_of_prodVec_mem_range_choi (X : Set (Fin 4 → ℂ))
    (hsing : ∀ x ∈ X, ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ r, (Q r *ᵥ x) ⬝ᵥ y = 0)
    (hquad : ∀ c d : Fin 10 → ℂ, c ≠ 0 → d ≠ 0 →
      ∃ x ∈ X, c ⬝ᵥ veronese x ≠ 0 ∧ d ⬝ᵥ veronese x ≠ 0)
    (u v : Fin 10 → ℂ)
    (huv : prodVec u v ∈ LinearMap.range (choiMatrix (Φ₂ Q ∘ₗ Φ₁ Q)).mulVecLin) :
    u = 0 ∨ v = 0 := by
  have hcp : IsCompletelyPositive (Φ₂ Q ∘ₗ Φ₁ Q) :=
    (Φ₂_isPPTMap hreal hsymm).isCompletelyPositive.comp
      (Φ₁_isPPTMap hreal hsymm).isCompletelyPositive
  have hherm := ((isCompletelyPositive_iff_choi_posSemidef _).mp hcp).isHermitian
  exact eq_zero_of_prodVec_orthogonal_ker hreal X hsing hquad u v
    fun w hw => orthogonal_ker_of_mem_range hherm huv hw

include hreal in
/-- **Tensor criterion** (`f272`, Proposition 6.1). Let `Q` be a real family
whose map `L(A) = ∑ r, Q r A (Q r)ᵀ` is transpose invariant.  If the rank-loss
directions `X` of `L` are not covered by the zero sets of two nonzero quadrics
and `L` has a nonsingular output, the composition of the PPT maps `Φ₁ Q` and
`Φ₂ Q` is not entanglement breaking. -/
theorem not_isEntanglementBreaking_comp (X : Set (Fin 4 → ℂ))
    (hsing : ∀ x ∈ X, ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ r, (Q r *ᵥ x) ⬝ᵥ y = 0)
    (hquad : ∀ c d : Fin 10 → ℂ, c ≠ 0 → d ≠ 0 →
      ∃ x ∈ X, c ⬝ᵥ veronese x ≠ 0 ∧ d ⬝ᵥ veronese x ≠ 0)
    (hpd : ∃ (y : Fin 4 → ℂ) (r s r' s' : ι),
      (Matrix.of ![Q r *ᵥ y, Q s *ᵥ y, Q r' *ᵥ y, Q s' *ᵥ y]).det ≠ 0) :
    ¬ IsEntanglementBreaking (Φ₂ Q ∘ₗ Φ₁ Q) :=
  not_isEntanglementBreaking_of_forall_prodVec (choiMatrix_comp_ne_zero hreal hpd)
    (eq_zero_of_prodVec_orthogonal_ker hreal X hsing hquad)

end Family

/-! ## The integer pencil of `f272` -/

/-- The four integer `6 × 4` matrices `M₀, …, M₃` of `f272` (7.1). -/
def f272M : Fin 4 → Matrix (Fin 6) (Fin 4) ℤ :=
  ![!![6, 0, 0, 0; 0, 6, 0, 0; 0, 0, 6, 0; 0, 0, 0, 6; 0, 0, 0, 0; 0, 0, 0, 0],
    !![-12, 0, 0, 0; 0, -6, 0, 0; 0, 0, 6, 0; 0, 0, 0, 12; -6, 0, 6, 6; -6, -6, 6, 0],
    !![0, 6, -2, 0; 6, 6, 0, 2; -2, 0, 10, 0; 0, 2, 0, 24; 0, 0, 0, 6; 0, -6, 6, -6],
    !![0, 0, -4, -3; 0, -2, -3, -4; -4, -3, 11, 6; -3, -4, 6, 25; 6, 6, 0, 0; 0, -6, 6, 6]]

/-- The symmetry `MᵢᵀMⱼ = MⱼᵀMᵢ` of the pencil (`f272` (7.4)). -/
theorem f272M_symm : ∀ i j, (f272M i)ᵀ * f272M j = (f272M j)ᵀ * f272M i := by
  decide

/-- The Kraus operators of `L(E_ij) = MᵢᵀMⱼ`: the `i`-th column of `f272Q r` is
row `r` of `Mᵢ`. -/
def f272Q (r : Fin 6) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun c i => ((f272M i r c : ℤ) : ℂ)

/-- The pencil `M(x) = ∑ i, x i • Mᵢ`. -/
def f272Pencil (x : Fin 4 → ℂ) : Matrix (Fin 6) (Fin 4) ℂ :=
  ∑ i, x i • (f272M i).map (Int.cast : ℤ → ℂ)

theorem isRealMatrix_f272Q (r : Fin 6) : IsRealMatrix (f272Q r) := by
  intro c i; simp [f272Q]

theorem f272Q_symm (x y i j : Fin 4) :
    ∑ r, f272Q r x i * f272Q r y j = ∑ r, f272Q r x j * f272Q r y i := by
  have h := congrFun (congrFun (f272M_symm i j) x) y
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
  simp only [f272Q, Matrix.of_apply]
  exact_mod_cast h

theorem f272Q_mulVec (r : Fin 6) (x : Fin 4 → ℂ) : f272Q r *ᵥ x = f272Pencil x r := by
  ext c
  simp [f272Q, f272Pencil, Matrix.mulVec, dotProduct, Matrix.sum_apply, mul_comm]

/-- The first PPT map of `f272` on `M₁₀(ℂ)`. -/
def f272Φ₁ : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ := Φ₁ f272Q

/-- The second PPT map of `f272` on `M₁₀(ℂ)`. -/
def f272Φ₂ : Matrix (Fin 10) (Fin 10) ℂ →ₗ[ℂ] Matrix (Fin 10) (Fin 10) ℂ := Φ₂ f272Q

theorem f272Φ₁_isPPTMap : IsPPTMap f272Φ₁ :=
  Φ₁_isPPTMap isRealMatrix_f272Q f272Q_symm

theorem f272Φ₂_isPPTMap : IsPPTMap f272Φ₂ :=
  Φ₂_isPPTMap isRealMatrix_f272Q f272Q_symm

theorem f272_comp_isPPTMap : IsPPTMap (f272Φ₂ ∘ₗ f272Φ₁) :=
  f272Φ₂_isPPTMap.comp f272Φ₁_isPPTMap

/-- `L(e₀e₀ᵀ) = 36 I₄` is nonsingular: the first four rows of `M₀` are `6 I₄`. -/
theorem f272_det_ne_zero :
    ∃ (y : Fin 4 → ℂ) (r s r' s' : Fin 6),
      (Matrix.of ![f272Q r *ᵥ y, f272Q s *ᵥ y, f272Q r' *ᵥ y, f272Q s' *ᵥ y]).det ≠ 0 := by
  refine ⟨Pi.single 0 1, 0, 1, 2, 3, ?_⟩
  have h : Matrix.of ![f272Q 0 *ᵥ Pi.single 0 1, f272Q 1 *ᵥ Pi.single 0 1,
      f272Q 2 *ᵥ Pi.single 0 1, f272Q 3 *ᵥ Pi.single 0 1]
        = Matrix.diagonal fun _ : Fin 4 => (6 : ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f272Q, f272M, Function.swap]
  rw [h, Matrix.det_diagonal]
  simp

/-- The composite Choi matrix `Z = J(f272Φ₂ ∘ f272Φ₁)` is nonzero. -/
theorem f272_choiMatrix_ne_zero : choiMatrix (f272Φ₂ ∘ₗ f272Φ₁) ≠ 0 :=
  choiMatrix_comp_ne_zero isRealMatrix_f272Q f272_det_ne_zero

theorem f272_rankLoss {x : Fin 4 → ℂ} (hx : ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ f272Pencil x *ᵥ y = 0) :
    ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ ∀ r, (f272Q r *ᵥ x) ⬝ᵥ y = 0 := by
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, fun r => by rw [f272Q_mulVec]; exact congrFun hxy r⟩

/-- Every rank-loss direction `x` of the pencil gives the product vector
`x̂ ⊗ x̂` in the kernel of `Z`. -/
theorem f272_rankLoss_mem_ker {x : Fin 4 → ℂ}
    (hx : ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ f272Pencil x *ᵥ y = 0) :
    choiMatrix (f272Φ₂ ∘ₗ f272Φ₁) *ᵥ prodVec (star (veronese x)) (star (veronese x)) = 0 :=
  choi_mulVec_veronese_eq_zero isRealMatrix_f272Q (f272_rankLoss hx)

/-- More than eighteen points of which every nonzero quadric contains at most
nine are not covered by the zero sets of two nonzero quadrics. -/
theorem exists_not_mem_quadrics (X : Finset (Fin 4 → ℂ)) (hcard : 18 < X.card)
    (hquad : ∀ c : Fin 10 → ℂ, c ≠ 0 →
      (X.filter fun x => c ⬝ᵥ veronese x = 0).card ≤ 9)
    (c d : Fin 10 → ℂ) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ x ∈ (X : Set (Fin 4 → ℂ)), c ⬝ᵥ veronese x ≠ 0 ∧ d ⬝ᵥ veronese x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hsub : X ⊆ (X.filter fun x => c ⬝ᵥ veronese x = 0) ∪
      (X.filter fun x => d ⬝ᵥ veronese x = 0) := by
    intro x hx
    by_cases h : c ⬝ᵥ veronese x = 0
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hcon x hx h⟩)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (X.filter fun x => c ⬝ᵥ veronese x = 0)
    (X.filter fun x => d ⬝ᵥ veronese x = 0)
  have h3 := hquad c hc
  have h4 := hquad d hd
  omega

/-- **`f272` Theorem 1.2 from the rank-loss configuration.** If the pencil
`M(x)` loses rank at more than eighteen points `X ⊂ ℂ⁴` of which every nonzero
quadric contains at most nine (the configuration of `f272` Proposition 7.2,
with twenty points), then the composition of the PPT maps `f272Φ₁`, `f272Φ₂` on
`M₁₀(ℂ)` is not entanglement breaking. -/
theorem f272_not_isEntanglementBreaking_of_rankLoss (X : Finset (Fin 4 → ℂ))
    (hcard : 18 < X.card)
    (hsing : ∀ x ∈ X, ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ f272Pencil x *ᵥ y = 0)
    (hquad : ∀ c : Fin 10 → ℂ, c ≠ 0 →
      (X.filter fun x => c ⬝ᵥ veronese x = 0).card ≤ 9) :
    ¬ IsEntanglementBreaking (f272Φ₂ ∘ₗ f272Φ₁) :=
  not_isEntanglementBreaking_comp isRealMatrix_f272Q (X : Set (Fin 4 → ℂ))
    (fun x hx => f272_rankLoss (hsing x hx))
    (exists_not_mem_quadrics X hcard hquad) f272_det_ne_zero

/-- Under the same configuration the range of `Z` contains no nonzero product vector. -/
theorem f272_eq_zero_of_prodVec_mem_range (X : Finset (Fin 4 → ℂ))
    (hcard : 18 < X.card)
    (hsing : ∀ x ∈ X, ∃ y : Fin 4 → ℂ, y ≠ 0 ∧ f272Pencil x *ᵥ y = 0)
    (hquad : ∀ c : Fin 10 → ℂ, c ≠ 0 →
      (X.filter fun x => c ⬝ᵥ veronese x = 0).card ≤ 9)
    (u v : Fin 10 → ℂ)
    (huv : prodVec u v ∈ LinearMap.range (choiMatrix (f272Φ₂ ∘ₗ f272Φ₁)).mulVecLin) :
    u = 0 ∨ v = 0 :=
  eq_zero_of_prodVec_mem_range_choi isRealMatrix_f272Q f272Q_symm (X : Set (Fin 4 → ℂ))
    (fun x hx => f272_rankLoss (hsing x hx))
    (exists_not_mem_quadrics X hcard hquad) u v huv

end PPTSquared
end OperatorSystem
end Graphplay
