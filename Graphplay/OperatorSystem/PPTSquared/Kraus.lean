/-
# Graphplay.OperatorSystem.PPTSquared.Kraus

**Real Kraus families, transpose invariance, and Choi quadratic forms.**

For a family `C : ι → Matrix b a ℂ` the map `tkraus C : A ↦ ∑ r, C r * A * (C r)ᵀ`
is the Kraus map of `C` whenever the `C r` have real entries.  A family is
*transpose invariant* (`TInv`) when `tkraus C Aᵀ = tkraus C A`; this property is
stable under two-sided multiplication and under Kronecker squares, and a real
transpose-invariant family gives a PPT map (`isPPTMap_tkraus`).

The Choi matrix of a real Kraus map evaluates on product vectors as a sum of
squared moduli (`choi_tkraus_quadratic`), which characterizes the product
vectors in its kernel (`choi_tkraus_mulVec_prodVec_eq_zero_iff`).
-/

import Graphplay.OperatorSystem.PPTSquared.Basic

open scoped Matrix Kronecker ComplexOrder

namespace Graphplay
namespace OperatorSystem

/-! ## Real matrices -/

section Real

variable {a b c d : Type*}

/-- A complex matrix with real entries. -/
def IsRealMatrix (M : Matrix b a ℂ) : Prop := ∀ i j, star (M i j) = M i j

theorem IsRealMatrix.conjTranspose_eq {M : Matrix b a ℂ} (hM : IsRealMatrix M) : Mᴴ = Mᵀ := by
  ext i j; exact hM j i

theorem IsRealMatrix.transpose {M : Matrix b a ℂ} (hM : IsRealMatrix M) : IsRealMatrix Mᵀ :=
  fun i j => hM j i

theorem IsRealMatrix.mul [Fintype a] {M : Matrix b a ℂ} {N : Matrix a c ℂ}
    (hM : IsRealMatrix M) (hN : IsRealMatrix N) : IsRealMatrix (M * N) := by
  intro i j
  simp only [Matrix.mul_apply, star_sum, star_mul']
  exact Finset.sum_congr rfl fun k _ => by rw [hM i k, hN k j]

theorem IsRealMatrix.kronecker {M : Matrix b a ℂ} {N : Matrix d c ℂ}
    (hM : IsRealMatrix M) (hN : IsRealMatrix N) : IsRealMatrix (M ⊗ₖ N) := by
  intro i j
  simp only [Matrix.kroneckerMap_apply, star_mul']
  rw [hM, hN]

theorem IsRealMatrix.star_dotProduct_mulVec [Fintype a] [Fintype b] {M : Matrix b a ℂ}
    (hM : IsRealMatrix M) (q : b → ℂ) (p : a → ℂ) :
    star (q ⬝ᵥ M *ᵥ p) = star q ⬝ᵥ M *ᵥ star p := by
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ => by
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hM i j]

end Real

/-! ## Transpose-Kraus maps -/

section TKraus

variable {ι κ a b c : Type*} [Fintype ι] [Fintype a]

/-- The map `A ↦ ∑ r, C r * A * (C r)ᵀ`. For real `C r` this is the completely
positive map with Kraus operators `C r`. -/
def tkraus (C : ι → Matrix b a ℂ) : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ where
  toFun A := ∑ r, C r * A * (C r)ᵀ
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' z A := by simp [Finset.smul_sum]

theorem tkraus_apply (C : ι → Matrix b a ℂ) (A : Matrix a a ℂ) :
    tkraus C A = ∑ r, C r * A * (C r)ᵀ := rfl

theorem transpose_tkraus (C : ι → Matrix b a ℂ) (A : Matrix a a ℂ) :
    (tkraus C A)ᵀ = tkraus C Aᵀ := by
  simp [tkraus_apply, Matrix.transpose_sum, Matrix.transpose_mul, Matrix.mul_assoc]

theorem tkraus_comp [Fintype κ] [Fintype b] (D : κ → Matrix c b ℂ) (C : ι → Matrix b a ℂ) :
    tkraus D ∘ₗ tkraus C = tkraus fun p : κ × ι => D p.1 * C p.2 := by
  ext A : 1
  simp only [LinearMap.comp_apply, tkraus_apply, Fintype.sum_prod_type, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem tkraus_mul_mul {d : Type*} [Fintype b] [Fintype d] (G : Matrix c b ℂ)
    (C : ι → Matrix b a ℂ) (H : Matrix a d ℂ) (A : Matrix d d ℂ) :
    tkraus (fun r => G * C r * H) A = G * tkraus C (H * A * Hᵀ) * Gᵀ := by
  simp only [tkraus_apply, Matrix.mul_sum, Matrix.sum_mul, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- Entry formula for `tkraus`. -/
theorem tkraus_apply_apply (C : ι → Matrix b a ℂ) (A : Matrix a a ℂ) (x y : b) :
    tkraus C A x y = ∑ i, ∑ j, A i j * ∑ r, C r x i * C r y j := by
  have h : tkraus C A x y = ∑ r, ∑ j, ∑ i, C r x i * A i j * C r y j := by
    simp only [tkraus_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul]
  rw [h, Finset.sum_comm]
  have h2 : ∀ j, ∑ r, ∑ i, C r x i * A i j * C r y j = ∑ i, ∑ r, C r x i * A i j * C r y j :=
    fun j => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

/-- A Kraus family is **transpose invariant** when its map ignores input transposition. -/
def TInv (C : ι → Matrix b a ℂ) : Prop := ∀ A, tkraus C Aᵀ = tkraus C A

theorem TInv.transpose_tkraus {C : ι → Matrix b a ℂ} (hC : TInv C) (A : Matrix a a ℂ) :
    (tkraus C A)ᵀ = tkraus C A := by
  rw [OperatorSystem.transpose_tkraus, hC A]

theorem tInv_of_sum_eq {C : ι → Matrix b a ℂ}
    (h : ∀ x y i j, ∑ r, C r x i * C r y j = ∑ r, C r x j * C r y i) : TInv C := by
  intro A
  ext x y
  rw [tkraus_apply_apply, tkraus_apply_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, h x y j i]

theorem TInv.mul_mul {d : Type*} [Fintype b] [Fintype d] {C : ι → Matrix b a ℂ} (hC : TInv C)
    (G : Matrix c b ℂ) (H : Matrix a d ℂ) : TInv fun r => G * C r * H := by
  intro A
  rw [tkraus_mul_mul, tkraus_mul_mul]
  have : H * Aᵀ * Hᵀ = (H * A * Hᵀ)ᵀ := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [this, hC]

theorem tkraus_kronecker [Fintype b] (C : ι → Matrix b a ℂ) (A B : Matrix a a ℂ) :
    tkraus (fun p : ι × ι => C p.1 ⊗ₖ C p.2) (A ⊗ₖ B) = tkraus C A ⊗ₖ tkraus C B := by
  ext p q
  simp only [tkraus_apply, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul,
    Fintype.sum_prod_type, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]

theorem TInv.kronecker [Fintype b] [DecidableEq a] {C : ι → Matrix b a ℂ} (hC : TInv C) :
    TInv fun p : ι × ι => C p.1 ⊗ₖ C p.2 := by
  intro X
  have key : tkraus (fun p : ι × ι => C p.1 ⊗ₖ C p.2) ∘ₗ
      (Matrix.transposeLinearEquiv (a × a) (a × a) ℂ ℂ).toLinearMap
      = tkraus (fun p : ι × ι => C p.1 ⊗ₖ C p.2) := by
    apply Matrix.ext_linearMap
    intro p q
    apply LinearMap.ext
    intro z
    obtain ⟨i, j⟩ := p
    obtain ⟨k, l⟩ := q
    show tkraus (fun p : ι × ι => C p.1 ⊗ₖ C p.2) (Matrix.single (i, j) (k, l) z)ᵀ
      = tkraus (fun p : ι × ι => C p.1 ⊗ₖ C p.2) (Matrix.single (i, j) (k, l) z)
    have h1 : Matrix.single (i, j) (k, l) z
        = Matrix.single i k z ⊗ₖ Matrix.single j l (1 : ℂ) := by
      rw [Matrix.single_kronecker_single, mul_one]
    rw [h1, ← Matrix.kroneckerMap_transpose, tkraus_kronecker, tkraus_kronecker, hC, hC]
  exact congrArg (fun f => f X) key

/-! ## Complete positivity and the PPT property -/

theorem mul_single_mul_transpose [DecidableEq a] (C : Matrix b a ℂ) (i k : a) :
    C * Matrix.single i k (1 : ℂ) * Cᵀ = Matrix.vecMulVec (fun x => C x i) (fun y => C y k) := by
  rw [Matrix.single_eq_single_vecMulVec_single, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.vecMul_transpose]
  congr 1 <;> ext x <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end TKraus

section Fin

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n m l : ℕ}

/-- The Choi matrix of a real Kraus map is a sum of rank-one projections. -/
theorem choiMatrix_tkraus (C : ι → Matrix (Fin m) (Fin n) ℂ) (hC : ∀ r, IsRealMatrix (C r)) :
    choiMatrix (tkraus C)
      = ∑ r, Matrix.vecMulVec (fun p : Fin n × Fin m => C r p.2 p.1)
          (star fun p : Fin n × Fin m => C r p.2 p.1) := by
  ext p q
  show (tkraus C (Matrix.single p.1 q.1 (1 : ℂ))) p.2 q.2 = _
  simp only [tkraus_apply, mul_single_mul_transpose, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [hC r q.2 q.1]

theorem isCompletelyPositive_tkraus (C : ι → Matrix (Fin m) (Fin n) ℂ)
    (hC : ∀ r, IsRealMatrix (C r)) : IsCompletelyPositive (tkraus C) := by
  rw [isCompletelyPositive_iff_choi_posSemidef, choiMatrix_tkraus C hC]
  exact Matrix.posSemidef_sum _ fun r _ => Matrix.posSemidef_vecMulVec_self_star _

/-- A real, transpose-invariant Kraus family defines a PPT map. -/
theorem isPPTMap_tkraus (C : ι → Matrix (Fin m) (Fin n) ℂ)
    (hC : ∀ r, IsRealMatrix (C r)) (hT : TInv C) : IsPPTMap (tkraus C) := by
  rw [isPPTMap_iff]
  refine ⟨isCompletelyPositive_tkraus C hC, ?_⟩
  have : transposeLin m ∘ₗ tkraus C = tkraus C := by
    ext A : 1
    exact hT.transpose_tkraus A
  rw [this]
  exact isCompletelyPositive_tkraus C hC

/-! ## The Choi quadratic form on product vectors -/

/-- The Choi matrix pairs product vectors with the map itself:
`(u ⊗ v)* J(φ) (u ⊗ v) = v* φ(ū uᵀ) v`. -/
theorem choiMatrix_quadratic
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
    star (prodVec u v) ⬝ᵥ choiMatrix φ *ᵥ prodVec u v
      = star v ⬝ᵥ φ (Matrix.vecMulVec (star u) u) *ᵥ v := by
  have hφ : φ (Matrix.vecMulVec (star u) u)
      = ∑ i, ∑ k, (star (u i) * u k) • φ (Matrix.single i k (1 : ℂ)) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single (Matrix.vecMulVec (star u) u)]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one, Matrix.vecMulVec_apply,
      Pi.star_apply]
  simp only [hφ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.sum_apply,
    Matrix.smul_apply, choiMatrix, prodVec_apply, Pi.star_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h2 : ∀ i, ∑ k, ∑ y, star (u i) * star (v x) * (φ (Matrix.single i k 1) x y * (u k * v y))
      = ∑ y, ∑ k, star (u i) * star (v x) * (φ (Matrix.single i k 1) x y * (u k * v y)) :=
    fun i => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

/-- On product vectors the Choi form of a real Kraus map is a sum of squared moduli. -/
theorem choi_tkraus_quadratic (W : ι → Matrix (Fin m) (Fin n) ℂ) (hW : ∀ r, IsRealMatrix (W r))
    (p : Fin n → ℂ) (q : Fin m → ℂ) :
    star (prodVec (star p) (star q)) ⬝ᵥ choiMatrix (tkraus W) *ᵥ prodVec (star p) (star q)
      = ∑ r, star (q ⬝ᵥ W r *ᵥ p) * (q ⬝ᵥ W r *ᵥ p) := by
  rw [choiMatrix_quadratic, tkraus_apply, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [star_star, star_star, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Matrix.vecMulVec_mulVec, (hW r).star_dotProduct_mulVec]
  simp only [dotProduct, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
    Finset.mul_sum, Finset.sum_mul, Pi.star_apply]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- A product vector lies in the kernel of the Choi matrix of a real Kraus map
exactly when every Kraus operator pairs its two factors to zero. -/
theorem choi_tkraus_mulVec_prodVec_eq_zero_iff (W : ι → Matrix (Fin m) (Fin n) ℂ)
    (hW : ∀ r, IsRealMatrix (W r)) (p : Fin n → ℂ) (q : Fin m → ℂ) :
    choiMatrix (tkraus W) *ᵥ prodVec (star p) (star q) = 0 ↔ ∀ r, q ⬝ᵥ W r *ᵥ p = 0 := by
  have hpsd : (choiMatrix (tkraus W)).PosSemidef :=
    (isCompletelyPositive_iff_choi_posSemidef _).mp (isCompletelyPositive_tkraus W hW)
  rw [← hpsd.dotProduct_mulVec_zero_iff, choi_tkraus_quadratic W hW,
    Finset.sum_eq_zero_iff_of_nonneg fun r _ => star_mul_self_nonneg _]
  simp

end Fin

end OperatorSystem
end Graphplay
