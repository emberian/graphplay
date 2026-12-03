/-
# Graphplay.OperatorSystem.PPTSquared.Absorbing

**A trace-preserving PPT channel from a square PPT pair** (`openai/math` `f272`,
Proposition 8.1).

Let `Ψ₁, Ψ₂ : M_m(ℂ) → M_m(ℂ)` be PPT maps. On `ℂ^{2m+1} = ℂ^m ⊕ ℂ^m ⊕ ℂ e⋆`, with
real coordinate inclusions `W₀, W₁` and the flag projection `P⋆ = e⋆ e⋆*`, put

  `Θ(X) = c₂ W₀ Ψ₂(W₁ᵀ X W₁) W₀ᵀ + c₁ W₁ Ψ₁(W₀ᵀ X W₀) W₁ᵀ + tr(G X) P⋆`,

where `A_i` is the trace effect of `Ψ_i` (`tr Ψ_i(B) = tr(A_i B)`, `traceEffect`),
`c_i > 0` is small enough that `F_i = 1 - c_i A_i` is positive semidefinite
(`effectScale`, `missingEffect`), and `G = W₀ F₁ W₀ᵀ + W₁ F₂ W₁ᵀ + P⋆`.

* `theta_isPPTMap`, `theta_isTracePreserving`: `Θ` is a PPT channel.  The moving
  branches are real conjugations of PPT maps, and the flag branch is a
  measure-and-prepare map with Choi matrix `Gᵀ ⊗ P⋆` (`choiMatrix_measurePrepare`).
* `compress_theta_comp_theta`: `W₀ᵀ Θ²(W₀ B W₀ᵀ) W₀ = c₁ c₂ Ψ₂(Ψ₁(B))`.
* `not_isEntanglementBreaking_theta_comp`: if `J(Ψ₂ ∘ Ψ₁)` is not separable then
  `Θ ∘ Θ` is not entanglement breaking.
-/

import Graphplay.OperatorSystem.PPTSquared.Kraus

open scoped Matrix Kronecker ComplexOrder

namespace Graphplay
namespace OperatorSystem

variable {n m l : ℕ}

/-! ## Sums and nonnegative multiples of PPT maps -/

theorem choiMatrix_add (φ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    choiMatrix (φ + ψ) = choiMatrix φ + choiMatrix ψ := by
  ext p q; rfl

theorem partialTranspose_add (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    partialTranspose (M + N) = partialTranspose M + partialTranspose N := by
  ext p q; rfl

theorem partialTranspose_smul (c : ℂ) (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    partialTranspose (c • M) = c • partialTranspose M := by
  ext p q; rfl

theorem IsPPTMap.add {φ ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsPPTMap φ) (hψ : IsPPTMap ψ) : IsPPTMap (φ + ψ) := by
  unfold IsPPTMap IsPPT at *
  rw [choiMatrix_add, partialTranspose_add]
  exact ⟨hφ.1.add hψ.1, hφ.2.add hψ.2⟩

theorem IsPPTMap.smul {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsPPTMap φ) {c : ℝ} (hc : 0 ≤ c) : IsPPTMap ((c : ℂ) • φ) := by
  unfold IsPPTMap IsPPT at *
  rw [choiMatrix_smul, partialTranspose_smul]
  have hc' : (0 : ℂ) ≤ (c : ℂ) := by exact_mod_cast hc
  exact ⟨hφ.1.smul hc', hφ.2.smul hc'⟩

/-! ## Real conjugations -/

theorem transposeLin_comp_tkraus {ι : Type*} [Fintype ι] (C : ι → Matrix (Fin m) (Fin n) ℂ) :
    transposeLin m ∘ₗ tkraus C = tkraus C ∘ₗ transposeLin n := by
  ext A : 1
  exact transpose_tkraus C A

/-- Postcomposing a PPT map with a real Kraus map gives a PPT map. -/
theorem IsPPTMap.tkraus_comp {ι : Type*} [Fintype ι] {C : ι → Matrix (Fin l) (Fin m) ℂ}
    (hC : ∀ r, IsRealMatrix (C r))
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ} (hφ : IsPPTMap φ) :
    IsPPTMap (tkraus C ∘ₗ φ) := by
  rw [isPPTMap_iff] at hφ ⊢
  refine ⟨(isCompletelyPositive_tkraus C hC).comp hφ.1, ?_⟩
  rw [← LinearMap.comp_assoc, transposeLin_comp_tkraus, LinearMap.comp_assoc]
  exact (isCompletelyPositive_tkraus C hC).comp hφ.2

theorem tkraus_unit {a b : Type*} [Fintype a] (C : Matrix b a ℂ) (A : Matrix a a ℂ) :
    tkraus (fun _ : Unit => C) A = C * A * Cᵀ := by
  simp [tkraus_apply]

/-! ## Measure-and-prepare maps -/

/-- The measure-and-prepare map `X ↦ tr (G X) • R`. -/
noncomputable def measurePrepare (G : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ where
  toFun X := (G * X).trace • R
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul]
    rfl

theorem measurePrepare_apply (G : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) : measurePrepare G R X = (G * X).trace • R := rfl

theorem trace_mul_single (G : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (G * Matrix.single i j (1 : ℂ)).trace = G j i := by
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem choiMatrix_measurePrepare (G : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin m) (Fin m) ℂ) :
    choiMatrix (measurePrepare G R) = Gᵀ ⊗ₖ R := by
  ext p q
  show (G * Matrix.single p.1 q.1 (1 : ℂ)).trace * R p.2 q.2 = G q.1 p.1 * R p.2 q.2
  rw [trace_mul_single]

/-- A measure-and-prepare map with positive semidefinite effect and output is PPT. -/
theorem isPPTMap_measurePrepare {G : Matrix (Fin n) (Fin n) ℂ} {R : Matrix (Fin m) (Fin m) ℂ}
    (hG : G.PosSemidef) (hR : R.PosSemidef) : IsPPTMap (measurePrepare G R) := by
  unfold IsPPTMap IsPPT
  rw [choiMatrix_measurePrepare, partialTranspose_kronecker]
  exact ⟨hG.transpose.kronecker hR, hG.transpose.kronecker hR.transpose⟩

theorem posSemidef_single_self (i : Fin n) : (Matrix.single i i (1 : ℂ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
    by_cases ha : i = a <;> by_cases hb : i = b <;> simp [ha, hb]
  · have : star v ⬝ᵥ (Matrix.single i i (1 : ℂ) *ᵥ v) = star (v i) * v i := by
      simp [dotProduct, Matrix.mulVec, Matrix.single_apply, ite_and]
    rw [this]
    exact star_mul_self_nonneg _

/-! ## Trace effects and their completions -/

/-- The trace effect of `φ`: the matrix `A` with `tr φ(B) = tr (A B)`. -/
noncomputable def traceEffect (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun x y => (φ (Matrix.single y x 1)).trace

theorem trace_apply_eq_trace_traceEffect_mul
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    (φ B).trace = (traceEffect φ * B).trace := by
  have h : ∀ i j, φ (Matrix.single i j (B i j)) = B i j • φ (Matrix.single i j 1) := by
    intro i j
    rw [← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  have hL : (φ B).trace = ∑ i, ∑ j, B i j * (φ (Matrix.single i j 1)).trace := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single B]
    simp only [map_sum, Matrix.trace_sum, h, Matrix.trace_smul, smul_eq_mul]
  have hR : (traceEffect φ * B).trace = ∑ i, ∑ j, B i j * (φ (Matrix.single i j 1)).trace := by
    show ∑ x, ∑ y, traceEffect φ x y * B y x = _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hL, hR]

theorem traceEffect_isHermitian {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsCompletelyPositive φ) : (traceEffect φ).IsHermitian := by
  have hJ := ((isCompletelyPositive_iff_choi_posSemidef φ).mp hφ).isHermitian
  ext x y
  show star ((φ (Matrix.single x y 1)).trace) = (φ (Matrix.single y x 1)).trace
  simp only [Matrix.trace, Matrix.diag_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact congrFun (congrFun hJ (y, a)) (x, a)

/-- The entrywise `ℓ¹` size of the trace effect. -/
noncomputable def effectBound (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  ∑ x, ∑ y, ‖traceEffect φ x y‖

/-- The scale `c = 1 / (1 + ‖A‖₁)` making `c φ` trace nonincreasing. -/
noncomputable def effectScale (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : ℝ :=
  1 / (1 + effectBound φ)

/-- The missing effect `F = 1 - c A`. -/
noncomputable def missingEffect (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  1 - ((effectScale φ : ℝ) : ℂ) • traceEffect φ

theorem effectBound_nonneg (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    0 ≤ effectBound φ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem effectScale_pos (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    0 < effectScale φ :=
  one_div_pos.mpr (by linarith [effectBound_nonneg φ])

theorem norm_star_dotProduct_mulVec_le (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ (∑ x, ∑ y, ‖A x y‖) * ∑ i, ‖v i‖ ^ 2 := by
  set V := ∑ i, ‖v i‖ ^ 2
  have hvx : ∀ x, ‖v x‖ ^ 2 ≤ V := fun x =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ x)
  have hpair : ∀ x y, ‖v x‖ * ‖v y‖ ≤ V := fun x y => by
    nlinarith [hvx x, hvx y, sq_nonneg (‖v x‖ - ‖v y‖)]
  calc ‖star v ⬝ᵥ (A *ᵥ v)‖ = ‖∑ x, star (v x) * ∑ y, A x y * v y‖ := rfl
    _ ≤ ∑ x, ‖star (v x) * ∑ y, A x y * v y‖ := norm_sum_le _ _
    _ ≤ ∑ x, ∑ y, ‖A x y‖ * V := by
        refine Finset.sum_le_sum fun x _ => ?_
        calc ‖star (v x) * ∑ y, A x y * v y‖ = ‖v x‖ * ‖∑ y, A x y * v y‖ := by
              rw [norm_mul, norm_star]
          _ ≤ ‖v x‖ * ∑ y, ‖A x y * v y‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)
          _ = ∑ y, ‖A x y‖ * (‖v x‖ * ‖v y‖) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [norm_mul]
              ring
          _ ≤ ∑ y, ‖A x y‖ * V :=
              Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hpair x y) (norm_nonneg _)
    _ = (∑ x, ∑ y, ‖A x y‖) * V := by simp only [Finset.sum_mul]

theorem missingEffect_posSemidef
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ} (hφ : IsCompletelyPositive φ) :
    (missingEffect φ).PosSemidef := by
  have hA := traceEffect_isHermitian hφ
  have hc := effectScale_pos φ
  have hs := effectBound_nonneg φ
  have hherm : (missingEffect φ).IsHermitian := by
    unfold missingEffect
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
  set A := traceEffect φ
  set c := effectScale φ
  set s := effectBound φ
  set V := ∑ i, ‖v i‖ ^ 2
  set q := star v ⬝ᵥ (A *ᵥ v)
  have hq_im : q.im = 0 := hA.im_star_dotProduct_mulVec_self v
  have hq : ‖q‖ ≤ s * V := norm_star_dotProduct_mulVec_le A v
  have hvv : star v ⬝ᵥ v = (V : ℂ) := by
    simp only [V, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hform : star v ⬝ᵥ (missingEffect φ *ᵥ v) = (V : ℂ) - (c : ℂ) * q := by
    simp only [missingEffect, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hvv]
    rfl
  rw [hform, Complex.nonneg_iff]
  have hV : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hre : |q.re| ≤ s * V := (Complex.abs_re_le_norm q).trans hq
  have hcs : c * s ≤ 1 := by
    simp only [c, effectScale]
    rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]
    linarith
  constructor
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul,
      sub_zero]
    have h1 : c * q.re ≤ c * (s * V) := mul_le_mul_of_nonneg_left (le_of_abs_le hre) hc.le
    nlinarith
  · simp [hq_im]

/-! ## Coordinates of `ℂ^{m+m+1}` -/

section Coordinates

variable (m)

/-- The first block `ℂ^m ↪ ℂ^{m+m+1}`. -/
def ι0 (x : Fin m) : Fin (m + m + 1) := Fin.castAdd 1 (Fin.castAdd m x)

/-- The second block `ℂ^m ↪ ℂ^{m+m+1}`. -/
def ι1 (x : Fin m) : Fin (m + m + 1) := Fin.castAdd 1 (Fin.natAdd m x)

/-- The flag coordinate. -/
def ιs : Fin (m + m + 1) := Fin.natAdd (m + m) 0

/-- The real coordinate inclusion of the first block. -/
def W0 : Matrix (Fin (m + m + 1)) (Fin m) ℂ := Matrix.of fun i x => if i = ι0 m x then 1 else 0

/-- The real coordinate inclusion of the second block. -/
def W1 : Matrix (Fin (m + m + 1)) (Fin m) ℂ := Matrix.of fun i x => if i = ι1 m x then 1 else 0

/-- The flag projection `P⋆ = e⋆ e⋆*`. -/
def Pst : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ := Matrix.single (ιs m) (ιs m) 1

variable {m}

theorem W0_apply (i : Fin (m + m + 1)) (x : Fin m) : W0 m i x = if i = ι0 m x then 1 else 0 := rfl
theorem W1_apply (i : Fin (m + m + 1)) (x : Fin m) : W1 m i x = if i = ι1 m x then 1 else 0 := rfl

theorem ι0_val (x : Fin m) : (ι0 m x : ℕ) = x := rfl
theorem ι1_val (x : Fin m) : (ι1 m x : ℕ) = m + x := rfl
theorem ιs_val : (ιs m : ℕ) = m + m := rfl

@[simp] theorem ι0_inj {x y : Fin m} : ι0 m x = ι0 m y ↔ x = y := by
  simp only [Fin.ext_iff, ι0_val]

@[simp] theorem ι1_inj {x y : Fin m} : ι1 m x = ι1 m y ↔ x = y := by
  simp only [Fin.ext_iff, ι1_val, Nat.add_left_cancel_iff]

@[simp] theorem ι0_ne_ι1 (x y : Fin m) : ι0 m x ≠ ι1 m y := by
  simp only [ne_eq, Fin.ext_iff, ι0_val, ι1_val]; omega

@[simp] theorem ι1_ne_ι0 (x y : Fin m) : ι1 m x ≠ ι0 m y := fun h => ι0_ne_ι1 y x h.symm

@[simp] theorem ι0_ne_ιs (x : Fin m) : ι0 m x ≠ ιs m := by
  simp only [ne_eq, Fin.ext_iff, ι0_val, ιs_val]; omega

@[simp] theorem ι1_ne_ιs (x : Fin m) : ι1 m x ≠ ιs m := by
  simp only [ne_eq, Fin.ext_iff, ι1_val, ιs_val]; omega

@[simp] theorem ιs_ne_ι0 (x : Fin m) : ιs m ≠ ι0 m x := fun h => ι0_ne_ιs x h.symm

@[simp] theorem ιs_ne_ι1 (x : Fin m) : ιs m ≠ ι1 m x := fun h => ι1_ne_ιs x h.symm

theorem isRealMatrix_W0 : IsRealMatrix (W0 m) := by
  intro i x; simp only [W0, Matrix.of_apply]; split_ifs <;> simp

theorem isRealMatrix_W1 : IsRealMatrix (W1 m) := by
  intro i x; simp only [W1, Matrix.of_apply]; split_ifs <;> simp

theorem W0T_mul_W0 : (W0 m)ᵀ * W0 m = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W0_apply, Matrix.one_apply, eq_comm]

theorem W1T_mul_W1 : (W1 m)ᵀ * W1 m = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W1_apply, Matrix.one_apply, eq_comm]

theorem W0T_mul_W1 : (W0 m)ᵀ * W1 m = 0 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W0_apply, W1_apply]

theorem W1T_mul_W0 : (W1 m)ᵀ * W0 m = 0 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W0_apply, W1_apply]

theorem W0T_mul_Pst : (W0 m)ᵀ * Pst m = 0 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W0_apply, Pst, Matrix.single_apply, ite_and]

theorem W1T_mul_Pst : (W1 m)ᵀ * Pst m = 0 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, W1_apply, Pst, Matrix.single_apply, ite_and]

theorem Pst_mul_W0 : Pst m * W0 m = 0 := by
  ext x y
  simp [Matrix.mul_apply, W0_apply, Pst, Matrix.single_apply, ite_and]

theorem Pst_mul_W1 : Pst m * W1 m = 0 := by
  ext x y
  simp [Matrix.mul_apply, W1_apply, Pst, Matrix.single_apply, ite_and]

theorem W0T_mul_mul_W0 (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    (W0 m)ᵀ * X * W0 m = X.submatrix (ι0 m) (ι0 m) := by
  ext x y
  simp [Matrix.mul_apply, W0_apply]

theorem W1T_mul_mul_W1 (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    (W1 m)ᵀ * X * W1 m = X.submatrix (ι1 m) (ι1 m) := by
  ext x y
  simp [Matrix.mul_apply, W1_apply]

theorem trace_Pst_mul (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    (Pst m * X).trace = X (ιs m) (ιs m) := by
  simp [Pst, Matrix.trace, Matrix.mul_apply, Matrix.single_apply, ite_and]

theorem trace_Pst : (Pst m).trace = 1 := by
  simp [Pst, Matrix.trace]

/-- The diagonal of `ℂ^{m+m+1}` splits into the two blocks and the flag. -/
theorem trace_eq_blocks (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    X.trace = (X.submatrix (ι0 m) (ι0 m)).trace + (X.submatrix (ι1 m) (ι1 m)).trace +
      X (ιs m) (ιs m) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  rfl

end Coordinates

theorem W0_mul_cancel (Z : Matrix (Fin m) (Fin m) ℂ) : (W0 m)ᵀ * (W0 m * Z) = Z := by
  rw [← Matrix.mul_assoc, W0T_mul_W0, Matrix.one_mul]

theorem W1_mul_cancel (Z : Matrix (Fin m) (Fin m) ℂ) : (W1 m)ᵀ * (W1 m * Z) = Z := by
  rw [← Matrix.mul_assoc, W1T_mul_W1, Matrix.one_mul]

theorem W0_mul_W1_zero (Z : Matrix (Fin m) (Fin (m + m + 1)) ℂ) : (W0 m)ᵀ * (W1 m * Z) = 0 := by
  rw [← Matrix.mul_assoc, W0T_mul_W1, Matrix.zero_mul]

theorem W1_mul_W0_zero (Z : Matrix (Fin m) (Fin (m + m + 1)) ℂ) : (W1 m)ᵀ * (W0 m * Z) = 0 := by
  rw [← Matrix.mul_assoc, W1T_mul_W0, Matrix.zero_mul]

theorem trace_conj_mul {N : ℕ} (W : Matrix (Fin N) (Fin m) ℂ) (F : Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin N) (Fin N) ℂ) : (W * F * Wᵀ * X).trace = (F * (Wᵀ * X * W)).trace := by
  rw [show W * F * Wᵀ * X = W * (F * (Wᵀ * X)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ## The channel -/

section Theta

variable (Ψ₁ Ψ₂ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)

/-- The flag effect `G = W₀ F₁ W₀ᵀ + W₁ F₂ W₁ᵀ + P⋆`. -/
noncomputable def flagEffect : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ :=
  W0 m * missingEffect Ψ₁ * (W0 m)ᵀ + W1 m * missingEffect Ψ₂ * (W1 m)ᵀ + Pst m

/-- The absorbing-flag channel `Θ` of `f272` (8.3). -/
noncomputable def theta :
    Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ →ₗ[ℂ]
      Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ :=
  ((effectScale Ψ₂ : ℝ) : ℂ) •
      (tkraus (fun _ : Unit => W0 m) ∘ₗ Ψ₂ ∘ₗ tkraus (fun _ : Unit => (W1 m)ᵀ)) +
    ((effectScale Ψ₁ : ℝ) : ℂ) •
      (tkraus (fun _ : Unit => W1 m) ∘ₗ Ψ₁ ∘ₗ tkraus (fun _ : Unit => (W0 m)ᵀ)) +
    measurePrepare (flagEffect Ψ₁ Ψ₂) (Pst m)

theorem theta_apply (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    theta Ψ₁ Ψ₂ X =
      ((effectScale Ψ₂ : ℝ) : ℂ) • (W0 m * Ψ₂ ((W1 m)ᵀ * X * W1 m) * (W0 m)ᵀ) +
      ((effectScale Ψ₁ : ℝ) : ℂ) • (W1 m * Ψ₁ ((W0 m)ᵀ * X * W0 m) * (W1 m)ᵀ) +
      (flagEffect Ψ₁ Ψ₂ * X).trace • Pst m := by
  simp only [theta, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, tkraus_unit,
    Matrix.transpose_transpose, measurePrepare_apply]

variable {Ψ₁ Ψ₂}

/-- `Θ` is a PPT map. -/
theorem theta_isPPTMap (h₁ : IsPPTMap Ψ₁) (h₂ : IsPPTMap Ψ₂) : IsPPTMap (theta Ψ₁ Ψ₂) := by
  have hW0 : ∀ _ : Unit, IsRealMatrix (W0 m) := fun _ => isRealMatrix_W0
  have hW1 : ∀ _ : Unit, IsRealMatrix (W1 m) := fun _ => isRealMatrix_W1
  have hW0T : ∀ _ : Unit, IsRealMatrix (W0 m)ᵀ := fun _ => isRealMatrix_W0.transpose
  have hW1T : ∀ _ : Unit, IsRealMatrix (W1 m)ᵀ := fun _ => isRealMatrix_W1.transpose
  have hF₁ := missingEffect_posSemidef h₁.isCompletelyPositive
  have hF₂ := missingEffect_posSemidef h₂.isCompletelyPositive
  have hG : (flagEffect Ψ₁ Ψ₂).PosSemidef := by
    unfold flagEffect
    have e0 : (W0 m)ᵀ = (W0 m)ᴴ := isRealMatrix_W0.conjTranspose_eq.symm
    have e1 : (W1 m)ᵀ = (W1 m)ᴴ := isRealMatrix_W1.conjTranspose_eq.symm
    rw [e0, e1]
    exact ((hF₁.mul_mul_conjTranspose_same _).add (hF₂.mul_mul_conjTranspose_same _)).add
      (posSemidef_single_self _)
  refine ((IsPPTMap.smul ?_ (effectScale_pos Ψ₂).le).add
    (IsPPTMap.smul ?_ (effectScale_pos Ψ₁).le)).add
    (isPPTMap_measurePrepare hG (posSemidef_single_self _))
  · exact IsPPTMap.tkraus_comp hW0 (h₂.comp_isCompletelyPositive (isCompletelyPositive_tkraus _ hW1T))
  · exact IsPPTMap.tkraus_comp hW1 (h₁.comp_isCompletelyPositive (isCompletelyPositive_tkraus _ hW0T))

theorem trace_scale_add_missing {φ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (B : Matrix (Fin m) (Fin m) ℂ) :
    ((effectScale φ : ℝ) : ℂ) * (φ B).trace + (missingEffect φ * B).trace = B.trace := by
  rw [trace_apply_eq_trace_traceEffect_mul, missingEffect, Matrix.sub_mul, Matrix.one_mul,
    Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- `Θ` preserves trace. -/
theorem theta_isTracePreserving :
    IsTracePreserving (theta Ψ₁ Ψ₂) := by
  intro X
  have hG : (flagEffect Ψ₁ Ψ₂ * X).trace = (missingEffect Ψ₁ * ((W0 m)ᵀ * X * W0 m)).trace +
      (missingEffect Ψ₂ * ((W1 m)ᵀ * X * W1 m)).trace + X (ιs m) (ιs m) := by
    rw [flagEffect, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      trace_Pst_mul, trace_conj_mul, trace_conj_mul]
  rw [theta_apply, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, trace_Pst, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, hG]
  rw [Matrix.trace_mul_cycle, W0T_mul_W0, Matrix.one_mul, Matrix.trace_mul_cycle, W1T_mul_W1,
    Matrix.one_mul]
  have e1 := trace_scale_add_missing (φ := Ψ₁) ((W0 m)ᵀ * X * W0 m)
  have e2 := trace_scale_add_missing (φ := Ψ₂) ((W1 m)ᵀ * X * W1 m)
  rw [trace_eq_blocks X, ← W0T_mul_mul_W0, ← W1T_mul_mul_W1]
  linear_combination e1 + e2

theorem compress0_theta (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    (W0 m)ᵀ * theta Ψ₁ Ψ₂ X * W0 m =
      ((effectScale Ψ₂ : ℝ) : ℂ) • Ψ₂ ((W1 m)ᵀ * X * W1 m) := by
  rw [theta_apply]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    W0_mul_cancel, W0_mul_W1_zero, W0T_mul_W0, Pst_mul_W0, Matrix.mul_zero,
    Matrix.mul_one, smul_zero, add_zero]

theorem compress1_theta (X : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ) :
    (W1 m)ᵀ * theta Ψ₁ Ψ₂ X * W1 m =
      ((effectScale Ψ₁ : ℝ) : ℂ) • Ψ₁ ((W0 m)ᵀ * X * W0 m) := by
  rw [theta_apply]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc,
    W1_mul_cancel, W1_mul_W0_zero, W1T_mul_W1, Pst_mul_W1, Matrix.mul_zero,
    Matrix.mul_one, smul_zero, add_zero, zero_add]

/-- **Corner identity** (`f272` (8.4)): `W₀ᵀ Θ²(W₀ B W₀ᵀ) W₀ = c₁ c₂ Ψ₂(Ψ₁(B))`. -/
theorem compress_theta_comp_theta :
    tkraus (fun _ : Unit => (W0 m)ᵀ) ∘ₗ (theta Ψ₁ Ψ₂ ∘ₗ theta Ψ₁ Ψ₂) ∘ₗ
        tkraus (fun _ : Unit => W0 m) =
      ((effectScale Ψ₂ * effectScale Ψ₁ : ℝ) : ℂ) • (Ψ₂ ∘ₗ Ψ₁) := by
  ext B : 1
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, tkraus_unit, Matrix.transpose_transpose,
    compress0_theta, compress1_theta]
  simp only [Matrix.mul_assoc, W0_mul_cancel, W0T_mul_W0, Matrix.mul_one, map_smul, smul_smul,
    Complex.ofReal_mul]

/-- **`f272` Proposition 8.1.** If the composite Choi matrix of a PPT pair is not
separable, then `Θ ∘ Θ` is not entanglement breaking. -/
theorem not_isEntanglementBreaking_theta_comp
    (hns : ¬ IsSeparable (choiMatrix (Ψ₂ ∘ₗ Ψ₁))) :
    ¬ IsEntanglementBreaking (theta Ψ₁ Ψ₂ ∘ₗ theta Ψ₁ Ψ₂) := by
  intro hEB
  have hW0 : ∀ _ : Unit, IsRealMatrix (W0 m) := fun _ => isRealMatrix_W0
  have hW0T : ∀ _ : Unit, IsRealMatrix (W0 m)ᵀ := fun _ => isRealMatrix_W0.transpose
  have h := IsSeparable.choiMatrix_comp hEB.choiMatrix_isSeparable
    (isCompletelyPositive_tkraus _ hW0T) (isCompletelyPositive_tkraus _ hW0)
  rw [compress_theta_comp_theta, choiMatrix_smul] at h
  set c := effectScale Ψ₂ * effectScale Ψ₁
  have hc : 0 < c := mul_pos (effectScale_pos Ψ₂) (effectScale_pos Ψ₁)
  have h' := h.smul (c := 1 / c) (one_div_pos.mpr hc).le
  rw [smul_smul, ← Complex.ofReal_mul, one_div_mul_cancel hc.ne', Complex.ofReal_one,
    one_smul] at h'
  exact hns h'

/-- **`f272` Proposition 8.1, existence form.** A PPT pair with nonseparable
composite Choi matrix yields a trace-preserving PPT channel whose square is not
entanglement breaking. -/
theorem exists_pptChannel_sq_not_entanglementBreaking (h₁ : IsPPTMap Ψ₁) (h₂ : IsPPTMap Ψ₂)
    (hns : ¬ IsSeparable (choiMatrix (Ψ₂ ∘ₗ Ψ₁))) :
    ∃ Θ : Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ →ₗ[ℂ]
        Matrix (Fin (m + m + 1)) (Fin (m + m + 1)) ℂ,
      IsPPTChannel Θ ∧ ¬ IsEntanglementBreaking (Θ ∘ₗ Θ) :=
  ⟨theta Ψ₁ Ψ₂, ⟨theta_isPPTMap h₁ h₂,
    theta_isTracePreserving⟩,
    not_isEntanglementBreaking_theta_comp hns⟩

end Theta

end OperatorSystem
end Graphplay
