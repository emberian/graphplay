/-
# Graphplay.Information.GKLSContraction

**Hilbert–Schmidt dissipativity of the GKLS generator and contractivity of the
GKLS semigroup, through the Lumer–Phillips bound on the numerical range.**

Under the Hilbert–Schmidt identification `Matrix V V ℂ ≅ EuclideanSpace ℂ (V × V)`
a superoperator `Φ` is the matrix `superMatrix Φ` on the index type `V × V`, and
`⟨X, Φ X⟩_HS = Tr (Xᴴ Φ X)` is the quadratic form whose values on unit vectors
make up `OperatorSystem.numericalRange (superMatrix Φ)`.

1. **Dissipativity** (`trace_conjTranspose_mul_lindbladDissipator`,
   `re_trace_conjTranspose_mul_hamiltonian`, `gklsGeneratorOf_hs_dissipative`):
   for a Hermitian jump operator `Tr (Xᴴ 𝒟_L X) = -½ ‖[L, X]‖²_HS`, the Hamiltonian
   part is skew, and hence `Re ⟨X, 𝓛 X⟩_HS = -½ ∑ γ ‖[L, X]‖²_HS ≤ 0` for
   nonnegative rates.

2. **Numerical range** (`numericalRange_superMatrix_gklsGeneratorOf_re_nonpos`):
   the numerical range of the generator's matrix lies in the closed left half-plane.

3. **Contraction** (`gklsSemigroupOf_hs_contraction`, `lindbladSemigroup_hs_contraction`):
   by `OperatorSystem.norm_exp_le_of_numericalRange_re_le`,
   `‖Λ_t ρ‖_HS ≤ ‖ρ‖_HS` for every `t ≥ 0` and every operator `ρ`.
-/

import Graphplay.Information.GKLSSemigroup
import Graphplay.OperatorSystem.NumericalRange

open scoped Matrix ComplexOrder
open scoped Matrix.Norms.L2Operator

universe u

namespace Graphplay
namespace Information

section HilbertSchmidt

variable {V : Type u} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `Tr (Xᴴ X) = ∑ ‖X x y‖²`: the squared Hilbert–Schmidt norm. -/
theorem trace_conjTranspose_mul_self_eq_sum (X : Matrix V V ℂ) :
    (Xᴴ * X).trace = ((∑ x, ∑ y, ‖X x y‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

omit [DecidableEq V] in
/-- **Dissipator identity.**  For a Hermitian jump operator,
`⟨X, 𝒟_L X⟩_HS = -½ ‖[L, X]‖²_HS`. -/
theorem trace_conjTranspose_mul_lindbladDissipator {L : Matrix V V ℂ} (hL : L.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * lindbladDissipator L X).trace =
      -(1 / 2 : ℂ) * ((L * X - X * L)ᴴ * (L * X - X * L)).trace := by
  have e1 : (Xᴴ * lindbladDissipator L X).trace =
      (Xᴴ * L * X * L).trace -
        (1 / 2 : ℂ) * ((Xᴴ * L * L * X).trace + (Xᴴ * X * L * L).trace) := by
    unfold lindbladDissipator
    rw [hL.eq]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, Matrix.mul_assoc]
  have e2 : ((L * X - X * L)ᴴ * (L * X - X * L)).trace =
      (Xᴴ * L * L * X).trace - (Xᴴ * L * X * L).trace - (L * Xᴴ * L * X).trace +
        (L * Xᴴ * X * L).trace := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hL.eq, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
    ring
  have c1 : (L * Xᴴ * L * X).trace = (Xᴴ * L * X * L).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have c2 : (L * Xᴴ * X * L).trace = (Xᴴ * X * L * L).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e1, e2, c1, c2]
  ring

omit [DecidableEq V] in
/-- Real form of the dissipator identity. -/
theorem re_trace_conjTranspose_mul_lindbladDissipator {L : Matrix V V ℂ} (hL : L.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * lindbladDissipator L X).trace.re =
      -(1 / 2) * ∑ x, ∑ y, ‖(L * X - X * L) x y‖ ^ 2 := by
  rw [trace_conjTranspose_mul_lindbladDissipator hL, trace_conjTranspose_mul_self_eq_sum,
    show (-(1 / 2 : ℂ)) = ((-(1 / 2) : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul,
    Complex.ofReal_re]

omit [DecidableEq V] in
/-- **The Hamiltonian part is skew**: `Re ⟨X, -i [H, X]⟩_HS = 0` for Hermitian `H`. -/
theorem re_trace_conjTranspose_mul_hamiltonian {H : Matrix V V ℂ} (hH : H.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * (-Complex.I • (H * X - X * H))).trace.re = 0 := by
  have ha : (Xᴴ * (H * X)).trace.im = 0 := by
    have h : star (Xᴴ * (H * X)).trace = (Xᴴ * (H * X)).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq,
        Matrix.mul_assoc]
    exact Complex.conj_eq_iff_im.mp h
  have hb : (Xᴴ * (X * H)).trace.im = 0 := by
    have h : star (Xᴴ * (X * H)).trace = (Xᴴ * (X * H)).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hH.eq]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
    exact Complex.conj_eq_iff_im.mp h
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub]
  simp [ha, hb]

/-- **Hilbert–Schmidt dissipation of the GKLS generator.**  For a Hermitian
Hamiltonian and Hermitian jump operators,
`Re ⟨X, 𝓛 X⟩_HS = -½ ∑ (γ, L) ∈ jumps, γ ‖[L, X]‖²_HS`. -/
theorem re_trace_conjTranspose_mul_gklsGeneratorOf {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {jumps : Finset (ℝ × Matrix V V ℂ)} (hJ : ∀ p ∈ jumps, p.2.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * gklsGeneratorOf H jumps X).trace.re =
      -(1 / 2) * ∑ p ∈ jumps, p.1 * ∑ x, ∑ y, ‖(p.2 * X - X * p.2) x y‖ ^ 2 := by
  rw [gklsGeneratorOf_apply, Matrix.mul_add, Matrix.trace_add, Complex.add_re,
    re_trace_conjTranspose_mul_hamiltonian hH, zero_add, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    re_trace_conjTranspose_mul_lindbladDissipator (hJ p hp)]
  ring

/-- **The GKLS generator is Hilbert–Schmidt dissipative**: `Re ⟨X, 𝓛 X⟩_HS ≤ 0` for a
Hermitian Hamiltonian, nonnegative rates and Hermitian jump operators. -/
theorem gklsGeneratorOf_hs_dissipative {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {jumps : Finset (ℝ × Matrix V V ℂ)} (hJ : ∀ p ∈ jumps, 0 ≤ p.1 ∧ p.2.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * gklsGeneratorOf H jumps X).trace.re ≤ 0 := by
  rw [re_trace_conjTranspose_mul_gklsGeneratorOf hH (fun p hp => (hJ p hp).2)]
  have hsum : 0 ≤ ∑ p ∈ jumps, p.1 * ∑ x, ∑ y, ‖(p.2 * X - X * p.2) x y‖ ^ 2 :=
    Finset.sum_nonneg fun p hp => mul_nonneg (hJ p hp).1
      (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by positivity)
  linarith

/-- Hilbert–Schmidt dissipativity of the graph GKLS generator. -/
theorem gklsGenerator_hs_dissipative (G : WeightedGraph V)
    {jumps : Finset (ℝ × Matrix V V ℂ)} (hJ : ∀ p ∈ jumps, 0 ≤ p.1 ∧ p.2.IsHermitian)
    (X : Matrix V V ℂ) :
    (Xᴴ * gklsGenerator G jumps X).trace.re ≤ 0 :=
  gklsGeneratorOf_hs_dissipative G.herm hJ X

/-! ### The Hilbert–Schmidt identification -/

/-- Vectorization `Matrix V V ℂ → (V × V → ℂ)`. -/
def vec (X : Matrix V V ℂ) : V × V → ℂ := fun p => X p.1 p.2

/-- The matrix on `V × V` of a superoperator in the matrix-unit basis. -/
def superMatrix (Φ : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ) : Matrix (V × V) (V × V) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single q.1 q.2 1) p.1 p.2

theorem superMatrix_mulVec_vec (Φ : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ) (X : Matrix V V ℂ) :
    superMatrix Φ *ᵥ vec X = vec (Φ X) := by
  have hX : X = ∑ q : V × V, X q.1 q.2 • Matrix.single q.1 q.2 (1 : ℂ) := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp [Matrix.smul_single]
  ext p
  conv_rhs => rw [hX, map_sum]
  simp only [map_smul, vec, superMatrix, Matrix.mulVec, dotProduct, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun q _ => mul_comm _ _

omit [DecidableEq V] in
theorem star_vec_dotProduct_vec (X Y : Matrix V V ℂ) :
    star (vec X) ⬝ᵥ vec Y = (Xᴴ * Y).trace := by
  simp only [dotProduct, vec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq V] in
/-- The Hilbert–Schmidt norm is the Euclidean norm of the vectorization. -/
theorem norm_toLp_vec (X : Matrix V V ℂ) :
    ‖(WithLp.toLp 2 (vec X) : EuclideanSpace ℂ (V × V))‖ =
      Real.sqrt (∑ x, ∑ y, ‖X x y‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
  rfl

/-- **The numerical range of the GKLS generator lies in the closed left half-plane.** -/
theorem numericalRange_superMatrix_gklsGeneratorOf_re_nonpos {H : Matrix V V ℂ}
    (hH : H.IsHermitian) {jumps : Finset (ℝ × Matrix V V ℂ)}
    (hJ : ∀ p ∈ jumps, 0 ≤ p.1 ∧ p.2.IsHermitian) :
    ∀ z ∈ OperatorSystem.numericalRange
        (superMatrix (gklsGeneratorOf H jumps : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ)),
      z.re ≤ 0 := by
  rintro z ⟨u, -, rfl⟩
  set X : Matrix V V ℂ := Matrix.of fun x y => u.ofLp (x, y) with hX
  have hvec : vec X = u.ofLp := by
    funext p
    rfl
  have hinner : inner ℂ u (Matrix.toEuclideanCLM (n := V × V) (𝕜 := ℂ)
      (superMatrix (gklsGeneratorOf H jumps : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ)) u) =
      (Xᴴ * gklsGeneratorOf H jumps X).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, Matrix.ofLp_toEuclideanCLM,
      ← hvec, superMatrix_mulVec_vec, star_vec_dotProduct_vec]
    rfl
  rw [hinner]
  exact gklsGeneratorOf_hs_dissipative hH hJ X

/-- The semigroup orbit in vectorized form: `vec (Λ_t ρ) = exp (t • M_𝓛) *ᵥ vec ρ`. -/
theorem vec_gklsSemigroupOf (H : Matrix V V ℂ) (jumps : Finset (ℝ × Matrix V V ℂ))
    (t : ℝ) (ρ : Matrix V V ℂ) :
    vec (gklsSemigroupOf H jumps t ρ) =
      NormedSpace.exp ((t : ℂ) •
        superMatrix (gklsGeneratorOf H jumps : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ)) *ᵥ vec ρ := by
  set M := superMatrix (gklsGeneratorOf H jumps : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ) with hM
  let f : ℝ → Matrix V V ℂ := fun s =>
    Matrix.of fun i j => (NormedSpace.exp ((s : ℂ) • M) *ᵥ vec ρ) (i, j)
  have hvecf : ∀ s, vec (f s) = NormedSpace.exp ((s : ℂ) • M) *ᵥ vec ρ := fun s => by
    funext p
    rfl
  have hf : ∀ s i j, HasDerivAt (fun r => f r i j) (gklsGeneratorOf H jumps (f s) i j) s := by
    intro s i j
    let coord : Matrix (V × V) (V × V) ℂ →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun Y => (Y *ᵥ vec ρ) (i, j)
          map_add' := fun Y Z => by simp [Matrix.add_mulVec]
          map_smul' := fun c Y => by simp [Matrix.smul_mulVec] }
    have hc : HasDerivAt (fun z : ℂ => coord (NormedSpace.exp (z • M)))
        (coord (M * NormedSpace.exp ((s : ℂ) • M))) (s : ℂ) :=
      coord.hasFDerivAt.comp_hasDerivAt (s : ℂ) (hasDerivAt_exp_smul_const' M (s : ℂ))
    have hval : gklsGeneratorOf H jumps (f s) i j = coord (M * NormedSpace.exp ((s : ℂ) • M)) := by
      have h1 : vec (gklsGeneratorOf H jumps (f s)) = M *ᵥ vec (f s) :=
        (superMatrix_mulVec_vec _ (f s)).symm
      have h2 := congrFun h1 (i, j)
      rw [hvecf, Matrix.mulVec_mulVec] at h2
      exact h2
    rw [hval]
    exact hc.comp_ofReal
  have h0 : f 0 = ρ := by
    ext i j
    simp [f, vec, NormedSpace.exp_zero]
  rw [gklsSemigroupOf_apply_eq_of_hasDerivAt H jumps hf h0 t, hvecf]

/-- **Hilbert–Schmidt contraction of the GKLS semigroup.**  For a Hermitian
Hamiltonian, nonnegative rates and Hermitian jump operators, the semigroup is a
contraction in the Hilbert–Schmidt norm at every `t ≥ 0`.  The bound is the
Lumer–Phillips estimate `‖exp (t • M_𝓛)‖ ≤ exp (t * 0)` for the generator's matrix
`M_𝓛` on `V × V`, whose numerical range lies in the closed left half-plane. -/
theorem gklsSemigroupOf_hs_contraction {H : Matrix V V ℂ} (hH : H.IsHermitian)
    {jumps : Finset (ℝ × Matrix V V ℂ)} (hJ : ∀ p ∈ jumps, 0 ≤ p.1 ∧ p.2.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (ρ : Matrix V V ℂ) :
    Real.sqrt (∑ x, ∑ y, ‖gklsSemigroupOf H jumps t ρ x y‖ ^ 2) ≤
      Real.sqrt (∑ x, ∑ y, ‖ρ x y‖ ^ 2) := by
  set M := superMatrix (gklsGeneratorOf H jumps : Matrix V V ℂ →ₗ[ℂ] Matrix V V ℂ) with hM
  have hLP : ‖NormedSpace.exp ((t : ℂ) • M)‖ ≤ 1 := by
    have h := OperatorSystem.norm_exp_le_of_numericalRange_re_le M 0 t ht
      (numericalRange_superMatrix_gklsGeneratorOf_re_nonpos hH hJ)
    simpa using h
  rw [← norm_toLp_vec, ← norm_toLp_vec, vec_gklsSemigroupOf, ← Matrix.toEuclideanCLM_toLp]
  calc ‖Matrix.toEuclideanCLM (n := V × V) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • M))
          (WithLp.toLp 2 (vec ρ))‖
      ≤ ‖Matrix.toEuclideanCLM (n := V × V) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • M))‖ *
          ‖(WithLp.toLp 2 (vec ρ) : EuclideanSpace ℂ (V × V))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖NormedSpace.exp ((t : ℂ) • M)‖ * ‖(WithLp.toLp 2 (vec ρ) : EuclideanSpace ℂ (V × V))‖ := by
        rw [← Matrix.cstar_norm_def]
    _ ≤ 1 * ‖(WithLp.toLp 2 (vec ρ) : EuclideanSpace ℂ (V × V))‖ :=
        mul_le_mul_of_nonneg_right hLP (norm_nonneg _)
    _ = ‖(WithLp.toLp 2 (vec ρ) : EuclideanSpace ℂ (V × V))‖ := one_mul _

/-- **Hilbert–Schmidt contraction of the graph GKLS semigroup**:
`‖Λ_t ρ‖_HS ≤ ‖ρ‖_HS` for all `t ≥ 0`, nonnegative rates and Hermitian jumps. -/
theorem lindbladSemigroup_hs_contraction (G : WeightedGraph V)
    {jumps : Finset (ℝ × Matrix V V ℂ)} (hJ : ∀ p ∈ jumps, 0 ≤ p.1 ∧ p.2.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (ρ : Matrix V V ℂ) :
    Real.sqrt (∑ x, ∑ y, ‖lindbladSemigroup G jumps t ρ x y‖ ^ 2) ≤
      Real.sqrt (∑ x, ∑ y, ‖ρ x y‖ ^ 2) :=
  gklsSemigroupOf_hs_contraction G.herm hJ ht ρ

end HilbertSchmidt

end Information
end Graphplay
