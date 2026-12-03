/-
# Graphplay.OperatorSystem.PPTSquared.Basic

**Positive partial transpose, separability, and entanglement breaking for maps
between matrix algebras.**

Built on `Graphplay.OperatorSystem` (`amplification`, `IsCompletelyPositive`,
`choiMatrix`, Choi's theorem), this module develops the cone-level theory used
by the PPT-squared problem of Christandl, Müller-Hermes and Wolf:

* `partialTranspose`, `IsPPT`: positive partial transpose for bipartite
  matrices on `Fin n × Fin m`.
* `IsSeparable`: finite sums of Kronecker products of positive semidefinite
  matrices.
* `IsPPTMap`: a completely positive map whose Choi matrix is PPT;
  equivalently both `φ` and `T ∘ φ` are completely positive
  (`isPPTMap_iff`).  PPT maps are closed under composition
  (`IsPPTMap.comp`).  `IsPPTChannel` adds trace preservation
  (`IsTracePreserving`).
* `IsEntanglementBreaking`: every amplification sends positive semidefinite
  inputs to separable outputs (Holevo's definition, without a trace condition).
  Holevo's theorem (`isEntanglementBreaking_iff_choiMatrix_isSeparable`): a map
  is entanglement breaking iff its Choi matrix is separable.  Entanglement-breaking
  maps are PPT (`IsEntanglementBreaking.isPPTMap`) and are stable under pre- and
  postcomposition with completely positive maps, so local completely positive
  operations preserve separability of Choi matrices (`IsSeparable.choiMatrix_comp`,
  `IsSeparable.conj_kronecker`).
* The range criterion (`IsSeparable.exists_prodVec_orthogonal_ker`): a nonzero
  separable matrix admits a nonzero product vector orthogonal to its kernel.
  Product vectors in the range of a Hermitian matrix are orthogonal to its
  kernel (`orthogonal_ker_of_mem_range`), so a nonzero matrix with no nonzero
  product vector orthogonal to its kernel is not separable
  (`not_isSeparable_of_forall_prodVec`).
-/

import Graphplay.OperatorSystem
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef

open scoped Matrix Kronecker ComplexOrder

namespace Graphplay
namespace OperatorSystem

variable {n m l : ℕ}

/-! ## Partial transpose and PPT matrices -/

/-- The **partial transpose** on the second tensor factor of a bipartite matrix. -/
def partialTranspose (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

@[simp] theorem partialTranspose_apply (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    (p q : Fin n × Fin m) : partialTranspose M p q = M (p.1, q.2) (q.1, p.2) := rfl

@[simp] theorem partialTranspose_partialTranspose
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    partialTranspose (partialTranspose M) = M := by
  ext p q; rfl

theorem partialTranspose_kronecker (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin m) (Fin m) ℂ) : partialTranspose (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext p q; rfl

theorem partialTranspose_sum {ι : Type*} (s : Finset ι)
    (f : ι → Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) :
    partialTranspose (∑ r ∈ s, f r) = ∑ r ∈ s, partialTranspose (f r) := by
  ext p q; simp [Matrix.sum_apply]

/-- A bipartite matrix is **PPT** when it and its partial transpose are positive
semidefinite. -/
def IsPPT (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : Prop :=
  M.PosSemidef ∧ (partialTranspose M).PosSemidef

/-! ## Separable matrices -/

/-- A bipartite matrix is **separable** when it is a finite sum of Kronecker
products of positive semidefinite matrices. -/
def IsSeparable (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ) : Prop :=
  ∃ (N : ℕ) (A : Fin N → Matrix (Fin n) (Fin n) ℂ) (B : Fin N → Matrix (Fin m) (Fin m) ℂ),
    (∀ r, (A r).PosSemidef) ∧ (∀ r, (B r).PosSemidef) ∧ M = ∑ r, A r ⊗ₖ B r

theorem IsSeparable.posSemidef {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM : IsSeparable M) : M.PosSemidef := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hM
  exact Matrix.posSemidef_sum _ fun r _ => (hA r).kronecker (hB r)

theorem IsSeparable.partialTranspose_posSemidef
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hM : IsSeparable M) :
    (partialTranspose M).PosSemidef := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hM
  rw [partialTranspose_sum]
  refine Matrix.posSemidef_sum _ fun r _ => ?_
  rw [partialTranspose_kronecker]
  exact (hA r).kronecker (hB r).transpose

/-- Separable matrices are PPT (the Peres criterion). -/
theorem IsSeparable.isPPT {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM : IsSeparable M) : IsPPT M :=
  ⟨hM.posSemidef, hM.partialTranspose_posSemidef⟩

/-! ## Product vectors and the range criterion -/

/-- The product vector `u ⊗ v` on `Fin n × Fin m`. -/
def prodVec (u : Fin n → ℂ) (v : Fin m → ℂ) : Fin n × Fin m → ℂ :=
  fun p => u p.1 * v p.2

@[simp] theorem prodVec_apply (u : Fin n → ℂ) (v : Fin m → ℂ) (p : Fin n × Fin m) :
    prodVec u v p = u p.1 * v p.2 := rfl

theorem prodVec_eq_zero_iff {u : Fin n → ℂ} {v : Fin m → ℂ} :
    prodVec u v = 0 ↔ u = 0 ∨ v = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne.1
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne.2
    exact mul_ne_zero hi hj (congrFun h (i, j))
  · rintro (rfl | rfl) <;> ext p <;> simp

theorem kronecker_mulVec_prodVec (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (a : Fin n → ℂ) (b : Fin m → ℂ) :
    (A ⊗ₖ B) *ᵥ prodVec a b = prodVec (A *ᵥ a) (B *ᵥ b) := by
  ext p
  simp only [Matrix.mulVec, dotProduct, prodVec_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A product vector in the range of a Hermitian matrix is orthogonal to its kernel. -/
theorem orthogonal_ker_of_mem_range {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM : M.IsHermitian) {ξ : Fin n × Fin m → ℂ} (hξ : ξ ∈ LinearMap.range M.mulVecLin)
    {w : Fin n × Fin m → ℂ} (hw : M *ᵥ w = 0) : star ξ ⬝ᵥ w = 0 := by
  obtain ⟨z, rfl⟩ := hξ
  rw [Matrix.mulVecLin_apply, Matrix.star_mulVec, hM.eq, ← Matrix.dotProduct_mulVec, hw,
    dotProduct_zero]

/-- **Range criterion.** A nonzero separable matrix admits a nonzero product
vector orthogonal to its kernel. -/
theorem IsSeparable.exists_prodVec_orthogonal_ker
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hM : IsSeparable M) (h0 : M ≠ 0) :
    ∃ (u : Fin n → ℂ) (v : Fin m → ℂ), u ≠ 0 ∧ v ≠ 0 ∧
      ∀ w, M *ᵥ w = 0 → star (prodVec u v) ⬝ᵥ w = 0 := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hM
  have hr : ∃ r, A r ≠ 0 ∧ B r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h0
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hAr : A r = 0
    · simp [hAr]
    · simp [hcon r hAr]
  obtain ⟨r, hAr, hBr⟩ := hr
  have hex : ∀ {d : ℕ} {C : Matrix (Fin d) (Fin d) ℂ}, C ≠ 0 → ∃ a, C *ᵥ a ≠ 0 := by
    intro d C hC
    by_contra hcon
    push Not at hcon
    apply hC
    apply Matrix.mulVec_injective
    funext a
    simp [hcon a]
  obtain ⟨a, ha⟩ := hex hAr
  obtain ⟨b, hb⟩ := hex hBr
  refine ⟨A r *ᵥ a, B r *ᵥ b, ha, hb, fun w hw => ?_⟩
  have hPr : (A r ⊗ₖ B r).PosSemidef := (hA r).kronecker (hB r)
  have hsum : ∑ s, star w ⬝ᵥ (A s ⊗ₖ B s) *ᵥ w = 0 := by
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, hw, dotProduct_zero]
  have hterm : star w ⬝ᵥ (A r ⊗ₖ B r) *ᵥ w = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => ((hA s).kronecker (hB s)).dotProduct_mulVec_nonneg w)).mp hsum r
      (Finset.mem_univ r)
  have hker : (A r ⊗ₖ B r) *ᵥ w = 0 := hPr.dotProduct_mulVec_zero_iff.mp hterm
  rw [← kronecker_mulVec_prodVec, Matrix.star_mulVec, hPr.isHermitian.eq,
    ← Matrix.dotProduct_mulVec, hker, dotProduct_zero]

/-- A nonzero bipartite matrix such that every product vector orthogonal to its
kernel vanishes is not separable. -/
theorem not_isSeparable_of_forall_prodVec
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (h0 : M ≠ 0)
    (h : ∀ (u : Fin n → ℂ) (v : Fin m → ℂ),
      (∀ w, M *ᵥ w = 0 → star (prodVec u v) ⬝ᵥ w = 0) → u = 0 ∨ v = 0) :
    ¬ IsSeparable M := by
  intro hM
  obtain ⟨u, v, hu, hv, huv⟩ := hM.exists_prodVec_orthogonal_ker h0
  rcases h u v huv with rfl | rfl
  · exact hu rfl
  · exact hv rfl

/-! ## PPT maps -/

/-- Transposition as a linear map on `M_m(ℂ)`. -/
def transposeLin (m : ℕ) : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.transposeLinearEquiv (Fin m) (Fin m) ℂ ℂ).toLinearMap

@[simp] theorem transposeLin_apply (A : Matrix (Fin m) (Fin m) ℂ) :
    transposeLin m A = Aᵀ := rfl

/-- The Choi matrix of `T ∘ φ` is the partial transpose of the Choi matrix of `φ`. -/
theorem choiMatrix_transposeLin_comp
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    choiMatrix (transposeLin m ∘ₗ φ) = partialTranspose (choiMatrix φ) := by
  ext p q; rfl

/-- A linear map between matrix algebras is a **PPT map** when its Choi matrix
is PPT. No trace condition is imposed. -/
def IsPPTMap (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsPPT (choiMatrix φ)

/-- A map is PPT iff both it and its output transpose are completely positive. -/
theorem isPPTMap_iff (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsPPTMap φ ↔
      IsCompletelyPositive φ ∧ IsCompletelyPositive (transposeLin m ∘ₗ φ) := by
  rw [isCompletelyPositive_iff_choi_posSemidef, isCompletelyPositive_iff_choi_posSemidef,
    choiMatrix_transposeLin_comp]
  rfl

/-- A linear map between matrix algebras is **trace preserving**. -/
def IsTracePreserving (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ A, (φ A).trace = A.trace

/-- A **PPT channel**: a trace-preserving PPT map. -/
def IsPPTChannel (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  IsPPTMap φ ∧ IsTracePreserving φ

theorem IsPPTMap.isCompletelyPositive
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ} (hφ : IsPPTMap φ) :
    IsCompletelyPositive φ :=
  ((isPPTMap_iff φ).mp hφ).1

/-- Post-composing a completely positive map with a PPT map gives a PPT map. -/
theorem IsPPTMap.comp_isCompletelyPositive
    {ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin l) (Fin l) ℂ}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hψ : IsPPTMap ψ) (hφ : IsCompletelyPositive φ) : IsPPTMap (ψ ∘ₗ φ) := by
  rw [isPPTMap_iff] at hψ ⊢
  refine ⟨hψ.1.comp hφ, ?_⟩
  rw [← LinearMap.comp_assoc]
  exact hψ.2.comp hφ

/-- **PPT maps compose to PPT maps.** -/
theorem IsPPTMap.comp
    {ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin l) (Fin l) ℂ}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hψ : IsPPTMap ψ) (hφ : IsPPTMap φ) : IsPPTMap (ψ ∘ₗ φ) :=
  hψ.comp_isCompletelyPositive hφ.isCompletelyPositive

/-! ## Entanglement-breaking maps -/

/-- A linear map `φ : M_n(ℂ) → M_m(ℂ)` is **entanglement breaking** when every
amplification `id_k ⊗ φ` sends positive semidefinite matrices to separable ones.
This is Holevo's definition, extended to maps that need not preserve trace. -/
def IsEntanglementBreaking
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (W : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ),
    W.PosSemidef → IsSeparable (amplification k φ W)

/-- The unnormalized maximally entangled matrix `Ω Ω*`, `Ω = ∑ i, e_i ⊗ e_i`. -/
def maxEntangled (n : ℕ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.vecMulVec (fun p => if p.1 = p.2 then 1 else 0)
    (star fun p : Fin n × Fin n => if p.1 = p.2 then (1 : ℂ) else 0)

theorem maxEntangled_posSemidef (n : ℕ) : (maxEntangled n).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

/-- The Choi matrix is the amplification applied to the maximally entangled matrix. -/
theorem amplification_maxEntangled
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    amplification n φ (maxEntangled n) = choiMatrix φ := by
  ext p q
  show φ (fun i j => maxEntangled n (p.1, i) (q.1, j)) p.2 q.2
    = φ (Matrix.single p.1 q.1 (1 : ℂ)) p.2 q.2
  have hblk : (fun i j => maxEntangled n (p.1, i) (q.1, j))
      = Matrix.single p.1 q.1 (1 : ℂ) := by
    funext i j
    by_cases h1 : p.1 = i <;> by_cases h2 : q.1 = j <;>
      simp [maxEntangled, Matrix.vecMulVec_apply, h1, h2]
  rw [hblk]

theorem IsEntanglementBreaking.choiMatrix_isSeparable
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsEntanglementBreaking φ) : IsSeparable (choiMatrix φ) := by
  rw [← amplification_maxEntangled]
  exact hφ n _ (maxEntangled_posSemidef n)

theorem IsEntanglementBreaking.isCompletelyPositive
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsEntanglementBreaking φ) : IsCompletelyPositive φ :=
  fun k W hW => (hφ k W hW).posSemidef

/-- **Every entanglement-breaking map is PPT.** -/
theorem IsEntanglementBreaking.isPPTMap
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hφ : IsEntanglementBreaking φ) : IsPPTMap φ :=
  hφ.choiMatrix_isSeparable.isPPT

/-- A map whose Choi matrix is nonzero and admits no nonzero product vector
orthogonal to its kernel is not entanglement breaking. -/
theorem not_isEntanglementBreaking_of_forall_prodVec
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (h0 : choiMatrix φ ≠ 0)
    (h : ∀ (u : Fin n → ℂ) (v : Fin m → ℂ),
      (∀ w, choiMatrix φ *ᵥ w = 0 → star (prodVec u v) ⬝ᵥ w = 0) → u = 0 ∨ v = 0) :
    ¬ IsEntanglementBreaking φ :=
  fun hφ => not_isSeparable_of_forall_prodVec h0 h hφ.choiMatrix_isSeparable

/-! ## Holevo's characterization of entanglement-breaking maps -/

/-- A map is recovered from its Choi matrix:
`φ(X)_{ab} = ∑ i j, X_{ij} J(φ)_{(i,a),(j,b)}`. -/
theorem apply_eq_sum_choiMatrix
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin n) (Fin n) ℂ) (a b : Fin m) :
    φ X a b = ∑ i, ∑ j, X i j * choiMatrix φ (i, a) (j, b) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul]
  rfl

theorem choiMatrix_smul (c : ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    choiMatrix (c • φ) = c • choiMatrix φ := by
  ext p q; rfl

/-- Nonnegative multiples of separable matrices are separable. -/
theorem IsSeparable.smul {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}
    (hM : IsSeparable M) {c : ℝ} (hc : 0 ≤ c) : IsSeparable ((c : ℂ) • M) := by
  obtain ⟨N, A, B, hA, hB, rfl⟩ := hM
  refine ⟨N, fun r => (c : ℂ) • A r, B,
    fun r => (hA r).smul (by exact_mod_cast hc), hB, ?_⟩
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => (Matrix.smul_kronecker _ _ _).symm

/-- **Local operations preserve separability.** -/
theorem IsSeparable.conj_kronecker {n' m' : ℕ}
    {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ} (hM : IsSeparable M)
    (A : Matrix (Fin n) (Fin n') ℂ) (B : Matrix (Fin m) (Fin m') ℂ) :
    IsSeparable ((A ⊗ₖ B)ᴴ * M * (A ⊗ₖ B)) := by
  obtain ⟨N, X, Y, hX, hY, rfl⟩ := hM
  refine ⟨N, fun r => Aᴴ * X r * A, fun r => Bᴴ * Y r * B,
    fun r => (hX r).conjTranspose_mul_mul_same A,
    fun r => (hY r).conjTranspose_mul_mul_same B, ?_⟩
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Pairing the second tensor factor of a positive semidefinite matrix against a
positive semidefinite matrix leaves a positive semidefinite matrix. -/
theorem posSemidef_partialPairing {k : ℕ}
    {W : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ} (hW : W.PosSemidef)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    (Matrix.of fun p q : Fin k => ∑ i, ∑ j, W (p, i) (q, j) * A i j).PosSemidef := by
  set U : Matrix (Fin n) (Fin n) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  set d : Fin n → ℂ := fun s => RCLike.ofReal (hA.1.eigenvalues s)
  have hd : ∀ s, 0 ≤ d s := fun s => RCLike.ofReal_nonneg.mpr (hA.eigenvalues_nonneg s)
  have hAij : ∀ i j, A i j = ∑ s, d s * (U i s * star (U j s)) := by
    intro i j
    have h := congrFun (congrFun hA.1.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Matrix.mul_diagonal, Matrix.star_apply]
    simp only [Function.comp_apply, d, U]
    ring
  set X : Fin n → Fin k → Fin k → ℂ := fun s p q => ∑ i, ∑ j, U i s * W (p, i) (q, j) * star (U j s)
  set M := Matrix.of fun p q : Fin k => ∑ i, ∑ j, W (p, i) (q, j) * A i j
  have E1 : ∀ p q, M p q = ∑ s, d s * X s p q := by
    intro p q
    simp only [M, X, Matrix.of_apply, hAij, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]; arg 2; ext i; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun s _ => ?_
    ring
  have hherm : M.IsHermitian := by
    ext p q
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hW.1.apply, hA.1.apply]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
  set u : Fin n → Fin k × Fin n → ℂ := fun s x => v x.1 * star (U x.2 s)
  have E3 : ∀ s, star (u s) ⬝ᵥ (W *ᵥ u s) = ∑ p, ∑ q, star (v p) * X s p q * v q := by
    intro s
    simp only [u, X, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : star v ⬝ᵥ (M *ᵥ v) = ∑ s, d s * (star (u s) ⬝ᵥ (W *ᵥ u s)) := by
    simp_rw [E3]
    simp only [dotProduct, Matrix.mulVec, E1, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => ?_
    rw [Pi.star_apply]
    ring
  rw [key]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hd s) (hW.dotProduct_mulVec_nonneg _)

/-- **Holevo's theorem, converse direction.** A map with separable Choi matrix is
measure-and-prepare, `φ(X) = ∑ r, tr(A_rᵀ X) B_r`, hence entanglement breaking. -/
theorem isEntanglementBreaking_of_choiMatrix_isSeparable
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (h : IsSeparable (choiMatrix φ)) : IsEntanglementBreaking φ := by
  obtain ⟨N, A, B, hA, hB, hAB⟩ := h
  intro k W hW
  refine ⟨N, fun r => Matrix.of fun p q => ∑ i, ∑ j, W (p, i) (q, j) * A r i j, B,
    fun r => posSemidef_partialPairing hW (hA r), hB, ?_⟩
  ext p q
  show φ (fun i j => W (p.1, i) (q.1, j)) p.2 q.2 = _
  refine (apply_eq_sum_choiMatrix φ _ p.2 q.2).trans ?_
  rw [hAB]
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, Finset.mul_sum,
    Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  ring

/-- **Holevo's theorem.** A map is entanglement breaking iff its Choi matrix is
separable. -/
theorem isEntanglementBreaking_iff_choiMatrix_isSeparable
    (φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsEntanglementBreaking φ ↔ IsSeparable (choiMatrix φ) :=
  ⟨IsEntanglementBreaking.choiMatrix_isSeparable,
    isEntanglementBreaking_of_choiMatrix_isSeparable⟩

/-- Precomposing an entanglement-breaking map with a completely positive map
gives an entanglement-breaking map. -/
theorem IsEntanglementBreaking.comp_isCompletelyPositive
    {ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin l) (Fin l) ℂ}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hψ : IsEntanglementBreaking ψ) (hφ : IsCompletelyPositive φ) :
    IsEntanglementBreaking (ψ ∘ₗ φ) := by
  intro k W hW
  rw [amplification_comp]
  exact hψ k _ (hφ k W hW)

/-- Amplification acts on the second factor of a Kronecker product. -/
theorem amplification_kronecker {k : ℕ}
    (ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin k) (Fin k) ℂ) (B : Matrix (Fin n) (Fin n) ℂ) :
    amplification k ψ (A ⊗ₖ B) = A ⊗ₖ ψ B := by
  ext p q
  show ψ (fun i j => (A ⊗ₖ B) (p.1, i) (q.1, j)) p.2 q.2 = _
  have h : (fun i j => (A ⊗ₖ B) (p.1, i) (q.1, j)) = A p.1 q.1 • B := by
    funext i j; rfl
  rw [h, map_smul]
  rfl

/-- Postcomposing an entanglement-breaking map with a completely positive map
gives an entanglement-breaking map. -/
theorem IsCompletelyPositive.comp_isEntanglementBreaking
    {ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin l) (Fin l) ℂ}
    {φ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hψ : IsCompletelyPositive ψ) (hφ : IsEntanglementBreaking φ) :
    IsEntanglementBreaking (ψ ∘ₗ φ) := by
  intro k W hW
  obtain ⟨N, A, B, hA, hB, hAB⟩ := hφ k W hW
  refine ⟨N, A, fun r => ψ (B r), hA, fun r => hψ.isPositive _ (hB r), ?_⟩
  rw [amplification_comp, LinearMap.comp_apply, hAB, map_sum]
  exact Finset.sum_congr rfl fun r _ => amplification_kronecker ψ (A r) (B r)

/-- **Local completely positive operations preserve separability of Choi
matrices**: if `J(Γ)` is separable then so is `J(ψ ∘ Γ ∘ φ)`. -/
theorem IsSeparable.choiMatrix_comp {n' l' : ℕ}
    {Γ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ}
    (hΓ : IsSeparable (choiMatrix Γ))
    {ψ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin l') (Fin l') ℂ}
    {φ : Matrix (Fin n') (Fin n') ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ}
    (hψ : IsCompletelyPositive ψ) (hφ : IsCompletelyPositive φ) :
    IsSeparable (choiMatrix (ψ ∘ₗ Γ ∘ₗ φ)) :=
  (hψ.comp_isEntanglementBreaking
    ((isEntanglementBreaking_of_choiMatrix_isSeparable hΓ).comp_isCompletelyPositive
      hφ)).choiMatrix_isSeparable

end OperatorSystem
end Graphplay
