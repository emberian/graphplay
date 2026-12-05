/-
# Perfect state transfer on graph bundles and products

* `GraphBundle.pst_iff_quotient`: for a bundle with regular fibers and
  biregular couplings, cell-uniform PST between two fibers of the total graph
  is equivalent to PST on the symmetric quotient by the fiber partition.
* `cartesianProduct_pst`: `G □ H` has PST from `(u₁, w)` to `(u₂, w)` when `G`
  has PST from `u₁` to `u₂` and `H` is periodic at `w` at the same time
  (Ge–Greenberg–Perez–Tamon, arXiv:1009.1340).
* `lexProduct_adj_eq`: `A_{G[H]} = 1 ⊗ A_H + A_G ⊗ J`.
* `tensorProduct_evolve_eigenvector`, `strongProduct_evolve_eigenvector`: a
  product `x ⊗ y` of eigenvectors evolves by the phase `exp(-iτ·λμ)`,
  respectively `exp(-iτ·(λ+μ+λμ))`.
* `cartesianProduct_quotient_naturality`: the quotient of `G □ H` by the product
  of two equitable partitions is the Kronecker sum of the factor quotients
  (Bachman–Tamon, arXiv:1108.0339 §3; Feder, PRL 97 180502).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.Bundle
import Graphplay.PST
import Graphplay.PST.QuotientIff
import Graphplay.Loopy
import Graphplay.Product
import Graphplay.Product.PST

open scoped Matrix

universe u v w

namespace Graphplay
namespace GraphBundle

variable {I : Type u} [Fintype I] [DecidableEq I]
variable {Q : SimpleGraph I} {V : I → Type v}
variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-! ## 1. The fiber partition and its quotient -/

/-- The canonical equitable partition of the total bundle by fiber index,
given regularity of each fiber and biregularity of every coupling. -/
noncomputable def fiberEquitable
    (B : GraphBundle Q V)
    (d : I → ℂ) (hfib : ∀ i, (B.fiber i).isRegular (d i))
    (α β : ∀ {i j : I}, Q.Adj i j → ℂ)
    (hcouple : ∀ {i j : I} (h : Q.Adj i j),
      IsBiregular (B.coupling h) (α h) (β h)) :
    EquitablePartition B.total I :=
  B.fiberPartition d hfib α β hcouple

/-- The symmetric quotient of the fiber partition as a `LoopyWeightedGraph`: its
diagonal entries are the fiber regularity degrees `d i`. -/
noncomputable def fiberQuotient
    (B : GraphBundle Q V)
    (d : I → ℂ) (hfib : ∀ i, (B.fiber i).isRegular (d i))
    (α β : ∀ {i j : I}, Q.Adj i j → ℂ)
    (hcouple : ∀ {i j : I} (h : Q.Adj i j),
      IsBiregular (B.coupling h) (α h) (β h)) :
    LoopyWeightedGraph I where
  adj := (B.fiberEquitable d hfib α β hcouple).symmQuotient
  herm := (B.fiberEquitable d hfib α β hcouple).symmQuotient_isHermitian

/-! ## 2. Bundle PST and the quotient -/

/-- **Bundle PST lift.**  If every fiber of a graph bundle is `d i`-regular,
every coupling is `(α e, β e)`-biregular and every fiber is nonempty, then
cell-uniform PST between the fibers `i` and `j` at time `τ` on the total graph
holds iff PST between `i` and `j` holds on the fiber quotient. -/
theorem pst_iff_quotient
    (B : GraphBundle Q V)
    (d : I → ℂ) (hfib : ∀ i, (B.fiber i).isRegular (d i))
    (α β : ∀ {i j : I}, Q.Adj i j → ℂ)
    (hcouple : ∀ {i j : I} (h : Q.Adj i j),
      IsBiregular (B.coupling h) (α h) (β h))
    (hne : ∀ k, (B.fiberEquitable d hfib α β hcouple).cellCard k ≠ 0)
    (i j : I) (τ : ℝ) :
    IsCellUniformPST B.total (B.fiberEquitable d hfib α β hcouple) i j τ ↔
    LoopyWeightedGraph.IsLoopyPST (B.fiberQuotient d hfib α β hcouple) j i τ := by
  exact (B.fiberEquitable d hfib α β hcouple).cellUniformPST_iff_quotientPST hne i j τ

end GraphBundle

/-! ## 3. Products -/

namespace BundlePSTCorollaries

variable {V W : Type*}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ### 3.1 Cartesian product -/

/-- `GraphBundle.cartesianProduct G H` and `WeightedGraph.cartesianProduct G H`
have the same adjacency matrix. -/
theorem graphBundle_cartesianProduct_adj_eq
    (G : WeightedGraph V) (H : WeightedGraph W) :
    (GraphBundle.cartesianProduct G H).adj =
      (WeightedGraph.cartesianProduct G H).adj := by
  funext p q
  show (if p.1 = q.1 then H.adj p.2 q.2 else 0) + (if p.2 = q.2 then G.adj p.1 q.1 else 0)
      = (if p.2 = q.2 then G.adj p.1 q.1 else 0) + (if p.1 = q.1 then H.adj p.2 q.2 else 0)
  exact add_comm _ _

/-- The two Cartesian products have the same quantum-walk evolution (since the
walk only depends on the adjacency matrix and the adjacencies agree). -/
theorem graphBundle_cartesianProduct_evolve_eq
    (G : WeightedGraph V) (H : WeightedGraph W) (τ : ℝ) :
    (GraphBundle.cartesianProduct G H).evolve τ =
      (WeightedGraph.cartesianProduct G H).evolve τ := by
  unfold WeightedGraph.evolve
  rw [graphBundle_cartesianProduct_adj_eq]

/-- **Cartesian products preserve PST** (GGPT 1009.1340 §1; Christandl et al.).
`G □ H` exhibits PST between `(u₁, w)` and `(u₂, w)` whenever `G` exhibits PST
between `u₁` and `u₂` and `H` is periodic at `w` at the same time `τ`.  Iterating
from the single edge `K₂` gives PST on the hypercube. -/
theorem cartesianProduct_pst
    (G : WeightedGraph V) (H : WeightedGraph W)
    (u₁ u₂ : V) (w : W) (τ : ℝ)
    (hG : IsPST G u₁ u₂ τ) (hH : ‖(H.evolve τ) w w‖ = 1) :
    IsPST (GraphBundle.cartesianProduct G H) (u₁, w) (u₂, w) τ := by
  have hcore : IsPST (WeightedGraph.cartesianProduct G H) (u₁, w) (u₂, w) τ :=
    WeightedGraph.cartesianProduct_pst G H hG hH
  unfold IsPST at hcore ⊢
  rwa [graphBundle_cartesianProduct_evolve_eq]

/-! ### 3.2 Lexicographic product -/

open scoped Kronecker in
/-- The lexicographic adjacency is the Kronecker sum-plus-product
`A_{G[H]} = 1_V ⊗ₖ A_H + A_G ⊗ₖ J_W` (`J_W` the all-ones `W × W` block: the
lex coupling is constant `G.adj v₁ v₂` across every `H`-coordinate pair). -/
theorem lexProduct_adj_eq (G : WeightedGraph V) (H : WeightedGraph W) :
    (GraphBundle.lexProduct G H).adj
      = (1 : Matrix V V ℂ) ⊗ₖ H.adj
        + G.adj ⊗ₖ (Matrix.of fun _ _ : W => (1 : ℂ)) := by
  ext p q
  obtain ⟨v₁, w₁⟩ := p; obtain ⟨v₂, w₂⟩ := q
  show (if v₁ = v₂ then H.adj w₁ w₂ else G.adj v₁ v₂)
      = (1 : Matrix V V ℂ) v₁ v₂ * H.adj w₁ w₂ + G.adj v₁ v₂ * (1 : ℂ)
  rw [Matrix.one_apply]
  by_cases h : v₁ = v₂
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]; simp [G.loopless]
  · rw [ite_eq_right h, ite_eq_right h]; simp

/-! ### 3.3 Tensor and strong products -/

open scoped Kronecker in
/-- **Exponential acts as `exp(eigenvalue)` on an eigenvector.**  If `M x = λ x`
then `(exp M) x = exp(λ) x`.  Pushed through the exp power series via the
continuous additive homomorphism `A ↦ A x`. -/
theorem exp_mulVec_eigen {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℂ) {x : U → ℂ} {lam : ℂ} (h : M.mulVec x = lam • x) :
    Matrix.mulVec (NormedSpace.exp M) x = (Complex.exp lam) • x := by
  let := Matrix.linftyOpNormedRing (n := U) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (n := U) (R := ℂ) (α := ℂ)
  have hpow : ∀ n : ℕ, (M ^ n).mulVec x = (lam ^ n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hsum : HasSum (fun n => (Nat.factorial n : ℂ)⁻¹ • M ^ n) (NormedSpace.exp M) :=
    NormedSpace.exp_series_hasSum_exp' M
  have hcont : Continuous (fun A : Matrix U U ℂ => A.mulVec x) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => (continuous_id.matrix_elem i j).mul continuous_const)
  let φ : Matrix U U ℂ →+ (U → ℂ) :=
    { toFun := fun A => A.mulVec x
      map_zero' := by simp
      map_add' := fun A B => by simp [Matrix.add_mulVec] }
  have hφ := hsum.map φ hcont
  have hterm : (φ ∘ fun n => (Nat.factorial n : ℂ)⁻¹ • M ^ n)
      = (fun n => ((Nat.factorial n : ℂ)⁻¹ * (lam ^ n)) • x) := by
    funext n
    show ((Nat.factorial n : ℂ)⁻¹ • M ^ n).mulVec x = _
    rw [Matrix.smul_mulVec, hpow n, smul_smul]
  rw [hterm] at hφ
  have hscalar : HasSum (fun n => (Nat.factorial n : ℂ)⁻¹ * (lam ^ n)) (Complex.exp lam) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam
  exact hφ.unique (hscalar.smul_const x)

/-- **Tensor product: eigenvector evolution.**  The tensor adjacency is the
Kronecker product `A_G ⊗ₖ A_H`, so a product `x ⊗ y` of eigenvectors
(`A_G x = λx`, `A_H y = μy`) evolves by the scalar phase `exp(-iτ·λμ)`.  PST of
`G` alone does not transfer to `G ⊗ H` (for edgeless `H` the adjacency is `0`);
GGPT §3 obtain PST from spectral conditions on both factors through this law. -/
theorem tensorProduct_evolve_eigenvector
    (G : WeightedGraph V) (H : WeightedGraph W)
    {x : V → ℂ} {y : W → ℂ} {lam mu : ℂ}
    (hx : G.adj.mulVec x = lam • x) (hy : H.adj.mulVec y = mu • y) (τ : ℝ) :
    Matrix.mulVec ((WeightedGraph.tensorProduct G H).evolve τ) (WeightedGraph.tensorVec x y)
      = (Complex.exp (-(Complex.I * (τ : ℂ)) * (lam * mu))) • WeightedGraph.tensorVec x y := by
  classical
  let := Matrix.linftyOpNormedRing (n := V × W) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (n := V × W) (R := ℂ) (α := ℂ)
  -- `A_{G⊗H} (x⊗y) = (λμ)(x⊗y)` (`tensorProduct_mulVec`), so `x⊗y` is an
  -- eigenvector of the generator `-(iτ)•A` with eigenvalue `-(iτ)·λμ`.
  have heig : (WeightedGraph.tensorProduct G H).adj.mulVec (WeightedGraph.tensorVec x y)
      = (lam * mu) • WeightedGraph.tensorVec x y :=
    WeightedGraph.tensorProduct_mulVec G H hx hy
  have hgen : (-(Complex.I * (τ : ℂ)) • (WeightedGraph.tensorProduct G H).adj).mulVec
      (WeightedGraph.tensorVec x y)
      = (-(Complex.I * (τ : ℂ)) * (lam * mu)) • WeightedGraph.tensorVec x y := by
    rw [Matrix.smul_mulVec, heig, smul_smul]
  -- `exp` of a matrix acts as the scalar `exp(eigenvalue)` on an eigenvector
  -- (`exp_mulVec_eigen`).
  unfold WeightedGraph.evolve
  exact exp_mulVec_eigen _ hgen

/-- **Strong product: eigenvector evolution.**  The strong adjacency is
`A_G ⊗ I + I ⊗ A_H + A_G ⊗ₖ A_H`, so a product `x ⊗ y` of eigenvectors evolves
by the phase `exp(-iτ·(λ+μ+λμ))`. -/
theorem strongProduct_evolve_eigenvector
    (G : WeightedGraph V) (H : WeightedGraph W)
    {x : V → ℂ} {y : W → ℂ} {lam mu : ℂ}
    (hx : G.adj.mulVec x = lam • x) (hy : H.adj.mulVec y = mu • y) (τ : ℝ) :
    Matrix.mulVec ((WeightedGraph.strongProduct G H).evolve τ) (WeightedGraph.tensorVec x y)
      = (Complex.exp (-(Complex.I * (τ : ℂ)) * (lam + mu + lam * mu)))
        • WeightedGraph.tensorVec x y := by
  classical
  let := Matrix.linftyOpNormedRing (n := V × W) (α := ℂ)
  let := Matrix.linftyOpNormedAlgebra (n := V × W) (R := ℂ) (α := ℂ)
  have heig : (WeightedGraph.strongProduct G H).adj.mulVec (WeightedGraph.tensorVec x y)
      = (lam + mu + lam * mu) • WeightedGraph.tensorVec x y :=
    WeightedGraph.strongProduct_mulVec G H hx hy
  have hgen : (-(Complex.I * (τ : ℂ)) • (WeightedGraph.strongProduct G H).adj).mulVec
      (WeightedGraph.tensorVec x y)
      = (-(Complex.I * (τ : ℂ)) * (lam + mu + lam * mu)) • WeightedGraph.tensorVec x y := by
    rw [Matrix.smul_mulVec, heig, smul_smul]
  unfold WeightedGraph.evolve
  exact exp_mulVec_eigen _ hgen

end BundlePSTCorollaries

/-! ## 4. Quotients of Cartesian products

The quotient of `G □ H` by the product of equitable partitions of `G` and `H`
is the Kronecker sum of the two quotients (Bachman–Tamon arXiv:1108.0339 §3;
Feder, Phys. Rev. Lett. 97 180502). -/

namespace BundleFederReduction

variable {V W : Type*}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The product of two equitable partitions, indexed by `I × J`. -/
noncomputable def productPartition
    (G : WeightedGraph V) (H : WeightedGraph W)
    (P : EquitablePartition G I) (P' : EquitablePartition H J) :
    EquitablePartition (GraphBundle.cartesianProduct G H) (I × J) where
  cells := fun ⟨v, w⟩ => (P.cells v, P'.cells w)
  uniform := by
    -- Block-diagonal independence: row sums into a `(i', j')`-cell split
    -- as the sum of row sums into `i'` on the `G` side and into `j'` on
    -- the `H` side, each of which depends only on the source cell by
    -- equitability of `P` and `P'`.
    rintro ⟨i', j'⟩ ⟨k', l'⟩ ⟨x, xw⟩ ⟨y, yw⟩ hx hy
    -- Unpack the cell equalities for the source vertices.
    obtain ⟨hxv, hxw⟩ := Prod.mk.injEq .. ▸ hx
    obtain ⟨hyv, hyw⟩ := Prod.mk.injEq .. ▸ hy
    -- Abbreviation for the cartesian-product adjacency.
    show (∑ z : V × W,
            if (P.cells z.1, P'.cells z.2) = (k', l') then
              ((if x = z.1 then H.adj xw z.2 else 0)
                + (if xw = z.2 then G.adj x z.1 else 0)) else 0)
        = (∑ z : V × W,
            if (P.cells z.1, P'.cells z.2) = (k', l') then
              ((if y = z.1 then H.adj yw z.2 else 0)
                + (if yw = z.2 then G.adj y z.1 else 0)) else 0)
    -- A pointwise rewrite turning the product-guard into a conjunction and
    -- distributing the `if` over the sum of the two coupling terms.
    have key : ∀ (a : V) (aw : W),
        (∑ z : V × W,
            if (P.cells z.1, P'.cells z.2) = (k', l') then
              ((if a = z.1 then H.adj aw z.2 else 0)
                + (if aw = z.2 then G.adj a z.1 else 0)) else 0)
        = (if P.cells a = k' then
              (∑ zw : W, if P'.cells zw = l' then H.adj aw zw else 0) else 0)
          + (if P'.cells aw = l' then
              (∑ z : V, if P.cells z = k' then G.adj a z else 0) else 0) := by
      intro a aw
      -- Expand the product sum into a double sum and distribute the guarded
      -- `if` over the two coupling terms.
      rw [Fintype.sum_prod_type]
      have hsplit : ∀ (zv : V) (zw : W),
          (if (P.cells zv, P'.cells zw) = (k', l') then
              ((if a = zv then H.adj aw zw else 0)
                + (if aw = zw then G.adj a zv else 0)) else 0)
          = (if (P.cells zv = k' ∧ P'.cells zw = l') then
                (if a = zv then H.adj aw zw else 0) else 0)
            + (if (P.cells zv = k' ∧ P'.cells zw = l') then
                (if aw = zw then G.adj a zv else 0) else 0) := by
        intro zv zw
        by_cases hc : (P.cells zv, P'.cells zw) = (k', l')
        · rw [ite_eq_left hc]
          rw [Prod.mk.injEq] at hc
          rw [ite_eq_left hc, ite_eq_left hc]
        · rw [ite_eq_right hc]
          have hc' : ¬ (P.cells zv = k' ∧ P'.cells zw = l') := by
            rw [← Prod.mk.injEq]; exact hc
          rw [ite_eq_right hc', ite_eq_right hc', add_zero]
      simp only [hsplit, Finset.sum_add_distrib]
      congr 1
      · -- The `H`-coupling term: nonzero only at `zv = a`.
        rw [Finset.sum_comm]
        by_cases ha : P.cells a = k'
        · rw [ite_eq_left ha]
          refine Finset.sum_congr rfl (fun zw _ => ?_)
          rw [Finset.sum_eq_single a]
          · by_cases hw : P'.cells zw = l' <;> simp [ha, hw]
          · intro b _ hba; rw [ite_eq_right (Ne.symm hba), ite_self]
          · intro hcon; exact absurd (Finset.mem_univ a) hcon
        · rw [ite_eq_right ha]
          refine Finset.sum_eq_zero (fun zw _ => ?_)
          refine Finset.sum_eq_zero (fun zv _ => ?_)
          by_cases hzv : P.cells zv = k'
          · -- `P.cells zv = k'` but `P.cells a ≠ k'` forces `a ≠ zv`, so the
            -- inner `if a = zv` vanishes.
            have hne : a ≠ zv := fun h => ha (h ▸ hzv)
            by_cases hw : P'.cells zw = l' <;> simp [hzv, hw, hne]
          · simp [hzv]
      · -- The `G`-coupling term: nonzero only at `zw = aw`.
        by_cases hw : P'.cells aw = l'
        · rw [ite_eq_left hw]
          refine Finset.sum_congr rfl (fun zv _ => ?_)
          rw [Finset.sum_eq_single aw]
          · by_cases ha : P.cells zv = k' <;> simp [ha, hw]
          · intro b _ hba; rw [ite_eq_right (Ne.symm hba), ite_self]
          · intro hcon; exact absurd (Finset.mem_univ aw) hcon
        · rw [ite_eq_right hw]
          refine Finset.sum_eq_zero (fun zv _ => ?_)
          refine Finset.sum_eq_zero (fun zw _ => ?_)
          by_cases hzw : P'.cells zw = l'
          · -- `P'.cells zw = l'` but `P'.cells aw ≠ l'` forces `aw ≠ zw`.
            have hne : aw ≠ zw := fun h => hw (h ▸ hzw)
            by_cases ha : P.cells zv = k' <;> simp [ha, hzw, hne]
          · simp [hzw]
    rw [key x xw, key y yw]
    -- Rewrite all source-cell labels to the common cell indices `i', j'`.
    rw [hxv, hyv, hxw, hyw]
    congr 1
    · -- `H`-side: depends only on the source `H`-cell `j' = P'.cells xw`.
      by_cases h : i' = k'
      · rw [ite_eq_left h, ite_eq_left h]
        exact P'.uniform j' l' xw yw hxw hyw
      · rw [ite_eq_right h, ite_eq_right h]
    · -- `G`-side: depends only on the source `G`-cell `i' = P.cells x`.
      by_cases h : j' = l'
      · rw [ite_eq_left h, ite_eq_left h]
        exact P.uniform i' k' x y hxv hyv
      · rw [ite_eq_right h, ite_eq_right h]

/-- The quotient of the Cartesian product by `productPartition P P'` is the
Kronecker sum of the factor quotients:
`Q_{(i,j),(i',j')} = Q^P_{i i'} δ_{j j'} + δ_{i i'} Q^{P'}_{j j'}`. -/
theorem cartesianProduct_quotient_naturality
    (G : WeightedGraph V) (H : WeightedGraph W)
    (P : EquitablePartition G I) (P' : EquitablePartition H J)
    (hne : ∀ (i : I) (j : J), ∃ v : V, ∃ w : W, P.cells v = i ∧ P'.cells w = j)
    (i i' : I) (j j' : J) :
    (productPartition G H P P').quotient (i, j) (i', j')
      = P.quotient i i' * (if j = j' then 1 else 0)
        + (if i = i' then 1 else 0) * P'.quotient j j' := by
  classical
  obtain ⟨v, w, hv, hw⟩ := hne i j
  -- `(P×P').quotient (i,j) (i',j') = branching of (v,w) into cell (i',j')`.
  have hcell : (productPartition G H P P').cells (v, w) = (i, j) := by
    show (P.cells v, P'.cells w) = (i, j); rw [hv, hw]
  rw [EquitablePartition.quotient_apply (productPartition G H P P') (i, j) (i', j') (v, w) hcell]
  -- Unfold `branching`: row sum of the cartesian adjacency from `(v,w)` into the
  -- `(i',j')`-cell, which splits into the `G`-branching·δ + δ·`H`-branching.
  show (∑ z : V × W, if (productPartition G H P P').cells z = (i', j')
        then (GraphBundle.cartesianProduct G H).adj (v, w) z else 0)
      = P.quotient i i' * (if j = j' then 1 else 0)
        + (if i = i' then 1 else 0) * P'.quotient j j'
  -- The cartesian adjacency `(v,w)→(zv,zw)` is
  -- `δ_{v,zv} H.adj w zw + δ_{w,zw} G.adj v zv`.
  rw [Fintype.sum_prod_type]
  -- Split the indicator + the two coupling terms.
  have hsplit : ∀ (zv : V) (zw : W),
      (if (productPartition G H P P').cells (zv, zw) = (i', j')
        then (GraphBundle.cartesianProduct G H).adj (v, w) (zv, zw) else 0)
      = (if (P.cells zv = i' ∧ P'.cells zw = j')
          then (if v = zv then H.adj w zw else 0) else 0)
        + (if (P.cells zv = i' ∧ P'.cells zw = j')
          then (if w = zw then G.adj v zv else 0) else 0) := by
    intro zv zw
    have hpc : (productPartition G H P P').cells (zv, zw) = (P.cells zv, P'.cells zw) := rfl
    rw [hpc]
    by_cases hc : (P.cells zv, P'.cells zw) = (i', j')
    · rw [ite_eq_left hc]
      rw [Prod.mk.injEq] at hc
      rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc]
      have hc' : ¬ (P.cells zv = i' ∧ P'.cells zw = j') := by rw [← Prod.mk.injEq]; exact hc
      rw [ite_eq_right hc', ite_eq_right hc', add_zero]
  simp only [hsplit, Finset.sum_add_distrib]
  -- The H-coupling term (proved first) matches the `δ_{ii'}·P'.quotient` summand,
  -- the G-coupling term the `P.quotient·δ_{jj'}` summand; reorder the RHS to match.
  conv_rhs => rw [add_comm]
  congr 1
  · -- `H`-coupling term: only `zv = v` survives, leaving `δ_{i=i'} · H-branching`.
    rw [Finset.sum_comm]
    by_cases hi : i = i'
    · -- `P.cells v = i = i'`, so the `zv = v` term contributes the `H`-branching
      -- into cell `j'`; that branching = `P'.quotient j j'`.
      rw [ite_eq_left hi, one_mul]
      have hbranch : (∑ zw : W, if P'.cells zw = j' then H.adj w zw else 0)
          = P'.quotient j j' := (EquitablePartition.quotient_apply P' j j' w hw).symm
      rw [← hbranch]
      refine Finset.sum_congr rfl (fun zw _ => ?_)
      rw [Finset.sum_eq_single v]
      · rw [hv, ite_eq_left rfl]
        by_cases hzw : P'.cells zw = j' <;> simp [hzw, hi]
      · intro b _ hb
        by_cases hbi : P.cells b = i'
        · by_cases hzw : P'.cells zw = j' <;> simp [hbi, hzw, Ne.symm hb]
        · simp [hbi]
      · intro hcon; exact absurd (Finset.mem_univ v) hcon
    · -- `i ≠ i'`: `P.cells v = i ≠ i'`, so the `zv = v` term's guard fails; all 0.
      rw [ite_eq_right hi, zero_mul]
      refine Finset.sum_eq_zero (fun zw _ => ?_)
      refine Finset.sum_eq_zero (fun zv _ => ?_)
      by_cases hzv : P.cells zv = i'
      · have hne' : v ≠ zv := by rintro rfl; exact hi (hv ▸ hzv)
        by_cases hzw : P'.cells zw = j' <;> simp [hzv, hzw, hne']
      · simp [hzv]
  · -- `G`-coupling term: only `zw = w` survives, leaving `δ_{j=j'} · G-branching`.
    by_cases hj : j = j'
    · rw [ite_eq_left hj, mul_one]
      have hbranch : (∑ zv : V, if P.cells zv = i' then G.adj v zv else 0)
          = P.quotient i i' := (EquitablePartition.quotient_apply P i i' v hv).symm
      rw [← hbranch]
      refine Finset.sum_congr rfl (fun zv _ => ?_)
      rw [Finset.sum_eq_single w]
      · rw [hw, ite_eq_left rfl]
        by_cases hzv : P.cells zv = i' <;> simp [hzv, hj]
      · intro b _ hb
        by_cases hbj : P'.cells b = j'
        · by_cases hzv : P.cells zv = i' <;> simp [hbj, hzv, Ne.symm hb]
        · simp [hbj]
      · intro hcon; exact absurd (Finset.mem_univ w) hcon
    · rw [ite_eq_right hj, mul_zero]
      refine Finset.sum_eq_zero (fun zv _ => ?_)
      refine Finset.sum_eq_zero (fun zw _ => ?_)
      by_cases hzw : P'.cells zw = j'
      · have hne' : w ≠ zw := by rintro rfl; exact hj (hw ▸ hzw)
        by_cases hzv : P.cells zv = i' <;> simp [hzv, hzw, hne']
      · simp [hzw]

end BundleFederReduction

end Graphplay
