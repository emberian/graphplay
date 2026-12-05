/-
# Graphplay.StdLib.Feder

**Many-particle quantum walks on tuple space: Feder's bosonic and fermionic
state-transfer lifts.**

`k` non-interacting particles hopping on a host graph `G` evolve on the tuple
space `Fin k → V` under the Kronecker sum `∑ᵢ 1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1` of `k` copies of
the host adjacency (`bosonicAdj`).  This operator commutes with relabelling the
particles, so it preserves both the symmetric (bosonic) and the antisymmetric
(fermionic) wavefunctions; the two statistics are the two sectors of the same
walk.

* `evolve_bosonicWalk_apply`: the propagator is the `k`-fold Kronecker power of
  the single-particle propagator, `U_k(τ) x y = ∏ᵢ U(τ) (x i) (y i)`.
* `feder_bosonic_pst_lift`: single-particle PST `u → v` lifts to PST between the
  all-`u` and all-`v` configurations at the same time.
* `evolve_antisymmetrized`: the antisymmetrised amplitude between tuples `x` and
  `y` is the determinant `det [U(τ) (x i) (y j)]`.
* `feder_fermionic_pst_lift`: if every `x i` has PST to `y i` at a common time
  and the `y i` are distinct, the Slater-determinant amplitude has modulus one.
* `bosonicWalk_isPST_of_forall`, `bosonicWalk_isUniformMixing`: PST between
  product configurations and uniform mixing lift from one particle to `k`.
* `EquitablePartition.tuplePower`: an equitable partition of `G` induces the
  product equitable partition of the tuple-space walk.

References:

  * D. M. Feder, "Perfect quantum state transfer with bosons",
    *Phys. Rev. Lett.* **97**, 180502 (2006).
  * Ge, Greenberg, Perez, Tamon, "Perfect state transfer, graph products and
    equitable partitions" (arXiv:1009.1340).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.GroupTheory.Perm.Sign
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.Equitable
import Graphplay.Mixing
import Graphplay.Product.PST
import Graphplay.StdLib.HypercubeProduct
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open scoped Matrix
open NormedSpace

universe u v

namespace Graphplay

namespace Feder

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## 1.  The `k`-particle configuration space and the single-move relation -/

/-- The **`k`-particle (tuple) configuration space**: an ordered `k`-tuple of
vertices. -/
abbrev Config (V : Type u) (k : ℕ) : Type u := Fin k → V

/-- The set of coordinates at which two configurations differ. -/
def diffSet (x y : Config V k) : Finset (Fin k) :=
  Finset.univ.filter (fun i => x i ≠ y i)

/-- A **single move** at coordinate `i`: `x` and `y` agree on every coordinate
other than `i` and differ at `i`. -/
def OneMove (x y : Config V k) (i : Fin k) : Prop :=
  (∀ j, j ≠ i → x j = y j) ∧ x i ≠ y i

omit [Fintype V] in
instance (x y : Config V k) (i : Fin k) :
    Decidable (OneMove x y i) := by
  unfold OneMove; infer_instance

/-- The host hop amplitude carried by a single move at coordinate `i`:
`G.adj (x i) (y i)`. -/
noncomputable def moveAmpl (G : WeightedGraph V) (x y : Config V k) (i : Fin k) : ℂ :=
  G.adj (x i) (y i)

/-! ## 2.  The `k`-particle adjacency on tuple space -/

/-- The **`k`-particle adjacency matrix** on the tuple configuration space, the
Kronecker sum of `k` copies of `G.adj`.  The matrix element between
configurations `x` and `y` is the sum, over coordinates `i` realising a single
move `x →ᵢ y`, of the host amplitude `G.adj (x i) (y i)`; it vanishes when the
tuples differ in two or more coordinates. -/
noncomputable def bosonicAdj (G : WeightedGraph V) (k : ℕ) :
    Matrix (Config V k) (Config V k) ℂ :=
  fun x y => ∑ i : Fin k, if OneMove x y i then moveAmpl G x y i else 0

/-- **Bosonic `k`-particle adjacency is Hermitian.**  A single move `x →ᵢ y`
is reversed by the single move `y →ᵢ x` at the same coordinate, and the host
amplitude is conjugate-symmetric (`star (G.adj a b) = G.adj b a`). -/
theorem bosonicAdj_isHermitian (G : WeightedGraph V) (k : ℕ) :
    (bosonicAdj G k).IsHermitian := by
  refine Matrix.IsHermitian.ext ?_
  intro x y
  show star (bosonicAdj G k y x) = bosonicAdj G k x y
  unfold bosonicAdj moveAmpl
  rw [star_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : OneMove y x i
  · have h' : OneMove x y i :=
      ⟨fun j hj => (h.1 j hj).symm, fun hc => h.2 hc.symm⟩
    rw [ite_eq_left h, ite_eq_left h']
    exact G.herm.apply (x i) (y i)
  · have h' : ¬ OneMove x y i := by
      intro hc; exact h ⟨fun j hj => (hc.1 j hj).symm, fun he => hc.2 he.symm⟩
    rw [ite_eq_right h, ite_eq_right h', star_zero]

/-- The bosonic `k`-particle adjacency is **loopless**: the diagonal vanishes,
because a single move requires `x i ≠ y i` at the moving coordinate, which is
impossible when `y = x`. -/
theorem bosonicAdj_loopless (G : WeightedGraph V) (k : ℕ) (x : Config V k) :
    bosonicAdj G k x x = 0 := by
  unfold bosonicAdj
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have : ¬ OneMove x x i := fun h => h.2 rfl
  rw [ite_eq_right this]

/-- The `k`-particle walk as a `WeightedGraph` on the tuple configuration
space. -/
noncomputable def bosonicWalk (G : WeightedGraph V) (k : ℕ) :
    WeightedGraph (Config V k) where
  adj := bosonicAdj G k
  herm := bosonicAdj_isHermitian G k
  loopless := bosonicAdj_loopless G k

/-! ## 3.  Symmetric and antisymmetric wavefunctions -/

/-- The diagonal action of `Equiv.Perm (Fin k)` on configurations: `(π · x) =
x ∘ π`.  Relabelling the particles. -/
def permConfig (π : Equiv.Perm (Fin k)) (x : Config V k) : Config V k :=
  fun i => x (π i)

/-- A configuration wavefunction `ψ : Config V k → ℂ` is **symmetric** (bosonic)
if it is invariant under every particle relabelling. -/
def IsSymmetric (k : ℕ) (ψ : Config V k → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (x : Config V k), ψ (permConfig π x) = ψ x

/-- A configuration wavefunction `ψ : Config V k → ℂ` is **antisymmetric**
(fermionic) if relabelling by `π` multiplies it by `Equiv.Perm.sign π`. -/
def IsAntisymmetric (k : ℕ) (ψ : Config V k → ℂ) : Prop :=
  ∀ (π : Equiv.Perm (Fin k)) (x : Config V k),
    ψ (permConfig π x) = (Equiv.Perm.sign π : ℂ) * ψ x

omit [Fintype V] [DecidableEq V] in
/-- `permConfig` is a (left-)action up to the group multiplication on `Perm`:
`permConfig π (permConfig σ x) = permConfig (σ * π) x`. -/
theorem permConfig_permConfig (π σ : Equiv.Perm (Fin k)) (x : Config V k) :
    permConfig π (permConfig σ x) = permConfig (σ * π) x := by
  funext i; rfl

/-- `permConfig π` as an equivalence on the configuration space, with inverse
`permConfig π⁻¹`.  This is the reindexing bijection of the matrix-vector sum. -/
def permConfigEquiv (π : Equiv.Perm (Fin k)) : Config V k ≃ Config V k where
  toFun := permConfig π
  invFun := permConfig π⁻¹
  left_inv x := by
    rw [permConfig_permConfig, mul_inv_cancel]; rfl
  right_inv x := by
    rw [permConfig_permConfig, inv_mul_cancel]; rfl

omit [Fintype V] [DecidableEq V] in
/-- **`OneMove` is `permConfig`-equivariant.**  Relabelling both configurations
by `π` carries the move at coordinate `π i` to the move at coordinate `i`. -/
theorem oneMove_permConfig (π : Equiv.Perm (Fin k))
    (x y : Config V k) (i : Fin k) :
    OneMove (permConfig π x) (permConfig π y) i ↔ OneMove x y (π i) := by
  unfold OneMove permConfig
  constructor
  · rintro ⟨hagree, hne⟩
    refine ⟨fun j hj => ?_, hne⟩
    -- write `j = π (π⁻¹ j)`, with `π⁻¹ j ≠ i`
    have : π⁻¹ j ≠ i := fun e => hj (by rw [← e]; simp)
    have hh := hagree (π⁻¹ j) this
    have he : π (π⁻¹ j) = j := by simp
    rwa [he] at hh
  · rintro ⟨hagree, hne⟩
    refine ⟨fun j hj => hagree (π j) (fun e => hj (π.injective e)), hne⟩

/-- **The bosonic adjacency is `permConfig`-equivariant.**
`bosonicAdj G k (permConfig π x) (permConfig π y) = bosonicAdj G k x y`. -/
theorem bosonicAdj_permConfig (G : WeightedGraph V) (k : ℕ)
    (π : Equiv.Perm (Fin k)) (x y : Config V k) :
    bosonicAdj G k (permConfig π x) (permConfig π y) = bosonicAdj G k x y := by
  unfold bosonicAdj moveAmpl
  rw [← Equiv.sum_comp π (fun i => if OneMove x y i then G.adj (x i) (y i) else 0)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  show (if OneMove (permConfig π x) (permConfig π y) i
          then G.adj ((permConfig π x) i) ((permConfig π y) i) else 0)
      = (if OneMove x y (π i) then G.adj (x (π i)) (y (π i)) else 0)
  rw [if_congr (oneMove_permConfig π x y i) rfl rfl]
  rfl

/-- **The walk preserves the symmetric subspace.**  If `ψ` is symmetric then so
is `(bosonicAdj G k) *ᵥ ψ`: the bosonic sector is invariant. -/
theorem bosonic_preserves_symmetric (G : WeightedGraph V) (k : ℕ)
    (ψ : Config V k → ℂ) (hψ : IsSymmetric k ψ) :
    IsSymmetric k ((bosonicAdj G k).mulVec ψ) := by
  intro π x
  -- The hop matrix is `permConfig`-equivariant and `ψ` is invariant, so the
  -- matrix-vector product is again invariant after reindexing the sum by `π`.
  simp only [Matrix.mulVec, dotProduct]
  rw [← (permConfigEquiv π).sum_comp
    (fun y => bosonicAdj G k (permConfig π x) y * ψ y)]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show bosonicAdj G k (permConfig π x) (permConfig π y) * ψ (permConfig π y)
      = bosonicAdj G k x y * ψ y
  rw [bosonicAdj_permConfig G k π x y, hψ π y]

/-- **The walk preserves the antisymmetric subspace.**  If `ψ` is antisymmetric
then so is `(bosonicAdj G k) *ᵥ ψ`: the fermionic sector is invariant. -/
theorem bosonic_preserves_antisymmetric (G : WeightedGraph V) (k : ℕ)
    (ψ : Config V k → ℂ) (hψ : IsAntisymmetric k ψ) :
    IsAntisymmetric k ((bosonicAdj G k).mulVec ψ) := by
  intro π x
  simp only [Matrix.mulVec, dotProduct]
  rw [← (permConfigEquiv π).sum_comp
    (fun y => bosonicAdj G k (permConfig π x) y * ψ y), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  show bosonicAdj G k (permConfig π x) (permConfig π y) * ψ (permConfig π y)
      = (Equiv.Perm.sign π : ℂ) * (bosonicAdj G k x y * ψ y)
  rw [bosonicAdj_permConfig G k π x y, hψ π y]
  ring

/-- The diagonal configuration `diagConfig v = (v, v, …, v)`: all `k` particles
on the same vertex `v`. -/
def diagConfig (k : ℕ) (v : V) : Config V k := fun _ => v

/-! ### The tuple-space propagator is the `k`-fold Kronecker power

On the tuple space `Fin k → V` the bosonic hop matrix is the Kronecker sum
`∑ᵢ 1 ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ 1` of `k` commuting copies of the host adjacency: a move at
coordinate `i` fixes every other coordinate, and looplessness of `G` makes the
side condition `x i ≠ y i` automatic.  Peeling off the first particle
identifies `bosonicWalk G (k + 1)` with the Cartesian product
`G □ bosonicWalk G k`, so the propagator factors entrywise as
`∏ᵢ U(τ) (x i) (y i)`.  On diagonal configurations this is the `k`-th power of
the single-particle amplitude, which is Feder's bosonic lift; antisymmetrising
over particle relabellings gives a determinant, which is the fermionic lift. -/

/-- **First-particle decomposition of the bosonic adjacency**: a hop either
moves particle `0` and fixes the rest, or fixes particle `0` and is a hop of
the remaining `k` particles. -/
theorem bosonicAdj_succ (G : WeightedGraph V) (k : ℕ) (x y : Config V (k + 1)) :
    bosonicAdj G (k + 1) x y =
      (if Fin.tail x = Fin.tail y then G.adj (x 0) (y 0) else 0)
        + (if x 0 = y 0 then bosonicAdj G k (Fin.tail x) (Fin.tail y) else 0) := by
  unfold bosonicAdj moveAmpl
  rw [Fin.sum_univ_succ]
  congr 1
  · by_cases ht : Fin.tail x = Fin.tail y
    · rw [ite_eq_left ht]
      by_cases h0 : x 0 = y 0
      · have hno : ¬ OneMove x y 0 := fun h => h.2 h0
        rw [ite_eq_right hno, h0, G.loopless]
      · have hmove : OneMove x y 0 := by
          refine ⟨fun j hj => ?_, h0⟩
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
          exact congrFun ht j'
        rw [ite_eq_left hmove]
    · have hno : ¬ OneMove x y 0 := fun h =>
        ht (funext fun j => h.1 j.succ (Fin.succ_ne_zero j))
      rw [ite_eq_right hno, ite_eq_right ht]
  · by_cases h0 : x 0 = y 0
    · rw [ite_eq_left h0]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hiff : OneMove x y i.succ ↔ OneMove (Fin.tail x) (Fin.tail y) i := by
        constructor
        · rintro ⟨hagree, hne⟩
          exact ⟨fun j hj => hagree j.succ (fun e => hj (Fin.succ_injective _ e)), hne⟩
        · rintro ⟨hagree, hne⟩
          refine ⟨fun j hj => ?_, hne⟩
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
          · exact h0
          · exact hagree j' (fun e => hj (congrArg Fin.succ e))
      rw [if_congr hiff rfl rfl]
      rfl
    · rw [ite_eq_right h0]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hno : ¬ OneMove x y i.succ := fun h =>
        h0 (h.1 0 (Fin.succ_ne_zero i).symm)
      rw [ite_eq_right hno]

/-- Splitting a `(k + 1)`-particle configuration into its first particle and
the remaining `k`-particle configuration. -/
def headTailEquiv (V : Type u) (k : ℕ) : Config V (k + 1) ≃ V × Config V k where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv p := by ext : 1 <;> simp

/-- Under `headTailEquiv`, the `(k + 1)`-boson walk is the Cartesian product of
the host with the `k`-boson walk. -/
theorem bosonicWalk_succ_adj (G : WeightedGraph V) (k : ℕ) :
    (bosonicWalk G (k + 1)).adj =
      (WeightedGraph.cartesianProduct G (bosonicWalk G k)).adj.submatrix
        (headTailEquiv V k) (headTailEquiv V k) := by
  ext x y
  rw [Matrix.submatrix_apply, WeightedGraph.cartesianProduct_adj]
  exact bosonicAdj_succ G k x y

section Propagator

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The matrix exponential commutes with relabelling the index type along an
equivalence. -/
private theorem exp_submatrix_equiv {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (A : Matrix β β ℂ) :
    NormedSpace.exp (A.submatrix e e) = (NormedSpace.exp A).submatrix e e := by
  let E := Matrix.reindexAlgEquiv ℂ ℂ e.symm
  have hcont : Continuous (E.toAlgHom : Matrix β β ℂ → Matrix α α ℂ) :=
    E.toLinearMap.continuous_of_finiteDimensional
  have hm := map_exp E.toAlgHom hcont A
  change (NormedSpace.exp A).submatrix e e = NormedSpace.exp (A.submatrix e e) at hm
  exact hm.symm

/-- **The bosonic tuple-space propagator is the `k`-fold Kronecker power of the
single-particle propagator**: the amplitude between configurations `x` and `y`
is the product over particles of the single-particle amplitudes. -/
theorem evolve_bosonicWalk_apply (G : WeightedGraph V) (k : ℕ) (τ : ℝ)
    (x y : Config V k) :
    (bosonicWalk G k).evolve τ x y = ∏ i, G.evolve τ (x i) (y i) := by
  induction k with
  | zero =>
    have hadj : (bosonicWalk G 0).adj = 0 := by
      ext a b
      show bosonicAdj G 0 a b = 0
      simp [bosonicAdj]
    have hev : (bosonicWalk G 0).evolve τ = 1 := by
      unfold WeightedGraph.evolve
      rw [hadj, smul_zero, NormedSpace.exp_zero]
    rw [hev, Subsingleton.elim x y, Matrix.one_apply_eq, Finset.univ_eq_empty,
      Finset.prod_empty]
  | succ k ih =>
    have hev : (bosonicWalk G (k + 1)).evolve τ =
        ((WeightedGraph.cartesianProduct G (bosonicWalk G k)).evolve τ).submatrix
          (headTailEquiv V k) (headTailEquiv V k) := by
      unfold WeightedGraph.evolve
      rw [bosonicWalk_succ_adj, ← exp_submatrix_equiv]
      rfl
    rw [hev, Matrix.submatrix_apply]
    show (WeightedGraph.cartesianProduct G (bosonicWalk G k)).evolve τ
        (x 0, Fin.tail x) (y 0, Fin.tail y) = _
    rw [WeightedGraph.evolve_cartesianProduct_apply, ih, Fin.prod_univ_succ]
    rfl

/-- On diagonal configurations the `k`-boson amplitude is the `k`-th power of
the single-particle amplitude. -/
theorem evolve_bosonicWalk_diagConfig (G : WeightedGraph V) (k : ℕ) (τ : ℝ) (u v : V) :
    (bosonicWalk G k).evolve τ (diagConfig k u) (diagConfig k v) = (G.evolve τ u v) ^ k := by
  rw [evolve_bosonicWalk_apply]
  simp [diagConfig]

end Propagator

/-- **Feder's theorem (bosonic).**  If the single-particle host `G` has PST from
`u` to `v` at time `τ`, then the `k`-particle walk has PST from the all-`u`
configuration to the all-`v` configuration at the same time `τ`: the amplitude is the `k`-th power of the single-particle amplitude
(`evolve_bosonicWalk_diagConfig`), still of modulus one.

Reference: D. M. Feder, *Phys. Rev. Lett.* **97**, 180502 (2006);
Ge, Greenberg, Perez, Tamon (arXiv:1009.1340). -/
theorem feder_bosonic_pst_lift
    (G : WeightedGraph V) (k : ℕ) (u v : V) (τ : ℝ)
    (hPST : IsPST G u v τ) :
    IsPST (bosonicWalk G k) (diagConfig k u) (diagConfig k v) τ := by
  unfold IsPST at hPST ⊢
  rw [evolve_bosonicWalk_diagConfig, norm_pow, hPST, one_pow]

/-! ## 4.  The fermionic sector: Slater determinants -/

/-- **The antisymmetrised amplitude is a determinant.**  Summing the tuple-space
propagator over particle relabellings of the source, weighted by the sign, gives
the determinant of the single-particle amplitudes.  Up to the normalisation this
is the amplitude between the Slater determinants on `x` and on `y`. -/
theorem evolve_antisymmetrized (G : WeightedGraph V) (k : ℕ) (τ : ℝ)
    (x y : Config V k) :
    ∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign π : ℤ) : ℂ) * (bosonicWalk G k).evolve τ (permConfig π x) y
      = Matrix.det (Matrix.of fun i j => G.evolve τ (x i) (y j)) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl (fun π _ => ?_)
  rw [evolve_bosonicWalk_apply]
  rfl

/-- A row of the propagator carrying perfect state transfer to `v` vanishes at
every other vertex: the row has unit norm. -/
theorem evolve_eq_zero_of_isPST (G : WeightedGraph V) {u v w : V} {τ : ℝ}
    (h : IsPST G u v τ) (hw : w ≠ v) : G.evolve τ u w = 0 := by
  have h1 := congrFun (congrFun (G.evolve_unitary' τ) u) u
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj'] at h1
  have h2 : ∑ z, ‖G.evolve τ u z‖ ^ 2 = 1 := by exact_mod_cast h1
  have hsplit : ‖G.evolve τ u v‖ ^ 2 + ∑ z ∈ Finset.univ.erase v, ‖G.evolve τ u z‖ ^ 2
      = ∑ z, ‖G.evolve τ u z‖ ^ 2 :=
    Finset.add_sum_erase Finset.univ (fun z => ‖G.evolve τ u z‖ ^ 2) (Finset.mem_univ v)
  have hle : ‖G.evolve τ u w‖ ^ 2 ≤ ∑ z ∈ Finset.univ.erase v, ‖G.evolve τ u z‖ ^ 2 :=
    Finset.single_le_sum (f := fun z => ‖G.evolve τ u z‖ ^ 2) (fun z _ => sq_nonneg _)
      (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩)
  have hv : ‖G.evolve τ u v‖ ^ 2 = 1 := by
    unfold IsPST at h
    rw [h, one_pow]
  have hz : ‖G.evolve τ u w‖ ^ 2 ≤ 0 := by linarith
  have hn : ‖G.evolve τ u w‖ = 0 := by nlinarith [norm_nonneg (G.evolve τ u w)]
  exact norm_eq_zero.mp hn

/-- **Feder's theorem (fermionic).**  If the host has PST from `x i` to `y i` at
a common time `τ` for every particle `i`, and the targets `y i` are distinct,
then the antisymmetrised `k`-particle amplitude from `x` to `y` has modulus one:
the Slater determinant on `x` is transferred perfectly to the Slater determinant
on `y`. -/
theorem feder_fermionic_pst_lift (G : WeightedGraph V) (k : ℕ) (x y : Config V k)
    (τ : ℝ) (hy : Function.Injective y) (hPST : ∀ i, IsPST G (x i) (y i) τ) :
    ‖∑ π : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign π : ℤ) : ℂ)
          * (bosonicWalk G k).evolve τ (permConfig π x) y‖ = 1 := by
  rw [evolve_antisymmetrized]
  have hdiag : (Matrix.of fun i j => G.evolve τ (x i) (y j))
      = Matrix.diagonal (fun i => G.evolve τ (x i) (y i)) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact evolve_eq_zero_of_isPST G (hPST i) (fun e => hij (hy e).symm)
  rw [hdiag, Matrix.det_diagonal, norm_prod]
  exact Finset.prod_eq_one (fun i _ => hPST i)

/-- Two fermions on the single edge `K₂`: at `τ = π/2` the two particles swap
ends, and the Slater determinant on `(0, 1)` is carried to the one on `(1, 0)`
with amplitude of modulus one. -/
example :
    ‖∑ π : Equiv.Perm (Fin 2),
        ((Equiv.Perm.sign π : ℤ) : ℂ)
          * (bosonicWalk StdLib.HypercubeProduct.K2 2).evolve (Real.pi / 2)
              (permConfig π ![0, 1]) ![1, 0]‖ = 1 := by
  refine feder_fermionic_pst_lift StdLib.HypercubeProduct.K2 2 ![0, 1] ![1, 0]
    (Real.pi / 2) (by decide) (fun i => ?_)
  fin_cases i
  · exact StdLib.HypercubeProduct.isPST_K2
  · exact StdLib.HypercubeProduct.isPST_K2_symm

/-- Three bosons on `K₂` move together from `0` to `1` at `τ = π/2`. -/
example :
    IsPST (bosonicWalk StdLib.HypercubeProduct.K2 3) (diagConfig 3 0) (diagConfig 3 1)
      (Real.pi / 2) :=
  feder_bosonic_pst_lift _ 3 0 1 _ StdLib.HypercubeProduct.isPST_K2

/-! ## 5.  Product configurations: state transfer, uniform mixing, equitable partitions -/

/-- **Product PST.**  If particle `i` has single-particle PST from `x i` to
`y i` at a common time `τ`, the tuple-space walk has PST from `x` to `y`. -/
theorem bosonicWalk_isPST_of_forall (G : WeightedGraph V) (k : ℕ) (x y : Config V k)
    (τ : ℝ) (h : ∀ i, IsPST G (x i) (y i) τ) : IsPST (bosonicWalk G k) x y τ := by
  unfold IsPST at h ⊢
  rw [evolve_bosonicWalk_apply, norm_prod]
  exact Finset.prod_eq_one (fun i _ => h i)

/-- **Uniform mixing lifts to the tuple-space walk** at the same time: every
squared amplitude is `(1/|V|)^k = 1/|V|^k`. -/
theorem bosonicWalk_isUniformMixing (G : WeightedGraph V) (k : ℕ) (τ : ℝ)
    (h : IsUniformMixing G τ) : IsUniformMixing (bosonicWalk G k) τ := by
  intro x y
  show ‖(bosonicWalk G k).evolve τ x y‖ ^ 2 = 1 / (Fintype.card (Fin k → V) : ℝ)
  rw [evolve_bosonicWalk_apply, norm_prod, ← Finset.prod_pow]
  have hk : ∀ i, ‖G.evolve τ (x i) (y i)‖ ^ 2 = 1 / (Fintype.card V : ℝ) :=
    fun i => h (x i) (y i)
  rw [Finset.prod_congr rfl (fun i _ => hk i), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, div_pow, one_pow, Nat.cast_pow]

/-- The tuple-space adjacency as a sum over the moving particle with the other
coordinates frozen.  Looplessness of `G` makes the side condition `x i ≠ z i` of
`OneMove` redundant. -/
theorem bosonicAdj_eq_sum_frozen (G : WeightedGraph V) (k : ℕ) (x z : Config V k) :
    bosonicAdj G k x z
      = ∑ i : Fin k, if (∀ j ≠ i, x j = z j) then G.adj (x i) (z i) else 0 := by
  unfold bosonicAdj moveAmpl
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases h : ∀ j ≠ i, x j = z j
  · rw [ite_eq_left h]
    by_cases hi : x i = z i
    · have hno : ¬ OneMove x z i := fun hm => hm.2 hi
      rw [ite_eq_right hno, hi, G.loopless]
    · have hyes : OneMove x z i := ⟨h, hi⟩
      rw [ite_eq_left hyes]
  · have hno : ¬ OneMove x z i := fun hm => h hm.1
    rw [ite_eq_right h, ite_eq_right hno]

variable {G : WeightedGraph V} {I : Type v} [Fintype I] [DecidableEq I]

/-- **Branching factorization.**  The branching number of the tuple-space walk
from a configuration `x` into the product cell `d : Fin N → I` is the sum, over
the moving particle `k`, of the single-particle branching number
`P.branching (d k) (x k)`, counted when the frozen particles already sit in the
cells prescribed by `d`. -/
theorem bosonicAdj_branching_factor
    (P : EquitablePartition G I) (N : ℕ) (d : Fin N → I) (x : Fin N → V) :
    (∑ z : Fin N → V, (if P.cells ∘ z = d then bosonicAdj G N x z else 0))
    = ∑ k : Fin N,
        (if (∀ i ≠ k, P.cells (x i) = d i) then P.branching (d k) (x k) else 0) := by
  classical
  -- Unfold the matrix entry and push the cell indicator `[P∘z = d]` into the
  -- `k`-sum, then swap the `z`-sum past the `k`-sum.
  have hstep1 :
      (∑ z : Fin N → V,
        (if P.cells ∘ z = d then bosonicAdj G N x z else 0))
      = ∑ k : Fin N, ∑ z : Fin N → V,
          (if P.cells ∘ z = d then
            (if (∀ i ≠ k, x i = z i) then G.adj (x k) (z k) else 0) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [bosonicAdj_eq_sum_frozen]
    by_cases hp : P.cells ∘ z = d
    · rw [ite_eq_left hp]
      exact Finset.sum_congr rfl (fun k _ => (ite_eq_left hp).symm)
    · rw [ite_eq_right hp]
      exact (Finset.sum_eq_zero (fun k _ => ite_eq_right hp)).symm
  rw [hstep1]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  -- Per `k`: reindex the `z`-sum along the fiber `{z | ∀ i≠k, x i = z i}` (off the
  -- fiber the summand is 0) by `z ↦ z k`, identifying the cell constraint
  -- `P∘z = d` with `frozen-cells ∧ P(z k) = d k`.
  have hreindex :
      (∑ z : Fin N → V,
        if P.cells ∘ z = d then
          (if (∀ i ≠ k, x i = z i) then G.adj (x k) (z k) else 0) else 0)
      = ∑ w : V,
          if (∀ i ≠ k, P.cells (x i) = d i) ∧ P.cells w = d k
            then G.adj (x k) w else 0 := by
    rw [← Finset.sum_subset
          (Finset.filter_subset (fun z : Fin N → V => ∀ i ≠ k, x i = z i) Finset.univ)
          (by
            -- off-fiber summands vanish: the inner indicator is false there.
            intro z _ hz
            rw [Finset.mem_filter, not_and] at hz
            have hz' : ¬ (∀ i ≠ k, x i = z i) := hz (Finset.mem_univ _)
            rw [ite_eq_right hz', ite_self])]
    refine Finset.sum_nbij' (i := fun z => z k) (j := Function.update x k)
      ?_ ?_ ?_ ?_ ?_
    · intro z _; exact Finset.mem_univ _
    · intro w _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun i hi => ?_⟩
      rw [Function.update_of_ne hi]
    · intro z hz
      rw [Finset.mem_filter] at hz
      funext i
      by_cases hi : i = k
      · subst hi; rw [Function.update_self]
      · rw [Function.update_of_ne hi]; exact hz.2 i hi
    · intro w _; show Function.update x k w k = w; rw [Function.update_self]
    · -- summand agreement under `z ↦ z k`: `F z = G (z k)`, where the outer
      -- cell constraint `P∘z = d` matches `frozen-cells ∧ P(z k) = d k`.
      intro z hz
      rw [Finset.mem_filter] at hz
      by_cases hzd : P.cells ∘ z = d
      · rw [ite_eq_left hzd, ite_eq_left hz.2, ite_eq_left]
        refine ⟨fun i hi => ?_, ?_⟩
        · have hh := congrFun hzd i
          rw [Function.comp_apply] at hh
          rw [hz.2 i hi]; exact hh
        · have hh := congrFun hzd k; rwa [Function.comp_apply] at hh
      · rw [ite_eq_right hzd, ite_eq_right]
        rintro ⟨hfr, hk⟩
        apply hzd
        funext i
        by_cases hi : i = k
        · subst hi; rw [Function.comp_apply]; exact hk
        · rw [Function.comp_apply, ← hz.2 i hi]; exact hfr i hi
  rw [hreindex]
  -- Split off the frozen-cell indicator and recognise the branching sum.
  by_cases hfrozen : (∀ i ≠ k, P.cells (x i) = d i)
  · rw [ite_eq_left hfrozen]
    unfold EquitablePartition.branching
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases hw : P.cells w = d k
    · rw [ite_eq_left ⟨hfrozen, hw⟩, ite_eq_left hw]
    · rw [ite_eq_right (fun h => hw h.2), ite_eq_right hw]
  · rw [ite_eq_right hfrozen]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    rw [ite_eq_right (fun h => hfrozen h.1)]

end Feder

/-- **The product partition.**  An equitable partition `P` of `G` induces the
equitable partition `x ↦ P.cells ∘ x` of the `N`-particle tuple-space walk,
with cells indexed by `Fin N → I`. -/
def EquitablePartition.tuplePower {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (N : ℕ) :
    EquitablePartition (Feder.bosonicWalk G N) (Fin N → I) where
  cells := fun x => P.cells ∘ x
  uniform := by
    classical
    intro c d x y hx hy
    show (∑ z : Fin N → V, if P.cells ∘ z = d then Feder.bosonicAdj G N x z else 0)
        = ∑ z : Fin N → V, if P.cells ∘ z = d then Feder.bosonicAdj G N y z else 0
    rw [Feder.bosonicAdj_branching_factor P N d x,
        Feder.bosonicAdj_branching_factor P N d y]
    -- `P.cells ∘ x = c = P.cells ∘ y`, so `P.cells (x i) = P.cells (y i)` for all `i`.
    have hxy : (P.cells ∘ x : Fin N → I) = P.cells ∘ y := hx.trans hy.symm
    have hcell : ∀ i : Fin N, P.cells (x i) = P.cells (y i) := by
      intro i
      have := congrFun hxy i
      rwa [Function.comp_apply, Function.comp_apply] at this
    refine Finset.sum_congr rfl (fun k _ => ?_)
    -- The frozen-cell gate agrees (it only reads `P.cells (x i)`), and each
    -- single-particle branching agrees by single-particle equitability.
    have hgate : (∀ i ≠ k, P.cells (x i) = d i) ↔ (∀ i ≠ k, P.cells (y i) = d i) := by
      constructor <;> intro h i hi
      · rw [← hcell i]; exact h i hi
      · rw [hcell i]; exact h i hi
    have hbr : P.branching (d k) (x k) = P.branching (d k) (y k) :=
      P.branching_eq (P.cells (x k)) (d k) (x k) (y k) rfl (hcell k).symm
    by_cases hg : (∀ i ≠ k, P.cells (x i) = d i)
    · rw [ite_eq_left hg, ite_eq_left (hgate.mp hg), hbr]
    · rw [ite_eq_right hg, ite_eq_right (fun h => hg (hgate.mpr h))]

end Graphplay
