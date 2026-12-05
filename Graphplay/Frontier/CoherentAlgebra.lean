/-
# Coherent algebras, block algebras of partitions, and Bose–Mesner algebras

A *coherent algebra* (`Graphplay.IsCoherentAlgebra`) is a subspace of
`Matrix V V ℂ` containing `1` and the all-ones matrix `J` and closed under
conjugate transpose, matrix product and Schur (entrywise) product.

* §1: algebra of the Schur product.
* §2: `span {1, J}` and `⊤` are coherent; intersections of coherent algebras
  are coherent.
* §3: the block algebra of a partition `cells : V → I`, spanned by the block
  indicators `1_{Cᵢ × Cⱼ}`.  It contains `J` and is closed under the three
  operations (`blockAlgebra_isCoherentNoOne`), and it is commutative iff at most
  one cell is occupied (`blockAlgebra_mulCommutative_iff`).
* §4: a partition is *coherent* for `G` when `G.adj` lies in its block algebra,
  i.e. when `G.adj` is block-constant (`isCoherentPartition_iff`); a coherent
  partition is equitable (`IsCoherentPartition.toEquitablePartition`).
* §5: a coherent algebra is the Bose–Mesner algebra of a commutative
  association scheme iff it is commutative and has a Hermitian,
  Schur-orthogonal basis summing to `J` (`boseMesner_characterization`).
* §6: the coherent algebra of `G` is contained in the algebra of matrices
  invariant under any set of automorphisms of `G`
  (`coherentAlgebra_le_orbitAlgebra`).

References:
* Chan, Coutinho, Tamon, Vinet, Zhan, *Quantum fractional revival on graphs and
  the Bose-Mesner algebra of an association scheme*, arXiv:1907.04729.
* Godsil, Royle, *Algebraic Graph Theory*.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.QuantumGraph

open scoped Matrix BigOperators

universe u v w

namespace Graphplay
namespace Frontier

/-! ## 1. The Schur (entrywise) product

`schur` is `Graphplay.schurProduct`: a commutative associative bilinear product
on `Matrix V V ℂ` with unit the all-ones matrix `J`. -/

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {I : Type v} [Fintype I] [DecidableEq I]
variable {I' : Type w} [Fintype I'] [DecidableEq I']

/-- The all-ones matrix `Jₙ : V × V → 1`. This is the Schur-product unit. -/
def matJ : Matrix V V ℂ := fun _ _ => (1 : ℂ)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem matJ_apply (x y : V) : (matJ (V := V)) x y = 1 := rfl

/-- Schur (entrywise) product on `Matrix V V ℂ`. Re-exported notation for
`Graphplay.schurProduct`. -/
def schur (A B : Matrix V V ℂ) : Matrix V V ℂ := Graphplay.schurProduct A B

omit [Fintype V] [DecidableEq V] in
@[simp] theorem schur_apply (A B : Matrix V V ℂ) (x y : V) :
    schur A B x y = A x y * B x y := rfl

omit [Fintype V] [DecidableEq V] in
/-- Commutativity of the Schur product. -/
@[simp] theorem schur_comm (A B : Matrix V V ℂ) : schur A B = schur B A := by
  ext i j; simp [mul_comm]

omit [Fintype V] [DecidableEq V] in
/-- Associativity of the Schur product. -/
theorem schur_assoc (A B C : Matrix V V ℂ) :
    schur (schur A B) C = schur A (schur B C) := by
  ext i j; simp [mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- `Jₙ` is a left unit for the Schur product. -/
@[simp] theorem schur_J_left (A : Matrix V V ℂ) :
    schur (matJ (V := V)) A = A := by
  ext i j; simp

omit [Fintype V] [DecidableEq V] in
/-- `Jₙ` is a right unit for the Schur product. -/
@[simp] theorem schur_J_right (A : Matrix V V ℂ) :
    schur A (matJ (V := V)) = A := by
  ext i j; simp

omit [Fintype V] [DecidableEq V] in
/-- Bilinearity of the Schur product over `ℂ` (left side). -/
theorem schur_add_left (A B C : Matrix V V ℂ) :
    schur (A + B) C = schur A C + schur B C := by
  ext i j; simp [Matrix.add_apply, add_mul]

omit [Fintype V] [DecidableEq V] in
/-- Bilinearity of the Schur product over `ℂ` (right side). -/
theorem schur_add_right (A B C : Matrix V V ℂ) :
    schur A (B + C) = schur A B + schur A C := by
  ext i j; simp [Matrix.add_apply, mul_add]

omit [Fintype V] [DecidableEq V] in
/-- Compatibility of Schur with scalar multiplication. -/
theorem schur_smul_left (c : ℂ) (A B : Matrix V V ℂ) :
    schur (c • A) B = c • schur A B := by
  ext i j; simp [Matrix.smul_apply, mul_assoc]

omit [Fintype V] [DecidableEq V] in
/-- The Schur product preserves the conjugate transpose: `(A ∘ B)ᴴ = Aᴴ ∘ Bᴴ`. -/
theorem schur_conjTranspose (A B : Matrix V V ℂ) :
    (schur A B)ᴴ = schur Aᴴ Bᴴ := by
  ext i j
  -- `(A∘B)ᴴ x y = conj ((A∘B) y x) = conj (A y x) * conj (B y x)`
  -- and `(Aᴴ ∘ Bᴴ) x y = Aᴴ x y * Bᴴ x y = conj (A y x) * conj (B y x)`.
  simp [Matrix.conjTranspose_apply, star_mul']

/-! ## 2. Coherent algebras -/

/-- A subspace containing `J` and closed under conjugate transpose, matrix
product and Schur product, but not required to contain `1`.  The block algebra
of a partition is of this kind (`blockAlgebra_isCoherentNoOne`); it contains `1`
only when every cell is a singleton. -/
structure IsCoherentNoOne (S : Submodule ℂ (Matrix V V ℂ)) : Prop where
  J_mem : matJ (V := V) ∈ S
  star_mem : ∀ A ∈ S, Aᴴ ∈ S
  mul_mem : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S
  schur_mem : ∀ A ∈ S, ∀ B ∈ S, schur A B ∈ S

/-- A coherent algebra satisfies the closure axioms of `IsCoherentNoOne`. -/
theorem IsCoherentNoOne.of_isCoherentAlgebra {S : Submodule ℂ (Matrix V V ℂ)}
    (h : IsCoherentAlgebra S) : IsCoherentNoOne S :=
  ⟨h.J_mem, h.star_mem, h.mul_mem, h.schur_mem⟩

/-- Matrix multiplication is commutative on the subspace `S`. -/
def MulCommutative (S : Submodule ℂ (Matrix V V ℂ)) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A * B = B * A

/-! ### 2a. The smallest and largest coherent algebras -/

/-- The initial (smallest) coherent subalgebra: `span_ℂ {1, J}`. -/
noncomputable def initialCoherent : Submodule ℂ (Matrix V V ℂ) :=
  Submodule.span ℂ ({1, matJ (V := V)} : Set (Matrix V V ℂ))

omit [DecidableEq V] in
/-- `J * J = |V| • J`. -/
theorem matJ_mul_matJ :
    (matJ (V := V)) * (matJ (V := V)) = (Fintype.card V : ℂ) • (matJ (V := V)) := by
  ext i j
  simp [Matrix.mul_apply, matJ, Matrix.smul_apply, Finset.card_univ]

omit [Fintype V] [DecidableEq V] in
/-- The all-ones matrix is Hermitian. -/
theorem matJ_isHermitian : (matJ (V := V)).IsHermitian := by
  apply Matrix.IsHermitian.ext; intro i j; simp [matJ]

theorem initialCoherent_isCoherent : IsCoherentAlgebra (initialCoherent (V := V)) := by
  -- Both `1` and `J` are Hermitian; the products `1·1 = 1`, `1·J = J = J·1`,
  -- and `J·J = |V|·J` stay in the span. Similarly `1∘1 = 1`, `1∘J = 1`,
  -- `J∘J = J`.
  have h1 : (1 : Matrix V V ℂ) ∈ initialCoherent (V := V) :=
    Submodule.subset_span (by simp)
  have hJ : matJ (V := V) ∈ initialCoherent (V := V) :=
    Submodule.subset_span (by simp)
  -- the spanning set, for `span_induction`
  refine ⟨h1, hJ, ?_, ?_, ?_⟩
  · -- star_mem: it suffices on generators, then extends ℂ-linearly.
    intro A hA
    refine Submodule.span_induction
      (p := fun A _ => Aᴴ ∈ initialCoherent (V := V)) ?_ ?_ ?_ ?_ hA
    · rintro x (rfl | rfl)
      · rw [Matrix.conjTranspose_one]; exact h1
      · rw [(matJ_isHermitian (V := V)).eq]; exact hJ
    · simp
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.conjTranspose_smul]
      exact Submodule.smul_mem _ _ hx
  · -- mul_mem
    intro A hA B hB
    refine Submodule.span_induction
      (p := fun A _ => ∀ B ∈ initialCoherent (V := V), A * B ∈ initialCoherent (V := V))
      ?_ ?_ ?_ ?_ hA B hB
    · rintro x (rfl | rfl) B hB
      · rw [one_mul]; exact hB
      · -- J * B: induct on B
        refine Submodule.span_induction
          (p := fun B _ => matJ (V := V) * B ∈ initialCoherent (V := V)) ?_ ?_ ?_ ?_ hB
        · rintro y (rfl | rfl)
          · rw [mul_one]; exact hJ
          · rw [matJ_mul_matJ]; exact Submodule.smul_mem _ _ hJ
        · simp
        · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
        · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    · intro B _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy B hB; rw [add_mul]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
    · intro c x _ hx B hB; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx B hB)
  · -- schur_mem
    intro A hA B hB
    refine Submodule.span_induction
      (p := fun A _ => ∀ B ∈ initialCoherent (V := V), schur A B ∈ initialCoherent (V := V))
      ?_ ?_ ?_ ?_ hA B hB
    · rintro x (rfl | rfl) B hB
      · -- 1 ∘ B: induct on B
        refine Submodule.span_induction
          (p := fun B _ => schur (1 : Matrix V V ℂ) B ∈ initialCoherent (V := V)) ?_ ?_ ?_ ?_ hB
        · rintro y (rfl | rfl)
          · have : schur (1 : Matrix V V ℂ) 1 = 1 := by
              ext i j; simp only [schur_apply, Matrix.one_apply]; split <;> simp
            rw [this]; exact h1
          · have : schur (1 : Matrix V V ℂ) (matJ (V := V)) = 1 := by
              ext i j; simp [Matrix.one_apply]
            rw [this]; exact h1
        · show schur (1 : Matrix V V ℂ) 0 ∈ _
          have hz : schur (1 : Matrix V V ℂ) 0 = 0 := by ext i j; simp
          rw [hz]; exact Submodule.zero_mem _
        · intro u v _ _ hu hv; rw [schur_add_right]; exact Submodule.add_mem _ hu hv
        · intro c u _ hu
          rw [show schur (1 : Matrix V V ℂ) (c • u) = c • schur 1 u by
            rw [schur_comm, schur_smul_left, schur_comm]]
          exact Submodule.smul_mem _ _ hu
      · -- J ∘ B = B
        rw [schur_J_left]; exact hB
    · intro B _; rw [show schur (0 : Matrix V V ℂ) B = 0 by ext i j; simp]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy B hB; rw [schur_add_left]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
    · intro c x _ hx B hB; rw [schur_smul_left]; exact Submodule.smul_mem _ _ (hx B hB)

/-- The terminal (largest) coherent subalgebra: all of `Matrix V V ℂ`. -/
noncomputable def fullCoherent : Submodule ℂ (Matrix V V ℂ) := ⊤

theorem fullCoherent_isCoherent : IsCoherentAlgebra (fullCoherent (V := V)) where
  one_mem := Submodule.mem_top
  J_mem := show matJ (V := V) ∈ (⊤ : Submodule ℂ (Matrix V V ℂ)) from Submodule.mem_top
  star_mem := fun _ _ => Submodule.mem_top
  mul_mem := fun _ _ _ _ => Submodule.mem_top
  schur_mem := fun _ _ _ _ => Submodule.mem_top

/-! ### 2b. Intersection of coherent subalgebras is again coherent.

This justifies the `sInf` definition of `coherentAlgebra` in
`Graphplay/QuantumGraph.lean`. -/

theorem isCoherent_sInf
    (𝒮 : Set (Submodule ℂ (Matrix V V ℂ)))
    (h : ∀ S ∈ 𝒮, IsCoherentAlgebra S) :
    IsCoherentAlgebra (sInf 𝒮) := by
  -- Every closure axiom is preserved by intersections of submodules:
  -- if every member contains `1`, the intersection does; etc.
  constructor
  · rw [Submodule.mem_sInf]; intro S hS; exact (h S hS).one_mem
  · show matJ (V := V) ∈ sInf 𝒮
    exact Submodule.mem_sInf.mpr fun S hS => (h S hS).J_mem
  · intro A hA
    rw [Submodule.mem_sInf] at hA ⊢
    intro S hS; exact (h S hS).star_mem A (hA S hS)
  · intro A hA B hB
    rw [Submodule.mem_sInf] at hA hB ⊢
    intro S hS; exact (h S hS).mul_mem A (hA S hS) B (hB S hS)
  · intro A hA B hB
    rw [Submodule.mem_sInf] at hA hB ⊢
    intro S hS; exact (h S hS).schur_mem A (hA S hS) B (hB S hS)


/-! ## 3. The partition algebra and the block algebra of a partition

For `cells : V → I` (any function), the *partition algebra* is spanned by the
diagonal block indicators `1_{Cᵢ × Cᵢ}` and the *block algebra* by all block
indicators `1_{Cᵢ × Cⱼ}`; the latter is the space of block-constant matrices. -/

/-- The indicator matrix `1_{Cᵢ × Cᵢ}` of the diagonal block of cell `i`. -/
def cellIndicatorMat (cells : V → I) (i : I) : Matrix V V ℂ :=
  fun x y => if cells x = i ∧ cells y = i then (1 : ℂ) else 0

/-- The **partition algebra**: the ℂ-span of the diagonal block indicators
`cellIndicatorMat cells i`. -/
noncomputable def partitionAlgebra (cells : V → I) : Submodule ℂ (Matrix V V ℂ) :=
  Submodule.span ℂ (Set.range (cellIndicatorMat (V := V) (I := I) cells))

omit [Fintype V] [DecidableEq V] in
/-- The diagonal block indicators sum to the block-diagonal matrix
`[cells x = cells y]`. -/
theorem sum_cellIndicatorMat (cells : V → I) :
    (∑ i, cellIndicatorMat (V := V) cells i)
      = fun x y => if cells x = cells y then (1 : ℂ) else 0 := by
  funext x y
  rw [Matrix.sum_apply]
  simp only [cellIndicatorMat]
  by_cases hxy : cells x = cells y
  · -- exactly the index `i = cells x` contributes a `1`.
    rw [ite_eq_left hxy]
    rw [Finset.sum_eq_single (cells x)]
    · rw [ite_eq_left ⟨rfl, hxy.symm⟩]
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨hbx, _⟩
      exact hb hbx.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  · -- no index contributes: `cells x = i ∧ cells y = i` would force `cells x = cells y`.
    rw [ite_eq_right hxy]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right]
    rintro ⟨hix, hiy⟩
    exact hxy (hix.trans hiy.symm)
omit [Fintype I] in
/-- The partition algebra is closed under matrix product, Schur product and
conjugate transpose.  (It contains neither `1` nor `J` unless the partition is
trivial.) -/
theorem partitionAlgebra_closed (cells : V → I) :
    (∀ A ∈ partitionAlgebra (V := V) cells, ∀ B ∈ partitionAlgebra (V := V) cells,
        A * B ∈ partitionAlgebra (V := V) cells) ∧
    (∀ A ∈ partitionAlgebra (V := V) cells, ∀ B ∈ partitionAlgebra (V := V) cells,
        schur A B ∈ partitionAlgebra (V := V) cells) ∧
    (∀ A ∈ partitionAlgebra (V := V) cells, Aᴴ ∈ partitionAlgebra (V := V) cells) := by
  -- The partition algebra is spanned by the cell-indicators `Π_i =
  -- cellIndicatorMat cells i`, which satisfy `Π_i · Π_j = δ_{ij} |C_i| · Π_i`,
  -- `Π_i ∘ Π_j = δ_{ij} Π_i`, and `Π_iᴴ = Π_i`.  All three closures follow by
  -- `span_induction`.
  refine ⟨?_, ?_, ?_⟩
  · -- matrix-product closure
    intro A hA B hB
    refine Submodule.span_induction
      (p := fun A _ => ∀ B ∈ partitionAlgebra (V := V) cells,
          A * B ∈ partitionAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hA B hB
    · rintro a ⟨i, rfl⟩ B hB
      refine Submodule.span_induction
        (p := fun B _ => cellIndicatorMat (V := V) cells i * B
            ∈ partitionAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hB
      · rintro b ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij
          have : cellIndicatorMat (V := V) cells i * cellIndicatorMat (V := V) cells i
              = ((Finset.univ.filter (fun w : V => cells w = i)).card : ℂ)
                  • cellIndicatorMat (V := V) cells i := by
            ext x y
            simp only [Matrix.mul_apply, cellIndicatorMat, Matrix.smul_apply, smul_eq_mul]
            -- rewrite each summand to `if cells z = i then [cells x=i ∧ cells y=i] else 0`.
            have hsum : ∀ z : V,
                (if cells x = i ∧ cells z = i then (1:ℂ) else 0)
                  * (if cells z = i ∧ cells y = i then (1:ℂ) else 0)
                = (if cells z = i then (1:ℂ) else 0)
                    * (if cells x = i ∧ cells y = i then (1:ℂ) else 0) := by
              intro z
              by_cases hz : cells z = i
              · by_cases hx : cells x = i <;> by_cases hy : cells y = i <;> simp [hz, hx, hy]
              · simp [hz]
            rw [Finset.sum_congr rfl (fun z _ => hsum z), ← Finset.sum_mul, Finset.sum_boole]
          rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        · have : cellIndicatorMat (V := V) cells i * cellIndicatorMat (V := V) cells j = 0 := by
            ext x y
            simp only [Matrix.mul_apply, cellIndicatorMat, Matrix.zero_apply]
            apply Finset.sum_eq_zero; intro z _
            by_cases hz : cells z = i
            · -- second factor `[cells z = j ∧ …]` is false since `cells z = i ≠ j`.
              rw [ite_eq_right (show ¬ (cells z = j ∧ cells y = j) from
                    fun h => hij (hz.symm.trans h.1)), mul_zero]
            · -- first factor `[… ∧ cells z = i]` is false.
              rw [ite_eq_right (show ¬ (cells x = i ∧ cells z = i) from fun h => hz h.2), zero_mul]
          rw [this]; exact Submodule.zero_mem _
      · simp
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    · intro B _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy B hB; rw [add_mul]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
    · intro c x _ hx B hB; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx B hB)
  · -- Schur-product closure
    intro A hA B hB
    refine Submodule.span_induction
      (p := fun A _ => ∀ B ∈ partitionAlgebra (V := V) cells,
          schur A B ∈ partitionAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hA B hB
    · rintro a ⟨i, rfl⟩ B hB
      refine Submodule.span_induction
        (p := fun B _ => schur (cellIndicatorMat (V := V) cells i) B
            ∈ partitionAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hB
      · rintro b ⟨j, rfl⟩
        by_cases hij : i = j
        · subst hij
          have : schur (cellIndicatorMat (V := V) cells i) (cellIndicatorMat (V := V) cells i)
              = cellIndicatorMat (V := V) cells i := by
            ext x y; simp only [schur_apply, cellIndicatorMat]; split <;> simp
          rw [this]; exact Submodule.subset_span ⟨i, rfl⟩
        · have : schur (cellIndicatorMat (V := V) cells i) (cellIndicatorMat (V := V) cells j) = 0 := by
            ext x y
            simp only [schur_apply, cellIndicatorMat, Matrix.zero_apply]
            by_cases hx : cells x = i ∧ cells y = i
            · rw [ite_eq_right (show ¬ (cells x = j ∧ cells y = j) from
                    fun h => hij (hx.1.symm.trans h.1)), mul_zero]
            · rw [ite_eq_right hx, zero_mul]
          rw [this]; exact Submodule.zero_mem _
      · show schur (cellIndicatorMat (V := V) cells i) 0 ∈ _
        rw [show schur (cellIndicatorMat (V := V) cells i) 0 = 0 by ext x y; simp]
        exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [schur_add_right]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu
        rw [show schur (cellIndicatorMat (V := V) cells i) (c • u) = c • schur _ u by
          rw [schur_comm, schur_smul_left, schur_comm]]
        exact Submodule.smul_mem _ _ hu
    · intro B _; rw [show schur (0 : Matrix V V ℂ) B = 0 by ext x y; simp]
      exact Submodule.zero_mem _
    · intro x y _ _ hx hy B hB; rw [schur_add_left]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
    · intro c x _ hx B hB; rw [schur_smul_left]; exact Submodule.smul_mem _ _ (hx B hB)
  · -- conjugate-transpose closure
    intro A hA
    refine Submodule.span_induction
      (p := fun A _ => Aᴴ ∈ partitionAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hA
    · rintro a ⟨i, rfl⟩
      have : (cellIndicatorMat (V := V) cells i)ᴴ = cellIndicatorMat (V := V) cells i := by
        ext x y
        simp only [Matrix.conjTranspose_apply, cellIndicatorMat]
        by_cases h : cells y = i ∧ cells x = i
        · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_one]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), star_zero]
      rw [this]; exact Submodule.subset_span ⟨i, rfl⟩
    · show (0 : Matrix V V ℂ)ᴴ ∈ _
      rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx
/-- The indicator matrix `1_{Cᵢ × Cⱼ}` of the block `Cᵢ × Cⱼ`. -/
def blockIndicatorMat (cells : V → I) (i j : I) : Matrix V V ℂ :=
  fun x y => if cells x = i ∧ cells y = j then (1 : ℂ) else 0

/-- The **block algebra** of a partition. -/
noncomputable def blockAlgebra (cells : V → I) : Submodule ℂ (Matrix V V ℂ) :=
  Submodule.span ℂ
    (Set.range (fun p : I × I => blockIndicatorMat (V := V) cells p.1 p.2))

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- A generic closure principle for the block algebra under a binary operation
`op` that is additive and ℂ-linear in each argument: if `op` of any two
*generators* lands in the algebra, then `op` of any two members does. -/
theorem blockAlgebra_binop_mem (cells : V → I)
    (op : Matrix V V ℂ → Matrix V V ℂ → Matrix V V ℂ)
    (op_add_left : ∀ a b c, op (a + b) c = op a c + op b c)
    (op_add_right : ∀ a b c, op a (b + c) = op a b + op a c)
    (op_smul_left : ∀ (r : ℂ) a c, op (r • a) c = r • op a c)
    (op_smul_right : ∀ (r : ℂ) a c, op a (r • c) = r • op a c)
    (op_zero_left : ∀ c, op 0 c = 0)
    (op_zero_right : ∀ a, op a 0 = 0)
    (hgen : ∀ p q : I × I,
        op (blockIndicatorMat (V := V) cells p.1 p.2)
           (blockIndicatorMat (V := V) cells q.1 q.2)
        ∈ blockAlgebra (V := V) cells)
    (A B : Matrix V V ℂ)
    (hA : A ∈ blockAlgebra (V := V) cells)
    (hB : B ∈ blockAlgebra (V := V) cells) :
    op A B ∈ blockAlgebra (V := V) cells := by
  refine Submodule.span_induction
    (p := fun A _ => ∀ B ∈ blockAlgebra (V := V) cells,
        op A B ∈ blockAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hA B hB
  · -- left generator; induct on right
    rintro a ⟨p, rfl⟩ B hB
    refine Submodule.span_induction
      (p := fun B _ => op (blockIndicatorMat (V := V) cells p.1 p.2) B
          ∈ blockAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hB
    · rintro b ⟨q, rfl⟩; exact hgen p q
    · show op (blockIndicatorMat (V := V) cells p.1 p.2) 0 ∈ _
      rw [op_zero_right]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [op_add_right]; exact Submodule.add_mem _ hu hv
    · intro r u _ hu; rw [op_smul_right]; exact Submodule.smul_mem _ _ hu
  · intro B _
    show op 0 B ∈ _
    rw [op_zero_left]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy B hB; rw [op_add_left]; exact Submodule.add_mem _ (hx B hB) (hy B hB)
  · intro r x _ hx B hB; rw [op_smul_left]; exact Submodule.smul_mem _ _ (hx B hB)

omit [Fintype I] in
/-- The block algebra is closed under matrix multiplication: blocks compose
via `1_{Cᵢ×Cⱼ} · 1_{Cⱼ'×C_k} = |Cⱼ| · δ_{j j'} · 1_{Cᵢ×C_k}`. -/
theorem blockAlgebra_mul_mem (cells : V → I)
    (A B : Matrix V V ℂ)
    (hA : A ∈ blockAlgebra (V := V) cells)
    (hB : B ∈ blockAlgebra (V := V) cells) :
    A * B ∈ blockAlgebra (V := V) cells := by
  refine blockAlgebra_binop_mem cells (· * ·)
    (fun a b c => add_mul a b c) (fun a b c => mul_add a b c)
    (fun r a c => smul_mul_assoc r a c) (fun r a c => mul_smul_comm r a c)
    (fun c => zero_mul c) (fun a => mul_zero a) ?_ A B hA hB
  -- generator case: `1_{Ci×Cj} · 1_{Ck×Cl} = |Cj| · δ_{j k} · 1_{Ci×Cl}`.
  rintro ⟨i, j⟩ ⟨k, l⟩
  show blockIndicatorMat (V := V) cells i j * blockIndicatorMat (V := V) cells k l
      ∈ blockAlgebra (V := V) cells
  by_cases hjk : j = k
  · -- product equals `|Cj| • 1_{Ci×Cl}`
    subst hjk
    have hprod :
        blockIndicatorMat (V := V) cells i j * blockIndicatorMat (V := V) cells j l
        = ((Finset.univ.filter (fun w : V => cells w = j)).card : ℂ)
            • blockIndicatorMat (V := V) cells i l := by
      ext x y
      simp only [Matrix.mul_apply, blockIndicatorMat, Matrix.smul_apply, smul_eq_mul]
      -- the summand is `[cells z = j] * ([cells x=i] * [cells y=l])`.
      have hsummand : ∀ z : V,
          (if cells x = i ∧ cells z = j then (1:ℂ) else 0)
            * (if cells z = j ∧ cells y = l then (1:ℂ) else 0)
          = (if cells z = j then (1:ℂ) else 0)
              * (if cells x = i ∧ cells y = l then (1:ℂ) else 0) := by
        intro z
        by_cases hzj : cells z = j
        · by_cases hxi : cells x = i <;> by_cases hyl : cells y = l <;>
            simp [hzj, hxi, hyl]
        · simp [hzj]
      rw [Finset.sum_congr rfl (fun z _ => hsummand z), ← Finset.sum_mul]
      congr 1
      simp [Finset.sum_boole]
    rw [hprod]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, l), rfl⟩)
  · -- product is zero
    have hprod :
        blockIndicatorMat (V := V) cells i j * blockIndicatorMat (V := V) cells k l = 0 := by
      ext x y
      simp only [Matrix.mul_apply, blockIndicatorMat, Matrix.zero_apply]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hzj : cells z = j
      · -- then `cells z = k` is false (since `j ≠ k`), killing the right factor.
        rw [ite_eq_right (show ¬ (cells z = k ∧ cells y = l) from
              fun h => hjk (hzj.symm.trans h.1)), mul_zero]
      · -- the left factor is false.
        rw [ite_eq_right (show ¬ (cells x = i ∧ cells z = j) from
              fun h => hzj h.2), zero_mul]
    rw [hprod]; exact Submodule.zero_mem _

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- The block algebra is closed under Schur product: `1_{Cᵢ×Cⱼ} ∘ 1_{Cᵢ'×Cⱼ'}
= δ_{i i'} δ_{j j'} · 1_{Cᵢ×Cⱼ}`. -/
theorem blockAlgebra_schur_mem (cells : V → I)
    (A B : Matrix V V ℂ)
    (hA : A ∈ blockAlgebra (V := V) cells)
    (hB : B ∈ blockAlgebra (V := V) cells) :
    schur A B ∈ blockAlgebra (V := V) cells := by
  refine blockAlgebra_binop_mem cells schur
    (fun a b c => schur_add_left a b c) (fun a b c => schur_add_right a b c)
    (fun r a c => schur_smul_left r a c)
    (fun r a c => by rw [schur_comm, schur_smul_left, schur_comm])
    (fun c => by ext i j; simp) (fun a => by ext i j; simp) ?_ A B hA hB
  -- generator case: `1_{Ci×Cj} ∘ 1_{Ck×Cl} = δ_{i k} δ_{j l} · 1_{Ci×Cj}`.
  rintro ⟨i, j⟩ ⟨k, l⟩
  show schur (blockIndicatorMat (V := V) cells i j) (blockIndicatorMat (V := V) cells k l)
      ∈ blockAlgebra (V := V) cells
  by_cases hik : i = k
  · by_cases hjl : j = l
    · subst hik; subst hjl
      have : schur (blockIndicatorMat (V := V) cells i j)
              (blockIndicatorMat (V := V) cells i j)
          = blockIndicatorMat (V := V) cells i j := by
        ext x y; simp only [schur_apply, blockIndicatorMat]; split <;> simp
      rw [this]; exact Submodule.subset_span ⟨(i, j), rfl⟩
    · have : schur (blockIndicatorMat (V := V) cells i j)
              (blockIndicatorMat (V := V) cells k l) = 0 := by
        ext x y
        simp only [schur_apply, blockIndicatorMat, Matrix.zero_apply]
        by_cases h1 : cells x = i ∧ cells y = j
        · rw [ite_eq_right (show ¬ (cells x = k ∧ cells y = l) from
                fun h2 => hjl (h1.2.symm.trans h2.2)), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      rw [this]; exact Submodule.zero_mem _
  · have : schur (blockIndicatorMat (V := V) cells i j)
            (blockIndicatorMat (V := V) cells k l) = 0 := by
      ext x y
      simp only [schur_apply, blockIndicatorMat, Matrix.zero_apply]
      by_cases h1 : cells x = i ∧ cells y = j
      · rw [ite_eq_right (show ¬ (cells x = k ∧ cells y = l) from
              fun h2 => hik (h1.1.symm.trans h2.1)), mul_zero]
      · rw [ite_eq_right h1, zero_mul]
    rw [this]; exact Submodule.zero_mem _
/-- The block algebra contains `J` and is closed under matrix product, Schur
product and conjugate transpose. -/
theorem blockAlgebra_isCoherentNoOne (cells : V → I) :
    IsCoherentNoOne (blockAlgebra (V := V) cells) := by
  refine ⟨?_, ?_, fun A hA B hB => blockAlgebra_mul_mem cells A B hA hB,
    fun A hA B hB => blockAlgebra_schur_mem cells A B hA hB⟩
  · -- `J = ∑_{i,j} 1_{C_i × C_j}` is in the span of the block indicators.
    have : matJ (V := V) = ∑ p : I × I, blockIndicatorMat (V := V) cells p.1 p.2 := by
      ext x y
      rw [Matrix.sum_apply]
      simp only [matJ, blockIndicatorMat]
      rw [Finset.sum_eq_single (cells x, cells y)]
      · simp
      · rintro ⟨i, j⟩ _ hne
        rw [ite_eq_right]; rintro ⟨hi, hj⟩
        exact hne (Prod.ext hi.symm hj.symm)
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [this]
    exact Submodule.sum_mem _ (fun p _ => Submodule.subset_span ⟨p, rfl⟩)
  · -- conjugate-transpose closure: `(1_{C_i×C_j})ᴴ = 1_{C_j×C_i}`.
    intro A hA
    refine Submodule.span_induction
      (p := fun A _ => Aᴴ ∈ blockAlgebra (V := V) cells) ?_ ?_ ?_ ?_ hA
    · rintro a ⟨⟨i, j⟩, rfl⟩
      have : (blockIndicatorMat (V := V) cells i j)ᴴ = blockIndicatorMat (V := V) cells j i := by
        ext x y
        simp only [Matrix.conjTranspose_apply, blockIndicatorMat]
        by_cases h : cells y = i ∧ cells x = j
        · rw [ite_eq_left h, ite_eq_left ⟨h.2, h.1⟩, star_one]
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ⟨h'.2, h'.1⟩), star_zero]
      rw [this]; exact Submodule.subset_span ⟨(j, i), rfl⟩
    · show (0 : Matrix V V ℂ)ᴴ ∈ _
      rw [Matrix.conjTranspose_zero]; exact Submodule.zero_mem _
    · intro x y _ _ hx hy; rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ hx

/-- A cell of `cells` is **occupied** when some vertex lands in it. -/
def CellOccupied (cells : V → I) (i : I) : Prop :=
  ∃ x : V, cells x = i

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- A block generator `1_{Cᵢ × Cⱼ}` vanishes if either cell is empty. -/
theorem blockIndicatorMat_eq_zero_of_not_occupied (cells : V → I) {i j : I}
    (h : ¬ CellOccupied cells i ∨ ¬ CellOccupied cells j) :
    blockIndicatorMat (V := V) cells i j = 0 := by
  ext x y
  simp only [blockIndicatorMat, Matrix.zero_apply]
  rcases h with h | h
  · rw [ite_eq_right]; rintro ⟨hx, _⟩; exact h ⟨x, hx⟩
  · rw [ite_eq_right]; rintro ⟨_, hy⟩; exact h ⟨y, hy⟩

omit [Fintype I] in
/-- **Commutativity criterion for the block algebra.**  The block algebra of a
partition is commutative iff at most one cell is occupied: it is isomorphic to
`M_k(ℂ)` for `k` the number of occupied cells (via
`1_{Cᵢ × Cⱼ} ↦ √(|Cᵢ||Cⱼ|)·Eᵢⱼ`), which is commutative iff `k ≤ 1`. -/
theorem blockAlgebra_mulCommutative_iff
    (cells : V → I) :
    MulCommutative (blockAlgebra (V := V) cells)
      ↔ (∀ i j : I, CellOccupied cells i → CellOccupied cells j → i = j) := by
  constructor
  · -- commutative → at most one occupied cell.
    intro hcomm i j hi hj
    by_contra hij
    -- `A = 1_{Cᵢ×Cⱼ}`, `B = 1_{Cⱼ×Cᵢ}` are in the block algebra.
    have hA : blockIndicatorMat (V := V) cells i j ∈ blockAlgebra (V := V) cells :=
      Submodule.subset_span ⟨(i, j), rfl⟩
    have hB : blockIndicatorMat (V := V) cells j i ∈ blockAlgebra (V := V) cells :=
      Submodule.subset_span ⟨(j, i), rfl⟩
    have hAB := hcomm _ hA _ hB
    -- Evaluate `A*B = B*A` at `(x, x)` for some `x ∈ Cᵢ`.
    obtain ⟨x, hx⟩ := hi
    obtain ⟨w, hw⟩ := hj
    have hentry := congrFun (congrFun hAB x) x
    -- `(A*B) x x = ∑_z 1_{Cᵢ×Cⱼ}(x,z)·1_{Cⱼ×Cᵢ}(z,x) = |Cⱼ|` (since x ∈ Cᵢ).
    -- `(B*A) x x = ∑_z 1_{Cⱼ×Cᵢ}(x,z)·1_{Cᵢ×Cⱼ}(z,x) = 0` (needs x ∈ Cⱼ, false).
    rw [Matrix.mul_apply, Matrix.mul_apply] at hentry
    have hlhs : (∑ z, blockIndicatorMat (V := V) cells i j x z *
          blockIndicatorMat (V := V) cells j i z x)
        = ((Finset.univ.filter (fun z : V => cells z = j)).card : ℂ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro z _
      simp only [blockIndicatorMat]
      by_cases hz : cells z = j
      · rw [ite_eq_left ⟨hx, hz⟩, ite_eq_left ⟨hz, hx⟩, mul_one, ite_eq_left hz, Nat.cast_one]
      · rw [ite_eq_right (fun h => hz h.2), zero_mul, ite_eq_right hz, Nat.cast_zero]
    have hrhs : (∑ z, blockIndicatorMat (V := V) cells j i x z *
          blockIndicatorMat (V := V) cells i j z x) = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      simp only [blockIndicatorMat]
      rw [ite_eq_right (fun h => hij (hx.symm.trans h.1)), zero_mul]
    rw [hlhs, hrhs] at hentry
    -- `|Cⱼ| = 0`, but `Cⱼ` is occupied.
    have hc0 : (Finset.univ.filter (fun z : V => cells z = j)).card = 0 := by
      exact_mod_cast hentry
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc0
    exact hc0 (Finset.mem_univ w) hw
  · -- at most one occupied cell → commutative.
    intro hocc A hA B hB
    -- Reduce to commutativity of generators by ℂ-bilinear span induction.
    refine Submodule.span_induction
      (p := fun A _ => ∀ B ∈ blockAlgebra (V := V) cells, A * B = B * A) ?_ ?_ ?_ ?_ hA B hB
    · rintro a ⟨⟨i, j⟩, rfl⟩ B hB
      refine Submodule.span_induction
        (p := fun B _ => blockIndicatorMat (V := V) cells i j * B
            = B * blockIndicatorMat (V := V) cells i j) ?_ ?_ ?_ ?_ hB
      · rintro b ⟨⟨k, l⟩, rfl⟩
        show blockIndicatorMat (V := V) cells i j * blockIndicatorMat (V := V) cells k l
            = blockIndicatorMat (V := V) cells k l * blockIndicatorMat (V := V) cells i j
        -- Both generators vanish unless all four indices equal a single
        -- occupied cell `c`; in that case both products coincide.
        by_cases hi : CellOccupied cells i
        · by_cases hj : CellOccupied cells j
          · by_cases hk : CellOccupied cells k
            · by_cases hl : CellOccupied cells l
              · -- all occupied ⇒ i = j = k = l.
                have e1 := hocc i j hi hj
                have e2 := hocc j k hj hk
                have e3 := hocc k l hk hl
                subst e1; subst e2; subst e3; rfl
              · have h0 : blockIndicatorMat (V := V) cells k l = 0 :=
                  blockIndicatorMat_eq_zero_of_not_occupied cells (Or.inr hl)
                rw [h0, mul_zero, zero_mul]
            · have h0 : blockIndicatorMat (V := V) cells k l = 0 :=
                blockIndicatorMat_eq_zero_of_not_occupied cells (Or.inl hk)
              rw [h0, mul_zero, zero_mul]
          · have h0 : blockIndicatorMat (V := V) cells i j = 0 :=
              blockIndicatorMat_eq_zero_of_not_occupied cells (Or.inr hj)
            rw [h0, zero_mul, mul_zero]
        · have h0 : blockIndicatorMat (V := V) cells i j = 0 :=
            blockIndicatorMat_eq_zero_of_not_occupied cells (Or.inl hi)
          rw [h0, zero_mul, mul_zero]
      · simp
      · intro u v _ _ hu hv; rw [mul_add, add_mul, hu, hv]
      · intro c u _ hu; rw [mul_smul_comm, smul_mul_assoc, hu]
    · intro B _; rw [zero_mul, mul_zero]
    · intro x y _ _ hx hy B hB; rw [add_mul, mul_add, hx B hB, hy B hB]
    · intro c x _ hx B hB; rw [smul_mul_assoc, mul_smul_comm, hx B hB]


/-! ## 4. Coherent partitions

A partition is *coherent* for `G` when `G.adj` lies in its block algebra.  This
is stronger than equitability: the one-cell partition of the `4`-cycle
`K_{2,2}` is equitable (the graph is regular) but not coherent (the adjacency
matrix is not constant), while its bipartition is coherent. -/

omit [DecidableEq V] in
/-- Any **block-constant** matrix lies in the block algebra: it is the
ℂ-combination `∑_{i,j} c_{ij} · 1_{C_i × C_j}` of the block indicators. -/
theorem blockConstant_mem_blockAlgebra {cells : V → I} {M : Matrix V V ℂ}
    (hM : ∀ x x' z z' : V, cells x = cells x' → cells z = cells z' →
        M x z = M x' z') :
    M ∈ blockAlgebra (V := V) cells := by
  classical
  -- coefficient on block `(i, j)`: the common value of `M` there (or `0` if a
  -- cell is empty, in which case the indicator vanishes anyway).
  let coeff : I × I → ℂ := fun p =>
    if hi : ∃ x : V, cells x = p.1 then
      (if hj : ∃ z : V, cells z = p.2 then M hi.choose hj.choose else 0)
    else 0
  have hM_eq : M = ∑ p : I × I, coeff p • blockIndicatorMat (V := V) cells p.1 p.2 := by
    ext x z
    rw [Matrix.sum_apply]
    rw [Finset.sum_eq_single (cells x, cells z)]
    · -- the surviving term is the `(cells x, cells z)` block, value `coeff = M x z`.
      have hi : ∃ w : V, cells w = cells x := ⟨x, rfl⟩
      have hj : ∃ w : V, cells w = cells z := ⟨z, rfl⟩
      simp only [Matrix.smul_apply, blockIndicatorMat, smul_eq_mul, and_self,
        ite_true, mul_one, coeff, dite_eq_left hi, dite_eq_left hj]
      exact (hM hi.choose x hj.choose z hi.choose_spec hj.choose_spec).symm
    · rintro ⟨i, j⟩ _ hne
      simp only [Matrix.smul_apply, blockIndicatorMat, smul_eq_mul]
      rw [ite_eq_right, mul_zero]
      rintro ⟨hi, hj⟩
      exact hne (Prod.ext hi.symm hj.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hM_eq]
  exact Submodule.sum_mem _ (fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

/-- A partition `cells : V → I` is **coherent** for `G` if `G.adj` lies in the
block algebra of the partition. -/
def IsCoherentPartition (G : WeightedGraph V) (cells : V → I) : Prop :=
  G.adj ∈ blockAlgebra (V := V) cells

omit [Fintype V] [DecidableEq V] [Fintype I] in
/-- Every element of the block algebra is **block-constant**: its value at
`(x, z)` depends only on `(cells x, cells z)`. -/
theorem blockAlgebra_block_constant {cells : V → I} {M : Matrix V V ℂ}
    (hM : M ∈ blockAlgebra (V := V) cells)
    (x x' z z' : V) (hx : cells x = cells x') (hz : cells z = cells z') :
    M x z = M x' z' := by
  refine Submodule.span_induction
    (p := fun M _ => M x z = M x' z') ?_ ?_ ?_ ?_ hM
  · rintro b ⟨⟨p, q⟩, rfl⟩
    simp only [blockIndicatorMat, hx, hz]
  · rfl
  · intro a b _ _ ha hb
    simp only [Matrix.add_apply, ha, hb]
  · intro r a _ ha
    simp only [Matrix.smul_apply, ha]

/-- A partition is coherent for `G` iff `G.adj` is block-constant. -/
theorem isCoherentPartition_iff {G : WeightedGraph V} {cells : V → I} :
    IsCoherentPartition G cells ↔
      ∀ x x' z z' : V, cells x = cells x' → cells z = cells z' →
        G.adj x z = G.adj x' z' :=
  ⟨fun h x x' z z' hx hz => blockAlgebra_block_constant h x x' z z' hx hz,
    fun h => blockConstant_mem_blockAlgebra h⟩

/-- Every coherent partition is equitable. -/
def IsCoherentPartition.toEquitablePartition
    {G : WeightedGraph V} {cells : V → I}
    (h : IsCoherentPartition G cells) : EquitablePartition G I where
  cells := cells
  uniform := by
    intro i j x y hx hy
    refine Finset.sum_congr rfl (fun z _ => ?_)
    by_cases hz : cells z = j
    · rw [ite_eq_left hz, ite_eq_left hz]
      exact blockAlgebra_block_constant h x y z z (hx.trans hy.symm) rfl
    · rw [ite_eq_right hz, ite_eq_right hz]

/-- The complete bipartite graph `K_{2,2}` on `Bool × Bool`, with sides indexed
by the first coordinate. -/
def bipartiteK22 : WeightedGraph (Bool × Bool) where
  adj := fun x y => if x.1 = y.1 then 0 else 1
  herm := by
    ext x y
    show star (if y.1 = x.1 then (0 : ℂ) else 1) = if x.1 = y.1 then 0 else 1
    by_cases h : x.1 = y.1
    · rw [ite_eq_left h, ite_eq_left h.symm, star_zero]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.symm), star_one]
  loopless := fun v => by
    show (if v.1 = v.1 then (0 : ℂ) else 1) = 0
    exact ite_eq_left rfl

/-- The bipartition of `K_{2,2}`, two cells of two vertices each, is coherent. -/
example : IsCoherentPartition bipartiteK22 (Prod.fst : Bool × Bool → Bool) :=
  isCoherentPartition_iff.mpr (fun x x' z z' hx hz => by
    show (if x.1 = z.1 then (0 : ℂ) else 1) = if x'.1 = z'.1 then 0 else 1
    rw [hx, hz])

/-- The one-cell partition of `K_{2,2}` is equitable, since the graph is regular,
but not coherent: the adjacency matrix is not constant. -/
example : ¬ IsCoherentPartition bipartiteK22 (fun _ : Bool × Bool => ()) := fun h => by
  have h01 := isCoherentPartition_iff.mp h (false, false) (false, false)
    (false, false) (true, false) rfl rfl
  simp [bipartiteK22] at h01

/-! ## 5. Bose–Mesner algebras

The Bose–Mesner algebra `Graphplay.BoseMesner S` of a commutative association
scheme is a commutative coherent algebra (`BoseMesner.isCoherentAlgebra`,
`BoseMesner.comm`).  Conversely, a commutative coherent algebra with a
Hermitian, Schur-orthogonal basis summing to `J` is the Bose–Mesner algebra of a
scheme: the basis matrices are `0/1`-valued, one of them is the identity, and
their products have natural-number structure constants. -/

/-- **Characterisation of Bose–Mesner algebras** among coherent algebras
(Chan–Coutinho–Tamon–Vinet–Zhan 2019 §3; Bannai–Ito). -/
theorem boseMesner_characterization
    {V : Type} [Fintype V] [DecidableEq V]
    (A : Submodule ℂ (Matrix V V ℂ)) (hA : IsCoherentAlgebra A) :
    (∃ d : ℕ, ∃ S : AssociationScheme V d, BoseMesner S = A)
      ↔
    (MulCommutative A ∧
      ∃ d : ℕ, ∃ basis : Fin (d + 1) → Matrix V V ℂ,
        (∀ i, basis i ∈ A) ∧
        (∀ i, (basis i).IsHermitian) ∧
        (∀ i j, i ≠ j → schur (basis i) (basis j) = 0) ∧
        ((∑ i, basis i) = matJ (V := V)) ∧
        (Submodule.span ℂ (Set.range basis) = A)) := by
  classical
  constructor
  · rintro ⟨d, S, rfl⟩
    refine ⟨?_, d, S.A, ?_, S.symm, ?_, ?_, ?_⟩
    · intro X hX Y hY
      exact BoseMesner.comm S X Y hX hY
    · exact fun i => Submodule.subset_span ⟨i, rfl⟩
    · intro i j hij
      show schurProduct (S.A i) (S.A j) = 0
      rw [S.schur i j, ite_eq_right_iff.mpr fun h => absurd h hij]
    · rw [S.sum_is_J]; rfl
    · rfl
  · rintro ⟨hAcomm, d, basis, hmem, hherm, hortho, hsum, hspan⟩
    have horthoPt : ∀ i j, i ≠ j → ∀ x y, basis i x y * basis j x y = 0 := by
      intro i j hij x y
      have := congrFun (congrFun (hortho i j hij) x) y
      simpa using this
    have hsum' : (∑ i, basis i) = (fun _ _ => (1 : ℂ)) := hsum
    have hunique : ∀ k x y, basis k x y ≠ 0 → ∀ m, m ≠ k → basis m x y = 0 := by
      intro k x y hk m hmk
      rcases mul_eq_zero.mp (horthoPt k m (Ne.symm hmk) x y) with h | h
      · exact absurd h hk
      · exact h
    have hzeroOne : ∀ i x y, basis i x y = 0 ∨ basis i x y = 1 := by
      intro i x y
      by_cases hbij : basis i x y = 0
      · exact Or.inl hbij
      · right
        have hsumxy : (∑ j, basis j x y) = 1 := by
          have := congrFun (congrFun hsum' x) y
          rwa [Matrix.sum_apply] at this
        have hcollapse : (∑ j, basis j x y) = basis i x y := by
          rw [Finset.sum_eq_single i]
          · intro j _ hji; exact hunique i x y hbij j hji
          · intro h; exact absurd (Finset.mem_univ i) h
        rwa [hcollapse] at hsumxy
    have heval_combo : ∀ (α : Fin (d + 1) → ℂ) (k : Fin (d + 1)) (x y : V),
        basis k x y = 1 → (∑ m, α m • basis m) x y = α k := by
      intro α k x y hk
      rw [Matrix.sum_apply, Finset.sum_eq_single k]
      · simp [hk]
      · intro m _ hmk
        have hm0 : basis m x y = 0 := hunique k x y (by rw [hk]; exact one_ne_zero) m hmk
        simp [hm0]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hspan_fun : ∀ M ∈ Submodule.span ℂ (Set.range basis),
        ∃ α : Fin (d + 1) → ℂ, (∑ k, α k • basis k) = M := by
      intro M hM
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hM
      · rintro _ ⟨k, rfl⟩
        refine ⟨fun m => if m = k then 1 else 0, ?_⟩
        simp
      · exact ⟨0, by simp⟩
      · rintro _ _ _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
        exact ⟨α₁ + α₂, by simp [add_smul, Finset.sum_add_distrib]⟩
      · rintro c _ _ ⟨α, rfl⟩
        exact ⟨c • α, by simp [mul_smul, Finset.smul_sum]⟩
    -- 1. Reconstruct the identity class `basis i₀ = 1` from `1 ∈ A`, `matJ ∈ A`, and `hAcomm`.
    have hid : ∃ i₀ : Fin (d + 1), basis i₀ = (1 : Matrix V V ℂ) := by
      by_cases hV : Nonempty V
      · rcases hV with ⟨x₀⟩
        have hex_i₀ : ∃ i₀ : Fin (d + 1), basis i₀ x₀ x₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsum0 : (∑ j, basis j x₀ x₀) = 0 :=
            Finset.sum_eq_zero fun j _ => hall j
          have hsum1 : (∑ j, basis j x₀ x₀) = 1 := by
            have := congrFun (congrFun hsum' x₀) x₀
            rwa [Matrix.sum_apply] at this
          rw [hsum0] at hsum1
          exact zero_ne_one hsum1
        rcases hex_i₀ with ⟨i₀, hi₀_nz⟩
        have hi₀x₀ : basis i₀ x₀ x₀ = 1 := (hzeroOne i₀ x₀ x₀).resolve_left hi₀_nz
        obtain ⟨c, hc⟩ := hspan_fun 1 (hspan.symm ▸ hA.one_mem)
        have hci₀ : c i₀ = 1 := by
          have h1 := congrFun (congrFun hc x₀) x₀
          rw [heval_combo c i₀ x₀ x₀ hi₀x₀, Matrix.one_apply_eq] at h1
          exact h1
        have hdiag : ∀ u v : V, u ≠ v → basis i₀ u v = 0 := by
          intro u v huv
          by_contra huv_nz
          have huv1 : basis i₀ u v = 1 := (hzeroOne i₀ u v).resolve_left huv_nz
          have h1 := congrFun (congrFun hc u) v
          rw [heval_combo c i₀ u v huv1, Matrix.one_apply_ne huv, hci₀] at h1
          exact one_ne_zero h1
        have hcommJ : basis i₀ * matJ (V := V) = matJ (V := V) * basis i₀ :=
          hAcomm (basis i₀) (hmem i₀) (matJ (V := V)) hA.J_mem
        have hdiag_one : ∀ u : V, basis i₀ u u = 1 := by
          intro u
          have hJ := congrFun (congrFun hcommJ u) x₀
          have hJL : (basis i₀ * matJ (V := V)) u x₀ = basis i₀ u u := by
            rw [Matrix.mul_apply, Finset.sum_eq_single u]
            · simp [matJ]
            · intro z _ hzu; simp [hdiag u z (Ne.symm hzu)]
            · intro hu; exact absurd (Finset.mem_univ u) hu
          have hJR : (matJ (V := V) * basis i₀) u x₀ = 1 := by
            rw [Matrix.mul_apply, Finset.sum_eq_single x₀]
            · simp [matJ, hi₀x₀]
            · intro z _ hzx₀; simp [hdiag z x₀ hzx₀]
            · intro hx; exact absurd (Finset.mem_univ x₀) hx
          rwa [hJL, hJR] at hJ
        refine ⟨i₀, ?_⟩
        ext u v
        by_cases huv : u = v
        · subst huv; rw [hdiag_one u, Matrix.one_apply_eq]
        · rw [hdiag u v huv, Matrix.one_apply_ne huv]
      · have : IsEmpty V := not_nonempty_iff.mp hV
        exact ⟨0, Matrix.ext fun x => isEmptyElim x⟩
    rcases hid with ⟨i₀, hi₀⟩
    -- 2. Reconstruct ℕ-valued structure constants `p i j k` from `hA.mul_mem` and `0/1` entries.
    let p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ := fun i j k =>
      if hk : ∃ xy : V × V, basis k xy.1 xy.2 ≠ 0 then
        (Finset.univ.filter (fun z : V =>
          basis i hk.choose.1 z = 1 ∧ basis j z hk.choose.2 = 1)).card
      else 0
    have hp : ∀ i j, basis i * basis j = ∑ k, (p i j k : ℂ) • basis k := by
      intro i j
      have hprod_mem : basis i * basis j ∈ A := hA.mul_mem _ (hmem i) _ (hmem j)
      obtain ⟨α, hα⟩ := hspan_fun (basis i * basis j) (hspan.symm ▸ hprod_mem)
      rw [← hα]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : ∃ xy : V × V, basis k xy.1 xy.2 ≠ 0
      · set xy := hk.choose
        have hxy_nz : basis k xy.1 xy.2 ≠ 0 := hk.choose_spec
        have hk1 : basis k xy.1 xy.2 = 1 := (hzeroOne k xy.1 xy.2).resolve_left hxy_nz
        have hαk : α k = (basis i * basis j) xy.1 xy.2 := by
          have h1 := congrFun (congrFun hα xy.1) xy.2
          rwa [heval_combo α k xy.1 xy.2 hk1] at h1
        have hcount : (basis i * basis j) xy.1 xy.2 = (p i j k : ℂ) := by
          rw [Matrix.mul_apply]
          have hterm : ∀ z : V, basis i xy.1 z * basis j z xy.2 =
              if basis i xy.1 z = 1 ∧ basis j z xy.2 = 1 then (1 : ℂ) else 0 := by
            intro z
            rcases hzeroOne i xy.1 z with hi | hi <;>
              rcases hzeroOne j z xy.2 with hj | hj <;>
              simp [hi, hj]
          rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.sum_filter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hp_eq : p i j k = (Finset.univ.filter (fun z : V =>
              basis i xy.1 z = 1 ∧ basis j z xy.2 = 1)).card :=
            dite_eq_left_of_eq_true (eq_true hk)
          rw [hp_eq]
        rw [hαk, hcount]
      · have hk_zero : basis k = 0 := by
          ext x y
          by_contra hne
          exact hk ⟨(x, y), hne⟩
        rw [hk_zero, smul_zero, smul_zero]
    have hschurIdem : ∀ i, schurProduct (basis i) (basis i) = basis i := by
      intro i; ext x y
      simp only [schurProduct]
      rcases hzeroOne i x y with h | h <;> rw [h] <;> ring
    set e : Equiv.Perm (Fin (d + 1)) := Equiv.swap (0 : Fin (d + 1)) i₀ with he
    refine ⟨d, ?_, ?_⟩
    · refine
        { A := fun i => basis (e i)
          symm := fun i => hherm (e i)
          zero_is_one := ?_
          sum_is_J := ?_
          closed := ?_
          schur := ?_
          comm := ?_ }
      · show basis (e 0) = 1
        rw [he, Equiv.swap_apply_left]; exact hi₀
      · rw [Equiv.sum_comp e basis]; exact hsum
      · intro i j
        refine ⟨fun k => (p (e i) (e j) (e k) : ℂ), ?_⟩
        rw [hp (e i) (e j), Equiv.sum_comp e (fun k => (p (e i) (e j) k : ℂ) • basis k)]
      · intro i j
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          exact hschurIdem (e i)
        · rw [ite_eq_right_iff.mpr fun h => absurd h hij]
          have : e i ≠ e j := fun h => hij (e.injective h)
          exact hortho (e i) (e j) this
      · intro i j
        exact hAcomm (basis (e i)) (hmem (e i)) (basis (e j)) (hmem (e j))
    · show Submodule.span ℂ (Set.range (fun i => basis (e i))) = A
      rw [show (Set.range (fun i => basis (e i))) = Set.range basis from
        e.surjective.range_comp basis]
      exact hspan


/-! ## 6. Orbit algebras

For a set `Γ` of permutations of `V`, the `Γ`-invariant matrices form a
coherent algebra.  If `Γ` consists of automorphisms of `G` it contains
`G.adj`, hence the coherent algebra of `G`: every matrix in the coherent
closure of `G.adj` is constant on the orbits of `Aut(G)` on `V × V`. -/

/-- The **orbit algebra** of a set `Γ` of permutations of `V`: the matrices
`A` with `A (σ x) (σ y) = A x y` for all `σ ∈ Γ`. -/
def orbitAlgebra (Γ : Set (Equiv.Perm V)) :
    Submodule ℂ (Matrix V V ℂ) :=
  { carrier := { A | ∀ σ ∈ Γ, ∀ x y : V, A (σ x) (σ y) = A x y }
    add_mem' := by
      intros A B hA hB σ hσ x y
      simp [Matrix.add_apply, hA σ hσ x y, hB σ hσ x y]
    zero_mem' := by intros σ _ x y; rfl
    smul_mem' := by
      intros c A hA σ hσ x y
      simp [Matrix.smul_apply, hA σ hσ x y] }

omit [Fintype V] [DecidableEq V] in
/-- Membership in the orbit algebra, unfolded: `A` is `Γ`-invariant. -/
theorem mem_orbitAlgebra_iff (Γ : Set (Equiv.Perm V)) (A : Matrix V V ℂ) :
    A ∈ orbitAlgebra Γ ↔ ∀ σ ∈ Γ, ∀ x y : V, A (σ x) (σ y) = A x y :=
  Iff.rfl
/-- The orbit algebra is a coherent algebra. -/
theorem orbitAlgebra_isCoherentAlgebra (Γ : Set (Equiv.Perm V)) :
    Graphplay.IsCoherentAlgebra (orbitAlgebra Γ) where
  one_mem := by
    intro σ _ x y
    simp only [Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  J_mem := by intro σ _ x y; rfl
  star_mem := by
    intro A hA σ hσ x y
    simp only [Matrix.conjTranspose_apply]
    rw [hA σ hσ y x]
  mul_mem := by
    intro A hA B hB σ hσ x y
    simp only [Matrix.mul_apply]
    -- reindex the sum by `σ`.
    rw [← Equiv.sum_comp σ (fun z => A (σ x) z * B z (σ y))]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [hA σ hσ x z, hB σ hσ z y]
  schur_mem := by
    intro A hA B hB σ hσ x y
    simp only [Graphplay.schurProduct]
    rw [hA σ hσ x y, hB σ hσ x y]

/-- The coherent algebra of `G` is contained in the orbit algebra of any set of
automorphisms of `G`. -/
theorem coherentAlgebra_le_orbitAlgebra
    (G : WeightedGraph V) (Γ : Set (Equiv.Perm V))
    (hΓ_aut : ∀ σ ∈ Γ, ∀ x y : V, G.adj (σ x) (σ y) = G.adj x y) :
    Graphplay.coherentAlgebra G ≤ orbitAlgebra Γ :=
  sInf_le ⟨orbitAlgebra_isCoherentAlgebra Γ, fun σ hσ x y => hΓ_aut σ hσ x y⟩

end Frontier
end Graphplay
