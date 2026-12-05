/-
# Operator systems, coherent algebras and Bose–Mesner algebras

* `QuantumGraph n`: a unital, `*`-closed subspace of `Matrix (Fin n) (Fin n) ℂ`
  (an operator system; the non-commutative confusability graphs of
  Duan–Severini–Winter).
* `coherentAlgebra G`: the smallest subspace of `Matrix V V ℂ` containing `G.adj`,
  `1` and the all-ones matrix, closed under conjugate transpose, matrix product and
  Schur product.
* `AssociationScheme`, `BoseMesner`: a commutative association scheme and the span
  of its classes, which is a commutative coherent algebra
  (`BoseMesner.isCoherentAlgebra`, `BoseMesner.comm`; Chan, Coutinho, Tamon, Vinet,
  Zhan, arXiv:1907.04729, §3).

The game-based quantum chromatic number is defined in `Graphplay.QuantumCSP`.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST

universe u v w

open scoped Matrix

namespace Graphplay

/-! ## Operator-system quantum graphs

We work with `n × n` complex matrices throughout. A **quantum graph** is a
unital, conjugate-closed subspace. This captures the Duan-Severini-Winter
notion of a non-commutative confusability graph and subsumes classical
graphs (and weighted graphs) through their adjacency matrices.
-/

/-- A **quantum graph** on `n` vertices in the operator-system sense:
a unital, *-closed (i.e. closed under conjugate transpose) ℂ-subspace of
`Matrix (Fin n) (Fin n) ℂ`. -/
structure QuantumGraph (n : ℕ) where
  carrier : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)
  one_mem : (1 : Matrix (Fin n) (Fin n) ℂ) ∈ carrier
  star_mem : ∀ A ∈ carrier, Matrix.conjTranspose A ∈ carrier

namespace QuantumGraph

variable {n : ℕ}

/-- Convenience predicate: `A` is in the operator system. -/
def Mem (S : QuantumGraph n) (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A ∈ S.carrier

instance : Membership (Matrix (Fin n) (Fin n) ℂ) (QuantumGraph n) :=
  ⟨QuantumGraph.Mem⟩

/-- A `ℂ`-span of a set whose every generator has its conjugate transpose
back in the span is itself closed under conjugate transpose. The proof is by
`span_induction`, using that `(·)ᴴ` is conjugate-linear and the span is closed
under arbitrary scalar multiples. -/
theorem conjTranspose_mem_span_of_generators {ι : Type*}
    {s : Set (Matrix ι ι ℂ)}
    (hs : ∀ g ∈ s, Matrix.conjTranspose g ∈ Submodule.span ℂ s)
    {A : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℂ s) :
    Matrix.conjTranspose A ∈ Submodule.span ℂ s := by
  induction hA using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
      rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
      rw [Matrix.conjTranspose_smul]
      exact Submodule.smul_mem _ _ hx

/-- The trivial quantum graph: only scalars. (Classical analogue: the
edgeless graph.) -/
noncomputable def trivial (n : ℕ) : QuantumGraph n where
  carrier := Submodule.span ℂ {(1 : Matrix (Fin n) (Fin n) ℂ)}
  one_mem := Submodule.subset_span (by simp)
  star_mem := by
    intro A hA
    -- The span of the single self-adjoint element `1` is closed under `star`.
    refine conjTranspose_mem_span_of_generators ?_ hA
    intro g hg
    rw [Set.mem_singleton_iff] at hg
    subst hg
    rw [Matrix.conjTranspose_one]
    exact Submodule.subset_span (by simp)

/-- The complete operator system: all matrices. (Classical analogue: the
complete graph plus loops.) -/
noncomputable def complete (n : ℕ) : QuantumGraph n where
  carrier := ⊤
  one_mem := Submodule.mem_top
  star_mem := by intro A _; exact Submodule.mem_top

end QuantumGraph

/-! ## The coherent algebra of a classical (weighted) graph

The **coherent algebra** of `G` is the smallest unital *-subalgebra of
`Matrix V V ℂ` that contains the adjacency `G.adj` and is closed under
Schur (Hadamard, entrywise) product.

-/

/-- Schur (entrywise) product of two matrices. -/
def schurProduct {V : Type u} (A B : Matrix V V ℂ) : Matrix V V ℂ :=
  fun x y => A x y * B x y

@[simp] theorem schurProduct_zero_left {V : Type u} (B : Matrix V V ℂ) :
    schurProduct 0 B = 0 := by
  ext x y; simp [schurProduct]

@[simp] theorem schurProduct_zero_right {V : Type u} (A : Matrix V V ℂ) :
    schurProduct A 0 = 0 := by
  ext x y; simp [schurProduct]

theorem schurProduct_add_left {V : Type u} (A₁ A₂ B : Matrix V V ℂ) :
    schurProduct (A₁ + A₂) B = schurProduct A₁ B + schurProduct A₂ B := by
  ext x y; simp [schurProduct, add_mul]

theorem schurProduct_add_right {V : Type u} (A B₁ B₂ : Matrix V V ℂ) :
    schurProduct A (B₁ + B₂) = schurProduct A B₁ + schurProduct A B₂ := by
  ext x y; simp [schurProduct, mul_add]

theorem schurProduct_smul_left {V : Type u} (a : ℂ) (A B : Matrix V V ℂ) :
    schurProduct (a • A) B = a • schurProduct A B := by
  ext x y; simp [schurProduct, mul_assoc]

theorem schurProduct_smul_right {V : Type u} (a : ℂ) (A B : Matrix V V ℂ) :
    schurProduct A (a • B) = a • schurProduct A B := by
  ext x y; simp only [schurProduct, Matrix.smul_apply, smul_eq_mul]; ring

/-- A *coherent algebra structure* on `S ⊆ Matrix V V ℂ`: a unital
*-subalgebra of matrices that is also closed under the Schur product. -/
structure IsCoherentAlgebra {V : Type u} [Fintype V] [DecidableEq V]
    (S : Submodule ℂ (Matrix V V ℂ)) : Prop where
  one_mem : (1 : Matrix V V ℂ) ∈ S
  J_mem : ((fun _ _ => (1 : ℂ)) : Matrix V V ℂ) ∈ S
  star_mem : ∀ A ∈ S, Matrix.conjTranspose A ∈ S
  mul_mem : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S
  schur_mem : ∀ A ∈ S, ∀ B ∈ S, schurProduct A B ∈ S

/-- The **coherent algebra** of a weighted graph: the smallest coherent
algebra containing `G.adj`. We define it abstractly as the infimum of
all coherent-algebra subspaces containing `G.adj`. (Existence of the
infimum uses that the property is closed under intersections.) -/
noncomputable def coherentAlgebra {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Submodule ℂ (Matrix V V ℂ) :=
  sInf {S | IsCoherentAlgebra S ∧ G.adj ∈ S}

/-- The coherent algebra of `G` is itself a coherent algebra. -/
theorem coherentAlgebra_isCoherentAlgebra
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    IsCoherentAlgebra (coherentAlgebra G) := by
  -- An intersection of coherent algebras is a coherent algebra: each closure
  -- property is checked memberwise against every `S` in the defining family,
  -- using `Submodule.mem_sInf`.
  unfold coherentAlgebra
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `1` is in every coherent algebra of the family.
    exact Submodule.mem_sInf.mpr fun S hS => hS.1.one_mem
  · -- `J` (all-ones) is in every coherent algebra of the family.
    exact (@Submodule.mem_sInf ℂ (Matrix V V ℂ) _ _ _ _
      ((fun _ _ => (1 : ℂ)) : Matrix V V ℂ)).mpr fun S hS => hS.1.J_mem
  · -- closed under conjugate transpose.
    intro A hA
    exact Submodule.mem_sInf.mpr fun S hS =>
      hS.1.star_mem A (Submodule.mem_sInf.mp hA S hS)
  · -- closed under matrix product.
    intro A hA B hB
    exact Submodule.mem_sInf.mpr fun S hS =>
      hS.1.mul_mem A (Submodule.mem_sInf.mp hA S hS) B (Submodule.mem_sInf.mp hB S hS)
  · -- closed under Schur product.
    intro A hA B hB
    exact Submodule.mem_sInf.mpr fun S hS =>
      hS.1.schur_mem A (Submodule.mem_sInf.mp hA S hS) B (Submodule.mem_sInf.mp hB S hS)

/-- `G.adj` lies in its own coherent algebra. -/
theorem adj_mem_coherentAlgebra
    {V : Type u} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    G.adj ∈ coherentAlgebra G := by
  -- Every member `S` of the defining family contains `G.adj` by construction,
  -- so `G.adj` lies in their intersection.
  unfold coherentAlgebra
  exact Submodule.mem_sInf.mpr fun S hS => hS.2

/-! ## Bose-Mesner algebras

An association scheme is a finite family `{A₀, ..., A_d}` of symmetric
01-matrices summing to `J`, with `A₀ = I`, whose linear span is closed
under ordinary matrix product. The span is then automatically closed
under Schur product as well — the `Aᵢ` are precisely the Schur-product
minimal idempotents — and equals the **Bose-Mesner algebra**.
-/

/-- A **(commutative) association scheme** on `V` with `d + 1` classes.

The `A i` are the *associate matrices*: in the standard combinatorial
definition they are `0/1` matrices with pairwise-disjoint supports summing to
the all-ones matrix `J`, with `A 0 = I`.  We carry the consequences of the
`0/1`/disjoint-support data directly as the fields `schur` (the Schur-product
law `A i ∘ A j = δ_{ij} A i`) and we restrict to the **commutative** case via
`comm` (the associate matrices pairwise commute under matrix multiplication).

Commutativity is the standard Bose-Mesner setting; general association schemes
can be non-commutative. -/
structure AssociationScheme (V : Type u) [Fintype V] [DecidableEq V]
    (d : ℕ) where
  A : Fin (d + 1) → Matrix V V ℂ
  symm : ∀ i, (A i).IsHermitian
  zero_is_one : A 0 = 1
  sum_is_J : (∑ i, A i) = fun _ _ => 1
  closed : ∀ i j, ∃ c : Fin (d + 1) → ℂ, A i * A j = ∑ k, c k • A k
  /-- The Schur-product law of the `0/1` associate matrices with disjoint
  supports: `A i ∘ A j = A i` if `i = j` and `0` otherwise.  (A consequence of
  the `0/1`/disjoint-support combinatorial data, carried here as structure since
  we work with the matrices abstractly.) -/
  schur : ∀ i j, schurProduct (A i) (A j) = if i = j then A i else 0
  /-- **Commutativity** of the associate matrices under matrix multiplication.
  This restricts to commutative association schemes — the Bose-Mesner setting. -/
  comm : ∀ i j, A i * A j = A j * A i

/-- The **Bose-Mesner algebra** of an association scheme: the linear span
of its classes. -/
noncomputable def BoseMesner {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : AssociationScheme V d) : Submodule ℂ (Matrix V V ℂ) :=
  Submodule.span ℂ (Set.range S.A)

/-- The Bose-Mesner algebra is a coherent algebra. -/
theorem BoseMesner.isCoherentAlgebra
    {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : AssociationScheme V d) :
    IsCoherentAlgebra (BoseMesner S) := by
  have hgen : ∀ i, S.A i ∈ BoseMesner S := fun i =>
    Submodule.subset_span ⟨i, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `1 = A 0 ∈ span`.
    rw [← S.zero_is_one]; exact hgen 0
  · -- `J = ∑ A i ∈ span`.
    rw [← S.sum_is_J]
    exact Submodule.sum_mem _ fun i _ => hgen i
  · -- Closed under conjugate transpose: each generator is Hermitian.
    intro X hX
    refine QuantumGraph.conjTranspose_mem_span_of_generators ?_ hX
    rintro g ⟨i, rfl⟩
    rw [(S.symm i).eq]; exact Submodule.subset_span ⟨i, rfl⟩
  · -- Closed under matrix product: bilinear, generators close via `S.closed`.
    intro X hX Y hY
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        obtain ⟨c, hc⟩ := S.closed i j
        rw [hc]; exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hgen k)
      | zero => simp
      | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx
  · -- Closed under Schur product: bilinear, generators close via `S.schur`.
    intro X hX Y hY
    induction hY using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      induction hX using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        rw [S.schur i j]
        by_cases hij : i = j
        · rw [ite_eq_left hij]; exact hgen i
        · rw [ite_eq_right hij]; exact Submodule.zero_mem _
      | zero => rw [schurProduct_zero_left]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [schurProduct_add_left]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [schurProduct_smul_left]; exact Submodule.smul_mem _ _ hx
    | zero => rw [schurProduct_zero_right]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [schurProduct_add_right]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [schurProduct_smul_right]; exact Submodule.smul_mem _ _ hx

/-- The Bose-Mesner algebra is commutative under matrix multiplication. -/
theorem BoseMesner.comm
    {V : Type u} [Fintype V] [DecidableEq V] {d : ℕ}
    (S : AssociationScheme V d)
    (A B : Matrix V V ℂ) (hA : A ∈ BoseMesner S) (hB : B ∈ BoseMesner S) :
    A * B = B * A := by
  -- Commutativity is bilinear, so it suffices to check it on the spanning
  -- generators `S.A i`, where it is the `comm` field of the scheme.  We run a
  -- `span_induction` on `B` (with `A` fixed in the span), then on `A`.
  unfold BoseMesner at hA hB
  induction hB using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    -- Now `A` is general in the span; induct on `A` against the generator `S.A j`.
    induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact S.comm i j
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul, hx, hy]
  | smul a x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul, hx]

end Graphplay
