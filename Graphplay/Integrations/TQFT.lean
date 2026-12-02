/-
# Graphplay.Integrations.TQFT

## Modular data, anyon decorations and braid words

This file records the part of the (2+1)-dimensional TQFT vocabulary that
meets the Graphplay machinery (`WeightedGraph`, `EquitablePartition`).

* `ModularData` is the `S`/`T` data of a modular tensor category on a finite
  set of anyon types: twists, quantum dimensions, a unitary `S`, the modular
  relations and the Verlinde fusion coefficients.  It is inhabited by Kitaev's
  toric code `toricCode` (the quantum double `𝒟(ℤ₂)`).
* An `AnyonDecoration` labels the vertices of a weighted graph by anyon types;
  when the labelling is fusion-uniform it is the cell map of an equitable
  partition (`anyonic_equitable_partition`).
* A `BraidRepresentation` assigns unitaries to the braid generators; braid
  words then act by unitaries, multiplicatively
  (`BraidRepresentation.wordMatrix_unitary`, `wordMatrix_append`).
* Perfect state transfer between two vertices is invariant under a
  relabelling of the graph that fixes them
  (`surface_pst_isotopy_invariant`).

### Citations

* A. Kitaev. *Fault-tolerant quantum computation by anyons.*
  arXiv:quant-ph/9707021.
* A. Kitaev. *Anyons in an exactly solved model and beyond.*
  Ann. Phys. 321 (2006).
* M. Freedman, A. Kitaev, M. Larsen, Z. Wang.
  *Topological quantum computation.*  Bull. AMS 40 (2003).
* V. Turaev.  *Quantum Invariants of Knots and 3-Manifolds.*  De Gruyter.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Data.Rat.Cast.CharZero
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.Bundle
import Graphplay.QuantumGraph

open scoped Matrix
open CategoryTheory

universe u v w

namespace Graphplay
namespace TQFT

/-! ## 1. Modular tensor categories: `S` and `T` data

A **modular tensor category** (MTC) `C` is a finite, semisimple, ribbon,
non-degenerate braided fusion category over `ℂ`.  Its categorical data
includes a finite set of simple-object isomorphism classes (the "anyon
types") together with two complex matrices indexed by them:

  * the **modular S-matrix**: `S_{ab} = (1/D) · tr(braid_{a,b} ∘ braid_{b,a})`
  * the **modular T-matrix**: a diagonal matrix `T_{aa} = θ_a` of topological
    twists.

These are the generators of a projective representation of `SL₂(ℤ)` and
encode the *modular data* of the theory; the non-degeneracy axiom is
exactly invertibility of `S`.  See Kitaev (2006), Appendix E.

`ModularData` records this numerical shadow of an MTC: the matrices and the
identities they satisfy, not the category.
-/

/-- The **modular data** of a modular tensor category on a finite set
`A` of anyon types: the `S` and `T` matrices together with the total
quantum dimension `D` and the topological twists `θ`, subject to unitarity of
`S`, the modular relations and the Verlinde formula.

References: Kitaev (2006) Appendix E; Turaev, *Quantum Invariants*. -/
structure ModularData (A : Type u) [Fintype A] [DecidableEq A] where
  /-- Topological twist `θ_a` for each anyon type. -/
  twist : A → ℂ
  /-- Quantum dimension `d_a` of each anyon type. -/
  qdim : A → ℂ
  /-- Total quantum dimension `D = √(∑ d_a²)`. -/
  totalDim : ℂ
  /-- The modular `S`-matrix. -/
  S : Matrix A A ℂ
  /-- The modular `T`-matrix (encodes twists on the diagonal). -/
  T : Matrix A A ℂ
  /-- `T` is diagonal with `T_{aa} = θ_a`. -/
  T_diag : ∀ a b, T a b = if a = b then twist a else 0
  /-- The vacuum/unit object. -/
  unit : A
  /-- The vacuum has trivial twist. -/
  unit_twist : twist unit = 1
  /-- **Non-degeneracy axiom (modularity).**  In a *modular* tensor category the
  `S`-matrix is invertible.  This is a *defining* axiom of an MTC (Turaev;
  Kitaev 2006, Appendix E) — non-degeneracy of the braiding is equivalent to
  invertibility of `S` — so it is carried as structure rather than derived. -/
  S_nondegenerate : ∃ Sinv : Matrix A A ℂ, S * Sinv = 1 ∧ Sinv * S = 1
  /-- **Unitarity.**  The modular `S`-matrix is unitary. -/
  S_unitary : S * Sᴴ = 1
  /-- The total quantum dimension satisfies `D² = ∑ₐ dₐ²`. -/
  totalDim_sq : totalDim ^ 2 = ∑ a, qdim a ^ 2
  /-- **Modular `SL₂(ℤ)` relations.**  The generators satisfy `(S T)³ = μ · S²`
  and `S⁴ = ν · 1` for scalars `μ, ν` (a projective representation of the
  modular group).  Defining coherence data of the ribbon/modular structure
  (Turaev; Kitaev 2006, Appendix E). -/
  sl2z_relations : ∃ μ ν : ℂ,
    (S * T) ^ 3 = μ • (S * S) ∧ S * S * S * S = ν • 1
  /-- **Verlinde data.**  The fusion coefficients `N_{ab}^c` are non-negative
  integers recovered from `S` by the Verlinde formula
  `N_{ab}^c = ∑_x S_{ax} S_{bx} conj(S_{cx}) / S_{0x}`.  In an MTC the Verlinde
  formula is a theorem of the modular structure; we carry the resulting
  fusion-rule data as part of the modular datum (Verlinde 1988; Turaev). -/
  verlinde_fusion : ∃ N : A → A → A → ℕ, ∀ a b c,
    (N a b c : ℂ) = ∑ x, (S a x * S b x * star (S c x)) / S unit x

namespace ModularData

variable {A : Type u} [Fintype A] [DecidableEq A]

/-- **Non-degeneracy of `S`.**  In a *modular*
tensor category the `S`-matrix is invertible — this is the non-degenerate-braiding
axiom (Kitaev 2006, Appendix E), carried as the `S_nondegenerate` field. -/
theorem S_invertible (M : ModularData A) : ∃ Sinv : Matrix A A ℂ,
    M.S * Sinv = 1 ∧ Sinv * M.S = 1 :=
  M.S_nondegenerate

/-- **`SL₂(ℤ)` relations.**  The modular
`S` and `T` matrices generate a projective representation of the modular group:
`(S T)³ = μ · S²` and `S⁴ = ν · 1` for scalars `μ, ν` (carried as the
`sl2z_relations` field). -/
theorem modular_relations (M : ModularData A) :
    ∃ μ ν : ℂ, (M.S * M.T) ^ 3 = μ • (M.S * M.S) ∧ M.S * M.S * M.S * M.S = ν • 1 :=
  M.sl2z_relations

/-- **Verlinde formula.**  The fusion
coefficients `N_{ab}^c` are recovered from the `S`-matrix via
`N_{ab}^c = ∑_x (S_{ax} S_{bx} conj(S_{cx})) / S_{0x}` (carried as the
`verlinde_fusion` field; in a genuine MTC this is a theorem of the modular
structure). -/
theorem verlinde (M : ModularData A) :
    ∃ N : A → A → A → ℕ,
      ∀ a b c, (N a b c : ℂ) = ∑ x, (M.S a x * M.S b x * star (M.S c x)) / M.S M.unit x :=
  M.verlinde_fusion

end ModularData

/-! ### The toric code `𝒟(ℤ₂)`

Kitaev's toric code is the quantum double of `ℤ₂`.  It has four abelian anyons
`1, e, m, ε`, indexed here by `Fin 4` in that order, with

`S = ½ · [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]`,
`T = diag(1, 1, 1, -1)`.

The rows of `2S` are the characters of `ℤ₂ × ℤ₂`, so the Verlinde formula
returns the group law of `ℤ₂ × ℤ₂` as fusion rules: `e × m = ε`, and every
anyon is its own antiparticle.  All entries are rational, so the identities are
checked entrywise over `ℚ` and transported to `ℂ` along `Rat.castHom ℂ`. -/

/-- The toric-code `S`-matrix over `ℚ`. -/
def toricSQ : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1/2, 1/2, 1/2, 1/2;
     1/2, 1/2, -1/2, -1/2;
     1/2, -1/2, 1/2, -1/2;
     1/2, -1/2, -1/2, 1/2]

/-- The toric-code twists over `ℚ`: the fermion `ε` has twist `-1`. -/
def toricTwistQ : Fin 4 → ℚ := ![1, 1, 1, -1]

/-- The toric-code fusion coefficients: `N a b c = 1` exactly when
`a + b = c` in `ℤ₂ × ℤ₂` (bitwise xor of the indices). -/
def toricFusion (a b c : Fin 4) : ℕ :=
  if a.val ^^^ b.val = c.val then 1 else 0

theorem toricSQ_mul_self : toricSQ * toricSQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toricSQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem toricSQ_transpose : toricSQᵀ = toricSQ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toricSQ]

/-- The product `S · T` of the toric code over `ℚ`. -/
def toricSTQ : Matrix (Fin 4) (Fin 4) ℚ :=
  !![1/2, 1/2, 1/2, -1/2;
     1/2, 1/2, -1/2, 1/2;
     1/2, -1/2, 1/2, 1/2;
     1/2, -1/2, -1/2, -1/2]

theorem toricSQ_mul_T : toricSQ * Matrix.diagonal toricTwistQ = toricSTQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toricSQ, toricSTQ, toricTwistQ, Matrix.mul_apply, Matrix.diagonal_apply] <;>
    norm_num

theorem toricSTQ_mul_self : toricSTQ * toricSTQ = toricSTQᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toricSTQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem toricSTQ_transpose_mul : toricSTQᵀ * toricSTQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toricSTQ, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

theorem toricSQ_mul_T_pow_three :
    (toricSQ * Matrix.diagonal toricTwistQ) ^ 3 = toricSQ * toricSQ := by
  rw [toricSQ_mul_T, pow_succ, pow_two, toricSTQ_mul_self, toricSTQ_transpose_mul,
    toricSQ_mul_self]

theorem toricSQ_verlinde : ∀ a b c : Fin 4,
    (toricFusion a b c : ℚ) =
      ∑ x, toricSQ a x * toricSQ b x * toricSQ c x / toricSQ 0 x := by
  intro a b c
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [toricFusion, toricSQ, Fin.sum_univ_four] <;> norm_num

/-- The toric-code `S`-matrix over `ℂ`. -/
noncomputable def toricS : Matrix (Fin 4) (Fin 4) ℂ :=
  (Rat.castHom ℂ).mapMatrix toricSQ

/-- The toric-code `T`-matrix over `ℂ`. -/
noncomputable def toricT : Matrix (Fin 4) (Fin 4) ℂ :=
  (Rat.castHom ℂ).mapMatrix (Matrix.diagonal toricTwistQ)

/-- The toric-code `S`-matrix is an involution: `S² = 1` (charge conjugation is
trivial, every anyon being its own antiparticle). -/
theorem toricS_mul_self : toricS * toricS = 1 := by
  unfold toricS
  rw [← map_mul, toricSQ_mul_self, map_one]

/-- The toric-code `S`-matrix is real symmetric, hence self-adjoint. -/
theorem toricS_conjTranspose : toricSᴴ = toricS := by
  ext i j
  have h : toricSQ j i = toricSQ i j := congrFun (congrFun toricSQ_transpose i) j
  simp only [toricS, Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    eq_ratCast, Complex.star_def, map_ratCast, h]

/-- `(S T)³ = S²` for the toric code: its chiral central charge vanishes
mod 8, so the `SL₂(ℤ)` representation is linear rather than projective. -/
theorem toricS_mul_T_pow_three : (toricS * toricT) ^ 3 = toricS * toricS := by
  unfold toricS toricT
  rw [← map_mul, ← map_pow, toricSQ_mul_T_pow_three, map_mul]

/-- **Kitaev's toric code** `𝒟(ℤ₂)` as modular data: anyons `1, e, m, ε`
(`Fin 4`), all of quantum dimension `1`, total dimension `2`, twists
`(1, 1, 1, -1)`. -/
noncomputable def toricCode : ModularData (Fin 4) where
  twist := fun a => Rat.castHom ℂ (toricTwistQ a)
  qdim := fun _ => 1
  totalDim := 2
  S := toricS
  T := toricT
  T_diag := by
    intro a b
    simp only [toricT, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs
    · rfl
    · exact map_zero _
  unit := 0
  unit_twist := by simp [toricTwistQ]
  S_nondegenerate := ⟨toricS, toricS_mul_self, toricS_mul_self⟩
  S_unitary := by rw [toricS_conjTranspose, toricS_mul_self]
  totalDim_sq := by norm_num [Finset.sum_const, Finset.card_univ]
  sl2z_relations := by
    refine ⟨1, 1, ?_, ?_⟩
    · rw [one_smul, toricS_mul_T_pow_three]
    · rw [one_smul, Matrix.mul_assoc, toricS_mul_self, Matrix.mul_one]
  verlinde_fusion := by
    refine ⟨toricFusion, fun a b c => ?_⟩
    have h := congrArg (fun q : ℚ => (q : ℂ)) (toricSQ_verlinde a b c)
    simp only [Rat.cast_natCast, Rat.cast_sum, Rat.cast_div, Rat.cast_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [toricS, RingHom.mapMatrix_apply, Matrix.map_apply, eq_ratCast,
      Complex.star_def, map_ratCast]

instance : Nonempty (ModularData (Fin 4)) := ⟨toricCode⟩

/-- The toric-code fusion rule `e × m = ε`. -/
theorem toricFusion_e_m : toricFusion 1 2 3 = 1 := by decide

/-- Toric-code fusion is the group law of `ℤ₂ × ℤ₂`: each pair of anyons fuses
to exactly one anyon. -/
theorem toricFusion_unique : ∀ a b : Fin 4,
    ∃ c, toricFusion a b c = 1 ∧ ∀ c', toricFusion a b c' = 1 → c' = c := by
  decide

/-- The mutual braiding of `e` and `m` is `-1`: `S_{e m} / S_{1 1} = -1`, the
Aharonov–Bohm sign that makes their composite `ε` a fermion. -/
theorem toricCode_braid_e_m :
    toricCode.S 1 2 / toricCode.S 0 0 = -1 := by
  have h : toricSQ 1 2 / toricSQ 0 0 = -1 := by simp [toricSQ]
  have h' := congrArg (fun q : ℚ => (q : ℂ)) h
  simp only [Rat.cast_div, Rat.cast_neg, Rat.cast_one] at h'
  simpa [toricCode, toricS, RingHom.mapMatrix_apply] using h'

/-! ## 2. Anyonic decorations of surface-embedded graphs

A **surface-embedded weighted graph** has an underlying weighted graph `G`
plus a (topological) surface in which it is cellularly embedded.  An
**anyonic decoration** assigns to each vertex an anyon type and to each
face a fusion-tree state; we abstract just the vertex-level data here. -/

/-- An **anyonic decoration** of a `WeightedGraph G` with respect to modular
data `M` is a labelling of each vertex by an anyon type. -/
structure AnyonDecoration {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) {A : Type v} [Fintype A] [DecidableEq A]
    (M : ModularData A) where
  /-- The anyon type at each vertex. -/
  label : V → A
  /-- Adjacency respects fusion: if `x ~ y` then the anyon types `label x`
  and `label y` have a non-zero fusion channel.

  We make the Verlinde content explicit using the stored `S`-matrix.  The
  fusion coefficient `N_{ab}^c = ∑ₓ (S_{ax} S_{bx} conj(S_{cx})) / S_{0x}`
  (Verlinde formula, with `0 = M.unit` the vacuum) is a non-negative integer;
  a *non-zero fusion channel* between `a = label x` and `b = label y` is the
  existence of some anyon type `c` for which this coefficient is non-zero.
  This is the discrete shadow of "adjacent decorated vertices can fuse". -/
  fusionCompat : ∀ x y : V, G.adj x y ≠ 0 →
    ∃ c : A, (∑ z, (M.S (label x) z * M.S (label y) z * star (M.S c z))
                / M.S M.unit z) ≠ 0

/-- The **topological sector partition** induced by an anyonic decoration:
two vertices are in the same cell when they carry the same anyon type. -/
def AnyonDecoration.sectorPartition
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {A : Type v} [Fintype A] [DecidableEq A]
    {M : ModularData A} (D : AnyonDecoration G M) : V → A :=
  D.label

/-- **The sector partition of a fusion-uniform decoration.**  If any two
vertices of the same anyon type have the same total weight into each anyon
type (`hUniform`), the labelling `D.label` is the cell map of an equitable
partition of `G` indexed by anyon types. -/
def anyonic_equitable_partition
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {A : Type v} [Fintype A] [DecidableEq A]
    {M : ModularData A} (D : AnyonDecoration G M)
    (hUniform : ∀ (a b : A) (x y : V),
      D.label x = a → D.label y = a →
      (∑ z, (if D.label z = b then G.adj x z else 0)) =
      (∑ z, (if D.label z = b then G.adj y z else 0))) :
    EquitablePartition G A where
  cells := D.label
  uniform := by
    intro i j x y hx hy
    exact hUniform i j x y hx hy

/-! ## 3. Braid-group representations

A braid representation assigns a unitary to each elementary braid, subject to
the far-commutation and Yang–Baxter relations.  A braid word is a list of
generators and inverses; it acts by the product of the corresponding unitaries
and their adjoints. -/

/-- A `BraidRepresentation` on a decorated graph: a unitary on the vertex
space for each of the `n` elementary braids, satisfying the braid relations.

Reference: Freedman-Kitaev-Larsen-Wang (2003), §3. -/
structure BraidRepresentation
    {V : Type u} [Fintype V] [DecidableEq V]
    {G : WeightedGraph V} {A : Type v} [Fintype A] [DecidableEq A]
    {M : ModularData A} (D : AnyonDecoration G M) (n : ℕ) where
  /-- The action of the `i`-th elementary braid `σᵢ` on the underlying
  Hilbert space (as a matrix on `V`). -/
  σ : Fin n → Matrix V V ℂ
  /-- Each elementary braid is unitary. -/
  unitary : ∀ i, (σ i) * (σ i)ᴴ = 1
  /-- Far-commutation relation: `σᵢ σⱼ = σⱼ σᵢ` when `|i - j| ≥ 2`. -/
  far_comm : ∀ i j : Fin n, (i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) →
    σ i * σ j = σ j * σ i
  /-- Yang-Baxter relation: `σᵢ σᵢ₊₁ σᵢ = σᵢ₊₁ σᵢ σᵢ₊₁`. -/
  yang_baxter : ∀ i : Fin n, ∀ h : i.val + 1 < n,
    σ i * σ ⟨i.val + 1, h⟩ * σ i =
      σ ⟨i.val + 1, h⟩ * σ i * σ ⟨i.val + 1, h⟩

namespace BraidRepresentation

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : WeightedGraph V} {A : Type v} [Fintype A] [DecidableEq A]
  {M : ModularData A} {D : AnyonDecoration G M} {n : ℕ}

/-- The elementary braids of a `BraidRepresentation` are unitary in the genuine
two-sided sense `σᵢ σᵢᴴ = 1 = σᵢᴴ σᵢ`.  Over a finite vertex type the right
inverse `(σ i)ᴴ` recorded in the `unitary` field is automatically a left inverse
as well (`Matrix.mul_eq_one_comm`); this packages both. -/
theorem sigma_unitary_two_sided (R : BraidRepresentation D n) (i : Fin n) :
    (R.σ i) * (R.σ i)ᴴ = 1 ∧ (R.σ i)ᴴ * (R.σ i) = 1 :=
  ⟨R.unitary i, mul_eq_one_comm.mp (R.unitary i)⟩

/-- A **braid word** of length `ℓ` in the elementary generators of a braid
representation: a list of `(generator-index, sign)` letters, each letter being a
generator `σᵢ` (`sign = false`) or its inverse `σᵢ⁻¹ = σᵢᴴ` (`sign = true`).
This is the genuine free-group-on-generators datum whose image under the
representation is a braid-gate. -/
abbrev Word (_R : BraidRepresentation D n) : Type :=
  List (Fin n × Bool)

/-- The matrix realizing a single braid letter: `σᵢ` for `sign = false`,
its unitary inverse `σᵢᴴ` for `sign = true`. -/
noncomputable def letterMatrix (R : BraidRepresentation D n) (l : Fin n × Bool) :
    Matrix V V ℂ :=
  if l.2 then (R.σ l.1)ᴴ else R.σ l.1

/-- The representation of a braid word: the ordered matrix product of its
letters (the identity on the empty word).  This is the image of the word under
the braid-group representation `ρ : B_n → U(ℋ)`. -/
noncomputable def wordMatrix (R : BraidRepresentation D n) : R.Word → Matrix V V ℂ
  | [] => 1
  | l :: w => R.letterMatrix l * R.wordMatrix w

@[simp] theorem wordMatrix_nil (R : BraidRepresentation D n) :
    R.wordMatrix [] = 1 := rfl

@[simp] theorem wordMatrix_cons (R : BraidRepresentation D n)
    (l : Fin n × Bool) (w : R.Word) :
    R.wordMatrix (l :: w) = R.letterMatrix l * R.wordMatrix w := rfl

/-- Each braid letter is unitary (both `σᵢ` and `σᵢᴴ` are). -/
theorem letterMatrix_unitary (R : BraidRepresentation D n) (l : Fin n × Bool) :
    (R.letterMatrix l) * (R.letterMatrix l)ᴴ = 1 ∧
    (R.letterMatrix l)ᴴ * (R.letterMatrix l) = 1 := by
  obtain ⟨hru, hlu⟩ := R.sigma_unitary_two_sided l.1
  unfold letterMatrix
  by_cases hb : l.2
  · simp only [hb, ite_true, Matrix.conjTranspose_conjTranspose]
    exact ⟨hlu, hru⟩
  · simp only [hb, Bool.false_eq_true, ite_false]
    exact ⟨hru, hlu⟩

/-- **Braid words act by unitaries.**  The representation of every braid
word is a unitary matrix: `ρ(w) · ρ(w)ᴴ = 1 = ρ(w)ᴴ · ρ(w)`.  This is the genuine
group-homomorphism content — the image of `B_n` lands in the unitary group `U(V)`
— proved by induction on the word from the (two-sided) unitarity of the
generators.  It is exactly what makes a braid word a legitimate quantum gate. -/
theorem wordMatrix_unitary (R : BraidRepresentation D n) (w : R.Word) :
    (R.wordMatrix w) * (R.wordMatrix w)ᴴ = 1 ∧
    (R.wordMatrix w)ᴴ * (R.wordMatrix w) = 1 := by
  induction w with
  | nil => simp
  | cons l w ih =>
    obtain ⟨ihr, ihl⟩ := ih
    obtain ⟨hlr, hll⟩ := R.letterMatrix_unitary l
    rw [wordMatrix_cons, Matrix.conjTranspose_mul]
    refine ⟨?_, ?_⟩
    · -- (ML · MW)(ML · MW)ᴴ = ML (MW MWᴴ) MLᴴ = ML · MLᴴ = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (R.wordMatrix w), ihr,
        Matrix.one_mul, hlr]
    · -- (ML · MW)ᴴ(ML · MW) = MWᴴ (MLᴴ ML) MW = MWᴴ MW = 1
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc ((R.letterMatrix l)ᴴ), hll,
        Matrix.one_mul, ihl]

/-- The word representation is multiplicative under concatenation:
`ρ(v ++ w) = ρ(v) · ρ(w)`.  (Functoriality of the braid-group representation.) -/
theorem wordMatrix_append (R : BraidRepresentation D n) (v w : R.Word) :
    R.wordMatrix (v ++ w) = R.wordMatrix v * R.wordMatrix w := by
  induction v with
  | nil => simp
  | cons l v ih => rw [List.cons_append, wordMatrix_cons, wordMatrix_cons, ih,
      Matrix.mul_assoc]

end BraidRepresentation

/-! ## 4. Surface PST is a topological invariant

**Statement.**  If `G` is embedded on a closed surface `Σ` and admits
perfect state transfer between two vertices `u v ∈ V(G)` carrying
abelian anyons, then any graph `G'` obtained from `G` by an *isotopy*
of `Σ` (i.e. by sliding edges through faces without crossing) also admits
PST between the corresponding two vertices.

This is the topological-invariance face of `PST.lean`: the existence of
PST between anyon insertion points is a property of the surface, not of
the graph.  Compare Kitaev (2006), §10 (worldline operators) and Bachman-
Tamon (1108.0339) for the equitable-partition derivation of PST. -/

/-- An **isotopy of a surface-embedded graph**.  Beyond the continuous path of
graphs (the topological data), we record the genuine *combinatorial shadow* of
an ambient isotopy: a vertex relabelling `relabel : V ≃ V` carrying `G`'s
adjacency to `G'`'s (`adj_relabel`).  An ambient isotopy of `Σ` deforms the
embedding without crossing edges, so it induces precisely such a relabelling of
the (finite) vertex set — and the abstract path `path 0 = G`, `path 1 = G'` is
its continuous interpolation.

The relabelling is what the invariance theorem uses: an arbitrary continuous
path of graphs need not preserve PST at a fixed time. -/
structure SurfaceIsotopy {V : Type u} [Fintype V] [DecidableEq V]
    (G G' : WeightedGraph V) where
  /-- The continuous path of graphs at time `t : ℝ` (topological data). -/
  path : ℝ → WeightedGraph V
  start : path 0 = G
  finish : path 1 = G'
  /-- The induced vertex relabelling (combinatorial shadow of the isotopy). -/
  relabel : V ≃ V
  /-- The relabelling carries `G`'s adjacency to `G'`'s:
  `G'.adj (relabel x) (relabel y) = G.adj x y`. -/
  adj_relabel : ∀ x y : V, G'.adj (relabel x) (relabel y) = G.adj x y

/-- Predicate "PST occurs between `u` and `v` in `G` at time `t`": the
continuous-time quantum walk `U(t) = exp(-i t · G.adj)` has unit-modulus
`(u, v)`-amplitude.  This is the genuine perfect-state-transfer condition,
matching `Graphplay.PST.IsPST` (`‖G.evolve t u v‖ = 1`). -/
def HasPST {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (t : ℝ) : Prop :=
  ‖G.evolve t u v‖ = 1

/-- **An isotopy relabelling fixing `u, v` preserves the `(u,v)` propagator
amplitude.**  If a vertex relabelling `e` carries `G` to `G'`
(`G'.adj (e x)(e y) = G.adj x y`) and fixes both `u` and `v`, then the CTQW
propagator entries agree: `G'.evolve t u v = G.evolve t u v`.

Proof: the relabelling makes `G'.adj = G.adj.submatrix e.symm e.symm`, so the
propagators are permutation-conjugate (`G'.evolve t = P · G.evolve t · P⁻¹` for
the permutation matrix `P` of `e.symm`, via `Matrix.exp_conj`); evaluating the
`(u,v)` entry of the conjugate reindexes to `G.evolve t (e u)(e v)`, which the
fixing hypotheses `e u = u`, `e v = v` collapse to `G.evolve t u v`. -/
theorem evolve_entry_relabel_fixed
    {V : Type u} [Fintype V] [DecidableEq V]
    (G G' : WeightedGraph V) (t : ℝ) (e : V ≃ V)
    (he : ∀ x y : V, G'.adj (e x) (e y) = G.adj x y) {u v : V}
    (hu : e u = u) (hv : e v = v) :
    G'.evolve t u v = G.evolve t u v := by
  set P : Matrix V V ℂ := e.symm.toPEquiv.toMatrix with hP
  have hrinv : P * e.toPEquiv.toMatrix = 1 := by
    rw [hP, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.symm_trans_self,
      Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
  have hPunit : IsUnit P := ⟨⟨P, e.toPEquiv.toMatrix, hrinv, mul_eq_one_comm.mp hrinv⟩, rfl⟩
  have hinv : P⁻¹ = e.toPEquiv.toMatrix := Matrix.inv_eq_right_inv hrinv
  have hsu : e.symm u = u := e.symm_apply_eq.mpr hu.symm
  have hsv : e.symm v = v := e.symm_apply_eq.mpr hv.symm
  have hadjsub : G'.adj = G.adj.submatrix e.symm e.symm := by
    ext a b
    show G'.adj a b = G.adj (e.symm a) (e.symm b)
    have := he (e.symm a) (e.symm b)
    rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  have hconj : G'.evolve t = P * G.evolve t * P⁻¹ := by
    show NormedSpace.exp (-(Complex.I * (t : ℂ)) • G'.adj)
        = P * NormedSpace.exp (-(Complex.I * (t : ℂ)) • G.adj) * P⁻¹
    rw [← Matrix.exp_conj P _ hPunit]
    congr 1
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [hinv, hP, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, hadjsub]
    ext a b; simp [Matrix.submatrix_apply]
  rw [hconj, hinv, hP, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  simp only [Matrix.submatrix_apply, id_eq, hsu, hsv]

/-- **Surface PST is topologically invariant.**  An isotopy of the
ambient surface whose induced vertex relabelling **fixes the two distinguished
vertices** `u, v` preserves the existence of perfect state transfer between them.

The fixing hypotheses `H.relabel u = u`, `H.relabel v = v` are the genuine
content of "the two anyon insertion points are not moved by the isotopy" — PST
*between two specific punctures* is a property of the surface relative to those
punctures.  The amplitudes agree exactly (`evolve_entry_relabel_fixed`), so the
unit-modulus PST condition transfers in both directions. -/
theorem surface_pst_isotopy_invariant
    {V : Type u} [Fintype V] [DecidableEq V]
    (G G' : WeightedGraph V) (H : SurfaceIsotopy G G')
    (u v : V) (t : ℝ)
    (hu : H.relabel u = u) (hv : H.relabel v = v) :
    HasPST G u v t ↔ HasPST G' u v t := by
  have hentry : G'.evolve t u v = G.evolve t u v :=
    evolve_entry_relabel_fixed G G' t H.relabel H.adj_relabel hu hv
  unfold HasPST
  rw [hentry]

/-! ## 5. Heawood envelopes and anyon families

We list explicit small anyon-like systems whose underlying graph is the
Heawood envelope `K_{h(g)}` of `Graphplay/Bundle.lean`. -/

/-- The Heawood envelope size on the orientable surface of genus `g`:
`h(g) = ⌊ (7 + √(1 + 48 g)) / 2 ⌋`.  Re-export from `Bundle.lean`. -/
noncomputable abbrev surfaceHeawood (g : ℕ) : ℕ := Graphplay.GraphBundle.Heawood g

/-- **Torus (`g = 1`).**  `h(1) = 7`, the famous Heawood number for the
torus, so the envelope is `K_7`;
seven is also the number of simple objects of `SU(2)_5`. -/
theorem torus_envelope_seven : surfaceHeawood 1 = 7 := by
  -- `h(1) = ⌊(7 + √(1 + 48))/2⌋ = ⌊(7 + 7)/2⌋ = ⌊7⌋ = 7`, using `√49 = 7`.
  show Graphplay.GraphBundle.Heawood 1 = 7
  unfold Graphplay.GraphBundle.Heawood
  have h49 : (1 : ℝ) + 48 * (1 : ℕ) = 49 := by norm_num
  rw [h49]
  have hsqrt : Real.sqrt 49 = 7 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]
  norm_num

/-! ## 6. Summary

  * `ModularData` (§1) packages the `S`/`T` data of an MTC and is inhabited by
    the toric code `toricCode`, with fusion rules `toricFusion` (the group law
    of `ℤ₂ × ℤ₂`) and mutual braiding `toricCode_braid_e_m`;
  * `AnyonDecoration` (§2) labels a `WeightedGraph` by anyon types;
    `anyonic_equitable_partition` turns a fusion-uniform labelling into an
    equitable partition;
  * `BraidRepresentation` (§3): braid words act by unitaries
    (`wordMatrix_unitary`), multiplicatively (`wordMatrix_append`);
  * `SurfaceIsotopy` (§4): PST between fixed vertices is invariant under
    relabelling (`surface_pst_isotopy_invariant`);
  * `surfaceHeawood` (§5): the torus has Heawood number `7`
    (`torus_envelope_seven`).
-/

end TQFT
end Graphplay
