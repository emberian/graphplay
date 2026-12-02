/-
# Graphplay.StdLib.CompleteMultipartite

Standard-library entry for **complete multipartite graphs**
`K_{n_1, n_2, …, n_k}`: the graph on the disjoint union of `k` parts of
sizes `n_1, …, n_k`, with every pair of vertices in *different* parts
adjacent and every pair in the *same* part non-adjacent.

Complete multipartite graphs are *Laplacian integral*: their Laplacian
spectrum is `{0, n_1 + ⋯ + n_k - n_i (with multiplicity n_i - 1), n}`.

We package the family, exhibit the explicit eigenvalues
(`completeMultipartite_laplacian_spectrum`), prove that they exhaust the
spectrum (`completeMultipartite_spectrum_subset`), and conclude Laplacian
integrality (`completeMultipartite_laplacian_integral`).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Multiset.Basic
import Graphplay.Weighted
import Graphplay.PST

open scoped Matrix Real
open Real

universe u

namespace Graphplay
namespace StdLib

/-! ## The complete multipartite graph `K_{n_1, …, n_k}` -/

/-- The **part-index** type of a multiset of part sizes
`parts : Multiset ℕ`: a sigma-type pairing each part index `i` with a
vertex `j : Fin (parts.toList.get i)` inside part `i`. -/
abbrev CompleteMultipartiteV (parts : List ℕ) : Type :=
  Σ i : Fin parts.length, Fin (parts.get i)

/-- The **complete multipartite graph** `K_{n_1, …, n_k}` as a weighted
graph on `CompleteMultipartiteV parts`: edge weight `1` between vertices
in different parts; `0` between vertices in the same part.

(Multiset input is canonicalised to a list for indexing; the underlying
graph is the same up to relabelling.) -/
noncomputable def CompleteMultipartite (parts : List ℕ) :
    WeightedGraph (CompleteMultipartiteV parts) where
  adj := fun x y => if x.1 ≠ y.1 then (1 : ℂ) else 0
  herm := by
    -- Symmetric real 0/1 matrix: `x.1 ≠ y.1 ↔ y.1 ≠ x.1`, and `star` fixes `0`, `1`.
    ext x y
    dsimp only [Matrix.conjTranspose, Matrix.transpose, Matrix.map, Matrix.of_apply]
    rw [apply_ite (star : ℂ → ℂ), star_one, star_zero]
    -- Goal: `(if y.1 ≠ x.1 then 1 else 0) = if x.1 ≠ y.1 then 1 else 0`.
    by_cases h : x.1 = y.1
    · rw [ite_eq_right (not_not.mpr h.symm), ite_eq_right (not_not.mpr h)]
    · rw [ite_eq_left (Ne.symm h), ite_eq_left h]
  loopless := by
    intro v
    simp

/-- The **multiset-flavoured constructor**: choose any list
representative of the multiset of part sizes. -/
noncomputable def CompleteMultipartite' (parts : Multiset ℕ) :
    WeightedGraph (CompleteMultipartiteV parts.toList) :=
  CompleteMultipartite parts.toList

/-! ## Laplacian spectrum (Laplacian-integral) -/

/-- The **Laplacian matrix** of a `WeightedGraph`: `L = D - A` where
`D` is the diagonal of row sums.  (Restated locally for self-containment.) -/
noncomputable def laplacian {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Matrix V V ℂ :=
  Matrix.diagonal (fun v => ∑ u, G.adj v u) - G.adj


/-! ## Explicit Laplacian eigen-computation (proven, non-vacuous)

We diagonalise the complete-multipartite Laplacian block-by-block.  Writing
`n = parts.sum` and `p_i = parts.get i`, the diagonal of `L` at a vertex in part
`i` is `n - p_i`, and `(A f)` at that vertex is `S - P_i` where `S = ∑ f` and
`P_i` is the part-`i` partial sum.  From this `L`-action formula we exhibit
genuine eigenvectors for `0` (all-ones), `n` (a part-constant vector with
`∑ p_i c_i = 0`, needing `≥ 2` parts), and `n - p_{i0}` (a within-part-`i0`
zero-sum vector, needing `p_{i0} ≥ 2`).  Each carries an explicit nonzero
witness, so every membership below is non-vacuous. -/

/-- Bridge: a nonzero vector `v` with `A v = (μ:ℂ) • v` puts `μ ∈ spectrum ℝ A`. -/
theorem cm_mem_spectrum_of_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (μ : ℝ) (v : V → ℂ) (hv : v ≠ 0)
    (heig : A.mulVec v = (μ : ℂ) • v) : μ ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  intro hunit
  have hker : (algebraMap ℝ (Matrix V V ℂ) μ - A).mulVec v = 0 := by
    have halg : (algebraMap ℝ (Matrix V V ℂ) μ).mulVec v = (μ : ℂ) • v := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Complex.coe_smul]
    rw [Matrix.sub_mulVec, halg, heig, sub_self]
  have hinj := (Matrix.mulVec_injective_iff_isUnit).mpr hunit
  exact hv (hinj (by rw [hker, Matrix.mulVec_zero]))

/-- Adjacency `mulVec` formula. -/
theorem cm_adj_mulVec (parts : List ℕ) (f : CompleteMultipartiteV parts → ℂ)
    (i : Fin parts.length) (j : Fin (parts.get i)) :
    ((CompleteMultipartite parts).adj.mulVec f) ⟨i, j⟩
      = (∑ v, f v) - (∑ j' : Fin (parts.get i), f ⟨i, j'⟩) := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [show (∑ k : CompleteMultipartiteV parts,
        (CompleteMultipartite parts).adj ⟨i,j⟩ k * f k)
      = ∑ k : Σ i : Fin parts.length, Fin (parts.get i),
        (CompleteMultipartite parts).adj ⟨i,j⟩ k * f k from rfl]
  rw [Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i))
        (fun k => (CompleteMultipartite parts).adj ⟨i,j⟩ k * f k)]
  have hadj : ∀ (i' : Fin parts.length) (j' : Fin (parts.get i')),
      (CompleteMultipartite parts).adj ⟨i,j⟩ ⟨i',j'⟩
        = if i ≠ i' then (1:ℂ) else 0 := fun i' j' => rfl
  simp_rw [hadj]
  have step : ∀ i' : Fin parts.length,
      (∑ j' : Fin (parts.get i'), (if i ≠ i' then (1:ℂ) else 0) * f ⟨i',j'⟩)
        = (if i ≠ i' then (∑ j' : Fin (parts.get i'), f ⟨i',j'⟩) else 0) := by
    intro i'
    by_cases h : i = i'
    · simp [h]
    · simp [h]
  simp_rw [step]
  have hS : (∑ v, f v)
      = ∑ i' : Fin parts.length, ∑ j' : Fin (parts.get i'), f ⟨i',j'⟩ :=
    Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i)) f
  rw [hS]
  set P : Fin parts.length → ℂ := fun i' => ∑ j' : Fin (parts.get i'), f ⟨i',j'⟩ with hP
  have key : ∀ i' : Fin parts.length,
      (if i ≠ i' then P i' else 0) = P i' - (if i' = i then P i' else 0) := by
    intro i'
    by_cases h : i = i'
    · simp [h]
    · rw [ite_eq_left h, ite_eq_right (fun e => h e.symm), sub_zero]
  rw [Finset.sum_congr rfl (fun i' _ => key i')]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i P]
  rw [ite_eq_left (Finset.mem_univ i)]

/-- Diagonal (row sum) at `⟨i,j⟩`: `n - parts.get i`. -/
theorem cm_rowsum (parts : List ℕ) (i : Fin parts.length) (j : Fin (parts.get i)) :
    (∑ u, (CompleteMultipartite parts).adj ⟨i,j⟩ u)
      = (parts.sum : ℂ) - (parts.get i : ℂ) := by
  rw [show (∑ u, (CompleteMultipartite parts).adj ⟨i,j⟩ u)
      = ∑ u : Σ i : Fin parts.length, Fin (parts.get i),
        (CompleteMultipartite parts).adj ⟨i,j⟩ u from rfl]
  rw [Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i))
        (fun u => (CompleteMultipartite parts).adj ⟨i,j⟩ u)]
  have hadj : ∀ (i' : Fin parts.length) (j' : Fin (parts.get i')),
      (CompleteMultipartite parts).adj ⟨i,j⟩ ⟨i',j'⟩
        = if i ≠ i' then (1:ℂ) else 0 := fun i' j' => rfl
  simp_rw [hadj]
  -- ∑_{i'} ∑_{j'} (if i ≠ i' then 1 else 0) = ∑_{i'} (if i ≠ i' then parts.get i' else 0)
  have step : ∀ i' : Fin parts.length,
      (∑ _j' : Fin (parts.get i'), (if i ≠ i' then (1:ℂ) else 0))
        = (if i ≠ i' then (parts.get i' : ℂ) else 0) := by
    intro i'
    by_cases h : i = i'
    · simp [h]
    · simp [h]
  simp_rw [step]
  -- ∑_{i'} (if i ≠ i' then parts.get i' else 0) = (∑_{i'} parts.get i') - parts.get i
  have key : ∀ i' : Fin parts.length,
      (if i ≠ i' then (parts.get i' : ℂ) else 0)
        = (parts.get i' : ℂ) - (if i' = i then (parts.get i' : ℂ) else 0) := by
    intro i'
    by_cases h : i = i'
    · simp [h]
    · rw [ite_eq_left h, ite_eq_right (fun e => h e.symm), sub_zero]
  rw [Finset.sum_congr rfl (fun i' _ => key i')]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i (fun i' => (parts.get i' : ℂ))]
  rw [ite_eq_left (Finset.mem_univ i)]
  congr 1
  rw [← Nat.cast_sum]
  congr 1
  rw [← List.sum_ofFn (f := parts.get), List.ofFn_get]

/-- Laplacian `mulVec` formula. -/
theorem cm_laplacian_mulVec (parts : List ℕ) (f : CompleteMultipartiteV parts → ℂ)
    (i : Fin parts.length) (j : Fin (parts.get i)) :
    ((laplacian (CompleteMultipartite parts)).mulVec f) ⟨i, j⟩
      = ((parts.sum : ℂ) - (parts.get i : ℂ)) * f ⟨i,j⟩
        - ((∑ v, f v) - (∑ j' : Fin (parts.get i), f ⟨i, j'⟩)) := by
  unfold laplacian
  rw [Matrix.sub_mulVec]
  dsimp only [Pi.sub_apply]
  rw [Matrix.mulVec_diagonal, cm_adj_mulVec parts f i j]
  -- diagonal entry at ⟨i,j⟩ is the rowsum
  have hd : (∑ u, (CompleteMultipartite parts).adj ⟨i,j⟩ u)
      = (parts.sum : ℂ) - (parts.get i : ℂ) := cm_rowsum parts i j
  rw [hd]

/-- Reduce `mulVec f = μ•f` to a per-vertex identity over the sigma type. -/
theorem cm_mulVec_ext (parts : List ℕ) (M : Matrix (CompleteMultipartiteV parts)
    (CompleteMultipartiteV parts) ℂ) (μ : ℝ) (f : CompleteMultipartiteV parts → ℂ)
    (h : ∀ (i : Fin parts.length) (j : Fin (parts.get i)),
      (M.mulVec f) ⟨i,j⟩ = (μ : ℂ) * f ⟨i,j⟩) :
    M.mulVec f = (μ : ℂ) • f := by
  funext v
  obtain ⟨i, j⟩ := v
  rw [Pi.smul_apply, smul_eq_mul]
  exact h i j

/-! ### 0 is a Laplacian eigenvalue (all-ones eigenvector). -/

theorem cm_zero_mem_spectrum (parts : List ℕ) [Nonempty (CompleteMultipartiteV parts)] :
    (0 : ℝ) ∈ spectrum ℝ (laplacian (CompleteMultipartite parts)) := by
  apply cm_mem_spectrum_of_mulVec _ 0 (fun _ => (1:ℂ))
  · intro h
    obtain ⟨v⟩ := (inferInstance : Nonempty (CompleteMultipartiteV parts))
    have := congrFun h v
    simp at this
  · apply cm_mulVec_ext
    intro i j
    rw [cm_laplacian_mulVec]
    have hcard : Fintype.card (CompleteMultipartiteV parts) = parts.sum := by
      rw [show Fintype.card (CompleteMultipartiteV parts)
          = Fintype.card (Σ i : Fin parts.length, Fin (parts.get i)) from rfl]
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [← List.sum_ofFn (f := parts.get), List.ofFn_get]
    have hS : (∑ _v : CompleteMultipartiteV parts, (1:ℂ)) = (parts.sum : ℂ) := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    simp only [hS, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Complex.ofReal_zero]
    ring

/-- Cardinality of the vertex type is `parts.sum`. -/
theorem cm_card (parts : List ℕ) :
    Fintype.card (CompleteMultipartiteV parts) = parts.sum := by
  rw [show Fintype.card (CompleteMultipartiteV parts)
      = Fintype.card (Σ i : Fin parts.length, Fin (parts.get i)) from rfl]
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← List.sum_ofFn (f := parts.get), List.ofFn_get]

/-! ### `n - p_{i0}` is an eigenvalue when part `i0` has size ≥ 2. -/

theorem cm_partEig_mem_spectrum (parts : List ℕ) (i0 : Fin parts.length)
    (hsize : 2 ≤ parts.get i0) :
    ((parts.sum : ℝ) - (parts.get i0 : ℝ))
      ∈ spectrum ℝ (laplacian (CompleteMultipartite parts)) := by
  -- two valid indices in part i0
  have h0 : (0 : ℕ) < parts.get i0 := by omega
  have h1 : (1 : ℕ) < parts.get i0 := by omega
  set a0 : Fin (parts.get i0) := ⟨0, h0⟩
  set a1 : Fin (parts.get i0) := ⟨1, h1⟩
  -- eigenvector: +1 at ⟨i0,a0⟩, -1 at ⟨i0,a1⟩, 0 elsewhere
  classical
  set f : CompleteMultipartiteV parts → ℂ :=
    fun v => (if v = (⟨i0, a0⟩ : CompleteMultipartiteV parts) then (1:ℂ) else 0)
      - (if v = (⟨i0, a1⟩ : CompleteMultipartiteV parts) then (1:ℂ) else 0) with hf
  -- part-sum over part i' : zero everywhere
  have hPi : ∀ i' : Fin parts.length, (∑ j' : Fin (parts.get i'), f ⟨i',j'⟩) = 0 := by
    intro i'
    by_cases hii : i' = i0
    · subst hii
      have hsingle : ∀ (w : Fin (parts.get i')),
          (∑ x : Fin (parts.get i'),
            (if (⟨i', x⟩ : CompleteMultipartiteV parts) = ⟨i', w⟩ then (1:ℂ) else 0)) = 1 := by
        intro w
        rw [Finset.sum_eq_single w]
        · rw [ite_eq_left rfl]
        · intro x _ hxw
          rw [ite_eq_right]
          intro h
          exact hxw (by simpa [Sigma.mk.injEq] using h)
        · intro hw; exact absurd (Finset.mem_univ w) hw
      calc (∑ j' : Fin (parts.get i'), f ⟨i', j'⟩)
          = (∑ x : Fin (parts.get i'),
              (if (⟨i', x⟩ : CompleteMultipartiteV parts) = ⟨i', a0⟩ then (1:ℂ) else 0))
            - (∑ x : Fin (parts.get i'),
              (if (⟨i', x⟩ : CompleteMultipartiteV parts) = ⟨i', a1⟩ then (1:ℂ) else 0)) := by
            rw [← Finset.sum_sub_distrib]
        _ = 0 := by rw [hsingle a0, hsingle a1, sub_self]
    · -- on a different part, both indicators are 0 since the part index differs
      have : ∀ j' : Fin (parts.get i'), f ⟨i',j'⟩ = 0 := by
        intro j'
        simp only [hf]
        rw [ite_eq_right (by intro h; exact hii (congrArg Sigma.fst h)),
            ite_eq_right (by intro h; exact hii (congrArg Sigma.fst h))]
        ring
      simp [this]
  -- total sum is zero
  have hStot : (∑ v, f v) = 0 := by
    rw [show (∑ v, f v)
        = ∑ v : Σ i : Fin parts.length, Fin (parts.get i), f v from rfl]
    rw [Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i)) f]
    simp only [hPi, Finset.sum_const_zero]
  apply cm_mem_spectrum_of_mulVec _ _ f
  · -- f ≠ 0: f ⟨i0,a0⟩ = 1
    have hne : (⟨i0, a0⟩ : CompleteMultipartiteV parts) ≠ ⟨i0, a1⟩ := by
      simp only [Ne, Sigma.mk.injEq, heq_eq_eq, true_and, a0, a1, Fin.mk.injEq]
      decide
    have hfa0 : f (⟨i0, a0⟩ : CompleteMultipartiteV parts) = 1 := by
      rw [hf]
      show (if (⟨i0,a0⟩ : CompleteMultipartiteV parts) = ⟨i0,a0⟩ then (1:ℂ) else 0)
            - (if (⟨i0,a0⟩ : CompleteMultipartiteV parts) = ⟨i0,a1⟩ then (1:ℂ) else 0) = 1
      rw [ite_eq_left rfl, ite_eq_right hne, sub_zero]
    intro hzero
    rw [hzero] at hfa0
    exact one_ne_zero hfa0.symm
  · apply cm_mulVec_ext
    intro i j
    rw [cm_laplacian_mulVec, hStot, hPi i]
    by_cases hii : i = i0
    · subst hii
      rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
      ring
    · -- off part i0, f ⟨i,j⟩ = 0, both sides vanish
      have hfij : f ⟨i, j⟩ = 0 := by
        simp only [hf]
        rw [ite_eq_right (by intro h; exact hii (congrArg Sigma.fst h)),
            ite_eq_right (by intro h; exact hii (congrArg Sigma.fst h))]
        ring
      rw [hfij]
      ring

/-! ### `n = parts.sum` is an eigenvalue when there are ≥ 2 parts. -/

theorem cm_total_mem_spectrum (parts : List ℕ) (hk : 2 ≤ parts.length)
    (hpos : ∀ ni ∈ parts, 1 ≤ ni) :
    (parts.sum : ℝ) ∈ spectrum ℝ (laplacian (CompleteMultipartite parts)) := by
  classical
  have hl0 : (0 : ℕ) < parts.length := by omega
  have hl1 : (1 : ℕ) < parts.length := by omega
  set i0 : Fin parts.length := ⟨0, hl0⟩
  set i1 : Fin parts.length := ⟨1, hl1⟩
  have hi01 : i0 ≠ i1 := by
    rw [Ne, Fin.ext_iff]; simp only [i0, i1]; omega
  -- part-constant weights: g i0 = p_{i1}, g i1 = -p_{i0}, else 0
  set g : Fin parts.length → ℂ :=
    fun i' => (if i' = i0 then (parts.get i1 : ℂ) else 0)
      - (if i' = i1 then (parts.get i0 : ℂ) else 0) with hg
  set f : CompleteMultipartiteV parts → ℂ := fun v => g v.1 with hf
  -- part sum: P i' = p_{i'} * g i'
  have hPi : ∀ i' : Fin parts.length,
      (∑ j' : Fin (parts.get i'), f ⟨i',j'⟩) = (parts.get i' : ℂ) * g i' := by
    intro i'
    simp only [hf]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- total sum: S = p_{i0} g_{i0} + p_{i1} g_{i1} = 0
  have hStot : (∑ v, f v) = 0 := by
    rw [show (∑ v, f v)
        = ∑ v : Σ i : Fin parts.length, Fin (parts.get i), f v from rfl]
    rw [Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i)) f]
    rw [Finset.sum_congr rfl (fun i' _ => hPi i')]
    -- ∑ i', p_{i'} * g i' = 0
    have hgi : ∀ i' : Fin parts.length, (parts.get i' : ℂ) * g i'
        = (if i' = i0 then (parts.get i0 : ℂ) * (parts.get i1 : ℂ) else 0)
          - (if i' = i1 then (parts.get i1 : ℂ) * (parts.get i0 : ℂ) else 0) := by
      intro i'
      simp only [hg, mul_sub]
      by_cases h0 : i' = i0
      · subst h0
        rw [ite_eq_left rfl, ite_eq_right hi01, ite_eq_left rfl, ite_eq_right hi01]
        ring
      · by_cases h1 : i' = i1
        · subst h1
          rw [ite_eq_right (Ne.symm hi01), ite_eq_right (Ne.symm hi01), ite_eq_left rfl, ite_eq_left rfl]
          ring
        · rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h0, ite_eq_right h1]
          ring
    rw [Finset.sum_congr rfl (fun i' _ => hgi i')]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i0, Finset.sum_ite_eq' Finset.univ i1]
    simp only [Finset.mem_univ, ite_true]
    ring
  apply cm_mem_spectrum_of_mulVec _ _ f
  · -- nonzero: f at part i0 = p_{i1} ≥ 1 ≠ 0
    have hp1 : 1 ≤ parts.get i1 := hpos _ (List.get_mem parts i1)
    have hp0 : 1 ≤ parts.get i0 := hpos _ (List.get_mem parts i0)
    have hgi0 : g i0 = (parts.get i1 : ℂ) := by
      show (if i0 = i0 then (parts.get i1 : ℂ) else 0)
            - (if i0 = i1 then (parts.get i0 : ℂ) else 0) = (parts.get i1 : ℂ)
      rw [ite_eq_left rfl, ite_eq_right hi01, sub_zero]
    have hfval : f (⟨i0, ⟨0, by omega⟩⟩ : CompleteMultipartiteV parts)
        = (parts.get i1 : ℂ) := hgi0
    intro hzero
    rw [hzero] at hfval
    have hne0 : (parts.get i1 : ℂ) ≠ 0 := by
      have : parts.get i1 ≠ 0 := by omega
      exact_mod_cast this
    exact hne0 hfval.symm
  · apply cm_mulVec_ext
    intro i j
    rw [cm_laplacian_mulVec, hStot, hPi i]
    -- f ⟨i,j⟩ = g i definitionally; (n - p_i) g_i - (0 - p_i g_i) = n g_i
    show ((parts.sum : ℂ) - (parts.get i : ℂ)) * g i - (0 - (parts.get i : ℂ) * g i)
        = (parts.sum : ℂ) * g i
    ring

/-! ### Assembled explicit spectrum (proven). -/

theorem cm_spectrum_assembled (parts : List ℕ) (hk : 2 ≤ parts.length)
    (hpos : ∀ ni ∈ parts, 1 ≤ ni) :
    ∃ μ : Finset ℝ,
      (μ : Set ℝ) ⊆ spectrum ℝ (laplacian (CompleteMultipartite parts)) ∧
      (0 : ℝ) ∈ μ ∧
      (parts.sum : ℝ) ∈ μ ∧
      ∀ i0 : Fin parts.length, 2 ≤ parts.get i0 →
        ((parts.sum : ℝ) - (parts.get i0 : ℝ)) ∈ μ := by
  classical
  have hne : Nonempty (CompleteMultipartiteV parts) := by
    have hl0 : (0 : ℕ) < parts.length := by omega
    have : 1 ≤ parts.get ⟨0, hl0⟩ := hpos _ (List.get_mem parts ⟨0, hl0⟩)
    exact ⟨⟨⟨0, hl0⟩, ⟨0, by omega⟩⟩⟩
  set S : Finset ℝ :=
    insert (0 : ℝ) (insert (parts.sum : ℝ)
      ((Finset.univ.filter (fun i0 : Fin parts.length => 2 ≤ parts.get i0)).image
        (fun i0 => (parts.sum : ℝ) - (parts.get i0 : ℝ)))) with hS
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [hS, Finset.coe_insert, Finset.coe_insert, Finset.coe_image] at hx
    simp only [Set.mem_insert_iff, Set.mem_image, Finset.coe_filter,
      Set.mem_ofPred_eq, Finset.mem_univ, true_and] at hx
    rcases hx with rfl | rfl | ⟨i0, hi0, rfl⟩
    · exact cm_zero_mem_spectrum parts
    · exact cm_total_mem_spectrum parts hk hpos
    · exact cm_partEig_mem_spectrum parts i0 hi0
  · rw [hS]; exact Finset.mem_insert_self _ _
  · rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · intro i0 hi0
    rw [hS]
    refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
    refine Finset.mem_image.mpr ⟨i0, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩


/-- **Laplacian spectrum of complete multipartite graphs.**
For `parts = [n_1, …, n_k]` with `k ≥ 2` parts each of size `≥ 1`, and
`n = n_1 + ⋯ + n_k`, the explicit eigenvalues

  `0`,  `n`,  and  `n - n_{i_0}` (for every part `i_0` with `n_{i_0} ≥ 2`)

are *genuinely* Laplacian eigenvalues of `K_{n_1, …, n_k}`.  We package the
existence of a `Finset ℝ` of *real* eigenvalues containing exactly these values
and contained in the spectrum.

The preconditions `2 ≤ parts.length` and `1 ≤ n_i` are TRUE-making and not
cosmetic: with a single part (`k = 1`) the graph is edgeless and `n` is *not* an
eigenvalue, and the `n - n_{i_0}` eigenvalue genuinely requires `n_{i_0} ≥ 2`
(e.g. `K_{1,1} = K_2` has spectrum `{0, 2}`, and `n - n_i = 1` is *not* an
eigenvalue).  Each membership is witnessed by an explicit nonzero eigenvector
(`cm_zero_mem_spectrum`, `cm_total_mem_spectrum`, `cm_partEig_mem_spectrum`).

Reference: Brouwer–Haemers, *Spectra of Graphs*, §1.4.3; Mohar, *The Laplacian
spectrum of graphs* (1991). -/
theorem completeMultipartite_laplacian_spectrum (parts : List ℕ)
    (hk : 2 ≤ parts.length) (hpos : ∀ ni ∈ parts, 1 ≤ ni) :
    ∃ μ : Finset ℝ,
      (μ : Set ℝ) ⊆ spectrum ℝ (laplacian (CompleteMultipartite parts)) ∧
      (0 : ℝ) ∈ μ ∧
      (parts.sum : ℝ) ∈ μ ∧
      ∀ i0 : Fin parts.length, 2 ≤ parts.get i0 →
        ((parts.sum : ℝ) - (parts.get i0 : ℝ)) ∈ μ :=
  cm_spectrum_assembled parts hk hpos

/-- **Spectral completeness for complete multipartite Laplacians.**

`completeMultipartite_laplacian_spectrum` exhibits `0`, `n`, and the
`n - n_{i_0}` as genuine eigenvalues; this theorem shows they are *all* of them:
every real Laplacian eigenvalue of `K_{n_1,…,n_k}` lies in the explicit integer
family `{0, n} ∪ {n - n_i : i}` (Brouwer–Haemers, *Spectra of Graphs*, §1.4.3). -/
theorem completeMultipartite_spectrum_subset (parts : List ℕ) :
    spectrum ℝ (laplacian (CompleteMultipartite parts)) ⊆
      (insert (0 : ℝ) (insert (parts.sum : ℝ)
        {x : ℝ | ∃ i : Fin parts.length, x = (parts.sum : ℝ) - (parts.get i : ℝ)})) := by
    intro μ hμ
    classical
    set L := laplacian (CompleteMultipartite parts)
    rw [spectrum.mem_iff] at hμ
    have hnotinj : ¬ Function.Injective (algebraMap ℝ (Matrix (CompleteMultipartiteV parts)
        (CompleteMultipartiteV parts) ℂ) μ - L).mulVec :=
      fun hinj => hμ ((Matrix.mulVec_injective_iff_isUnit).mp hinj)
    unfold Function.Injective at hnotinj
    push Not at hnotinj
    rcases hnotinj with ⟨u, w, hEq, hne⟩
    set v : CompleteMultipartiteV parts → ℂ := u - w
    have hv_ne : ∃ x₀ : CompleteMultipartiteV parts, v x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      funext x
      exact sub_eq_zero.mp (hall x)
    have hker : (algebraMap ℝ (Matrix (CompleteMultipartiteV parts)
        (CompleteMultipartiteV parts) ℂ) μ - L).mulVec v = 0 := by
      change (algebraMap ℝ _ μ - L).mulVec (u - w) = 0
      rw [Matrix.mulVec_sub, hEq, sub_self]
    have halg : (algebraMap ℝ (Matrix (CompleteMultipartiteV parts)
        (CompleteMultipartiteV parts) ℂ) μ).mulVec v = (μ : ℂ) • v := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Complex.coe_smul]
    have heig : L.mulVec v = (μ : ℂ) • v := by
      rw [Matrix.sub_mulVec, halg] at hker
      exact (sub_eq_zero.mp hker).symm
    have hpt : ∀ (i : Fin parts.length) (j : Fin (parts.get i)),
        ((parts.sum : ℂ) - (parts.get i : ℂ)) * v ⟨i, j⟩
          - ((∑ x, v x) - (∑ j' : Fin (parts.get i), v ⟨i, j'⟩))
          = (μ : ℂ) * v ⟨i, j⟩ := by
      intro i j
      have h1 := congrFun heig ⟨i, j⟩
      rw [Pi.smul_apply, smul_eq_mul] at h1
      rw [← cm_laplacian_mulVec parts v i j]
      exact h1
    set S : ℂ := ∑ x : CompleteMultipartiteV parts, v x
    set P : Fin parts.length → ℂ := fun i => ∑ j : Fin (parts.get i), v ⟨i, j⟩
    have hSP : S = ∑ i : Fin parts.length, P i :=
      Fintype.sum_sigma (α := fun i : Fin parts.length => Fin (parts.get i)) v
    have hpart : ∀ i : Fin parts.length,
        (parts.sum : ℂ) * P i - (parts.get i : ℂ) * S = (μ : ℂ) * P i := by
      intro i
      have hsum_j := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hpt i j)
      have hL : (∑ j : Fin (parts.get i),
            (((parts.sum : ℂ) - (parts.get i : ℂ)) * v ⟨i, j⟩ - (S - P i)))
          = (parts.sum : ℂ) * P i - (parts.get i : ℂ) * S := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        change ((parts.sum : ℂ) - (parts.get i : ℂ)) * P i - (parts.get i : ℂ) * (S - P i) = _
        ring
      have hR : (∑ j : Fin (parts.get i), (μ : ℂ) * v ⟨i, j⟩) = (μ : ℂ) * P i := by
        rw [← Finset.mul_sum]
      rw [hL, hR] at hsum_j
      exact hsum_j
    have hparts_sum : (∑ i : Fin parts.length, (parts.get i : ℂ)) = (parts.sum : ℂ) := by
      rw [← Nat.cast_sum]
      congr 1
      rw [← List.sum_ofFn (f := parts.get), List.ofFn_get]
    have htotal : (μ : ℂ) * S = 0 := by
      have hsum_i := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hpart i)
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        ← Finset.mul_sum, ← hSP, hparts_sum, sub_self] at hsum_i
      exact hsum_i.symm
    by_cases hS : S ≠ 0
    · have hμ0 : (μ : ℂ) = 0 := (mul_eq_zero.mp htotal).resolve_right hS
      have hμ0R : μ = 0 := Complex.ofReal_eq_zero.mp hμ0
      simp [hμ0R]
    · push Not at hS
      by_cases hPex : ∃ i : Fin parts.length, P i ≠ 0
      · rcases hPex with ⟨i, hPi⟩
        have hi := hpart i
        rw [hS, mul_zero, sub_zero] at hi
        have hμN : (parts.sum : ℂ) = (μ : ℂ) := mul_right_cancel₀ hPi hi
        have hμNR : μ = (parts.sum : ℝ) := by
          exact Complex.ofReal_inj.mp hμN.symm
        simp [hμNR]
      · push Not at hPex
        rcases hv_ne with ⟨⟨i₀, j₀⟩, hv0⟩
        have h0 := hpt i₀ j₀
        change ((parts.sum : ℂ) - (parts.get i₀ : ℂ)) * v ⟨i₀, j₀⟩ - (S - P i₀) =
          (μ : ℂ) * v ⟨i₀, j₀⟩ at h0
        rw [hS, hPex i₀, sub_zero, sub_zero] at h0
        have hμi : (parts.sum : ℂ) - (parts.get i₀ : ℂ) = (μ : ℂ) :=
          mul_right_cancel₀ hv0 h0
        have hμiR : μ = (parts.sum : ℝ) - (parts.get i₀ : ℝ) := by
          apply Complex.ofReal_inj.mp
          rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
          exact hμi.symm
        exact Or.inr (Or.inr ⟨i₀, hμiR⟩)

theorem completeMultipartite_laplacian_integral
    (parts : List ℕ)
    (hni : ∀ i : Fin parts.length, parts.get i ≤ parts.sum) :
    ∀ μ ∈ spectrum ℝ (laplacian (CompleteMultipartite parts)),
      ∃ n : ℕ, μ = (n : ℝ) := by
  intro μ hμ
  have hmem := completeMultipartite_spectrum_subset parts hμ
  simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at hmem
  rcases hmem with rfl | rfl | ⟨i, rfl⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨parts.sum, by norm_num⟩
  · -- n - n_i is a natural number since n_i ≤ n
    refine ⟨parts.sum - parts.get i, ?_⟩
    rw [Nat.cast_sub (hni i)]

end StdLib
end Graphplay
