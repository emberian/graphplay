/-
# Graphplay.PST.CirculantHadamardDescent

**The order restriction for real circulant Hadamard matrices: `n = 4 u²` with `u` odd.**

This module carries the first half of the proof of the circulant Hadamard theorem
(`Graphplay.PST.CirculantHadamard`), following "The circulant Hadamard conjecture"
(OpenAI, 2026), §2.

1. **Definitions, witnesses, Ryser's `n = 4 m²` obstruction and the CTQW bridge**:
   real-valued instantaneous uniform mixing on a `ZMod n` circulant `WeightedGraph`
   produces a real circulant Hadamard matrix of order `n`; row sums and orthogonality of
   adjacent rows force `n = 4 m²` for `n > 1`.
2. **Group-ring algebra on `ZMod N → ℂ`**: convolution `zmodConv`, the involution `zmodStar`,
   character evaluation `zmodEval` and the projection `zmodProj` along `ZMod M → ZMod N`.
3. **Cyclotomic divisibility (Lemma 2.1)**: for `p ∤ L`, `η` a primitive `L`-th root of unity
   and `m₀` a maximal ideal of `ℤ[η]` above `p`, the localization `A = ℤ[η]_{m₀}` (realized
   inside `ℂ` as `localSubring`) has maximal ideal `p A`; adjoining a primitive `p^k`-th root
   `ξ` gives a ring `A[ξ]` which is free over `A` on `1, ξ, …, ξ^(D-1)`, `D = (p-1) p^(k-1)`,
   local with maximal ideal `(ξ - 1)`, and in which `p` is a unit times `(ξ - 1)^D`.
   Consequently `p^ℓ ∣ R(ξ)` in `A[ξ]` with `deg R < D` forces `p^ℓ ∣ r_j` in `A` for every
   coefficient.
4. **Descent at the prime two (Proposition 2.2)**: repeated projection
   `C_{2^k} → C_{2^(k-1)}` with division by `2` shows that a real circulant Hadamard matrix
   of order `n > 1` has `n = 4 u²` with `u` odd
   (`turyn_odd_sq_of_existsRealCirculantHadamard`).
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.Mixing

open scoped BigOperators Matrix Polynomial

namespace Graphplay

/-! ## §1. Real circulant Hadamard matrices, Ryser's `n = 4 m²` obstruction and the CTQW bridge -/

/-- A scalar is a `±1` sign. -/
def IsSign {R : Type*} [One R] [Neg R] (x : R) : Prop :=
  x = 1 ∨ x = -1

/-- Real `n × n` matrices. -/
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Circulant predicate on `Fin n`. -/
def IsCirculant {n : ℕ} (H : RealMatrix n) : Prop :=
  ∃ h : Fin n → ℝ, ∀ i j, H i j = h (j - i)

/-- Real `±1` Hadamard predicate. -/
def IsSignHadamard {n : ℕ} (H : RealMatrix n) : Prop :=
  (∀ i j, IsSign (H i j)) ∧ H * H.transpose = (n : ℝ) • (1 : RealMatrix n)

/-- Existence of an order-`n` real circulant Hadamard matrix. -/
def ExistsRealCirculantHadamard (n : ℕ) : Prop :=
  ∃ H : RealMatrix n, IsCirculant H ∧ IsSignHadamard H

/-- Order `n = 1` admits the trivial `[1]` circulant Hadamard matrix. -/
theorem existsRealCirculantHadamard_one : ExistsRealCirculantHadamard 1 := by
  refine ⟨fun _ _ => 1, ⟨fun _ => 1, fun _ _ => rfl⟩, ⟨fun _ _ => Or.inl rfl, ?_⟩⟩
  ext i j
  fin_cases i
  fin_cases j
  change (∑ _ : Fin 1, (1 : ℝ) * 1) = ((1 : ℝ) • (1 : RealMatrix 1)) 0 0
  simp

/-- Order `n = 4` admits the classical circulant Hadamard matrix
`H i j = if j = i then -1 else 1` (`[-1, 1, 1, 1]`). -/
theorem existsRealCirculantHadamard_four : ExistsRealCirculantHadamard 4 := by
  let H : RealMatrix 4 := fun i j => if j = i then -1 else 1
  refine ⟨H, ⟨fun k => if k = 0 then -1 else 1, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j
    have hsub : (j - i = (0 : Fin 4)) ↔ j = i := sub_eq_zero
    by_cases hij : j = i
    · simp [H, hij]
    · have h0 : j - i ≠ 0 := fun h => hij (hsub.mp h)
      simp [H, hij, h0]
  · intro i j
    by_cases hij : j = i
    · simp [H, hij, IsSign]
    · simp [H, hij, IsSign]
  · ext i k
    change (∑ j : Fin 4, H i j * H k j) = ((4 : ℝ) • (1 : RealMatrix 4)) i k
    fin_cases i <;> fin_cases k <;>
      simp [H, Fin.sum_univ_four] <;> norm_num

/-- **Ryser's `n = 4 * m ^ 2` Obstruction**: every real circulant Hadamard matrix
of order `n > 1` has order `n = 4 * m ^ 2` for some integer `m ≥ 1`. -/
theorem ryser_four_mul_sq_of_existsRealCirculantHadamard {n : ℕ} (hn : 1 < n)
    (hex : ExistsRealCirculantHadamard n) :
    ∃ m : ℕ, 1 ≤ m ∧ n = 4 * m ^ 2 := by
  have : NeZero n := ⟨by omega⟩
  rcases hex with ⟨H, ⟨h, hcirc⟩, ⟨hsign, horth⟩⟩
  let z : Fin n → ℤ := fun k => if h k = 1 then 1 else -1
  have hz_sign : ∀ k : Fin n, z k = 1 ∨ z k = -1 := by
    intro k
    by_cases hk : h k = 1 <;> simp [z, hk]
  have hz_cast : ∀ k : Fin n, ((z k : ℤ) : ℝ) = h k := by
    intro k
    have hs : IsSign (h k) := by
      have h0k := hsign 0 k
      rw [hcirc 0 k, sub_zero] at h0k
      exact h0k
    rcases hs with hk1 | hkm1
    · simp [z, hk1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [z, hkm1, hne]
  have hH_int : ∀ i j : Fin n, H i j = ((z (j - i) : ℤ) : ℝ) := by
    intro i j
    rw [hcirc i j, hz_cast]
  let rz : ℤ := ∑ k : Fin n, z k
  have hrow_z : ∀ i : Fin n, (∑ j : Fin n, z (j - i)) = rz := by
    intro i
    exact Equiv.sum_comp (Equiv.subRight i) z
  have hcol_z : ∀ j : Fin n, (∑ i : Fin n, z (j - i)) = rz := by
    intro j
    exact Equiv.sum_comp (Equiv.subLeft j) z
  have hsum_orth_real :
      (∑ i : Fin n, ∑ k : Fin n, (H * H.transpose) i k) = ((n : ℝ) ^ 2) := by
    rw [horth]
    have hinner : ∀ i : Fin n, (∑ k : Fin n, ((n : ℝ) • (1 : RealMatrix n)) i k) = (n : ℝ) := by
      intro i
      simp [Matrix.one_apply]
    simp_rw [hinner]
    simp [Finset.sum_const, sq]
  have hsum_orth_int :
      (∑ i : Fin n, ∑ k : Fin n, (H * H.transpose) i k) = (n : ℝ) * ((rz : ℝ) ^ 2) := by
    have hentry : ∀ i k : Fin n,
        (H * H.transpose) i k = ∑ j : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ) := by
      intro i k
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, hH_int i j, hH_int k j]
    simp_rw [hentry]
    calc (∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ))
        = ∑ j : Fin n, ∑ i : Fin n, ∑ k : Fin n, ((z (j - i) : ℤ) : ℝ) * ((z (j - k) : ℤ) : ℝ) :=
          (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ j : Fin n, (∑ i : Fin n, ((z (j - i) : ℤ) : ℝ)) * (∑ k : Fin n, ((z (j - k) : ℤ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ _j : Fin n, (rz : ℝ) * (rz : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hc : (∑ i : Fin n, ((z (j - i) : ℤ) : ℝ)) = (rz : ℝ) := by
            rw [← Int.cast_sum, hcol_z j]
          rw [hc]
      _ = (n : ℝ) * ((rz : ℝ) ^ 2) := by
          simp [Finset.sum_const, sq]
  have hrz_sq_real : (rz : ℝ) ^ 2 = (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ hn_ne
    rw [hsum_orth_int.symm, hsum_orth_real, sq]
  have hrz_sq : rz ^ 2 = (n : ℤ) := by
    exact_mod_cast hrz_sq_real
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h01
    have : (0 : ℕ) = 1 := congrArg Fin.val h01
    omega
  have hdot_zero : (∑ j : Fin n, z (j - i₀) * z (j - i₁)) = 0 := by
    have h0_real : (H * H.transpose) i₀ i₁ = 0 := by
      rw [horth]
      simp [hi01]
    rw [Matrix.mul_apply] at h0_real
    have hcast :
        ((∑ j : Fin n, z (j - i₀) * z (j - i₁) : ℤ) : ℝ)
          = ∑ j : Fin n, H i₀ j * H.transpose j i₁ := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.transpose_apply, hH_int i₀ j, hH_int i₁ j]
    rw [h0_real] at hcast
    exact_mod_cast hcast
  have hdvd4 : (4 : ℤ) ∣ ∑ j : Fin n, (z (j - i₀) + 1) * (z (j - i₁) + 1) := by
    refine Finset.dvd_sum fun j _ => ?_
    rcases hz_sign (j - i₀) with ha | ha <;> rcases hz_sign (j - i₁) with hb | hb <;>
      rw [ha, hb] <;> decide
  have hexpand :
      (∑ j : Fin n, (z (j - i₀) + 1) * (z (j - i₁) + 1)) = 2 * rz + rz ^ 2 := by
    have hterm : ∀ j : Fin n,
        (z (j - i₀) + 1) * (z (j - i₁) + 1)
          = z (j - i₀) * z (j - i₁) + z (j - i₀) + z (j - i₁) + 1 := fun _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      hdot_zero, hrow_z i₀, hrow_z i₁]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [← hrz_sq]
    ring
  rw [hexpand] at hdvd4
  rcases hdvd4 with ⟨t, ht⟩
  let q : ℤ := rz / 2
  have hrem : rz % 2 = 0 ∨ rz % 2 = 1 := Int.emod_two_eq_zero_or_one rz
  have heven : rz % 2 = 0 := by
    rcases hrem with h0 | h1
    · exact h0
    · exfalso
      have hq1 : rz = 2 * q + 1 := by omega
      rw [hq1] at ht
      have hring : 2 * (2 * q + 1) + (2 * q + 1) ^ 2 = 4 * (q ^ 2 + 2 * q) + 3 := by ring
      rw [hring] at ht
      set s : ℤ := q ^ 2 + 2 * q
      omega
  have hrz_eq : rz = 2 * q := by omega
  have hn_int : (n : ℤ) = 4 * (q.natAbs : ℤ) ^ 2 := by
    have hqabs : (q.natAbs : ℤ) ^ 2 = q ^ 2 := Int.natAbs_pow_two q
    rw [hqabs, ← hrz_sq, hrz_eq]
    ring
  have hn_nat : n = 4 * q.natAbs ^ 2 := by exact_mod_cast hn_int
  refine ⟨q.natAbs, ?_, hn_nat⟩
  by_contra hm0
  have h0 : q.natAbs = 0 := by omega
  rw [h0] at hn_nat
  omega

/-- Group-circulant complex matrix on a finite abelian group `Γ`: entries depend
only on the difference `v - u` (`M u v = M 0 (v - u)`). -/
def IsGroupCirculant {Γ : Type*} [AddCommGroup Γ] (M : Matrix Γ Γ ℂ) : Prop :=
  ∀ u v : Γ, M u v = M 0 (v - u)

theorem isGroupCirculant_iff_exists {Γ : Type*} [AddCommGroup Γ] (M : Matrix Γ Γ ℂ) :
    IsGroupCirculant M ↔ ∃ c : Γ → ℂ, ∀ u v : Γ, M u v = c (v - u) := by
  constructor
  · intro h
    exact ⟨fun x => M 0 x, h⟩
  · rintro ⟨c, hc⟩ u v
    rw [hc u v, hc 0 (v - u), sub_zero]

theorem isGroupCirculant_one {Γ : Type*} [DecidableEq Γ] [AddCommGroup Γ] :
    IsGroupCirculant (1 : Matrix Γ Γ ℂ) := by
  intro u v
  simp only [Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · have h0 : (0 : Γ) ≠ v - u := fun h => huv (sub_eq_zero.mp h.symm).symm
    simp [huv, h0]

theorem isGroupCirculant_smul {Γ : Type*} [AddCommGroup Γ] {M : Matrix Γ Γ ℂ}
    (hM : IsGroupCirculant M) (s : ℂ) :
    IsGroupCirculant (s • M) := by
  intro u v
  simp [hM u v]

theorem isGroupCirculant_mul {Γ : Type*} [Fintype Γ] [AddCommGroup Γ]
    {M N : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) (hN : IsGroupCirculant N) :
    IsGroupCirculant (M * N) := by
  intro u v
  simp only [Matrix.mul_apply]
  calc (∑ w : Γ, M u w * N w v)
      = ∑ w : Γ, M 0 (w - u) * N 0 (v - w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hM u w, hN w v]
    _ = ∑ w : Γ, M 0 (w - u) * N 0 ((v - u) - (w - u)) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [sub_sub_sub_cancel_right v w u]
    _ = ∑ x : Γ, M 0 x * N 0 ((v - u) - x) :=
        Equiv.sum_comp (Equiv.subRight u) (fun x => M 0 x * N 0 ((v - u) - x))
    _ = ∑ x : Γ, M 0 (x - 0) * N 0 (v - u - x) := by
        refine Finset.sum_congr rfl fun x _ => by simp
    _ = (M * N) 0 (v - u) := by
        simp only [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← hM 0 x, ← hN x (v - u)]

theorem isGroupCirculant_pow {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    {M : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) (k : ℕ) :
    IsGroupCirculant (M ^ k) := by
  induction k with
  | zero => simpa using isGroupCirculant_one (Γ := Γ)
  | succ k ih =>
    rw [pow_succ]
    exact isGroupCirculant_mul ih hM

section CirculantExp

open NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Matrix exponentiation preserves group-circulant structure. -/
theorem isGroupCirculant_exp {Γ : Type*} [Fintype Γ] [DecidableEq Γ] [AddCommGroup Γ]
    {M : Matrix Γ Γ ℂ} (hM : IsGroupCirculant M) :
    IsGroupCirculant (NormedSpace.exp M) := by
  intro u v
  let φ : Matrix Γ Γ ℂ →+ ℂ :=
    { toFun := fun X => X u v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let ψ : Matrix Γ Γ ℂ →+ ℂ :=
    { toFun := fun X => X 0 (v - u)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφc : Continuous φ := (continuous_apply v).comp (continuous_apply u)
  have hψc : Continuous ψ := (continuous_apply (v - u)).comp (continuous_apply 0)
  have hexp : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) :=
    exp_series_hasSum_exp' M
  have h1 := hexp.map φ hφc
  have h2 := hexp.map ψ hψc
  have hterm :
      (φ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k)
        = (ψ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) := by
    funext k
    exact isGroupCirculant_smul (isGroupCirculant_pow hM k) (Nat.factorial k : ℂ)⁻¹ u v
  rw [hterm] at h1
  exact h1.unique h2

end CirculantExp

/-- On a `ZMod n` circulant `WeightedGraph`, the CTQW propagator `G.evolve τ` is
also circulant for every time `τ : ℝ`. -/
theorem isGroupCirculant_evolve {n : ℕ} [NeZero n]
    (G : WeightedGraph (ZMod n))
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u)) (τ : ℝ) :
    IsGroupCirculant (G.evolve τ) := by
  have hadj : IsGroupCirculant G.adj := (isGroupCirculant_iff_exists G.adj).mpr hcirc
  exact isGroupCirculant_exp (isGroupCirculant_smul hadj (-(Complex.I * (τ : ℂ))))

/-- **CTQW Real Uniform Mixing Bridge**: on a `ZMod n` circulant `WeightedGraph`
(`1 ≤ n`), real-valued instantaneous uniform mixing at time `τ` constructs an
explicit real circulant Hadamard matrix `H i j = √n * (G.evolve τ (e i) (e j)).re`
of order `n`. -/
theorem existsRealCirculantHadamard_of_real_uniformMixing {n : ℕ} [NeZero n]
    (G : WeightedGraph (ZMod n)) (τ : ℝ)
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u))
    (hum : IsUniformMixing G τ)
    (hreal : ∀ u v : ZMod n, (G.evolve τ u v).im = 0) :
    ExistsRealCirculantHadamard n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let e : Fin n ≃+* ZMod n := ZMod.finEquiv n
  let H : RealMatrix n := fun i j => Real.sqrt (n : ℝ) * (G.evolve τ (e i) (e j)).re
  have hev_circ : IsGroupCirculant (G.evolve τ) := isGroupCirculant_evolve G hcirc τ
  have hev_re_eq : ∀ u v : ZMod n, G.evolve τ u v = ((G.evolve τ u v).re : ℂ) := by
    intro u v
    exact Complex.ext rfl (by simp [hreal u v])
  have hre_sq : ∀ u v : ZMod n, ((G.evolve τ u v).re) ^ 2 = 1 / (n : ℝ) := by
    intro u v
    have hm := hum u v
    unfold WeightedGraph.mixing at hm
    rw [WeightedGraph.evolve'_eq, ZMod.card n] at hm
    have hnorm : ‖G.evolve τ u v‖ ^ 2 = ((G.evolve τ u v).re) ^ 2 := by
      conv_lhs => rw [hev_re_eq u v]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, hm]
  refine ⟨H, ⟨fun k => Real.sqrt (n : ℝ) * (G.evolve τ 0 (e k)).re, ?_⟩, ⟨?_, ?_⟩⟩
  · intro i j
    dsimp [H]
    rw [hev_circ (e i) (e j), ← map_sub e j i]
  · intro i j
    have hsq1 : (H i j) ^ 2 = 1 := by
      dsimp [H]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [mul_pow, Real.sq_sqrt hn_pos.le, hre_sq (e i) (e j), mul_one_div_cancel hn_pos.ne']
    exact sq_eq_one_iff.mp hsq1
  · ext i k
    rw [Matrix.mul_apply]
    have hU := congrFun (congrFun (G.evolve_unitary' τ) (e i)) (e k)
    rw [Matrix.mul_apply, Matrix.one_apply] at hU
    have hU_re :
        (∑ x : ZMod n, (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re)
          = if i = k then (1 : ℝ) else 0 := by
      have hcast :
          ((∑ x : ZMod n, (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re : ℝ) : ℂ)
            = ∑ x : ZMod n, G.evolve τ (e i) x * (G.evolve τ)ᴴ x (e k) := by
        push_cast
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Matrix.conjTranspose_apply]
        conv_rhs => rw [hev_re_eq (e i) x, hev_re_eq (e k) x]
        rw [Complex.star_def, Complex.conj_ofReal]
      have hinj : (e i = e k) ↔ i = k := e.injective.eq_iff
      rw [hU] at hcast
      by_cases hik : i = k
      · have heik : e i = e k := hinj.mpr hik
        simp only [heik, ite_true] at hcast
        simp only [hik, ite_true]
        exact_mod_cast hcast
      · have heik : e i ≠ e k := fun h => hik (hinj.mp h)
        simp only [heik, ite_false] at hcast
        simp only [hik, ite_false]
        exact_mod_cast hcast
    have hsum_fin :
        (∑ j : Fin n, (G.evolve τ (e i) (e j)).re * (G.evolve τ (e k) (e j)).re)
          = if i = k then (1 : ℝ) else 0 := by
      rw [← hU_re]
      exact Equiv.sum_comp e.toEquiv
        (fun x => (G.evolve τ (e i) x).re * (G.evolve τ (e k) x).re)
    calc (∑ j : Fin n, H i j * H.transpose j k)
        = (Real.sqrt (n : ℝ)) ^ 2 *
            ∑ j : Fin n, (G.evolve τ (e i) (e j)).re * (G.evolve τ (e k) (e j)).re := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.transpose_apply]
          dsimp [H]
          ring
      _ = (n : ℝ) * (if i = k then (1 : ℝ) else 0) := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n), hsum_fin]
      _ = ((n : ℝ) • (1 : RealMatrix n)) i k := by
          simp [Matrix.one_apply]

/-! ## §2. The cyclic group ring as functions `ZMod N → ℂ` -/

namespace CirculantHadamardProof

/-- Group-ring convolution `(F ⋆ K)(a) = ∑ b, F b * K (a - b)` on `ZMod N → ℂ`. -/
noncomputable def zmodConv {N : ℕ} [NeZero N] (F K : ZMod N → ℂ) (a : ZMod N) : ℂ :=
  ∑ b : ZMod N, F b * K (a - b)

/-- Conjugate-inversion involution `F*(a) = conj(F(-a))` on `ZMod N → ℂ`. -/
noncomputable def zmodStar {N : ℕ} (F : ZMod N → ℂ) (a : ZMod N) : ℂ :=
  star (F (-a))

/-- Scalar multiple of the group-ring identity element `0 : ZMod N`. -/
def zmodScalar {N : ℕ} (c : ℂ) (a : ZMod N) : ℂ :=
  if a = 0 then c else 0

/-- Evaluation of `F : ZMod N → ℂ` at a function (character) `χ : ZMod N → ℂ`. -/
noncomputable def zmodEval {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (χ : ZMod N → ℂ) : ℂ :=
  ∑ a : ZMod N, F a * χ a

/-- Quotient projection of `F : ZMod M → ℂ` to `ZMod N → ℂ` along `ZMod.castHom hdiv`. -/
noncomputable def zmodProj {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M)
    (F : ZMod M → ℂ) (y : ZMod N) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod M => ZMod.castHom hdiv (ZMod N) x = y), F x

theorem zmodConv_comm {N : ℕ} [NeZero N] (F K : ZMod N → ℂ) :
    zmodConv F K = zmodConv K F := by
  funext a
  unfold zmodConv
  have hbij := Equiv.sum_comp (Equiv.subLeft a) (fun b => F b * K (a - b))
  dsimp [Equiv.subLeft] at hbij
  rw [← hbij]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sub_sub_cancel, mul_comm]

theorem zmodConv_mem_subring {N : ℕ} [NeZero N] (R : Subring ℂ)
    {F K : ZMod N → ℂ} (hF : ∀ z, F z ∈ R) (hK : ∀ z, K z ∈ R) (a : ZMod N) :
    zmodConv F K a ∈ R :=
  R.sum_mem fun b _ => R.mul_mem (hF b) (hK (a - b))

theorem zmodEval_mem_subring {N : ℕ} [NeZero N] (R : Subring ℂ)
    {F χ : ZMod N → ℂ} (hF : ∀ z, F z ∈ R) (hχ : ∀ z, χ z ∈ R) :
    zmodEval F χ ∈ R :=
  R.sum_mem fun a _ => R.mul_mem (hF a) (hχ a)

theorem zmodEval_add {N : ℕ} [NeZero N] (F G χ : ZMod N → ℂ) :
    zmodEval (fun z => F z + G z) χ = zmodEval F χ + zmodEval G χ := by
  unfold zmodEval
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => add_mul (F a) (G a) (χ a)

theorem zmodEval_sub {N : ℕ} [NeZero N] (F G χ : ZMod N → ℂ) :
    zmodEval (fun z => F z - G z) χ = zmodEval F χ - zmodEval G χ := by
  unfold zmodEval
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => sub_mul (F a) (G a) (χ a)

theorem zmodEval_smul {N : ℕ} [NeZero N] (c : ℂ) (F χ : ZMod N → ℂ) :
    zmodEval (fun z => c * F z) χ = c * zmodEval F χ := by
  unfold zmodEval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => mul_assoc c (F a) (χ a)

theorem zmodEval_scalar {N : ℕ} [NeZero N] (c : ℂ) {χ : ZMod N → ℂ} (h0 : χ 0 = 1) :
    zmodEval (zmodScalar c) χ = c := by
  unfold zmodEval zmodScalar
  simp [h0]

theorem zmodEval_conv {N : ℕ} [NeZero N] (F K : ZMod N → ℂ) {χ : ZMod N → ℂ}
    (hadd : ∀ a b : ZMod N, χ (a + b) = χ a * χ b) :
    zmodEval (zmodConv F K) χ = zmodEval F χ * zmodEval K χ := by
  unfold zmodEval zmodConv
  calc (∑ a : ZMod N, (∑ b : ZMod N, F b * K (a - b)) * χ a)
      = ∑ a : ZMod N, ∑ b : ZMod N, F b * K (a - b) * χ a := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
    _ = ∑ b : ZMod N, ∑ a : ZMod N, (F b * χ b) * (K (a - b) * χ (a - b)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          have ha : χ a = χ b * χ (a - b) := by
            conv_lhs => rw [← add_sub_cancel b a]
            exact hadd b (a - b)
          rw [ha]
          ring
    _ = ∑ b : ZMod N, (F b * χ b) * ∑ c : ZMod N, K c * χ c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp (Equiv.subRight b) (fun c => K c * χ c)
    _ = (∑ b : ZMod N, F b * χ b) * (∑ c : ZMod N, K c * χ c) := by
          rw [← Finset.sum_mul]

theorem zmodEval_star {N : ℕ} [NeZero N] (F : ZMod N → ℂ) {χ : ZMod N → ℂ}
    (hneg : ∀ a : ZMod N, χ (-a) = star (χ a)) :
    zmodEval (zmodStar F) χ = star (zmodEval F χ) := by
  unfold zmodEval zmodStar
  rw [star_sum, ← Equiv.sum_comp (Equiv.neg (ZMod N))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Equiv.neg_apply, neg_neg, hneg a, star_mul']

theorem zmodProj_mem_subring {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (R : Subring ℂ)
    {F : ZMod M → ℂ} (hF : ∀ x, F x ∈ R) (y : ZMod N) :
    zmodProj hdiv F y ∈ R :=
  R.sum_mem fun x _ => hF x

theorem zmodProj_scalar {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (c : ℂ) :
    zmodProj hdiv (zmodScalar c) = zmodScalar c := by
  funext y
  unfold zmodProj zmodScalar
  by_cases hy : y = 0
  · subst hy
    have h0mem : (0 : ZMod M) ∈ Finset.univ.filter
        (fun x : ZMod M => ZMod.castHom hdiv (ZMod N) x = 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, map_zero _⟩
    rw [← Finset.add_sum_erase _ _ h0mem, ite_eq_left rfl, ite_eq_left rfl]
    have hrest : (∑ x ∈ (Finset.univ.filter
        (fun x : ZMod M => ZMod.castHom hdiv (ZMod N) x = 0)).erase 0,
        (if x = 0 then c else 0)) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      simp [hx0]
    rw [hrest, add_zero]
  · rw [ite_eq_right hy]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx0 : x ≠ 0 := by
      intro h0
      subst h0
      exact hy ((Finset.mem_filter.mp hx).2.symm.trans (map_zero _))
    simp [hx0]

theorem zmodProj_star {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (F : ZMod M → ℂ) :
    zmodProj hdiv (zmodStar F) = zmodStar (zmodProj hdiv F) := by
  funext y
  unfold zmodProj zmodStar
  rw [star_sum]
  refine Finset.sum_bij (fun x _ => -x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_neg, hx]
  · intro x₁ _ x₂ _ h
    exact neg_inj.mp h
  · intro x hx
    refine ⟨-x, ?_, neg_neg x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [map_neg, hx, neg_neg]
  · intro x _
    rfl

theorem zmodProj_conv {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (F K : ZMod M → ℂ) :
    zmodProj hdiv (zmodConv F K) = zmodConv (zmodProj hdiv F) (zmodProj hdiv K) := by
  funext y
  unfold zmodProj zmodConv
  let π := ZMod.castHom hdiv (ZMod N)
  have h1 :
      (∑ x ∈ Finset.univ.filter (fun x : ZMod M => π x = y), ∑ b : ZMod M, F b * K (x - b))
        = ∑ b : ZMod M, F b * ∑ x ∈ Finset.univ.filter (fun x : ZMod M => π x = y), K (x - b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
  rw [h1]
  have hinner : ∀ b : ZMod M,
      (∑ x ∈ Finset.univ.filter (fun x : ZMod M => π x = y), K (x - b))
        = ∑ c ∈ Finset.univ.filter (fun c : ZMod M => π c = y - π b), K c := by
    intro b
    refine Finset.sum_bij (fun x _ => x - b) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx]
    · intro x₁ _ x₂ _ h
      exact sub_left_inj.mp h
    · intro c hc
      refine ⟨c + b, ?_, add_sub_cancel_right c b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      rw [map_add, hc, sub_add_cancel]
    · intro _ _
      rfl
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hconst : ∀ b ∈ Finset.univ.filter (fun b : ZMod M => π b = u),
      F b * (∑ c ∈ Finset.univ.filter (fun c : ZMod M => π c = y - π b), K c)
        = F b * (∑ c ∈ Finset.univ.filter (fun c : ZMod M => π c = y - u), K c) := by
    intro b hb
    have hbu : π b = u := (Finset.mem_filter.mp hb).2
    rw [hbu]
  rw [Finset.sum_congr rfl hconst, ← Finset.sum_mul]

theorem zmodEval_proj {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M)
    (F : ZMod M → ℂ) (χ : ZMod N → ℂ) :
    zmodEval (zmodProj hdiv F) χ = zmodEval F (fun x => χ (ZMod.castHom hdiv (ZMod N) x)) := by
  unfold zmodEval zmodProj
  let π := ZMod.castHom hdiv (ZMod N)
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  change F x * χ (π x) = F x * χ y
  rw [(Finset.mem_filter.mp hx).2]

theorem zmodProj_eq_sum_fin (N q : ℕ) [NeZero N] [NeZero q] [NeZero (N * q)]
    (F : ZMod (N * q) → ℂ) (y : ZMod N) :
    zmodProj (dvd_mul_right N q) F y =
      ∑ t : Fin q, F ((y.val + N * t.val : ℕ) : ZMod (N * q)) := by
  unfold zmodProj
  symm
  refine Finset.sum_bij (fun (t : Fin q) _ => ((y.val + N * t.val : ℕ) : ZMod (N * q)))
    ?_ ?_ ?_ ?_
  · intro t _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val,
      CharP.cast_eq_zero (ZMod N) N, zero_mul, add_zero]
  · intro t₁ _ t₂ _ h
    have hy : y.val < N := ZMod.val_lt y
    have ht₁ : t₁.val < q := t₁.isLt
    have ht₂ : t₂.val < q := t₂.isLt
    have hlt₁ : y.val + N * t₁.val < N * q := by nlinarith
    have hlt₂ : y.val + N * t₂.val < N * q := by nlinarith
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
    have hN : 0 < N := NeZero.pos N
    ext
    have hmul : N * t₁.val = N * t₂.val := by omega
    exact Nat.eq_of_mul_eq_mul_left hN hmul
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hk_lt : x.val / N < q := by
      by_contra hge
      rw [not_lt] at hge
      have h1 : N * q ≤ N * (x.val / N) := Nat.mul_le_mul_left N hge
      have h2 : N * (x.val / N) ≤ x.val := Nat.mul_div_le x.val N
      have h3 : x.val < N * q := ZMod.val_lt x
      omega
    refine ⟨⟨x.val / N, hk_lt⟩, Finset.mem_univ _, ?_⟩
    dsimp only
    have hx_eq : ((x.val : ℕ) : ZMod N) = y := by
      have hcast := hx
      conv_lhs at hcast => rw [← ZMod.natCast_zmod_val x]
      rw [map_natCast] at hcast
      exact hcast
    have hmod : x.val % N = y.val := by
      have hv := congrArg ZMod.val hx_eq
      rwa [ZMod.val_natCast N x.val] at hv
    rw [← hmod, Nat.mod_add_div x.val N, ZMod.natCast_zmod_val]
  · intro _ _
    rfl

theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) :
    ∑ a : ZMod N, f a = ∑ m ∈ Finset.range N, f (m : ZMod N) := by
  symm
  refine Finset.sum_bij (fun m _ => (m : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    (fun _ _ => rfl)
  · intro a ha b hb h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp ha),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hb)] at hv
  · intro a _
    exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩

/-- Extracting the `ZMod n` integer sign row and group-ring norm `h ⋆ h* = n` from
`ExistsRealCirculantHadamard n`. -/
theorem exists_sign_zmodConv_eq_scalar {n : ℕ} [NeZero n]
    (hex : ExistsRealCirculantHadamard n) :
    ∃ z : ZMod n → ℤ,
      (∀ x : ZMod n, z x = 1 ∨ z x = -1) ∧
      zmodConv (fun x => (z x : ℂ)) (zmodStar (fun x => (z x : ℂ))) = zmodScalar (n : ℂ) := by
  rcases hex with ⟨H, ⟨h, hcirc⟩, ⟨hsign, horth⟩⟩
  let e : Fin n ≃+* ZMod n := ZMod.finEquiv n
  let zFin : Fin n → ℤ := fun k => if h k = 1 then 1 else -1
  have hzFin_sign : ∀ k : Fin n, zFin k = 1 ∨ zFin k = -1 := by
    intro k
    by_cases hk : h k = 1 <;> simp [zFin, hk]
  have hzFin_cast : ∀ k : Fin n, ((zFin k : ℤ) : ℝ) = h k := by
    intro k
    have hs : IsSign (h k) := by
      have h0k := hsign 0 k
      rw [hcirc 0 k, sub_zero] at h0k
      exact h0k
    rcases hs with hk1 | hkm1
    · simp [zFin, hk1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [zFin, hkm1, hne]
  let z : ZMod n → ℤ := fun x => zFin (e.symm x)
  refine ⟨z, fun x => hzFin_sign (e.symm x), ?_⟩
  funext a
  unfold zmodConv zmodStar zmodScalar
  have hconv_int :
      (∑ b : ZMod n, (z b : ℂ) * star ((z (- (a - b)) : ℤ) : ℂ))
        = ((∑ j : Fin n, zFin j * zFin (j - e.symm a) : ℤ) : ℂ) := by
    have hbij := Equiv.sum_comp e.toEquiv
      (fun b : ZMod n => (z b : ℂ) * star ((z (- (a - b)) : ℤ) : ℂ))
    rw [← hbij]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, map_intCast]
    have h1 : e.symm (e j) = j := e.symm_apply_apply j
    have h2 : e.symm (-(a - e j)) = j - e.symm a := by
      rw [neg_sub, map_sub, h1]
    dsimp [z]
    rw [h1, h2]
  rw [hconv_int]
  have hentry := congrFun (congrFun horth 0) (e.symm a)
  rw [Matrix.mul_apply] at hentry
  have hreal_eq :
      ((∑ j : Fin n, zFin j * zFin (j - e.symm a) : ℤ) : ℝ)
        = ∑ j : Fin n, H 0 j * H.transpose j (e.symm a) := by
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.transpose_apply, hcirc 0 j, sub_zero, hcirc (e.symm a) j,
      hzFin_cast j, hzFin_cast (j - e.symm a)]
  rw [hentry] at hreal_eq
  by_cases ha0 : a = 0
  · subst ha0
    have h00 : e.symm 0 = 0 := map_zero _
    rw [h00] at hreal_eq ⊢
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hreal_eq
    rw [ite_eq_left rfl]
    exact_mod_cast hreal_eq
  · have he_ne : (0 : Fin n) ≠ e.symm a := by
      intro h0
      apply ha0
      have := congrArg e h0
      simpa using this.symm
    simp only [Matrix.smul_apply, Matrix.one_apply, he_ne, ite_false, smul_eq_mul, mul_zero]
      at hreal_eq
    simp only [ha0, ite_false]
    have hint : (∑ j : Fin n, zFin j * zFin (j - e.symm a)) = 0 := by exact_mod_cast hreal_eq
    exact_mod_cast hint

/-! ## §3. Localizations inside `ℂ`, principal local domains and cyclotomic divisibility (Lemma 2.1) -/

section LocalSubring

theorem denom_ne_zero_of_notMem {R : Subring ℂ} {P : Ideal R} {s : R} (hs : s ∉ P) :
    (s : ℂ) ≠ 0 := by
  intro h0
  apply hs
  rw [show s = 0 from Subtype.ext h0]
  exact P.zero_mem

/-- Concrete localization of `R : Subring ℂ` inside `ℂ` at a prime ideal `P : Ideal R`:
fractions `(a : ℂ) / (s : ℂ)` with `a, s : R` and `s ∉ P`. -/
def localSubring (R : Subring ℂ) (P : Ideal R) [hp : P.IsPrime] : Subring ℂ where
  carrier := { z : ℂ | ∃ a s : R, s ∉ P ∧ z = (a : ℂ) / (s : ℂ) }
  mul_mem' := by
    rintro _ _ ⟨a₁, s₁, hs₁, rfl⟩ ⟨a₂, s₂, hs₂, rfl⟩
    refine ⟨a₁ * a₂, s₁ * s₂, fun h => (hp.mul_mem_iff_mem_or_mem.mp h).elim hs₁ hs₂, ?_⟩
    push_cast
    exact (mul_div_mul_comm _ _ _ _).symm
  one_mem' := ⟨1, 1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩
  add_mem' := by
    rintro _ _ ⟨a₁, s₁, hs₁, rfl⟩ ⟨a₂, s₂, hs₂, rfl⟩
    have hs₁0 : (s₁ : ℂ) ≠ 0 := denom_ne_zero_of_notMem hs₁
    have hs₂0 : (s₂ : ℂ) ≠ 0 := denom_ne_zero_of_notMem hs₂
    refine ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂, fun h => (hp.mul_mem_iff_mem_or_mem.mp h).elim hs₁ hs₂, ?_⟩
    rw [div_add_div _ _ hs₁0 hs₂0]
    push_cast
    ring
  zero_mem' := ⟨0, 1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, hs, rfl⟩
    refine ⟨-a, s, hs, ?_⟩
    push_cast
    rw [neg_div]

theorem le_localSubring (R : Subring ℂ) (P : Ideal R) [hp : P.IsPrime] :
    R ≤ localSubring R P := by
  intro z hz
  exact ⟨⟨z, hz⟩, 1, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩

/-- The canonical maximal ideal `P R_P` of `localSubring R P`. -/
def localMaxIdeal (R : Subring ℂ) (P : Ideal R) [hp : P.IsPrime] : Ideal (localSubring R P) where
  carrier := { x : localSubring R P | ∃ a s : R, a ∈ P ∧ s ∉ P ∧ (x : ℂ) = (a : ℂ) / (s : ℂ) }
  add_mem' := by
    rintro x₁ x₂ ⟨a₁, s₁, ha₁, hs₁, hx₁⟩ ⟨a₂, s₂, ha₂, hs₂, hx₂⟩
    have hs₁0 := denom_ne_zero_of_notMem hs₁
    have hs₂0 := denom_ne_zero_of_notMem hs₂
    refine ⟨a₁ * s₂ + a₂ * s₁, s₁ * s₂,
      P.add_mem (P.mul_mem_right s₂ ha₁) (P.mul_mem_right s₁ ha₂),
      fun h => (hp.mul_mem_iff_mem_or_mem.mp h).elim hs₁ hs₂, ?_⟩
    change (x₁ : ℂ) + (x₂ : ℂ) = _
    rw [hx₁, hx₂, div_add_div _ _ hs₁0 hs₂0]
    push_cast
    ring
  zero_mem' := ⟨0, 1, P.zero_mem, fun h1 => hp.ne_top ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩
  smul_mem' := by
    rintro c x ⟨a, s, ha, hs, hx⟩
    rcases c.2 with ⟨b, t, ht, hc⟩
    refine ⟨b * a, t * s, P.mul_mem_left b ha,
      fun h => (hp.mul_mem_iff_mem_or_mem.mp h).elim ht hs, ?_⟩
    change (c : ℂ) * (x : ℂ) = _
    rw [hc, hx]
    push_cast
    exact (mul_div_mul_comm _ _ _ _).symm

theorem div_mem_localMaxIdeal_iff {R : Subring ℂ} {P : Ideal R} [hp : P.IsPrime]
    {a s : R} (hs : s ∉ P) (x : localSubring R P) (hx : (x : ℂ) = (a : ℂ) / (s : ℂ)) :
    x ∈ localMaxIdeal R P ↔ a ∈ P := by
  constructor
  · rintro ⟨a', s', ha', hs', hx'⟩
    have hs0 := denom_ne_zero_of_notMem hs
    have hs'0 := denom_ne_zero_of_notMem hs'
    have heq : (a : ℂ) * (s' : ℂ) = (a' : ℂ) * (s : ℂ) :=
      (div_eq_div_iff hs0 hs'0).mp (hx.symm.trans hx')
    have hR : a * s' = a' * s := Subtype.ext heq
    have hmem : a * s' ∈ P := by
      rw [hR]
      exact P.mul_mem_right s ha'
    exact (hp.mul_mem_iff_mem_or_mem.mp hmem).resolve_right hs'
  · intro ha
    exact ⟨a, s, ha, hs, hx⟩

theorem mem_localMaxIdeal_iff_not_isUnit {R : Subring ℂ} {P : Ideal R} [hp : P.IsPrime]
    (x : localSubring R P) :
    x ∈ localMaxIdeal R P ↔ ¬ IsUnit x := by
  rcases x.2 with ⟨a, s, hs, hx⟩
  rw [div_mem_localMaxIdeal_iff hs x hx]
  constructor
  · intro ha hunit
    rcases hunit with ⟨u, rfl⟩
    rcases u.inv.2 with ⟨b, t, ht, hy⟩
    have hs0 := denom_ne_zero_of_notMem hs
    have ht0 := denom_ne_zero_of_notMem ht
    have hmul1 : (u.val : ℂ) * (u.inv : ℂ) = 1 := congrArg Subtype.val u.val_inv
    rw [hx, hy, ← mul_div_mul_comm, div_eq_one_iff_eq (mul_ne_zero hs0 ht0)] at hmul1
    have hR : a * b = s * t := Subtype.ext hmul1
    have hst : s * t ∈ P := hR ▸ P.mul_mem_right b ha
    exact (hp.mul_mem_iff_mem_or_mem.mp hst).elim hs ht
  · intro hnot
    by_contra ha
    apply hnot
    have ha0 := denom_ne_zero_of_notMem ha
    have hs0 := denom_ne_zero_of_notMem hs
    let y : localSubring R P := ⟨(s : ℂ) / (a : ℂ), s, a, ha, rfl⟩
    have hxy : x * y = 1 := by
      ext
      change (x : ℂ) * ((s : ℂ) / (a : ℂ)) = 1
      rw [hx, ← mul_div_mul_comm, mul_comm (a : ℂ), div_self (mul_ne_zero hs0 ha0)]
    have hyx : y * x = 1 := by rw [mul_comm, hxy]
    exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩

theorem localMaxIdeal_isMaximal (R : Subring ℂ) (P : Ideal R) [hp : P.IsPrime] :
    (localMaxIdeal R P).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => (mem_localMaxIdeal_iff_not_isUnit 1).mp h isUnit_one, ?_⟩
  intro J x _ hxM hxJ
  have hunit : IsUnit x := not_not.mp ((mem_localMaxIdeal_iff_not_isUnit x).not.mp hxM)
  rcases hunit with ⟨u, rfl⟩
  have hmem := J.mul_mem_left u.inv hxJ
  rwa [u.inv_val] at hmem

theorem eq_localMaxIdeal_of_isMaximal {R : Subring ℂ} {P : Ideal R} [hp : P.IsPrime]
    (M : Ideal (localSubring R P)) [hM : M.IsMaximal] :
    M = localMaxIdeal R P := by
  refine hM.eq_of_le (localMaxIdeal_isMaximal R P).ne_top fun x hx => ?_
  rw [mem_localMaxIdeal_iff_not_isUnit]
  intro hunit
  rcases hunit with ⟨u, rfl⟩
  apply hM.ne_top
  rw [Ideal.eq_top_iff_one]
  have hmem := M.mul_mem_left u.inv hx
  rwa [u.inv_val] at hmem

theorem isNoetherianRing_localSubring (R : Subring ℂ) (P : Ideal R) [hp : P.IsPrime]
    [IsNoetherianRing R] :
    IsNoetherianRing (localSubring R P) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro J
  let ι : R →+* localSubring R P := Subring.inclusion (le_localSubring R P)
  let J₀ : Ideal R := J.comap ι
  obtain ⟨S₀, hS₀⟩ := Ideal.fg_of_isNoetherianRing J₀
  refine ⟨S₀.image ι, ?_⟩
  rw [Finset.coe_image, ← Ideal.map_span, hS₀]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
  · intro x hxJ
    rcases x.2 with ⟨a, s, hs, hx⟩
    have hs0 := denom_ne_zero_of_notMem hs
    have hmul : ι s * x = ι a := by
      ext
      change (s : ℂ) * (x : ℂ) = (a : ℂ)
      rw [hx, mul_div_cancel₀ _ hs0]
    have haJ₀ : a ∈ J₀ := by
      change ι a ∈ J
      rw [← hmul]
      exact J.mul_mem_left (ι s) hxJ
    let sinv : localSubring R P := ⟨1 / (s : ℂ), 1, s, hs, by simp⟩
    have hx_eq : x = sinv * ι a := by
      ext
      change (x : ℂ) = (1 / (s : ℂ)) * (a : ℂ)
      rw [hx, one_div_mul_eq_div]
    rw [hx_eq]
    exact Ideal.mul_mem_left _ sinv (Ideal.mem_map_of_mem ι haJ₀)

end LocalSubring

section PrincipalLocalDomain

/-! ### The uniformizer order of a principal local Noetherian domain -/

theorem plnd_exists_unit_mul_pow {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {π : S} (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    (z : S) (hz : z ≠ 0) :
    ∃ (u : S) (n : ℕ), IsUnit u ∧ z = u * π ^ n := by
  have hπ_not_unit : ¬ IsUnit π := (hmax π).mp (Ideal.mem_span_singleton_self π)
  have hmain : ∀ (I : Ideal S), ∀ w : S, w ≠ 0 → Ideal.span ({w} : Set S) = I →
      ∃ (u : S) (n : ℕ), IsUnit u ∧ w = u * π ^ n := by
    intro I
    induction I using WellFoundedGT.induction with | ind J ih => ?_
    intro w hw0 hwJ
    by_cases hwu : IsUnit w
    · exact ⟨w, 0, hwu, by simp⟩
    · have hw_mem : w ∈ Ideal.span ({π} : Set S) := (hmax w).mpr hwu
      obtain ⟨w₁, hw₁_eq⟩ := Ideal.mem_span_singleton.mp hw_mem
      have hw₁0 : w₁ ≠ 0 := fun h0 => hw0 (by rw [hw₁_eq, h0, mul_zero])
      have hle : Ideal.span ({w} : Set S) ≤ Ideal.span ({w₁} : Set S) :=
        Ideal.span_singleton_le_span_singleton.mpr ⟨π, by rw [hw₁_eq, mul_comm]⟩
      have hnle : ¬ (Ideal.span ({w₁} : Set S) ≤ Ideal.span ({w} : Set S)) := by
        intro hrev
        obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.mp hrev
        have hzero : w₁ * (1 - π * c) = 0 := by
          calc w₁ * (1 - π * c) = w₁ - (π * w₁) * c := by ring
            _ = w₁ - w * c := by rw [← hw₁_eq]
            _ = 0 := sub_eq_zero.mpr hc
        have h1 : 1 - π * c = 0 := (mul_eq_zero.mp hzero).resolve_left hw₁0
        have hpc : π * c = 1 := (sub_eq_zero.mp h1).symm
        exact hπ_not_unit ⟨⟨π, c, hpc, by rw [mul_comm]; exact hpc⟩, rfl⟩
      have hgt : J < Ideal.span ({w₁} : Set S) := by
        rw [← hwJ]
        exact lt_of_le_not_ge hle hnle
      obtain ⟨u, n, hu, hw₁_pow⟩ := ih (Ideal.span ({w₁} : Set S)) hgt w₁ hw₁0 rfl
      refine ⟨u, n + 1, hu, ?_⟩
      rw [hw₁_eq, hw₁_pow]
      ring
  exact hmain (Ideal.span ({z} : Set S)) z hz rfl

theorem plnd_pow_eq_unique {S : Type*} [CommRing S] [IsDomain S]
    {π : S} (hπ0 : π ≠ 0) (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    {u₁ u₂ : S} {m n : ℕ} (hu₁ : IsUnit u₁) (hu₂ : IsUnit u₂)
    (heq : u₁ * π ^ m = u₂ * π ^ n) :
    m = n := by
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exfalso
    have hsub : n = m + (n - m) := (Nat.add_sub_of_le hlt.le).symm
    have hpow : π ^ m ≠ 0 := pow_ne_zero m hπ0
    have hcancel : u₁ * π ^ m = (u₂ * π ^ (n - m)) * π ^ m := by
      calc u₁ * π ^ m = u₂ * π ^ n := heq
        _ = u₂ * π ^ (m + (n - m)) := by rw [← hsub]
        _ = (u₂ * π ^ (n - m)) * π ^ m := by rw [pow_add]; ring
    have hu₁_eq : u₁ = u₂ * π ^ (n - m) := mul_right_cancel₀ hpow hcancel
    have hdvd : π ∣ u₁ := by
      rw [hu₁_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self π (by omega)) u₂
    exact (hmax u₁).mp (Ideal.mem_span_singleton.mpr hdvd) hu₁
  · rfl
  · exfalso
    have hsub : m = n + (m - n) := (Nat.add_sub_of_le hgt.le).symm
    have hpow : π ^ n ≠ 0 := pow_ne_zero n hπ0
    have hcancel : (u₁ * π ^ (m - n)) * π ^ n = u₂ * π ^ n := by
      calc (u₁ * π ^ (m - n)) * π ^ n = u₁ * π ^ (n + (m - n)) := by rw [pow_add]; ring
        _ = u₁ * π ^ m := by rw [← hsub]
        _ = u₂ * π ^ n := heq
    have hu₂_eq : u₂ = u₁ * π ^ (m - n) := (mul_right_cancel₀ hpow hcancel).symm
    have hdvd : π ∣ u₂ := by
      rw [hu₂_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self π (by omega)) u₁
    exact (hmax u₂).mp (Ideal.mem_span_singleton.mpr hdvd) hu₂

open Classical in
/-- Exact uniformizer exponent `ord_π(z)` for `z ≠ 0` in a principal local Noetherian domain. -/
noncomputable def plndOrd {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    (π : S) (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    (z : S) : ℕ :=
  if hz : z = 0 then 0 else (plnd_exists_unit_mul_pow hmax z hz).choose_spec.choose

theorem plndOrd_spec {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {π : S} (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    {z : S} (hz : z ≠ 0) :
    ∃ u : S, IsUnit u ∧ z = u * π ^ plndOrd π hmax z := by
  unfold plndOrd
  split
  · contradiction
  · exact ⟨(plnd_exists_unit_mul_pow hmax z hz).choose,
      (plnd_exists_unit_mul_pow hmax z hz).choose_spec.choose_spec.1,
      (plnd_exists_unit_mul_pow hmax z hz).choose_spec.choose_spec.2⟩

theorem plndOrd_eq_of_unit_mul_pow {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {π : S} (hπ0 : π ≠ 0) (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    {z u : S} {n : ℕ} (hu : IsUnit u) (hz_eq : z = u * π ^ n) :
    plndOrd π hmax z = n := by
  have hz : z ≠ 0 := by
    rw [hz_eq]
    exact mul_ne_zero hu.ne_zero (pow_ne_zero n hπ0)
  obtain ⟨u', hu', hz'⟩ := plndOrd_spec hmax hz
  exact plnd_pow_eq_unique hπ0 hmax hu' hu (hz'.symm.trans hz_eq)

theorem plndOrd_mul {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {π : S} (hπ0 : π ≠ 0) (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    {x y : S} (hx : x ≠ 0) (hy : y ≠ 0) :
    plndOrd π hmax (x * y) = plndOrd π hmax x + plndOrd π hmax y := by
  obtain ⟨ux, hux, hx_eq⟩ := plndOrd_spec hmax hx
  obtain ⟨uy, huy, hy_eq⟩ := plndOrd_spec hmax hy
  refine plndOrd_eq_of_unit_mul_pow hπ0 hmax (hux.mul huy) ?_
  calc x * y = (ux * π ^ plndOrd π hmax x) * (uy * π ^ plndOrd π hmax y) := by
        rw [← hx_eq, ← hy_eq]
    _ = (ux * uy) * π ^ (plndOrd π hmax x + plndOrd π hmax y) := by
        rw [pow_add]; ring

theorem plnd_pow_dvd_iff_le_ord {S : Type*} [CommRing S] [IsDomain S] [IsNoetherianRing S]
    {π : S} (hπ0 : π ≠ 0) (hmax : ∀ x : S, x ∈ Ideal.span ({π} : Set S) ↔ ¬ IsUnit x)
    {z : S} (hz : z ≠ 0) (d : ℕ) :
    π ^ d ∣ z ↔ d ≤ plndOrd π hmax z := by
  obtain ⟨u, hu, hz_eq⟩ := plndOrd_spec hmax hz
  set n := plndOrd π hmax z
  constructor
  · rintro ⟨w, hw⟩
    have hw0 : w ≠ 0 := fun h0 => hz (by rw [hw, h0, mul_zero])
    obtain ⟨uw, huw, hw_eq⟩ := plndOrd_spec hmax hw0
    have hcomb : z = uw * π ^ (plndOrd π hmax w + d) := by
      calc z = π ^ d * w := hw
        _ = π ^ d * (uw * π ^ plndOrd π hmax w) := by rw [← hw_eq]
        _ = uw * π ^ (plndOrd π hmax w + d) := by rw [pow_add]; ring
    have hn_eq : n = plndOrd π hmax w + d :=
      plndOrd_eq_of_unit_mul_pow hπ0 hmax huw hcomb
    omega
  · intro hle
    refine ⟨u * π ^ (n - d), ?_⟩
    calc z = u * π ^ n := hz_eq
      _ = u * π ^ (n - d + d) := by rw [Nat.sub_add_cancel hle]
      _ = π ^ d * (u * π ^ (n - d)) := by rw [pow_add]; ring

end PrincipalLocalDomain

section CyclotomicDivisibility

/-! ### Cyclotomic integer rings and Lemma 2.1 -/

/-- Cyclotomic integer subring `ℤ[η]` inside `ℂ`. -/
noncomputable def cycloIntSubring (η : ℂ) : Subring ℂ :=
  (Algebra.adjoin ℤ ({η} : Set ℂ)).toSubring

theorem mem_cycloIntSubring_self (η : ℂ) : η ∈ cycloIntSubring η :=
  Algebra.self_mem_adjoin_singleton ℤ η

theorem aeval_mem_cycloIntSubring (η : ℂ) (P : Polynomial ℤ) :
    Polynomial.aeval η P ∈ cycloIntSubring η :=
  Polynomial.aeval_mem_adjoin_singleton ℤ η

theorem exists_aeval_of_mem_cycloIntSubring {η z : ℂ} (hz : z ∈ cycloIntSubring η) :
    ∃ P : Polynomial ℤ, Polynomial.aeval η P = z := by
  change z ∈ Algebra.adjoin ℤ ({η} : Set ℂ) at hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
  exact hz

/-- An integer `p ≥ 2` is never a unit in any subring `R ≤ ℂ` integral over `ℤ`. -/
theorem nat_not_isUnit_of_isIntegral {R : Subring ℂ}
    (hint : ∀ x : R, IsIntegral ℤ (x : ℂ)) {p : ℕ} (hp2 : 2 ≤ p) :
    (1 : R) ∉ Ideal.span ({(p : R)} : Set R) := by
  intro hmem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hmem
  have hpy : (p : ℂ) * (y : ℂ) = 1 := by
    have hval := congrArg Subtype.val hy
    simpa using hval.symm
  obtain ⟨P, hPmonic, hPeval⟩ := hint y
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
  by_cases hd0 : d = 0
  · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmonic (hd.trans hd0)
    rw [hP1, Polynomial.eval₂_one] at hPeval
    exact one_ne_zero hPeval
  · have hsum0 : (p : ℂ) ^ d * Polynomial.eval₂ (algebraMap ℤ ℂ) (y : ℂ) P = 0 := by
      rw [hPeval, mul_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum, hd] at hsum0
    simp only [eq_intCast] at hsum0
    have hterm : ∀ i ∈ Finset.range (d + 1),
        (p : ℂ) ^ d * ((P.coeff i : ℂ) * (y : ℂ) ^ i)
          = ((P.coeff i * (p : ℤ) ^ (d - i) : ℤ) : ℂ) := by
      intro i hi
      have hle : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : d = (d - i) + i := (Nat.sub_add_cancel hle).symm
      push_cast
      calc (p : ℂ) ^ d * ((P.coeff i : ℂ) * (y : ℂ) ^ i)
          = (P.coeff i : ℂ) * ((p : ℂ) ^ ((d - i) + i) * (y : ℂ) ^ i) := by
              rw [← hsplit]; ring
        _ = (P.coeff i : ℂ) * ((p : ℂ) ^ (d - i) * ((p : ℂ) * (y : ℂ)) ^ i) := by
              rw [pow_add, mul_pow]; ring
        _ = (P.coeff i : ℂ) * (p : ℂ) ^ (d - i) := by
              rw [hpy, one_pow, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Int.cast_sum] at hsum0
    have hint_sum : ∑ i ∈ Finset.range (d + 1), P.coeff i * (p : ℤ) ^ (d - i) = 0 := by
      exact_mod_cast hsum0
    have hlead : P.coeff d = 1 := by rw [← hd]; exact hPmonic.coeff_natDegree
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, hlead] at hint_sum
    have hdvd_sum : (p : ℤ) ∣ ∑ i ∈ Finset.range d, P.coeff i * (p : ℤ) ^ (d - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hlt : i < d := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
    rcases hdvd_sum with ⟨c, hc⟩
    rw [hc] at hint_sum
    have hp_dvd_1 : (p : ℤ) ∣ 1 := ⟨-c, by linarith⟩
    have hp1 : (p : ℤ) ≤ 1 := Int.le_of_dvd zero_lt_one hp_dvd_1
    omega

theorem isIntegral_mem_cycloIntSubring {η : ℂ} {L : ℕ} (hL : 0 < L) (hpow : η ^ L = 1)
    (x : cycloIntSubring η) :
    IsIntegral ℤ (x : ℂ) := by
  have hη_int : IsIntegral ℤ η :=
    ⟨Polynomial.X ^ L - 1, Polynomial.monic_X_pow_sub_one hL.ne', by simp [hpow]⟩
  exact adjoin_le_integralClosure hη_int x.2

theorem moduleFinite_cycloIntSubring {η : ℂ} {L : ℕ} (hL : 0 < L) (hpow : η ^ L = 1) :
    Module.Finite ℤ (cycloIntSubring η) := by
  rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
  let η₀ : cycloIntSubring η := ⟨η, mem_cycloIntSubring_self η⟩
  refine ⟨L, fun j : Fin L => η₀ ^ (j : ℕ), eq_top_iff.mpr fun x _ => ?_⟩
  obtain ⟨P, hP⟩ := exists_aeval_of_mem_cycloIntSubring x.2
  let M : Polynomial ℤ := Polynomial.X ^ L - 1
  have hM_monic : M.Monic := Polynomial.monic_X_pow_sub_one hL.ne'
  have hM_deg : M.natDegree = L := by
    simpa using Polynomial.natDegree_X_pow_sub_C (R := ℤ) (n := L) (1 : ℤ)
  have hM_ne_one : M ≠ 1 := by
    intro h1
    have : M.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
    omega
  let R : Polynomial ℤ := P %ₘ M
  have hR_deg : R.natDegree < L := hM_deg ▸ Polynomial.natDegree_modByMonic_lt P hM_monic hM_ne_one
  have hP_div : R + M * (P /ₘ M) = P := Polynomial.modByMonic_add_div P M
  have hM_eval : Polynomial.aeval η M = 0 := by simp [M, hpow]
  have hx_val : (x : ℂ) = ∑ j ∈ Finset.range L, (R.coeff j : ℂ) * η ^ j := by
    have hae : Polynomial.aeval η R = (x : ℂ) := by
      calc Polynomial.aeval η R
          = Polynomial.aeval η R + Polynomial.aeval η M * Polynomial.aeval η (P /ₘ M) := by
              rw [hM_eval, zero_mul, add_zero]
        _ = Polynomial.aeval η (R + M * (P /ₘ M)) := by rw [map_add, map_mul]
        _ = (x : ℂ) := by rw [hP_div, hP]
    rw [← hae, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ hR_deg]
    simp only [eq_intCast]
  have hx_sum : x = ∑ j : Fin L, R.coeff j • (η₀ ^ (j : ℕ)) := by
    ext
    push_cast
    rw [hx_val, ← Fin.sum_univ_eq_sum_range (fun j => (R.coeff j : ℂ) * η ^ j) L]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul]
  rw [hx_sum]
  refine Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (R.coeff j) (Submodule.subset_span ⟨j, rfl⟩)

theorem hasFiniteQuotients_cycloIntSubring {η : ℂ} {L : ℕ} (hL : 0 < L) (hpow : η ^ L = 1) :
    Ring.HasFiniteQuotients (cycloIntSubring η) := by
  have : Module.Finite ℤ (cycloIntSubring η) := moduleFinite_cycloIntSubring hL hpow
  exact Ring.HasFiniteQuotients.of_module_finite ℤ (cycloIntSubring η)

theorem isNoetherianRing_cycloIntSubring {η : ℂ} {L : ℕ} (hL : 0 < L) (hpow : η ^ L = 1) :
    IsNoetherianRing (cycloIntSubring η) := by
  have := hasFiniteQuotients_cycloIntSubring hL hpow
  infer_instance

/-- Coefficientwise lift of a polynomial over `ZMod p` to `Polynomial ℤ`. -/
noncomputable def liftZModPoly (p : ℕ) (q : Polynomial (ZMod p)) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.C ((q.coeff i).val : ℤ) * Polynomial.X ^ i

theorem map_liftZModPoly {p : ℕ} [NeZero p] (q : Polynomial (ZMod p)) :
    (liftZModPoly p q).map (Int.castRingHom (ZMod p)) = q := by
  ext n
  rw [Polynomial.coeff_map, liftZModPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hn : n < q.natDegree + 1
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b _ hbn
      simp [hbn.symm]
    · intro hn_mem
      exact absurd (Finset.mem_range.mpr hn) hn_mem
  · rw [Finset.sum_eq_zero]
    · simp only [map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
    · intro b hb
      have hb_lt : b < q.natDegree + 1 := Finset.mem_range.mp hb
      have hbn : n ≠ b := by omega
      simp [hbn]

theorem exists_aeval_eq_cycloIntSubring {η : ℂ} (x : cycloIntSubring η) :
    ∃ P : Polynomial ℤ,
      Polynomial.aeval (⟨η, mem_cycloIntSubring_self η⟩ : cycloIntSubring η) P = x := by
  obtain ⟨P, hP⟩ := exists_aeval_of_mem_cycloIntSubring x.2
  refine ⟨P, Subtype.ext ?_⟩
  rw [← hP]
  exact (Polynomial.aeval_algebraMap_apply ℂ
    (⟨η, mem_cycloIntSubring_self η⟩ : cycloIntSubring η) P).symm

/-- Separability of `X ^ L - 1` modulo a prime `p ∤ L`: in a ring `R = ℤ[η₀]` with `η₀ ^ L = 1`,
every element of a maximal ideal `m₀ ∋ p` becomes divisible by `p` after multiplication by an
element outside `m₀`. -/
theorem exists_mul_eq_prime_mul_of_pow_eq_one {R : Type*} [CommRing R] {p L : ℕ} (hp : p.Prime)
    (hL : 0 < L) (hpL : ¬ p ∣ L) {η₀ : R} (hpow : η₀ ^ L = 1)
    (hsurj : Function.Surjective (Polynomial.aeval η₀ : Polynomial ℤ → R))
    (m₀ : Ideal R) [hm₀ : m₀.IsMaximal] (hp_mem : (p : R) ∈ m₀) {x : R} (hx : x ∈ m₀) :
    ∃ s y : R, s ∉ m₀ ∧ s * x = (p : R) * y := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Field (R ⧸ m₀) := Ideal.Quotient.field m₀
  let π₀ : R →+* R ⧸ m₀ := Ideal.Quotient.mk m₀
  have hp_k₀ : ((p : ℕ) : R ⧸ m₀) = 0 := by
    have h : π₀ (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
    rwa [map_natCast] at h
  have : CharP (R ⧸ m₀) p := (CharP.charP_iff_prime_eq_zero hp).mpr hp_k₀
  let ιp : ZMod p →+* R ⧸ m₀ := ZMod.castHom (dvd_refl p) (R ⧸ m₀)
  let φ : Polynomial (ZMod p) →+* R ⧸ m₀ := Polynomial.eval₂RingHom ιp (π₀ η₀)
  have hφ_int : ∀ P : Polynomial ℤ,
      φ (P.map (Int.castRingHom (ZMod p))) = π₀ (Polynomial.aeval η₀ P) := by
    intro P
    change Polynomial.eval₂ ιp (π₀ η₀) (P.map (Int.castRingHom (ZMod p))) =
      π₀ (Polynomial.eval₂ (algebraMap ℤ R) η₀ P)
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  obtain ⟨f, hf⟩ := Submodule.IsPrincipal.principal (RingHom.ker φ)
  have hXL : (Polynomial.X ^ L - 1 : Polynomial (ZMod p)) ∈ RingHom.ker φ := by
    change Polynomial.eval₂ ιp (π₀ η₀) (Polynomial.X ^ L - 1) = 0
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_one, ← map_pow, hpow,
      map_one, sub_self]
  rw [hf] at hXL
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hXL
  rw [smul_eq_mul] at hq
  have hφf : φ f = 0 := by
    have hmem : f ∈ RingHom.ker φ := by
      rw [hf]
      exact Submodule.mem_span_singleton_self f
    exact hmem
  have hφq_ne : φ q ≠ 0 := by
    intro hφq0
    have hder := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.derivative_one, sub_zero] at hder
    have h2 := congrArg φ hder
    rw [map_add, map_mul, map_mul, hφq0, hφf, mul_zero, zero_mul, add_zero] at h2
    have h3 : φ (Polynomial.C (L : ZMod p) * Polynomial.X ^ (L - 1)) =
        ιp (L : ZMod p) * π₀ η₀ ^ (L - 1) := by
      change Polynomial.eval₂ ιp (π₀ η₀) _ = _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    rw [h3] at h2
    have h4 : ιp (L : ZMod p) = 0 := by
      have h5 : ιp (L : ZMod p) * π₀ η₀ ^ (L - 1) * π₀ η₀ = 0 := by rw [← h2, zero_mul]
      rwa [mul_assoc, ← pow_succ, Nat.sub_add_cancel hL, ← map_pow, hpow, map_one, mul_one] at h5
    have hL0 : (L : ZMod p) = 0 := ιp.injective (by rw [h4, map_zero])
    exact hpL ((ZMod.natCast_eq_zero_iff L p).mp hL0)
  obtain ⟨P, rfl⟩ := hsurj x
  have hP_ker : P.map (Int.castRingHom (ZMod p)) ∈ RingHom.ker φ := by
    change φ _ = 0
    rw [hφ_int]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  rw [hf] at hP_ker
  obtain ⟨h, hh⟩ := Submodule.mem_span_singleton.mp hP_ker
  rw [smul_eq_mul] at hh
  have hW_map : (liftZModPoly p q * P - (Polynomial.X ^ L - 1) * liftZModPoly p h).map
      (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one, map_liftZModPoly]
    rw [← hh, ← hq]
    ring
  obtain ⟨V, hV⟩ : Polynomial.C (p : ℤ) ∣
      liftZModPoly p q * P - (Polynomial.X ^ L - 1) * liftZModPoly p h := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hc := congrArg (fun T => T.coeff i) hW_map
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] using hc
  refine ⟨Polynomial.aeval η₀ (liftZModPoly p q), Polynomial.aeval η₀ V, ?_, ?_⟩
  · intro hsm
    apply hφq_ne
    rw [← map_liftZModPoly q, hφ_int]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hsm
  · have hae := congrArg (Polynomial.aeval η₀) hV
    simp only [map_sub, map_mul, map_pow, map_one, Polynomial.aeval_X, hpow,
      sub_self, zero_mul, sub_zero, map_natCast] at hae
    exact hae

/-- **Unramifiedness of `ℤ[η]` at primes `p ∤ L` (`Lemma 2.1`, Part 1)**:
for any maximal ideal `m₀` of `A₀ = ℤ[η]` containing `p`, the maximal ideal of
`A = localSubring A₀ m₀` is generated by `p`. -/
theorem cycloLocal_maxIdeal_eq_span_prime {p L : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    {η : ℂ} (hpow : η ^ L = 1) (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) :
    localMaxIdeal (cycloIntSubring η) m₀ =
      Ideal.span ({(p : localSubring (cycloIntSubring η) m₀)} :
        Set (localSubring (cycloIntSubring η) m₀)) := by
  apply le_antisymm
  · intro z hz
    rcases hz with ⟨x, t, hx, ht, hz_eq⟩
    have hη₀_pow : (⟨η, mem_cycloIntSubring_self η⟩ : cycloIntSubring η) ^ L = 1 :=
      Subtype.ext (by rw [Subring.coe_pow, Subring.coe_one]; exact hpow)
    obtain ⟨s, y, hs, hsy⟩ := exists_mul_eq_prime_mul_of_pow_eq_one hp hL hpL hη₀_pow
      exists_aeval_eq_cycloIntSubring m₀ hp_mem hx
    have hst : s * t ∉ m₀ := fun h => (hm₀.isPrime.mul_mem_iff_mem_or_mem.mp h).elim hs ht
    have hs0 := denom_ne_zero_of_notMem hs
    have hsyC : (s : ℂ) * (x : ℂ) = (p : ℂ) * (y : ℂ) := by
      have h := congrArg Subtype.val hsy
      rwa [Subring.coe_mul, Subring.coe_mul, Subring.coe_natCast] at h
    rw [Ideal.mem_span_singleton]
    refine ⟨⟨(y : ℂ) / ((s : ℂ) * (t : ℂ)), y, s * t, hst, by rw [Subring.coe_mul]⟩,
      Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_natCast, hz_eq, ← mul_div_assoc, ← hsyC,
      mul_div_mul_left _ _ hs0]
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    refine ⟨(p : cycloIntSubring η), 1, hp_mem,
      fun h1 => hm₀.ne_top ((Ideal.eq_top_iff_one m₀).mpr h1), ?_⟩
    simp

/-- Degree `[ℚ(η, ξ) : ℚ(η)] = (p - 1) * p ^ (k - 1)` for coprime `L` and `p ^ k`,
establishing `ℚ(η)`-linear independence of `1, ξ, …, ξ ^ (D - 1)`. -/
theorem cyclo_minpoly_natDegree_eq_totient {p L k : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hpL : ¬ p ∣ L) (hk : 1 ≤ k) {η ξ : ℂ} (hη : IsPrimitiveRoot η L)
    (hξ : IsPrimitiveRoot ξ (p ^ k)) :
    (minpoly (IntermediateField.adjoin ℚ ({η} : Set ℂ)) ξ).natDegree =
      (p - 1) * p ^ (k - 1) := by
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hcop : L.Coprime (p ^ k) := ((hp.coprime_iff_not_dvd.mpr hpL).symm).pow_right k
  have hηξ : IsPrimitiveRoot (η * ξ) (L * p ^ k) := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hoη : orderOf η = L := hη.eq_orderOf.symm
    have hoξ : orderOf ξ = p ^ k := hξ.eq_orderOf.symm
    rw [(Commute.all η ξ).orderOf_mul_eq_mul_orderOf_of_coprime (by rwa [hoη, hoξ]), hoη, hoξ]
  let E₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({η} : Set ℂ)
  let E_ext : IntermediateField E₁ ℂ := IntermediateField.adjoin E₁ ({ξ} : Set ℂ)
  let E₂ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({η * ξ} : Set ℂ)
  have hη_int : IsIntegral ℚ η := (hη.isIntegral hL).tower_top
  have hξ_int_Q : IsIntegral ℚ ξ := (hξ.isIntegral hpk_pos).tower_top
  have hξ_int_E₁ : IsIntegral E₁ ξ := IsIntegral.tower_top hξ_int_Q
  have hηξ_int : IsIntegral ℚ (η * ξ) := (hηξ.isIntegral (Nat.mul_pos hL hpk_pos)).tower_top
  have : FiniteDimensional ℚ E₁ := IntermediateField.adjoin.finiteDimensional hη_int
  have : FiniteDimensional E₁ E_ext := IntermediateField.adjoin.finiteDimensional hξ_int_E₁
  have hE_eq : ∀ z : ℂ, z ∈ E_ext ↔ z ∈ E₂ := by
    have hsup : E_ext.restrictScalars ℚ = E₂ := by
      rw [IntermediateField.restrictScalars_adjoin_eq_sup]
      apply le_antisymm
      · have hadj := IsPrimitiveRoot.adjoin_pair_eq ℚ hη hξ hL.ne' hpk_pos.ne'
          (hcop.lcm_eq_mul.symm ▸ hηξ)
        have hη_mem : η ∈ E₂ := by
          have h1 : η ∈ Algebra.adjoin ℚ ({η, ξ} : Set ℂ) :=
            Algebra.subset_adjoin (Set.mem_insert η {ξ})
          rw [hadj] at h1
          exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
            (IntermediateField.mem_adjoin_simple_self ℚ (η * ξ))) h1
        have hξ_mem : ξ ∈ E₂ := by
          have h2 : ξ ∈ Algebra.adjoin ℚ ({η, ξ} : Set ℂ) :=
            Algebra.subset_adjoin (Set.mem_insert_of_mem η rfl)
          rw [hadj] at h2
          exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr
            (IntermediateField.mem_adjoin_simple_self ℚ (η * ξ))) h2
        exact sup_le (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hη_mem))
          (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hξ_mem))
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        have h1 : η ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) ⊔
            IntermediateField.adjoin ℚ ({ξ} : Set ℂ) :=
          (le_sup_left : IntermediateField.adjoin ℚ ({η} : Set ℂ) ≤
            IntermediateField.adjoin ℚ ({η} : Set ℂ) ⊔ IntermediateField.adjoin ℚ ({ξ} : Set ℂ))
            (IntermediateField.mem_adjoin_simple_self ℚ η)
        have h2 : ξ ∈ IntermediateField.adjoin ℚ ({η} : Set ℂ) ⊔
            IntermediateField.adjoin ℚ ({ξ} : Set ℂ) :=
          (le_sup_right : IntermediateField.adjoin ℚ ({ξ} : Set ℂ) ≤
            IntermediateField.adjoin ℚ ({η} : Set ℂ) ⊔ IntermediateField.adjoin ℚ ({ξ} : Set ℂ))
            (IntermediateField.mem_adjoin_simple_self ℚ ξ)
        exact mul_mem h1 h2
    intro z
    rw [← IntermediateField.mem_restrictScalars ℚ, hsup]
  let e_lin : E_ext ≃ₗ[ℚ] E₂ :=
    { toFun := fun x => ⟨x.1, (hE_eq x.1).mp x.2⟩
      invFun := fun y => ⟨y.1, (hE_eq y.1).mpr y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hfin_E₁ : Module.finrank ℚ E₁ = Nat.totient L := by
    rw [IntermediateField.adjoin.finrank hη_int,
      ← Polynomial.cyclotomic_eq_minpoly_rat hη hL, Polynomial.natDegree_cyclotomic]
  have hfin_E₂ : Module.finrank ℚ E₂ = Nat.totient L * ((p - 1) * p ^ (k - 1)) := by
    rw [IntermediateField.adjoin.finrank hηξ_int,
      ← Polynomial.cyclotomic_eq_minpoly_rat hηξ (Nat.mul_pos hL hpk_pos),
      Polynomial.natDegree_cyclotomic, Nat.totient_mul hcop,
      Nat.totient_prime_pow hp (by omega), mul_comm (p ^ (k - 1)) (p - 1)]
  have hfin_ext : Module.finrank E₁ E_ext = (minpoly E₁ ξ).natDegree :=
    IntermediateField.adjoin.finrank hξ_int_E₁
  have htower : Module.finrank ℚ E₁ * Module.finrank E₁ E_ext = Module.finrank ℚ E_ext :=
    Module.finrank_mul_finrank ℚ E₁ E_ext
  rw [e_lin.finrank_eq, hfin_E₁, hfin_E₂, hfin_ext] at htower
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hL) htower

/-- Adjoining `ξ` to a subring `A ≤ ℂ` inside `ℂ`. -/
noncomputable def adjoinSubring (A : Subring ℂ) (ξ : ℂ) : Subring ℂ :=
  (Algebra.adjoin A ({ξ} : Set ℂ)).toSubring

theorem le_adjoinSubring (A : Subring ℂ) (ξ : ℂ) : A ≤ adjoinSubring A ξ :=
  fun a ha => (Algebra.adjoin A ({ξ} : Set ℂ)).algebraMap_mem ⟨a, ha⟩

theorem self_mem_adjoinSubring (A : Subring ℂ) (ξ : ℂ) : ξ ∈ adjoinSubring A ξ :=
  Algebra.self_mem_adjoin_singleton A ξ

theorem aeval_eq_sum_fin {A : Subring ℂ} (ξ : ℂ) {R : Polynomial A} {D : ℕ}
    (hR : R.natDegree < D) :
    Polynomial.aeval ξ R = ∑ j : Fin D, (R.coeff j : ℂ) * ξ ^ (j : ℕ) :=
  (Polynomial.eval₂_eq_sum_range' (algebraMap A ℂ) hR ξ).trans
    (Fin.sum_univ_eq_sum_range (fun j => (algebraMap A ℂ) (R.coeff j) * ξ ^ j) D).symm

theorem aeval_cyclotomic_int_eq_zero {n : ℕ} (hn : 0 < n) {ξ : ℂ} (hξ : IsPrimitiveRoot ξ n) :
    Polynomial.aeval ξ (Polynomial.cyclotomic n ℤ) = 0 := by
  have : NeZero ((n : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  rw [Polynomial.aeval_def, algebraMap_int_eq, ← Polynomial.eval_map,
    Polynomial.map_cyclotomic_int]
  exact (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hξ

/-- **`Lemma 2.1` (`A`-Basis & Coefficient Divisibility)**:
every `z ∈ A[ξ]` can be written as `∑ j : Fin D, r_j ξ^j` (`r_j ∈ A`), and for any
`R ∈ A[X]` with `natDegree R < D`, if `(p : A[ξ]) ^ ℓ ∣ R(ξ)` in `A[ξ]`, then
`(p : A) ^ ℓ ∣ R.coeff j` in `A` for all `j`. -/
theorem cycloAdjoin_span_and_linIndep {p L k : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hpL : ¬ p ∣ L) (hk : 1 ≤ k) {η ξ : ℂ} (hη : IsPrimitiveRoot η L)
    (hξ : IsPrimitiveRoot ξ (p ^ k))
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal] :
    let A := localSubring (cycloIntSubring η) m₀
    let Aξ := adjoinSubring A ξ
    let D := (p - 1) * p ^ (k - 1)
    (∀ z : Aξ, ∃ r : Fin D → A, (z : ℂ) = ∑ j : Fin D, (r j : ℂ) * ξ ^ (j : ℕ)) ∧
    (∀ r : Fin D → A, (∑ j : Fin D, (r j : ℂ) * ξ ^ (j : ℕ)) = 0 → ∀ j : Fin D, r j = 0) := by
  intro A Aξ D
  have hD_pos : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos (k - 1))
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : NeZero ((p ^ k : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hpk_pos.ne'⟩
  constructor
  · intro z
    have hz_adj : (z : ℂ) ∈ Algebra.adjoin A ({ξ} : Set ℂ) := z.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz_adj
    obtain ⟨F, hF'⟩ := hz_adj
    have hF : Polynomial.aeval ξ F = (z : ℂ) := hF'
    let Φ_A : Polynomial A := (Polynomial.cyclotomic (p ^ k) ℤ).map (Int.castRingHom A)
    have hΦ_monic : Φ_A.Monic := (Polynomial.cyclotomic.monic (p ^ k) ℤ).map (Int.castRingHom A)
    have hΦ_deg : Φ_A.natDegree = D := by
      change ((Polynomial.cyclotomic (p ^ k) ℤ).map (Int.castRingHom A)).natDegree = D
      rw [(Polynomial.cyclotomic.monic (p ^ k) ℤ).natDegree_map, Polynomial.natDegree_cyclotomic,
        Nat.totient_prime_pow hp (by omega), mul_comm]
    have hΦ_ne_one : Φ_A ≠ 1 := by
      intro h1
      have : Φ_A.natDegree = 0 := by rw [h1, Polynomial.natDegree_one]
      omega
    let R : Polynomial A := F %ₘ Φ_A
    have hR_deg : R.natDegree < D := hΦ_deg ▸ Polynomial.natDegree_modByMonic_lt F hΦ_monic hΦ_ne_one
    have hF_div : R + Φ_A * (F /ₘ Φ_A) = F := Polynomial.modByMonic_add_div F Φ_A
    have hΦ_root : Polynomial.aeval ξ Φ_A = 0 := by
      have hrootC : Polynomial.eval ξ (Polynomial.cyclotomic (p ^ k) ℂ) = 0 :=
        (Polynomial.isRoot_cyclotomic_iff (R := ℂ)).mpr hξ
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : ((algebraMap A ℂ).comp (Int.castRingHom A)) = Int.castRingHom ℂ :=
        RingHom.ext fun _ => rfl
      rw [hcomp, ← Polynomial.eval_map, Polynomial.map_cyclotomic_int]
      exact hrootC
    refine ⟨fun j => R.coeff j.1, ?_⟩
    have hae : Polynomial.aeval ξ R = (z : ℂ) := by
      calc Polynomial.aeval ξ R
          = Polynomial.aeval ξ R + Polynomial.aeval ξ Φ_A * Polynomial.aeval ξ (F /ₘ Φ_A) := by
              rw [hΦ_root, zero_mul, add_zero]
        _ = Polynomial.aeval ξ (R + Φ_A * (F /ₘ Φ_A)) := by rw [map_add, map_mul]
        _ = (z : ℂ) := by rw [hF_div, hF]
    rw [← hae]
    exact aeval_eq_sum_fin ξ hR_deg
  · intro r hr0
    let E₁ : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({η} : Set ℂ)
    have hA_le_E₁ : ∀ a : A, (a : ℂ) ∈ E₁ := by
      intro a
      rcases a.2 with ⟨a₀, s₀, _, ha⟩
      rw [ha]
      have hsub : cycloIntSubring η ≤ E₁.toSubring := by
        change (Algebra.adjoin ℤ ({η} : Set ℂ)).toSubring ≤ E₁.toSubring
        intro w hw
        have hsub_alg : Algebra.adjoin ℤ ({η} : Set ℂ) ≤ E₁.toSubalgebra.restrictScalars ℤ :=
          Algebra.adjoin_le (Set.singleton_subset_iff.mpr
            (IntermediateField.mem_adjoin_simple_self ℚ η))
        exact hsub_alg hw
      exact E₁.div_mem (hsub a₀.2) (hsub s₀.2)
    let P : Polynomial E₁ :=
      ∑ j : Fin D, Polynomial.C ⟨(r j : ℂ), hA_le_E₁ (r j)⟩ * Polynomial.X ^ (j : ℕ)
    have hP_eval : Polynomial.aeval ξ P = 0 := by
      simp only [P, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
      exact hr0
    have hmin_deg := cyclo_minpoly_natDegree_eq_totient hp hL hpL hk hη hξ
    have hP_zero : P = 0 := by
      by_contra hP_ne
      have hdvd : minpoly E₁ ξ ∣ P := minpoly.dvd E₁ ξ hP_eval
      have hdeg_le : D ≤ P.natDegree :=
        le_of_eq_of_le hmin_deg.symm (Polynomial.natDegree_le_of_dvd hdvd hP_ne)
      have hP_lt : P.natDegree < D := by
        by_contra hge
        rw [not_lt] at hge
        have hc_ne : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
        apply hc_ne
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        have hjn : P.natDegree ≠ (j : ℕ) := by have := j.isLt; omega
        simp [hjn]
      omega
    intro j
    have hcj : P.coeff (j : ℕ) = 0 := by rw [hP_zero, Polynomial.coeff_zero]
    rw [Polynomial.finsetSum_coeff] at hcj
    simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcj
    rw [Finset.sum_eq_single j] at hcj
    · simp only [ite_true, mul_one] at hcj
      have h0 : (r j : ℂ) = 0 := congrArg (fun x : E₁ => (x : ℂ)) hcj
      exact Subtype.ext h0
    · intro b _ hbj
      have hval : (j : ℕ) ≠ (b : ℕ) := fun h => hbj (Fin.ext h.symm)
      simp [hval]
    · intro hj_mem
      exact absurd (Finset.mem_univ j) hj_mem

theorem cycloAdjoin_coeff_dvd {p L k : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hpL : ¬ p ∣ L) (hk : 1 ≤ k) {η ξ : ℂ} (hη : IsPrimitiveRoot η L)
    (hξ : IsPrimitiveRoot ξ (p ^ k))
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (ℓ : ℕ) (R : Polynomial (localSubring (cycloIntSubring η) m₀))
    (hR_deg : R.natDegree < (p - 1) * p ^ (k - 1))
    (hdvd : (p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) ^ ℓ ∣
      ⟨Polynomial.aeval ξ R, Polynomial.aeval_mem_adjoin_singleton _ ξ⟩) :
    ∀ j : ℕ, (p : localSubring (cycloIntSubring η) m₀) ^ ℓ ∣ R.coeff j := by
  let A := localSubring (cycloIntSubring η) m₀
  let Aξ := adjoinSubring A ξ
  let D := (p - 1) * p ^ (k - 1)
  obtain ⟨hspan, hlin⟩ := cycloAdjoin_span_and_linIndep hp hL hpL hk hη hξ m₀
  rcases hdvd with ⟨w, hw⟩
  obtain ⟨s, hs⟩ := hspan w
  have haeR : Polynomial.aeval ξ R = ∑ j : Fin D, (R.coeff j.1 : ℂ) * ξ ^ (j : ℕ) :=
    aeval_eq_sum_fin ξ hR_deg
  have hdiff : (∑ j : Fin D, ((R.coeff j.1 - (p : A) ^ ℓ * s j : A) : ℂ) * ξ ^ (j : ℕ)) = 0 := by
    have hwC : Polynomial.aeval ξ R = (p : ℂ) ^ ℓ * (w : ℂ) := congrArg Subtype.val hw
    rw [haeR, hs, Finset.mul_sum] at hwC
    rw [← sub_eq_zero.mpr hwC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have hall := hlin (fun j => R.coeff j.1 - (p : A) ^ ℓ * s j) hdiff
  intro j
  by_cases hj : j < D
  · refine ⟨s ⟨j, hj⟩, ?_⟩
    exact sub_eq_zero.mp (hall ⟨j, hj⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _

/-- **`Lemma 2.1` (Local Structure & Uniformizer Relation on `A[ξ]`)**:
`A[ξ]` is a Noetherian local domain whose unique maximal ideal is generated by `π = ξ - 1`,
and `(p : A[ξ]) = u_p * π ^ D` for a unit `u_p` of `A[ξ]`. -/
theorem cycloAdjoin_local_structure {p L k : ℕ} (hp : p.Prime) (hL : 0 < L)
    (hpL : ¬ p ∣ L) (hk : 1 ≤ k) {η ξ : ℂ} (hη : IsPrimitiveRoot η L)
    (hξ : IsPrimitiveRoot ξ (p ^ k))
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) :
    let A := localSubring (cycloIntSubring η) m₀
    let Aξ := adjoinSubring A ξ
    let D := (p - 1) * p ^ (k - 1)
    let π : Aξ := ⟨ξ, Algebra.self_mem_adjoin_singleton A ξ⟩ - 1
    IsNoetherianRing Aξ ∧
    π ≠ 0 ∧
    (∀ x : Aξ, x ∈ Ideal.span ({π} : Set Aξ) ↔ ¬ IsUnit x) ∧
    (∃ u_p : Aξ, IsUnit u_p ∧ (p : Aξ) = u_p * π ^ D) := by
  intro A Aξ D π
  have hD_pos : 0 < D := Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos (k - 1))
  have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero ((p ^ k : ℕ) : ℂ) := ⟨Nat.cast_ne_zero.mpr hpk_pos.ne'⟩
  have : IsNoetherianRing (cycloIntSubring η) :=
    isNoetherianRing_cycloIntSubring hL hη.pow_eq_one
  have : IsNoetherianRing A := isNoetherianRing_localSubring (cycloIntSubring η) m₀
  obtain ⟨hspan, _⟩ := cycloAdjoin_span_and_linIndep hp hL hpL hk hη hξ m₀
  let ξ₀ : Aξ := ⟨ξ, Algebra.self_mem_adjoin_singleton A ξ⟩
  let ι : A →+* Aξ := Subring.inclusion (le_adjoinSubring A ξ)
  let _ : Algebra A Aξ := ι.toAlgebra
  have hModFin : Module.Finite A Aξ := by
    rw [Module.finite_def, Submodule.fg_iff_exists_fin_generating_family]
    refine ⟨D, fun j : Fin D => ξ₀ ^ (j : ℕ), eq_top_iff.mpr fun z _ => ?_⟩
    obtain ⟨r, hr⟩ := hspan z
    have hz_eq : z = ∑ j : Fin D, r j • (ξ₀ ^ (j : ℕ)) := by
      ext
      push_cast
      rw [hr]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [hz_eq]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ (r j) (Submodule.subset_span ⟨j, rfl⟩)
  have hNoeth : IsNoetherianRing Aξ := IsNoetherianRing.of_finite A Aξ
  have hπ0 : π ≠ 0 := by
    intro h0
    have hξ1 : ξ = 1 := sub_eq_zero.mp (congrArg Subtype.val h0)
    exact hξ.ne_one hpk_gt1 hξ1
  -- Expand `Φ_{p^k}(1 + Y)` in `ℤ[Y]` to get `(p : Aξ) * u_π = - π ^ D` with `u_π ≡ 1 (mod π)`.
  let Φ : Polynomial ℤ := Polynomial.cyclotomic (p ^ k) ℤ
  let Ψ : Polynomial ℤ := Φ.comp (1 + Polynomial.X)
  have hΦ_monic : Φ.Monic := Polynomial.cyclotomic.monic (p ^ k) ℤ
  have hΦ_deg : Φ.natDegree = D := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow hp (by omega), mul_comm]
  have h1X_monic : (1 + Polynomial.X : Polynomial ℤ).Monic := by
    rw [add_comm]
    exact Polynomial.monic_X_add_C 1
  have h1X_deg : (1 + Polynomial.X : Polynomial ℤ).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  have hΨ_monic : Ψ.Monic := hΦ_monic.comp h1X_monic (by rw [h1X_deg]; exact one_ne_zero)
  have hΨ_deg : Ψ.natDegree = D := by
    rw [Polynomial.natDegree_comp, hΦ_deg, h1X_deg, mul_one]
  have hΨ_coeff0 : Ψ.coeff 0 = (p : ℤ) := by
    change ((Polynomial.cyclotomic (p ^ k) ℤ).comp (1 + Polynomial.X)).coeff 0 = (p : ℤ)
    rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, add_zero]
    have hk_eq : p ^ k = p ^ ((k - 1) + 1) := by rw [Nat.sub_add_cancel hk]
    rw [hk_eq, Polynomial.eval_one_cyclotomic_prime_pow]
  have hΨ_mod_p : Ψ.map (Int.castRingHom (ZMod p)) = Polynomial.X ^ D := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    have hmul_Z : Φ * (Polynomial.X ^ p ^ (k - 1) - 1) = Polynomial.X ^ p ^ k - 1 := by
      dsimp [Φ]
      rw [hk_eq]
      exact Polynomial.cyclotomic_prime_pow_mul_X_pow_sub_one ℤ p (k - 1)
    have hcomp_Z := congrArg (fun P : Polynomial ℤ =>
      (P.comp (1 + Polynomial.X)).map (Int.castRingHom (ZMod p))) hmul_Z
    simp only [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.one_comp, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X] at hcomp_Z
    have hfrob1 : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p ^ (k - 1) - 1) =
        Polynomial.X ^ p ^ (k - 1) := by
      rw [add_pow_char_pow, one_pow, add_sub_cancel_left]
    have hfrob2 : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p ^ k - 1) =
        Polynomial.X ^ p ^ k := by
      rw [add_pow_char_pow, one_pow, add_sub_cancel_left]
    rw [hfrob1, hfrob2] at hcomp_Z
    have hD_add : p ^ k = D + p ^ (k - 1) := by
      dsimp [D]
      have hp1 : 1 ≤ p := hp.one_lt.le
      calc p ^ k = p * p ^ (k - 1) := by conv_lhs => rw [hk_eq, pow_succ']
        _ = (p - 1) * p ^ (k - 1) + p ^ (k - 1) := by zify [hp1]; ring
    rw [hD_add, pow_add] at hcomp_Z
    have hX_ne : (Polynomial.X ^ p ^ (k - 1) : Polynomial (ZMod p)) ≠ 0 :=
      pow_ne_zero _ Polynomial.X_ne_zero
    exact mul_right_cancel₀ hX_ne hcomp_Z
  have hΨ_dvd : ∀ j ∈ Finset.Ico 1 D, (p : ℤ) ∣ Ψ.coeff j := by
    intro j hj
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd (Ψ.coeff j) p]
    have hc := congrArg (fun P => P.coeff j) hΨ_mod_p
    rw [Polynomial.coeff_map, Polynomial.coeff_X_pow] at hc
    have hjn : j ≠ D := (Finset.mem_Ico.mp hj).2.ne
    simpa [hjn] using hc
  let w_π : Aξ := ∑ j ∈ Finset.Ico 1 D, ((Ψ.coeff j / (p : ℤ) : ℤ) : Aξ) * π ^ (j - 1)
  let u_π : Aξ := 1 + π * w_π
  have hp_u_eq : (p : Aξ) * u_π = - π ^ D := by
    have hΦ_eval0 : Polynomial.aeval ξ Φ = 0 := aeval_cyclotomic_int_eq_zero hpk_pos hξ
    have hΨ_eval0 : Polynomial.aeval (π : ℂ) Ψ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_comp, Polynomial.eval₂_add,
        Polynomial.eval₂_one, Polynomial.eval₂_X]
      have h1π : 1 + (π : ℂ) = ξ := add_sub_cancel 1 ξ
      rw [h1π, ← Polynomial.aeval_def]
      exact hΦ_eval0
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, hΨ_deg, Finset.sum_range_succ]
      at hΨ_eval0
    have hsplit_range : Finset.range D = insert 0 (Finset.Ico 1 D) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit_range, Finset.sum_insert (by simp)] at hΨ_eval0
    have hΨ_lead : Ψ.coeff D = 1 := by rw [← hΨ_deg]; exact hΨ_monic.coeff_natDegree
    simp only [hΨ_coeff0, hΨ_lead, eq_intCast, Int.cast_natCast, Int.cast_one,
      pow_zero, mul_one, one_mul] at hΨ_eval0
    have hmid :
        (∑ j ∈ Finset.Ico 1 D, (Ψ.coeff j : ℂ) * (π : ℂ) ^ j) =
          (p : ℂ) * ((π : ℂ) * (w_π : ℂ)) := by
      have hwC : (w_π : ℂ) =
          ∑ j ∈ Finset.Ico 1 D, ((Ψ.coeff j / (p : ℤ) : ℤ) : ℂ) * (π : ℂ) ^ (j - 1) := by
        rw [show w_π = ∑ j ∈ Finset.Ico 1 D, ((Ψ.coeff j / (p : ℤ) : ℤ) : Aξ) * π ^ (j - 1)
          from rfl]
        push_cast
        rfl
      rw [hwC, mul_left_comm (p : ℂ) (π : ℂ), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hdiv_j : (p : ℤ) * (Ψ.coeff j / (p : ℤ)) = Ψ.coeff j :=
        Int.mul_ediv_cancel' (hΨ_dvd j hj)
      have hpow_j : (π : ℂ) * (π : ℂ) ^ (j - 1) = (π : ℂ) ^ j := by
        rw [← pow_succ', Nat.sub_add_cancel hj1]
      calc (Ψ.coeff j : ℂ) * (π : ℂ) ^ j
          = (((p : ℤ) * (Ψ.coeff j / (p : ℤ)) : ℤ) : ℂ) * ((π : ℂ) * (π : ℂ) ^ (j - 1)) := by
              rw [hdiv_j, hpow_j]
        _ = (π : ℂ) * ((p : ℂ) * (((Ψ.coeff j / (p : ℤ) : ℤ) : ℂ) * (π : ℂ) ^ (j - 1))) := by
              push_cast; ring
    rw [hmid] at hΨ_eval0
    have hu : (u_π : ℂ) = 1 + (π : ℂ) * (w_π : ℂ) := rfl
    refine Subtype.ext ?_
    rw [Subring.coe_mul, Subring.coe_natCast, Subring.coe_neg, Subring.coe_pow, hu]
    linear_combination hΨ_eval0
  -- Every maximal ideal of `Aξ` contains `π` and contracts to `localMaxIdeal A₀ m₀`.
  have hA_max_eq := cycloLocal_maxIdeal_eq_span_prime hp hL hpL hη.pow_eq_one m₀ hp_mem
  have hπ_in_all_max : ∀ M : Ideal Aξ, [M.IsMaximal] →
      π ∈ M ∧ M.comap ι = localMaxIdeal (cycloIntSubring η) m₀ := by
    intro M hM
    have h_int : ι.IsIntegral := by
      have : Algebra.IsIntegral A Aξ := Algebra.IsIntegral.of_finite A Aξ
      exact fun x => Algebra.IsIntegral.isIntegral (R := A) x
    have : (M.comap ι).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal ι h_int M
    have hcomap : M.comap ι = localMaxIdeal (cycloIntSubring η) m₀ :=
      eq_localMaxIdeal_of_isMaximal (M.comap ι)
    have hp_in_M : (p : Aξ) ∈ M := by
      have hp_in_A : (p : A) ∈ localMaxIdeal (cycloIntSubring η) m₀ := by
        rw [hA_max_eq]
        exact Ideal.mem_span_singleton_self _
      rw [← hcomap] at hp_in_A
      simpa using hp_in_A
    have hneg_pow : - π ^ D ∈ M := by
      rw [← hp_u_eq]
      exact M.mul_mem_right u_π hp_in_M
    have hpow_in_M : π ^ D ∈ M := by simpa using M.neg_mem hneg_pow
    exact ⟨hM.isPrime.mem_of_pow_mem D hpow_in_M, hcomap⟩
  have hu_π_unit : IsUnit u_π := by
    by_contra hnu
    have hne_top : Ideal.span ({u_π} : Set Aξ) ≠ ⊤ := by
      intro htop
      rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
      exact hnu (isUnit_of_dvd_one htop)
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
    have huM : u_π ∈ M := hle (Ideal.mem_span_singleton_self u_π)
    have hπM : π ∈ M := (hπ_in_all_max M).1
    have h1M : (1 : Aξ) ∈ M := by
      have hsub : (1 : Aξ) = u_π - π * w_π := by dsimp [u_π]; ring
      rw [hsub]
      exact M.sub_mem huM (M.mul_mem_right w_π hπM)
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  rcases hu_π_unit with ⟨u_unit, hu_val⟩
  have hp_assoc : (p : Aξ) = (- u_unit.inv) * π ^ D := by
    have hmul : (p : Aξ) * u_unit.val = - π ^ D := by rwa [hu_val]
    calc (p : Aξ) = ((p : Aξ) * u_unit.val) * u_unit.inv := by
          rw [mul_assoc, u_unit.val_inv, mul_one]
      _ = (- π ^ D) * u_unit.inv := by rw [hmul]
      _ = (- u_unit.inv) * π ^ D := by ring
  have hu_p_unit : IsUnit (- u_unit.inv) := (Units.isUnit u_unit⁻¹).neg
  have hπ_not_unit : ¬ IsUnit π := by
    obtain ⟨M, hM, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal Aξ) bot_ne_top
    have hπM : π ∈ M := (hπ_in_all_max M).1
    intro hunit
    rcases hunit with ⟨v, hv⟩
    apply hM.ne_top
    rw [Ideal.eq_top_iff_one]
    have hm := M.mul_mem_left v.inv hπM
    rwa [← hv, v.inv_val] at hm
  have hmax_iff : ∀ x : Aξ, x ∈ Ideal.span ({π} : Set Aξ) ↔ ¬ IsUnit x := by
    intro x
    constructor
    · intro hx hunit
      rcases hunit with ⟨v, rfl⟩
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hx
      have h1 : π * (c * v.inv) = 1 := by
        calc π * (c * v.inv) = (π * c) * v.inv := by ring
          _ = v.val * v.inv := by rw [← hc]
          _ = 1 := v.val_inv
      exact hπ_not_unit ⟨⟨π, c * v.inv, h1, mul_comm π _ ▸ h1⟩, rfl⟩
    · intro hnu
      have hne_top : Ideal.span ({x} : Set Aξ) ≠ ⊤ := by
        intro htop
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
        exact hnu (isUnit_of_dvd_one htop)
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne_top
      have hxM : x ∈ M := hle (Ideal.mem_span_singleton_self x)
      have ⟨hπM, hcomap⟩ := hπ_in_all_max M
      obtain ⟨r, hr⟩ := hspan x
      have hx_eq : x = ∑ j : Fin D, ι (r j) * ξ₀ ^ (j : ℕ) := by
        ext
        push_cast
        exact hr
      have hpow_sub : ∀ m : ℕ, ξ₀ ^ m - 1 ∈ Ideal.span ({π} : Set Aξ) := by
        intro m
        rw [Ideal.mem_span_singleton]
        exact ⟨∑ i ∈ Finset.range m, ξ₀ ^ i, by rw [mul_comm, geom_sum_mul]⟩
      have hdiff_span : x - ι (∑ j : Fin D, r j) ∈ Ideal.span ({π} : Set Aξ) := by
        rw [hx_eq, map_sum, ← Finset.sum_sub_distrib]
        refine Ideal.sum_mem _ fun j _ => ?_
        have hterm : ι (r j) * ξ₀ ^ (j : ℕ) - ι (r j) = ι (r j) * (ξ₀ ^ (j : ℕ) - 1) := by ring
        rw [hterm]
        exact Ideal.mul_mem_left _ (ι (r j)) (hpow_sub j.1)
      have hspan_le_M : Ideal.span ({π} : Set Aξ) ≤ M :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπM)
      have hsum_in_M : ι (∑ j : Fin D, r j) ∈ M := by
        have hsubM := M.sub_mem hxM (hspan_le_M hdiff_span)
        convert hsubM using 1
        ring
      have hsum_in_A : (∑ j : Fin D, r j) ∈ localMaxIdeal (cycloIntSubring η) m₀ := by
        rw [← hcomap]
        exact hsum_in_M
      rw [hA_max_eq, Ideal.mem_span_singleton] at hsum_in_A
      obtain ⟨a', ha'⟩ := hsum_in_A
      have hsum_span : ι (∑ j : Fin D, r j) ∈ Ideal.span ({π} : Set Aξ) := by
        rw [ha', map_mul, map_natCast, hp_assoc, Ideal.mem_span_singleton]
        refine ⟨(- u_unit.inv) * π ^ (D - 1) * ι a', ?_⟩
        have hD_pow : π ^ D = π * π ^ (D - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hD_pos, pow_succ']
        rw [hD_pow]
        ring
      have hadd := Ideal.add_mem _ hdiff_span hsum_span
      simpa using hadd
  exact ⟨hNoeth, hπ0, hmax_iff, ⟨- u_unit.inv, hu_p_unit, hp_assoc⟩⟩

end CyclotomicDivisibility

/-! ## §4. Descent at the prime two (Proposition 2.2) -/

section TurynDescent

/-- Complex conjugation inverts roots of unity: `conj ξ = ξ ^ (n - 1)` when `ξ ^ n = 1`. -/
theorem star_eq_pow_pred_of_pow_eq_one {ξ : ℂ} {n : ℕ} (hn : 0 < n) (h : ξ ^ n = 1) :
    star ξ = ξ ^ (n - 1) := by
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at h
    exact zero_ne_one h
  have hnorm : ‖ξ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hn.ne'
  have h1 : ξ * star ξ = 1 := by
    change ξ * (starRingEnd ℂ) ξ = 1
    rw [RCLike.mul_conj, hnorm]
    simp
  have h2 : ξ * ξ ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, h]
  exact mul_left_cancel₀ hξ0 (h1.trans h2.symm)

/-- Single `2`-descent step (Turyn 1965; Proposition 2.2 of *The circulant Hadamard
conjecture*, 2026): given `t : ZMod (2^k) → ℤ` (`k ≥ 2`) with odd integer entries and `T ⋆ T* = 2^(2 * t_exp) * u^2` (`t_exp ≥ 2`, `Odd u`),
half the projection to `ZMod (2^(k - 1))` again has odd integer entries and norm
`2^(2 * (t_exp - 1)) * u^2`. -/
private theorem turyn_two_descent_step {u k t_exp : ℕ} (hu_odd : Odd u)
    (hk : 2 ≤ k) (ht : 2 ≤ t_exp) [NeZero (2 ^ k)] [NeZero (2 ^ (k - 1))]
    {t : ZMod (2 ^ k) → ℤ} (ht_odd : ∀ x, Odd (t x))
    (hnorm : zmodConv (fun x => (t x : ℂ)) (zmodStar (fun x => (t x : ℂ))) =
      zmodScalar (((2 ^ (2 * t_exp) * u ^ 2 : ℕ) : ℂ))) :
    ∃ t' : ZMod (2 ^ (k - 1)) → ℤ,
      (∀ y, Odd (t' y)) ∧
      zmodConv (fun y => (t' y : ℂ)) (zmodStar (fun y => (t' y : ℂ))) =
        zmodScalar (((2 ^ (2 * (t_exp - 1)) * u ^ 2 : ℕ) : ℂ)) := by
  -- Apply Lemma 2.1 at `p = 2`, `L = 1`, `η = 1`, `ξ = exp(2πi / 2^k)`.
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hL1 : 0 < 1 := zero_lt_one
  have hpL1 : ¬ 2 ∣ 1 := by decide
  have hη1 : IsPrimitiveRoot (1 : ℂ) 1 := IsPrimitiveRoot.one
  let A₀ := cycloIntSubring (1 : ℂ)
  have h2_not_top : Ideal.span ({(2 : A₀)} : Set A₀) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    exact nat_not_isUnit_of_isIntegral (isIntegral_mem_cycloIntSubring hL1 (one_pow 1)) (by decide)
  obtain ⟨m₀, hm₀, hm₀_le⟩ := Ideal.exists_le_maximal _ h2_not_top
  have hp_mem : (2 : A₀) ∈ m₀ := hm₀_le (Ideal.mem_span_singleton_self _)
  let A := localSubring A₀ m₀
  let ξ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℕ))
  have hξ : IsPrimitiveRoot ξ (2 ^ k) := Complex.isPrimitiveRoot_exp (2 ^ k) (by positivity)
  let Aξ := adjoinSubring A ξ
  let D := (2 - 1) * 2 ^ (k - 1)
  have hD_eq : D = 2 ^ (k - 1) := one_mul _
  let π : Aξ := ⟨ξ, Algebra.self_mem_adjoin_singleton A ξ⟩ - 1
  obtain ⟨hNoeth, hπ0, hmax_iff, ⟨u_p, hu_p, hp_assoc⟩⟩ :=
    cycloAdjoin_local_structure hp2 hL1 hpL1 (by omega) hη1 hξ m₀ hp_mem
  rw [show ((2 : ℕ) : Aξ) = 2 from Nat.cast_ofNat] at hp_assoc
  have : IsNoetherianRing Aξ := hNoeth
  -- `star` preserves `A₀ = ℤ`, `m₀`, `A`, and `Aξ`, and preserves `plndOrd π`.
  have hA₀_int : ∀ a : A₀, ∃ m : ℤ, (a : ℂ) = (m : ℂ) := by
    intro a
    obtain ⟨P, hP⟩ := exists_aeval_of_mem_cycloIntSubring a.2
    refine ⟨Polynomial.aeval (1 : ℤ) P, ?_⟩
    rw [← hP]
    simpa using Polynomial.aeval_algebraMap_apply ℂ (1 : ℤ) P
  have hstar_A : ∀ a : A, star (a : ℂ) = (a : ℂ) := by
    intro a
    rcases a.2 with ⟨a₀, s₀, _, ha⟩
    obtain ⟨ma, hma⟩ := hA₀_int a₀
    obtain ⟨ms, hms⟩ := hA₀_int s₀
    rw [ha, hma, hms]
    simp
  have hstar_ξ : star ξ = ξ ^ (2 ^ k - 1) :=
    star_eq_pow_pred_of_pow_eq_one (by positivity) hξ.pow_eq_one
  have hξ_inv_mul : ξ * ξ ^ (2 ^ k - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide)), hξ.pow_eq_one]
  have hstar_mem_Aξ : ∀ z : Aξ, star (z : ℂ) ∈ Aξ := by
    intro z
    obtain ⟨r, hr⟩ := (cycloAdjoin_span_and_linIndep hp2 hL1 hpL1 (by omega) hη1 hξ m₀).1 z
    rw [hr, star_sum]
    refine Aξ.sum_mem fun j _ => ?_
    rw [star_mul', star_pow, hstar_A (r j), hstar_ξ]
    exact Aξ.mul_mem (le_adjoinSubring A ξ (r j).2)
      (Aξ.pow_mem (Aξ.pow_mem (Algebra.self_mem_adjoin_singleton A ξ) _) _)
  let starAξ : Aξ →+* Aξ :=
    { toFun := fun z => ⟨star (z : ℂ), hstar_mem_Aξ z⟩
      map_one' := Subtype.ext (star_one ℂ)
      map_mul' := fun x y => Subtype.ext (star_mul' (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (star_zero ℂ)
      map_add' := fun x y => Subtype.ext (star_add (x : ℂ) (y : ℂ)) }
  have hstar_inv : ∀ z : Aξ, starAξ (starAξ z) = z := fun z => Subtype.ext (star_star (z : ℂ))
  have hstar_unit : ∀ {w : Aξ}, IsUnit w → IsUnit (starAξ w) := fun hw => hw.map starAξ
  let ξ₀ : Aξ := ⟨ξ, Algebra.self_mem_adjoin_singleton A ξ⟩
  have hξ₀_pow : ξ₀ ^ (2 ^ k) = 1 := Subtype.ext (by simpa using hξ.pow_eq_one)
  have hξ₀_inv_mul : ξ₀ * ξ₀ ^ (2 ^ k - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow k 2 (by decide)), hξ₀_pow]
  have hneg_ξinv_unit : IsUnit (- ξ₀ ^ (2 ^ k - 1)) := by
    refine ⟨⟨- ξ₀ ^ (2 ^ k - 1), - ξ₀, ?_, ?_⟩, rfl⟩ <;>
      (simp only [neg_mul_neg]; first | exact hξ₀_inv_mul | (rw [mul_comm]; exact hξ₀_inv_mul))
  have hstar_π : starAξ π = (- ξ₀ ^ (2 ^ k - 1)) * π := by
    ext
    change star (ξ - 1) = - ξ ^ (2 ^ k - 1) * (ξ - 1)
    rw [star_sub, star_one, hstar_ξ]
    linear_combination hξ_inv_mul
  have hord_star : ∀ z : Aξ, plndOrd π hmax_iff (starAξ z) = plndOrd π hmax_iff z := by
    intro z
    by_cases hz : z = 0
    · subst hz; rw [map_zero]
    · obtain ⟨uz, huz, hz_eq⟩ := plndOrd_spec hmax_iff hz
      set n := plndOrd π hmax_iff z
      have hsz : starAξ z = (starAξ uz * (- ξ₀ ^ (2 ^ k - 1)) ^ n) * π ^ n := by
        calc starAξ z = starAξ uz * (starAξ π) ^ n := by rw [hz_eq, map_mul, map_pow]
          _ = starAξ uz * ((- ξ₀ ^ (2 ^ k - 1)) * π) ^ n := by rw [hstar_π]
          _ = (starAξ uz * (- ξ₀ ^ (2 ^ k - 1)) ^ n) * π ^ n := by rw [mul_pow]; ring
      exact plndOrd_eq_of_unit_mul_pow hπ0 hmax_iff (huz.map starAξ |>.mul (hneg_ξinv_unit.pow n)) hsz
  -- Evaluate `T ⋆ T* = 2^(2 * t_exp) * u^2` at `χ_ξ(x) = ξ ^ x.val`.
  let T : ZMod (2 ^ k) → ℂ := fun x => (t x : ℂ)
  let χ_ξ : ZMod (2 ^ k) → ℂ := fun x => ξ ^ x.val
  have hχ0 : χ_ξ 0 = 1 := by simp [χ_ξ]
  have hχ_add : ∀ a b : ZMod (2 ^ k), χ_ξ (a + b) = χ_ξ a * χ_ξ b := by
    intro a b
    dsimp [χ_ξ]
    rw [← pow_add]
    have hdiv_mod := (Nat.div_add_mod (a.val + b.val) (2 ^ k)).symm
    have hval_add : (a + b).val = (a.val + b.val) % (2 ^ k) := ZMod.val_add a b
    rw [hdiv_mod, pow_add, pow_mul, hξ.pow_eq_one, one_pow, one_mul, hval_add]
  have hχ_neg : ∀ a : ZMod (2 ^ k), χ_ξ (-a) = star (χ_ξ a) := by
    intro a
    have hmul1 : χ_ξ a * χ_ξ (-a) = 1 := by rw [← hχ_add, add_neg_cancel, hχ0]
    have hmul2 : χ_ξ a * star (χ_ξ a) = 1 := by
      change ξ ^ a.val * star (ξ ^ a.val) = 1
      rw [star_pow, ← mul_pow, hstar_ξ, hξ_inv_mul, one_pow]
    have hne0 : χ_ξ a ≠ 0 := pow_ne_zero _ (hξ.ne_zero (by positivity))
    exact mul_left_cancel₀ hne0 (hmul1.trans hmul2.symm)
  have heval_eq : zmodEval T χ_ξ * star (zmodEval T χ_ξ) =
      (2 : ℂ) ^ (2 * t_exp) * (u : ℂ) ^ 2 := by
    have h1 := congrArg (fun F => zmodEval F χ_ξ) hnorm
    rw [zmodEval_conv T (zmodStar T) hχ_add, zmodEval_star T hχ_neg,
      zmodEval_scalar _ hχ0] at h1
    push_cast at h1
    exact h1
  have hTξ_mem : zmodEval T χ_ξ ∈ Aξ := by
    refine zmodEval_mem_subring Aξ (fun x => intCast_mem Aξ (t x)) fun x => ?_
    exact Aξ.pow_mem (Algebra.self_mem_adjoin_singleton A ξ) x.val
  let zT : Aξ := ⟨zmodEval T χ_ξ, hTξ_mem⟩
  have hu_notMem : ((u ^ 2 : ℕ) : A₀) ∉ m₀ := by
    rcases Odd.pow hu_odd (n := 2) with ⟨q, hq⟩
    intro hum
    have h2q : (2 : A₀) * (q : A₀) ∈ m₀ := m₀.mul_mem_right (q : A₀) hp_mem
    have h1m : (1 : A₀) ∈ m₀ := by
      have hsub : (1 : A₀) = ((u ^ 2 : ℕ) : A₀) - (2 : A₀) * (q : A₀) := by
        rw [hq]; push_cast; ring
      rw [hsub]
      exact m₀.sub_mem hum h2q
    exact hm₀.ne_top ((Ideal.eq_top_iff_one m₀).mpr h1m)
  have hu_unit_Aξ : IsUnit ((u : Aξ) ^ 2) := by
    have hu_A : ¬ ((u ^ 2 : ℕ) : A) ∈ localMaxIdeal A₀ m₀ := by
      rw [div_mem_localMaxIdeal_iff (a := ((u ^ 2 : ℕ) : A₀)) (s := 1)
        (fun h1 => hm₀.ne_top ((Ideal.eq_top_iff_one m₀).mpr h1)) _ (by simp)]
      exact hu_notMem
    have hu_unit_A : IsUnit ((u ^ 2 : ℕ) : A) :=
      not_not.mp ((mem_localMaxIdeal_iff_not_isUnit _).not.mp hu_A)
    have hmap := hu_unit_A.map (Subring.inclusion (le_adjoinSubring A ξ))
    simpa using hmap
  have hzT_prod : zT * starAξ zT = (2 : Aξ) ^ (2 * t_exp) * (u : Aξ) ^ 2 :=
    Subtype.ext heval_eq
  have hrhs_eq : (2 : Aξ) ^ (2 * t_exp) * (u : Aξ) ^ 2 =
      (u_p ^ (2 * t_exp) * (u : Aξ) ^ 2) * π ^ (2 * t_exp * D) := by
    rw [hp_assoc, mul_pow, ← pow_mul, mul_comm D (2 * t_exp)]
    ring
  have hrhs_ne0 : (2 : Aξ) ^ (2 * t_exp) * (u : Aξ) ^ 2 ≠ 0 := by
    rw [hrhs_eq]
    exact mul_ne_zero ((hu_p.pow _).mul hu_unit_Aξ).ne_zero (pow_ne_zero _ hπ0)
  have hzT_ne0 : zT ≠ 0 := fun h0 => hrhs_ne0 (by rw [← hzT_prod, h0, zero_mul])
  have hstar_zT_ne0 : starAξ zT ≠ 0 := fun h0 => hrhs_ne0 (by rw [← hzT_prod, h0, mul_zero])
  have hord_rhs : plndOrd π hmax_iff (zT * starAξ zT) = 2 * t_exp * D := by
    rw [hzT_prod]
    exact plndOrd_eq_of_unit_mul_pow hπ0 hmax_iff ((hu_p.pow _).mul hu_unit_Aξ) hrhs_eq
  rw [plndOrd_mul hπ0 hmax_iff hzT_ne0 hstar_zT_ne0, hord_star zT] at hord_rhs
  have hord_zT : plndOrd π hmax_iff zT = t_exp * D := by linarith
  have h2pow_dvd_zT : (2 : Aξ) ^ t_exp ∣ zT := by
    have hπ_dvd : π ^ (t_exp * D) ∣ zT :=
      (plnd_pow_dvd_iff_le_ord hπ0 hmax_iff hzT_ne0 (t_exp * D)).mpr hord_zT.ge
    rcases hπ_dvd with ⟨w, hw⟩
    rcases hu_p.pow t_exp with ⟨uv, huv⟩
    refine ⟨uv.inv * w, ?_⟩
    calc zT = π ^ (t_exp * D) * w := hw
      _ = (uv.val * uv.inv) * π ^ (t_exp * D) * w := by rw [uv.val_inv, one_mul]
      _ = (u_p ^ t_exp * π ^ (t_exp * D)) * (uv.inv * w) := by rw [huv]; ring
      _ = (u_p * π ^ D) ^ t_exp * (uv.inv * w) := by rw [mul_pow, ← pow_mul, mul_comm D]
      _ = (2 : Aξ) ^ t_exp * (uv.inv * w) := by rw [← hp_assoc]
  -- Rewrite `zmodEval T χ_ξ` as `R(ξ)` for `R(X) = ∑_{j < 2^(k-1)} (t_j - t_{j + 2^(k-1)}) X^j`.
  have hξ_half : ξ ^ (2 ^ (k - 1)) = -1 := by
    have hsq : (ξ ^ (2 ^ (k - 1))) ^ 2 = 1 := by
      rw [← pow_mul, show 2 ^ (k - 1) * 2 = 2 ^ k by
        conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ], hξ.pow_eq_one]
    have hne1 : ξ ^ (2 ^ (k - 1)) ≠ 1 := by
      intro h1
      have hdvd := (hξ.pow_eq_one_iff_dvd (2 ^ (k - 1))).mp h1
      have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hdvd
      have hlt : 2 ^ (k - 1) < 2 ^ k :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  let d_coeff : ℕ → ℤ := fun j =>
    t ((j : ℕ) : ZMod (2 ^ k)) - t ((j + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  let R : Polynomial A :=
    ∑ j ∈ Finset.range (2 ^ (k - 1)), Polynomial.C (d_coeff j : A) * Polynomial.X ^ j
  have hR_deg : R.natDegree < D := by
    rw [hD_eq]
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]
      positivity
    · by_contra hge
      rw [not_lt] at hge
      apply Polynomial.leadingCoeff_ne_zero.mpr hR0
      rw [Polynomial.leadingCoeff, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hjn : R.natDegree ≠ j := by have := Finset.mem_range.mp hj; omega
      simp [hjn]
  have haeR_eq : Polynomial.aeval ξ R = zmodEval T χ_ξ := by
    unfold zmodEval
    rw [sum_zmod_eq_sum_range]
    have hterm : ∀ m ∈ Finset.range (2 ^ k),
        T (m : ZMod (2 ^ k)) * χ_ξ (m : ZMod (2 ^ k)) = (t (m : ZMod (2 ^ k)) : ℂ) * ξ ^ m := by
      intro m hm
      change (t (m : ZMod (2 ^ k)) : ℂ) * ξ ^ ((m : ZMod (2 ^ k)).val) = _
      rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)]
    rw [Finset.sum_congr rfl hterm]
    have h2k_split : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
      ring
    have hsplit := Finset.sum_range_add (fun m => (t (m : ZMod (2 ^ k)) : ℂ) * ξ ^ m)
      (2 ^ (k - 1)) (2 ^ (k - 1))
    rw [← h2k_split] at hsplit
    rw [hsplit]
    simp only [R, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm (2 ^ (k - 1)) j, pow_add, hξ_half,
      show (algebraMap A ℂ) ((d_coeff j : ℤ) : A) =
        ((t (j : ZMod (2 ^ k)) - t ((j + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k)) : ℤ) : ℂ) from rfl]
    push_cast
    ring
  have hdvd_R : (2 : Aξ) ^ t_exp ∣ ⟨Polynomial.aeval ξ R, Polynomial.aeval_mem_adjoin_singleton A ξ⟩ := by
    convert h2pow_dvd_zT using 1
    exact Subtype.ext haeR_eq
  have hcoeff_dvd := cycloAdjoin_coeff_dvd hp2 hL1 hpL1 (by omega) hη1 hξ m₀ t_exp R
    hR_deg hdvd_R
  have hint_dvd : ∀ j < 2 ^ (k - 1), (2 : ℤ) ^ t_exp ∣ d_coeff j := by
    intro j hj
    have hRcj : R.coeff j = (d_coeff j : A) := by
      rw [Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj.symm]
      · intro hjm
        exact absurd (Finset.mem_range.mpr hj) hjm
    obtain ⟨w, hw⟩ := hcoeff_dvd j
    rw [hRcj] at hw
    rcases w.2 with ⟨a₀, s₀, hs₀, hw_eq⟩
    obtain ⟨ma, hma⟩ := hA₀_int a₀
    obtain ⟨ms, hms⟩ := hA₀_int s₀
    have hs₀0 := denom_ne_zero_of_notMem hs₀
    have hwC : ((d_coeff j : ℤ) : ℂ) = (2 : ℂ) ^ t_exp * ((ma : ℂ) / (ms : ℂ)) := by
      have hc := congrArg Subtype.val hw
      push_cast at hc
      rw [hw_eq, hma, hms] at hc
      exact hc
    have hms0 : (ms : ℂ) ≠ 0 := by rw [← hms]; exact hs₀0
    have hmulC : ((d_coeff j * ms : ℤ) : ℂ) = (((2 : ℤ) ^ t_exp * ma : ℤ) : ℂ) := by
      push_cast
      rw [hwC]
      field_simp
    have hmulZ : d_coeff j * ms = (2 : ℤ) ^ t_exp * ma := by exact_mod_cast hmulC
    have hms_odd : ¬ (2 : ℤ) ∣ ms := by
      intro h2ms
      rcases h2ms with ⟨c, hc⟩
      apply hs₀
      have hs_eq : s₀ = ((2 * c : ℤ) : A₀) :=
        Subtype.ext (by rw [hms, hc, Subring.coe_intCast])
      rw [hs_eq, Int.cast_mul, Int.cast_ofNat]
      exact m₀.mul_mem_right (c : A₀) hp_mem
    have hcop2 : IsCoprime ((2 : ℤ) ^ t_exp) ms := by
      refine (IsCoprime.pow_left_iff (by omega)).mpr ?_
      rw [Prime.coprime_iff_not_dvd Int.prime_two]
      exact hms_odd
    exact hcop2.dvd_of_dvd_mul_right ⟨ma, hmulZ⟩
  -- Construct `t'` on `ZMod (2 ^ (k - 1))` as half the sum on each `2`-element fiber.
  let sum_fiber : ZMod (2 ^ (k - 1)) → ℤ := fun y =>
    t ((y.val : ℕ) : ZMod (2 ^ k)) + t ((y.val + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))
  have hsum_mod4 : ∀ y : ZMod (2 ^ (k - 1)),
      ∃ q : ℤ, sum_fiber y = 2 * (2 * q + 1) := by
    intro y
    have hy_lt : y.val < 2 ^ (k - 1) := ZMod.val_lt y
    have hdvd_t : (2 : ℤ) ^ t_exp ∣ d_coeff y.val := hint_dvd y.val hy_lt
    have hdvd4 : (4 : ℤ) ∣ d_coeff y.val := by
      refine dvd_trans ?_ hdvd_t
      have h2 : (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      rw [h2]
      exact pow_dvd_pow 2 ht
    rcases hdvd4 with ⟨c, hc⟩
    rcases ht_odd ((y.val : ℕ) : ZMod (2 ^ k)) with ⟨m, hm⟩
    refine ⟨m - c, ?_⟩
    have hrel : sum_fiber y = 2 * t ((y.val : ℕ) : ZMod (2 ^ k)) - d_coeff y.val := by
      dsimp [sum_fiber, d_coeff]; ring
    rw [hrel, hm, hc]
    ring
  let t' : ZMod (2 ^ (k - 1)) → ℤ := fun y => sum_fiber y / 2
  have ht'_odd : ∀ y : ZMod (2 ^ (k - 1)), Odd (t' y) := by
    intro y
    obtain ⟨q, hq⟩ := hsum_mod4 y
    refine ⟨q, ?_⟩
    dsimp [t']
    omega
  have h2t'_eq : ∀ y : ZMod (2 ^ (k - 1)), 2 * t' y = sum_fiber y := by
    intro y
    obtain ⟨q, hq⟩ := hsum_mod4 y
    dsimp [t']
    omega
  have hdiv_2k : 2 ^ (k - 1) ∣ 2 ^ k := pow_dvd_pow 2 (by omega)
  have hproj_eq : ∀ y : ZMod (2 ^ (k - 1)),
      zmodProj hdiv_2k T y = 2 * (t' y : ℂ) := by
    intro y
    have hmul_eq : 2 ^ k = 2 ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    have : NeZero (2 ^ (k - 1) * 2) := hmul_eq ▸ inferInstance
    have hproj_fin :
        zmodProj hdiv_2k T y =
          T ((y.val + 2 ^ (k - 1) * 0 : ℕ) : ZMod (2 ^ k)) +
          T ((y.val + 2 ^ (k - 1) * 1 : ℕ) : ZMod (2 ^ k)) := by
      unfold zmodProj
      symm
      have hset :
          Finset.univ.filter (fun x : ZMod (2 ^ k) =>
            ZMod.castHom hdiv_2k (ZMod (2 ^ (k - 1))) x = y) =
          {((y.val : ℕ) : ZMod (2 ^ k)), ((y.val + 2 ^ (k - 1) : ℕ) : ZMod (2 ^ k))} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have hx_eq : ((x.val : ℕ) : ZMod (2 ^ (k - 1))) = y := by
            conv_lhs at hx => rw [← ZMod.natCast_zmod_val x]
            rwa [map_natCast] at hx
          have hmod : x.val % 2 ^ (k - 1) = y.val := by
            have hv := congrArg ZMod.val hx_eq
            rwa [ZMod.val_natCast (2 ^ (k - 1)) x.val] at hv
          have hdiv_lt : x.val / 2 ^ (k - 1) < 2 := by
            have hx_lt : x.val < 2 ^ (k - 1) * 2 := hmul_eq ▸ ZMod.val_lt x
            by_contra hge
            rw [not_lt] at hge
            have h1 := Nat.mul_le_mul_left (2 ^ (k - 1)) hge
            have h2 := Nat.mul_div_le x.val (2 ^ (k - 1))
            omega
          have hq01 : x.val / 2 ^ (k - 1) = 0 ∨ x.val / 2 ^ (k - 1) = 1 :=
            Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hdiv_lt)
          have hdecomp := (Nat.mod_add_div x.val (2 ^ (k - 1))).symm
          rw [hmod] at hdecomp
          rcases hq01 with h0 | h1
          · left
            rw [h0, mul_zero, add_zero] at hdecomp
            conv_lhs => rw [← ZMod.natCast_zmod_val x, hdecomp]
          · right
            rw [h1, mul_one] at hdecomp
            conv_lhs => rw [← ZMod.natCast_zmod_val x, hdecomp]
        · rintro (rfl | rfl)
          · rw [map_natCast, ZMod.natCast_zmod_val]
          · rw [map_natCast, Nat.cast_add, ZMod.natCast_zmod_val,
              CharP.cast_eq_zero (ZMod (2 ^ (k - 1))) (2 ^ (k - 1)), add_zero]
      rw [hset, Finset.sum_pair]
      · simp
      · intro hsame
        have hy_lt : y.val < 2 ^ (k - 1) := ZMod.val_lt y
        have hlt1 : y.val < 2 ^ k := by omega
        have hlt2 : y.val + 2 ^ (k - 1) < 2 ^ k := by omega
        have hv := congrArg ZMod.val hsame
        rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
        have : 0 < 2 ^ (k - 1) := by positivity
        omega
    rw [hproj_fin]
    simp only [mul_zero, add_zero, mul_one, T]
    have hsumC : ((2 * t' y : ℤ) : ℂ) = ((sum_fiber y : ℤ) : ℂ) := by rw [h2t'_eq y]
    dsimp [sum_fiber] at hsumC
    push_cast at hsumC ⊢
    exact hsumC.symm
  refine ⟨t', ht'_odd, ?_⟩
  funext y
  have hconv_proj := congrFun (zmodProj_conv hdiv_2k T (zmodStar T)) y
  rw [zmodProj_star, hnorm, zmodProj_scalar] at hconv_proj
  have hlhs : zmodConv (zmodProj hdiv_2k T) (zmodStar (zmodProj hdiv_2k T)) y =
      4 * zmodConv (fun w => (t' w : ℂ)) (zmodStar (fun w => (t' w : ℂ))) y := by
    unfold zmodConv zmodStar
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    beta_reduce
    rw [hproj_eq b, hproj_eq (-(y - b)), star_mul', show star (2 : ℂ) = 2 by simp]
    ring
  have hrhs : zmodScalar (((2 ^ (2 * t_exp) * u ^ 2 : ℕ) : ℂ)) y =
      4 * zmodScalar (((2 ^ (2 * (t_exp - 1)) * u ^ 2 : ℕ) : ℂ)) y := by
    unfold zmodScalar
    have hpow_eq : (2 ^ (2 * t_exp) : ℕ) = 4 * 2 ^ (2 * (t_exp - 1)) := by
      have h2t : 2 * t_exp = 2 + 2 * (t_exp - 1) := by omega
      rw [h2t, pow_add]
      rfl
    split_ifs
    · rw [hpow_eq]; push_cast; ring
    · ring
  rw [hlhs, hrhs] at hconv_proj
  exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hconv_proj.symm

/-- Iterating the descent: for `s ≥ 2` there is no odd-coefficient element of `ℤ[C_{2^(e+s)}]`
of norm `2^(2e) u²` with `e ≥ 1`.  The descent reaches `e = 1`, where the identity coefficient
of the norm is a sum of `2^(1+s)` odd squares, hence `≡ 0 (mod 8)`, against `4 u² ≡ 4`. -/
private theorem turyn_no_odd_norm {u : ℕ} (hu_odd : Odd u) {s : ℕ}
    (hs : 2 ≤ s) :
    ∀ (e k : ℕ), 1 ≤ e → k = e + s → ∀ t : ZMod (2 ^ k) → ℤ, (∀ x, Odd (t x)) →
      zmodConv (fun x => (t x : ℂ)) (zmodStar (fun x => (t x : ℂ))) =
        zmodScalar (((2 ^ (2 * e) * u ^ 2 : ℕ) : ℂ)) → False := by
  intro e
  induction e with
  | zero => intro k h; omega
  | succ e ih =>
    intro k _ hk t ht_odd hnorm
    by_cases he : e = 0
    · subst he
      have hsumC : (∑ b : ZMod (2 ^ k), (t b : ℂ) * (t b : ℂ)) = ((4 * (u : ℤ) ^ 2 : ℤ) : ℂ) := by
        have h0 := congrFun hnorm 0
        have hlhs : zmodConv (fun x => (t x : ℂ)) (zmodStar fun x => (t x : ℂ)) 0 =
            ∑ b : ZMod (2 ^ k), (t b : ℂ) * (t b : ℂ) := by
          unfold zmodConv zmodStar
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [zero_sub, neg_neg, Complex.star_def, map_intCast]
        rw [← hlhs, h0]
        unfold zmodScalar
        rw [ite_eq_left rfl]
        push_cast
        norm_num
      have hsq_sum : (∑ b : ZMod (2 ^ k), (t b) ^ 2) = 4 * (u : ℤ) ^ 2 := by
        have hcast : ((∑ b : ZMod (2 ^ k), (t b) ^ 2 : ℤ) : ℂ) = ((4 * (u : ℤ) ^ 2 : ℤ) : ℂ) := by
          rw [← hsumC]
          push_cast
          exact Finset.sum_congr rfl fun b _ => sq _
        exact_mod_cast hcast
      have hodd_sq_mod8 : ∀ x : ℤ, Odd x → (8 : ℤ) ∣ (x ^ 2 - 1) := by
        rintro x ⟨q, rfl⟩
        rcases Int.emod_two_eq_zero_or_one q with hq0 | hq1
        · have hq_eq : q = 2 * (q / 2) := by omega
          refine ⟨(q / 2) * (2 * (q / 2) + 1), ?_⟩
          conv_lhs => rw [hq_eq]
          ring
        · have hq_eq : q = 2 * (q / 2) + 1 := by omega
          refine ⟨(q / 2 + 1) * (2 * (q / 2) + 1), ?_⟩
          conv_lhs => rw [hq_eq]
          ring
      have hdvd8_diff : (8 : ℤ) ∣ ((∑ b : ZMod (2 ^ k), (t b) ^ 2) - (2 ^ k : ℤ)) := by
        have hrew : (∑ b : ZMod (2 ^ k), (t b) ^ 2) - (2 ^ k : ℤ) =
            ∑ b : ZMod (2 ^ k), ((t b) ^ 2 - 1) := by
          rw [Finset.sum_sub_distrib]
          simp [ZMod.card]
        rw [hrew]
        exact Finset.dvd_sum fun b _ => hodd_sq_mod8 (t b) (ht_odd b)
      have hdvd8_card : (8 : ℤ) ∣ (2 ^ k : ℤ) := by
        have hk3 : 3 ≤ k := by omega
        have h8 : (8 : ℤ) = (2 : ℤ) ^ 3 := by norm_num
        rw [h8]
        exact pow_dvd_pow 2 hk3
      have hdvd8_4u : (8 : ℤ) ∣ 4 * (u : ℤ) ^ 2 := by
        rw [← hsq_sum]
        simpa using dvd_add hdvd8_diff hdvd8_card
      have hu_int_odd : Odd (u : ℤ) := by
        rcases hu_odd with ⟨q, rfl⟩
        exact ⟨q, by push_cast; rfl⟩
      rcases hodd_sq_mod8 (u : ℤ) hu_int_odd with ⟨c, hc⟩
      have hu_sq : (u : ℤ) ^ 2 = 8 * c + 1 := by linarith
      rw [hu_sq] at hdvd8_4u
      rcases hdvd8_4u with ⟨d, hd⟩
      omega
    · obtain ⟨t', ht'_odd, hnorm'⟩ :=
        turyn_two_descent_step hu_odd (k := k) (t_exp := e + 1) (by omega) (by omega)
          ht_odd hnorm
      rw [Nat.add_sub_cancel] at hnorm'
      exact ih (k - 1) (by omega) (by omega) t' ht'_odd hnorm'

end TurynDescent

end CirculantHadamardProof

/-- **Turyn's `n = 4 * u ^ 2` (`Odd u`) order restriction** (Turyn 1965; Proposition 2.2 of
*The circulant Hadamard conjecture*, 2026): every real circulant Hadamard matrix of order `n > 1` has order `n = 4 * u ^ 2`
for some odd integer `u ≥ 1`. -/
theorem turyn_odd_sq_of_existsRealCirculantHadamard {n : ℕ} (hn : 1 < n)
    (hex : ExistsRealCirculantHadamard n) :
    ∃ u : ℕ, Odd u ∧ 1 ≤ u ∧ n = 4 * u ^ 2 := by
  open CirculantHadamardProof in
  obtain ⟨m, hm1, hnm⟩ := ryser_four_mul_sq_of_existsRealCirculantHadamard hn hex
  obtain ⟨r, u, hu_not2, hm_decomp⟩ : ∃ r u : ℕ, ¬ 2 ∣ u ∧ 2 ^ r * u = m :=
    ⟨m.factorization 2, ordCompl[2] m, Nat.not_dvd_ordCompl Nat.prime_two (by omega),
      Nat.ordProj_mul_ordCompl_eq_self m 2⟩
  have hu_odd : Odd u := Nat.not_even_iff_odd.mp (fun hev => hu_not2 (even_iff_two_dvd.mp hev))
  have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; exact hu_not2 (dvd_zero 2))
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = r + 1 := ⟨_, rfl⟩
  have hn_eq : n = 2 ^ (2 * s) * u ^ 2 := by
    rw [hnm, ← hm_decomp]
    have h2s : 2 ^ (2 * s) = 4 * (2 ^ r) ^ 2 := by
      rw [hs, show 2 * (r + 1) = 2 + 2 * r by ring, pow_add, pow_mul']
      norm_num
    rw [h2s]
    ring
  by_cases hs1 : s = 1
  · refine ⟨u, hu_odd, hu1, ?_⟩
    rw [hn_eq, hs1]
    ring
  · exfalso
    have hs2 : 2 ≤ s := by omega
    have : NeZero n := ⟨by omega⟩
    have : NeZero (u ^ 2) := ⟨by positivity⟩
    obtain ⟨z, hz_sign, hz_norm⟩ := exists_sign_zmodConv_eq_scalar hex
    have hdiv_init : 2 ^ (2 * s) ∣ n := ⟨u ^ 2, hn_eq⟩
    obtain ⟨t₀, ht₀_odd, hT₀_eq⟩ : ∃ t₀ : ZMod (2 ^ (2 * s)) → ℤ,
        (∀ y, Odd (t₀ y)) ∧
          (∀ y, zmodProj hdiv_init (fun x => (z x : ℂ)) y = (t₀ y : ℂ)) := by
      let t₀ : ZMod (2 ^ (2 * s)) → ℤ := fun y =>
        ∑ i : Fin (u ^ 2), z ((y.val + 2 ^ (2 * s) * i.val : ℕ) : ZMod n)
      refine ⟨t₀, ?_, ?_⟩
      · intro y
        have hdiff2 : (2 : ℤ) ∣ (t₀ y - (u ^ 2 : ℕ)) := by
          have hrew : t₀ y - (u ^ 2 : ℕ) =
              ∑ i : Fin (u ^ 2), (z ((y.val + 2 ^ (2 * s) * i.val : ℕ) : ZMod n) - 1) := by
            rw [Finset.sum_sub_distrib]
            simp [t₀]
          rw [hrew]
          refine Finset.dvd_sum fun i _ => ?_
          rcases hz_sign ((y.val + 2 ^ (2 * s) * i.val : ℕ) : ZMod n) with h1 | hm1
          · rw [h1]; exact ⟨0, by ring⟩
          · rw [hm1]; exact ⟨-1, by ring⟩
        rcases hdiff2 with ⟨c, hc⟩
        rcases Odd.pow hu_odd (n := 2) with ⟨q, hq⟩
        refine ⟨c + q, ?_⟩
        have hqZ : ((u ^ 2 : ℕ) : ℤ) = 2 * (q : ℤ) + 1 := by exact_mod_cast hq
        linarith
      · intro y
        change _ = ((∑ i : Fin (u ^ 2), z ((y.val + 2 ^ (2 * s) * i.val : ℕ) : ZMod n) : ℤ) : ℂ)
        rw [Int.cast_sum]
        subst hn_eq
        exact zmodProj_eq_sum_fin (2 ^ (2 * s)) (u ^ 2) (fun x => (z x : ℂ)) y
    have ht₀_norm :
        zmodConv (fun y => (t₀ y : ℂ)) (zmodStar (fun y => (t₀ y : ℂ))) =
          zmodScalar (((2 ^ (2 * s) * u ^ 2 : ℕ) : ℂ)) := by
      have hconv := zmodProj_conv hdiv_init (fun x => (z x : ℂ)) (zmodStar (fun x => (z x : ℂ)))
      rw [zmodProj_star, hz_norm, zmodProj_scalar] at hconv
      have hfun : zmodProj hdiv_init (fun x => (z x : ℂ)) = fun y => (t₀ y : ℂ) := funext hT₀_eq
      rw [← hfun, ← hconv, hn_eq]
    exact turyn_no_odd_norm hu_odd hs2 s (2 * s) (by omega) (by omega) t₀ ht₀_odd ht₀_norm
