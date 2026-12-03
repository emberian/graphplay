/-
# Graphplay.PST.CirculantHadamardCompare

**Comparison of two character values (Lemma 3.1 of "The circulant Hadamard conjecture").**

Let `p` be a prime, `η` a primitive `L`-th root of unity with `p ∤ L`, and `A` the localization of
`ℤ[η]` at a maximal ideal above `p`.  If `F, K ∈ A[C_{p^e}]` satisfy `F K = p^e b` with `b ∈ Aˣ`
and `e ≥ 1`, then for a primitive `p`-th root of unity `ρ` both ratios `F(ρ) / F(1)` and
`K(ρ) / K(1)` lie in `1 + (ρ - 1) A[ρ]`: they are units of `A[ρ]` with residue one
(`character_comparison`).

The proof is the descent of the paper: evaluation at a primitive `p^(e+1)`-th root `ξ` shows that
one of the two factors has `p ∣ F(ξ)` in `A[ξ]`; the coefficient statement of Lemma 2.1 then makes
the projection of that factor to `A[C_{p^e}]` divisible by `p`, and dividing it out lowers both
the group order and the scalar by one factor of `p` without changing either ratio.
-/

import Graphplay.PST.CirculantHadamardDescent

open scoped BigOperators Polynomial

namespace Graphplay

namespace CirculantHadamardProof

/-! ## Characters of `ZMod N` attached to roots of unity -/

/-- The character `x ↦ θ ^ x.val` of `ZMod N` attached to an `N`-th root of unity `θ`. -/
noncomputable def zmodChar {N : ℕ} (θ : ℂ) (x : ZMod N) : ℂ :=
  θ ^ x.val

theorem zmodChar_zero {N : ℕ} [NeZero N] (θ : ℂ) : zmodChar θ (0 : ZMod N) = 1 := by
  simp [zmodChar]

theorem zmodChar_add {N : ℕ} [NeZero N] {θ : ℂ} (hθ : θ ^ N = 1) (a b : ZMod N) :
    zmodChar θ (a + b) = zmodChar θ a * zmodChar θ b := by
  unfold zmodChar
  rw [← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ hθ).symm

theorem zmodChar_neg {N : ℕ} [NeZero N] {θ : ℂ} (hθ : θ ^ N = 1) (a : ZMod N) :
    zmodChar θ (-a) = star (zmodChar θ a) := by
  have hN : 0 < N := NeZero.pos N
  have h1 : zmodChar θ a * zmodChar θ (-a) = 1 := by
    rw [← zmodChar_add hθ, add_neg_cancel, zmodChar_zero]
  have h2 : zmodChar θ a * star (zmodChar θ a) = 1 := by
    unfold zmodChar
    rw [star_pow, ← mul_pow, star_eq_pow_pred_of_pow_eq_one hN hθ, ← pow_succ',
      Nat.sub_add_cancel hN, hθ, one_pow]
  have h0 : zmodChar θ a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

/-- Evaluation of `F ∈ ℂ[C_N]` at the character attached to `θ`: `F(θ) = ∑ x, F x * θ ^ x`. -/
noncomputable def zmodAt {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (θ : ℂ) : ℂ :=
  zmodEval F (zmodChar θ)

theorem zmodAt_eq_sum_range {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (θ : ℂ) :
    zmodAt F θ = ∑ m ∈ Finset.range N, F (m : ZMod N) * θ ^ m := by
  unfold zmodAt zmodEval
  rw [sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun m hm => ?_
  unfold zmodChar
  rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)]

theorem zmodAt_conv {N : ℕ} [NeZero N] (F K : ZMod N → ℂ) {θ : ℂ} (hθ : θ ^ N = 1) :
    zmodAt (zmodConv F K) θ = zmodAt F θ * zmodAt K θ :=
  zmodEval_conv F K (zmodChar_add hθ)

theorem zmodAt_star {N : ℕ} [NeZero N] (F : ZMod N → ℂ) {θ : ℂ} (hθ : θ ^ N = 1) :
    zmodAt (zmodStar F) θ = star (zmodAt F θ) :=
  zmodEval_star F (zmodChar_neg hθ)

theorem zmodAt_scalar {N : ℕ} [NeZero N] (c θ : ℂ) :
    zmodAt (zmodScalar c : ZMod N → ℂ) θ = c :=
  zmodEval_scalar c (zmodChar_zero θ)

theorem zmodAt_mem_subring {N : ℕ} [NeZero N] (R : Subring ℂ) {F : ZMod N → ℂ}
    (hF : ∀ x, F x ∈ R) {θ : ℂ} (hθ : θ ∈ R) : zmodAt F θ ∈ R :=
  zmodEval_mem_subring R hF fun x => R.pow_mem hθ x.val

theorem zmodAt_mul_of_conv_eq_scalar {N : ℕ} [NeZero N] {F K : ZMod N → ℂ} {c θ : ℂ}
    (hθ : θ ^ N = 1) (h : zmodConv F K = zmodScalar c) : zmodAt F θ * zmodAt K θ = c := by
  rw [← zmodAt_conv F K hθ, h, zmodAt_scalar]

theorem val_castHom {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (x : ZMod M) :
    (ZMod.castHom hdiv (ZMod N) x).val = x.val % N := by
  have h : ZMod.castHom hdiv (ZMod N) x = ((x.val : ℕ) : ZMod N) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    rw [map_natCast]
  rw [h, ZMod.val_natCast]

/-- Characters of `ZMod N` pull back along `ZMod M → ZMod N`. -/
theorem zmodAt_proj {M N : ℕ} [NeZero M] [NeZero N] (hdiv : N ∣ M) (F : ZMod M → ℂ) {θ : ℂ}
    (hθ : θ ^ N = 1) : zmodAt (zmodProj hdiv F) θ = zmodAt F θ := by
  unfold zmodAt
  rw [zmodEval_proj]
  congr 1
  funext x
  unfold zmodChar
  rw [val_castHom]
  exact (pow_eq_pow_mod _ hθ).symm

/-- Twisting by a character is a ring automorphism of the group ring: convolutions. -/
theorem zmodConv_twist {N : ℕ} [NeZero N] (F K : ZMod N → ℂ) {χ : ZMod N → ℂ}
    (hadd : ∀ a b : ZMod N, χ (a + b) = χ a * χ b) :
    zmodConv (fun x => F x * χ x) (fun x => K x * χ x) = fun a => zmodConv F K a * χ a := by
  funext a
  unfold zmodConv
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h : χ a = χ b * χ (a - b) := by rw [← hadd, add_sub_cancel]
  rw [h]
  ring

/-- Twisting by a character commutes with the involution. -/
theorem zmodStar_twist {N : ℕ} (F : ZMod N → ℂ) {χ : ZMod N → ℂ}
    (hneg : ∀ a : ZMod N, χ (-a) = star (χ a)) :
    zmodStar (fun x => F x * χ x) = fun a => zmodStar F a * χ a := by
  funext a
  unfold zmodStar
  rw [star_mul', hneg a, star_star]

/-- Twisting by a character fixes scalars. -/
theorem zmodScalar_twist {N : ℕ} (c : ℂ) {χ : ZMod N → ℂ} (h0 : χ 0 = 1) :
    (fun a => zmodScalar c a * χ a) = zmodScalar c := by
  funext a
  unfold zmodScalar
  by_cases ha : a = 0
  · subst ha
    simp [h0]
  · simp [ha]

/-- The twist of `F` by the character of `θ`, evaluated at `ρ`, is `F(θ ρ)`. -/
theorem zmodAt_twist {N : ℕ} [NeZero N] (F : ZMod N → ℂ) (θ ρ : ℂ) :
    zmodAt (fun x => F x * zmodChar θ x) ρ = zmodAt F (θ * ρ) := by
  unfold zmodAt zmodEval zmodChar
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_pow, mul_assoc]

/-! ## Finite sums and polynomials of bounded degree -/

theorem sum_range_mul_block {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k N : ℕ) :
    ∑ m ∈ Finset.range (k * N), f m =
      ∑ j ∈ Finset.range k, ∑ r ∈ Finset.range N, f (j * N + r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem natDegree_sum_range_C_mul_X_pow_lt {R : Type*} [Semiring R] (a : ℕ → R) {D : ℕ}
    (hD : 0 < D) :
    (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m).natDegree < D := by
  have h : (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m).natDegree ≤ D - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm =>
      (Polynomial.natDegree_C_mul_X_pow_le (a m) m).trans (by
        have := Finset.mem_range.mp hm
        omega)
  omega

theorem coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (a : ℕ → R) {D j : ℕ}
    (hj : j < D) :
    (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m).coeff j = a j := by
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hbj
    simp [hbj.symm]
  · intro hjm
    exact absurd (Finset.mem_range.mpr hj) hjm

/-! ## The local rings `A` and `A[ξ]` -/

section Local

variable {p L : ℕ} {η : ℂ}

/-- The structure of `A[ξ]` (Lemma 2.1) with the uniformizer `π = ξ - 1` as a variable. -/
theorem cycloAdjoin_local_structure_exists {k : ℕ} (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hk : 1 ≤ k) {ξ : ℂ} (hη : IsPrimitiveRoot η L) (hξ : IsPrimitiveRoot ξ (p ^ k))
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) :
    IsNoetherianRing (adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) ∧
    ∃ π u_p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ,
      (π : ℂ) = ξ - 1 ∧ π ≠ 0 ∧
      (∀ x : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ,
        x ∈ Ideal.span ({π} : Set (adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ)) ↔
          ¬ IsUnit x) ∧
      IsUnit u_p ∧
      (p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) =
        u_p * π ^ ((p - 1) * p ^ (k - 1)) := by
  obtain ⟨h1, h2, h3, u_p, h4, h5⟩ := cycloAdjoin_local_structure hp hL hpL hk hη hξ m₀ hp_mem
  exact ⟨h1, _, u_p, rfl, h2, h3, h4, h5⟩

/-- A non-unit of `A = ℤ[η]_{m₀}` is divisible by `p`. -/
theorem exists_eq_prime_mul_of_not_isUnit (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) (x : localSubring (cycloIntSubring η) m₀)
    (hx : ¬ IsUnit x) :
    ∃ a : localSubring (cycloIntSubring η) m₀, (x : ℂ) = p * (a : ℂ) := by
  have hmem := (mem_localMaxIdeal_iff_not_isUnit x).mpr hx
  rw [cycloLocal_maxIdeal_eq_span_prime hp hL hpL hη.pow_eq_one m₀ hp_mem,
    Ideal.mem_span_singleton] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact ⟨a, by rw [ha, Subring.coe_mul, Subring.coe_natCast]⟩

/-- The prime `p` is not a unit of `A = ℤ[η]_{m₀}`. -/
theorem natCast_prime_not_isUnit (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) :
    ¬ IsUnit (p : localSubring (cycloIntSubring η) m₀) := by
  refine (mem_localMaxIdeal_iff_not_isUnit _).mp ?_
  rw [cycloLocal_maxIdeal_eq_span_prime hp hL hpL hη.pow_eq_one m₀ hp_mem]
  exact Ideal.mem_span_singleton_self _

/-- Elements of `1 + (ρ - 1) A[ρ]` are units of `A[ρ]`, with inverse of the same form. -/
theorem exists_inv_one_add_mul {ρ : ℂ} (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (hρ : IsPrimitiveRoot ρ p)
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) {w : ℂ}
    (hw : w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ) :
    ∃ w' ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ,
      (1 + (ρ - 1) * w) * (1 + (ρ - 1) * w') = 1 := by
  have hρ1 : IsPrimitiveRoot ρ (p ^ 1) := by rw [pow_one]; exact hρ
  obtain ⟨-, π, -, hπC, -, hmax, -, -⟩ :=
    cycloAdjoin_local_structure_exists hp hL hpL le_rfl hη hρ1 m₀ hp_mem
  have hz : IsUnit (1 + π * ⟨w, hw⟩) := by
    by_contra hnu
    have hzmem := (hmax _).mpr hnu
    have h1 : (1 : adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ) ∈
        Ideal.span ({π} : Set (adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ)) := by
      have he : (1 : adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ) =
          (1 + π * ⟨w, hw⟩) - π * ⟨w, hw⟩ := by ring
      rw [he]
      exact Ideal.sub_mem _ hzmem (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
    exact (hmax 1).mp h1 isUnit_one
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp hz
  refine ⟨-(w * (b : ℂ)), neg_mem (mul_mem hw b.2), ?_⟩
  have hb' : (1 + (ρ - 1) * w) * (b : ℂ) = 1 := by
    have h := congrArg Subtype.val hb
    rw [Subring.coe_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_one, hπC] at h
    exact h
  linear_combination (-(ρ - 1) * w) * hb'

end Local

/-! ## Coefficient extraction -/

/-- **Projection of a factor divisible by `p`.** If `F ∈ A[C_{p^(e+1)}]` and `p ∣ F(ξ)` in `A[ξ]`
for a primitive `p^(e+1)`-th root `ξ`, then the projection of `F` to `A[C_{p^e}]` is divisible by
`p`.  The remainder of `F` modulo `Φ_{p^(e+1)}` has coefficients `F_m - F_{D + (m mod p^e)}`,
`D = (p - 1) p^e`, all of which are divisible by `p` by Lemma 2.1. -/
theorem zmodProj_dvd_of_zmodAt_dvd {p L e : ℕ} [NeZero p] (hp : p.Prime) (hL : 0 < L)
    (hpL : ¬ p ∣ L) {η ξ : ℂ} (hη : IsPrimitiveRoot η L)
    (hξ : IsPrimitiveRoot ξ (p ^ (e + 1)))
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (F : ZMod (p ^ (e + 1)) → ℂ) (hF : ∀ x, F x ∈ localSubring (cycloIntSubring η) m₀)
    (hdvd : ∃ w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, zmodAt F ξ = p * w)
    (hdiv : p ^ e ∣ p ^ (e + 1)) (y : ZMod (p ^ e)) :
    ∃ a ∈ localSubring (cycloIntSubring η) m₀, zmodProj hdiv F y = p * a := by
  obtain ⟨w, hw, hFw⟩ := hdvd
  have hp1 : 1 ≤ p := hp.one_lt.le
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (p - 1) * p ^ e := ⟨_, rfl⟩
  have hDpos : 0 < D := by
    rw [hD]
    exact Nat.mul_pos (Nat.sub_pos_of_lt hp.one_lt) (pow_pos hp.pos e)
  have hM : p ^ (e + 1) = D + p ^ e := by
    rw [hD]
    calc p ^ (e + 1) = p * p ^ e := pow_succ' p e
      _ = (p - 1 + 1) * p ^ e := by rw [Nat.sub_add_cancel hp1]
      _ = (p - 1) * p ^ e + p ^ e := by rw [add_mul, one_mul]
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℂ, ∀ m, f m = F (m : ZMod (p ^ (e + 1))) := ⟨_, fun _ => rfl⟩
  have hfA : ∀ m, f m ∈ localSubring (cycloIntSubring η) m₀ := fun m => by
    rw [hf]
    exact hF _
  -- The relation `ξ ^ D = - ∑_{j < p - 1} ξ ^ (j p^e)`.
  have hξD : ξ ^ D = - ∑ j ∈ Finset.range (p - 1), ξ ^ (j * p ^ e) := by
    have hρ' : IsPrimitiveRoot (ξ ^ p ^ e) p :=
      hξ.pow (pow_pos hp.pos _) (pow_succ p e)
    have h0 : ∑ i ∈ Finset.range (p - 1 + 1), (ξ ^ p ^ e) ^ i = 0 := by
      rw [Nat.sub_add_cancel hp1]
      exact hρ'.geom_sum_eq_zero hp.one_lt
    rw [Finset.sum_range_succ] at h0
    have hsum : ∑ j ∈ Finset.range (p - 1), ξ ^ (j * p ^ e) =
        ∑ j ∈ Finset.range (p - 1), (ξ ^ p ^ e) ^ j :=
      Finset.sum_congr rfl fun j _ => pow_mul' ξ j (p ^ e)
    rw [hD, pow_mul', hsum]
    exact eq_neg_of_add_eq_zero_right h0
  have hblock : ∀ g : ℕ → ℂ, ∑ m ∈ Finset.range D, g m =
      ∑ j ∈ Finset.range (p - 1), ∑ r ∈ Finset.range (p ^ e), g (j * p ^ e + r) := by
    intro g
    rw [hD]
    exact sum_range_mul_block g (p - 1) (p ^ e)
  have h2 : ∑ r ∈ Finset.range (p ^ e), f (D + r) * ξ ^ (D + r) =
      - ∑ j ∈ Finset.range (p - 1), ∑ r ∈ Finset.range (p ^ e),
          f (D + r) * ξ ^ (j * p ^ e + r) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h3 : ∑ j ∈ Finset.range (p - 1), f (D + r) * ξ ^ (j * p ^ e + r) =
        f (D + r) * ((∑ j ∈ Finset.range (p - 1), ξ ^ (j * p ^ e)) * ξ ^ r) := by
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_add]
    rw [h3, pow_add, hξD]
    ring
  have hsumD : zmodAt F ξ = ∑ m ∈ Finset.range D, (f m - f (D + m % p ^ e)) * ξ ^ m := by
    rw [zmodAt_eq_sum_range]
    simp_rw [← hf]
    rw [hM, Finset.sum_range_add, h2, hblock (fun m => f m * ξ ^ m),
      hblock (fun m => (f m - f (D + m % p ^ e)) * ξ ^ m), ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.mul_add_mod_of_lt (Finset.mem_range.mp hr)]
    ring
  -- The remainder polynomial and Lemma 2.1.
  obtain ⟨a, ha⟩ : ∃ a : ℕ → localSubring (cycloIntSubring η) m₀,
      ∀ m, (a m : ℂ) = f m - f (D + m % p ^ e) :=
    ⟨fun m => ⟨f m, hfA m⟩ - ⟨f (D + m % p ^ e), hfA _⟩, fun _ => rfl⟩
  have hR_deg : (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m).natDegree <
      (p - 1) * p ^ (e + 1 - 1) := by
    rw [Nat.add_sub_cancel, ← hD]
    exact natDegree_sum_range_C_mul_X_pow_lt a hDpos
  have haeR : Polynomial.aeval ξ (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m) =
      zmodAt F ξ := by
    rw [hsumD]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow]
    exact Finset.sum_congr rfl fun m _ => by rw [← ha m]; rfl
  have hdvdR : (p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) ^ 1 ∣
      ⟨Polynomial.aeval ξ (∑ m ∈ Finset.range D, Polynomial.C (a m) * Polynomial.X ^ m),
        Polynomial.aeval_mem_adjoin_singleton _ ξ⟩ := by
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    rw [pow_one, Subring.coe_mul, Subring.coe_natCast]
    exact haeR.trans hFw
  have hcoeff := cycloAdjoin_coeff_dvd hp hL hpL (Nat.le_add_left 1 e) hη hξ m₀ 1 _ hR_deg hdvdR
  choose c hc using hcoeff
  have hac : ∀ m, m < D → f m = f (D + m % p ^ e) + p * (c m : ℂ) := by
    intro m hm
    have h := congrArg Subtype.val (hc m)
    rw [coeff_sum_range_C_mul_X_pow a hm, pow_one, Subring.coe_mul, Subring.coe_natCast,
      ha m] at h
    linear_combination h
  -- The projection is a sum over a fibre of `p` elements.
  have hy : y.val < p ^ e := ZMod.val_lt y
  have hproj : zmodProj hdiv F y = ∑ t ∈ Finset.range p, f (y.val + p ^ e * t) := by
    have h := zmodProj_eq_sum_fin (p ^ e) p F y
    rw [← Fin.sum_univ_eq_sum_range (fun t => f (y.val + p ^ e * t)) p]
    simp_rw [hf]
    exact h
  have hlast : y.val + p ^ e * (p - 1) = D + y.val := by
    rw [hD]
    ring
  have hterm : ∀ t ∈ Finset.range (p - 1),
      f (y.val + p ^ e * t) = f (D + y.val) + p * (c (y.val + p ^ e * t) : ℂ) := by
    intro t ht
    have ht' : t + 1 ≤ p - 1 := Finset.mem_range.mp ht
    have hlt : y.val + p ^ e * t < D := by
      have h1 : p ^ e * (t + 1) ≤ p ^ e * (p - 1) := Nat.mul_le_mul_left _ ht'
      have h2 : p ^ e * (t + 1) = p ^ e * t + p ^ e := by ring
      rw [hD, mul_comm (p - 1)]
      omega
    have hmod : (y.val + p ^ e * t) % p ^ e = y.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    have h := hac _ hlt
    rwa [hmod] at h
  refine ⟨∑ t ∈ Finset.range (p - 1), (c (y.val + p ^ e * t) : ℂ) + f (D + y.val),
    add_mem (sum_mem fun t _ => (c _).2) (hfA _), ?_⟩
  rw [hproj, show Finset.range p = Finset.range (p - 1 + 1) by rw [Nat.sub_add_cancel hp1],
    Finset.sum_range_succ, Finset.sum_congr rfl hterm, hlast, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, ← Finset.mul_sum, nsmul_eq_mul,
    Nat.cast_sub hp1, Nat.cast_one]
  ring

/-! ## Lemma 3.1 -/

/-- `F(ρ) / F(1)` is a unit of `A[ρ]` with residue one: `F(1) ≠ 0` and
`F(ρ) = F(1) (1 + (ρ - 1) w)` with `w ∈ A[ρ]`. -/
def RatioResidueOne (A : Subring ℂ) (ρ : ℂ) {N : ℕ} [NeZero N] (F : ZMod N → ℂ) : Prop :=
  zmodAt F 1 ≠ 0 ∧ ∃ w ∈ adjoinSubring A ρ, zmodAt F ρ = zmodAt F 1 * (1 + (ρ - 1) * w)

section Comparison

variable {p L : ℕ} {η ρ : ℂ}

/-- The case in which `F(1)` is a unit of `A`: evaluation at `ρ` is congruent to evaluation at
`1` modulo `ρ - 1`, and the two ratios multiply to one. -/
theorem ratioResidueOne_of_inv (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (hρ : IsPrimitiveRoot ρ p)
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) {N : ℕ} [NeZero N] (F K : ZMod N → ℂ)
    (hF : ∀ x, F x ∈ localSubring (cycloIntSubring η) m₀) {c : ℂ}
    (hc : c ∈ localSubring (cycloIntSubring η) m₀) (hunit : zmodAt F 1 * c = 1)
    (hprod : zmodAt F ρ * zmodAt K ρ = zmodAt F 1 * zmodAt K 1) (hK1 : zmodAt K 1 ≠ 0) :
    RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ F ∧
      RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ K := by
  have hF1 : zmodAt F 1 ≠ 0 := left_ne_zero_of_mul_eq_one hunit
  obtain ⟨v, hvmem, hveq⟩ : ∃ v ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ,
      zmodAt F ρ - zmodAt F 1 = (ρ - 1) * v := by
    refine ⟨∑ x : ZMod N, F x * ∑ i ∈ Finset.range x.val, ρ ^ i, ?_, ?_⟩
    · exact sum_mem fun x _ => mul_mem (le_adjoinSubring _ ρ (hF x))
        (sum_mem fun i _ => pow_mem (self_mem_adjoinSubring _ ρ) i)
    · unfold zmodAt zmodEval zmodChar
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h := mul_geom_sum ρ x.val
      rw [one_pow]
      linear_combination (-(F x)) * h
  have hw : v * c ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ρ :=
    mul_mem hvmem (le_adjoinSubring _ ρ hc)
  have hFρ : zmodAt F ρ = zmodAt F 1 * (1 + (ρ - 1) * (v * c)) := by
    linear_combination hveq - (ρ - 1) * v * hunit
  obtain ⟨w', hw', hzz'⟩ := exists_inv_one_add_mul hp hL hpL hη hρ m₀ hp_mem hw
  refine ⟨⟨hF1, v * c, hw, hFρ⟩, hK1, w', hw', ?_⟩
  rw [hFρ] at hprod
  apply mul_left_cancel₀ hF1
  linear_combination (-(zmodAt F 1 * zmodAt K ρ)) * hzz' + (1 + (ρ - 1) * w') * hprod

/-- One of the two factors is divisible by `p` at a primitive `p^(e+1)`-th root: the two
valuations of `F(ξ)` and `K(ξ)` in `A[ξ]` sum to `e + 1 ≥ 2`. -/
theorem exists_eq_prime_mul_zmodAt [NeZero p] (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) (e : ℕ) (he : 1 ≤ e) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (p ^ (e + 1))) {b : ℂ}
    (hb : b ∈ localSubring (cycloIntSubring η) m₀)
    (hb_unit : ∃ b' ∈ localSubring (cycloIntSubring η) m₀, b * b' = 1)
    (F K : ZMod (p ^ (e + 1)) → ℂ) (hF : ∀ x, F x ∈ localSubring (cycloIntSubring η) m₀)
    (hK : ∀ x, K x ∈ localSubring (cycloIntSubring η) m₀)
    (hFK : zmodConv F K = zmodScalar ((p : ℂ) ^ (e + 1) * b)) :
    (∃ w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, zmodAt F ξ = p * w) ∨
      (∃ w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, zmodAt K ξ = p * w) := by
  obtain ⟨hNoeth, π, u_p, -, hπ0, hmax, hu_p, hp_assoc⟩ :=
    cycloAdjoin_local_structure_exists hp hL hpL (Nat.le_add_left 1 e) hη hξ m₀ hp_mem
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = (p - 1) * p ^ (e + 1 - 1) := ⟨_, rfl⟩
  rw [← hD] at hp_assoc
  obtain ⟨b', hb', hbb'⟩ := hb_unit
  have hFmem : zmodAt F ξ ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ :=
    zmodAt_mem_subring _ (fun x => le_adjoinSubring _ ξ (hF x)) (self_mem_adjoinSubring _ ξ)
  have hKmem : zmodAt K ξ ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ :=
    zmodAt_mem_subring _ (fun x => le_adjoinSubring _ ξ (hK x)) (self_mem_adjoinSubring _ ξ)
  have hprod : zmodAt F ξ * zmodAt K ξ = (p : ℂ) ^ (e + 1) * b :=
    zmodAt_mul_of_conv_eq_scalar hξ.pow_eq_one hFK
  have hbξ : IsUnit (⟨b, le_adjoinSubring _ ξ hb⟩ :
      adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) :=
    isUnit_iff_exists_inv.mpr ⟨⟨b', le_adjoinSubring _ ξ hb'⟩, Subtype.ext hbb'⟩
  have hz_prod : (⟨zmodAt F ξ, hFmem⟩ : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) *
      ⟨zmodAt K ξ, hKmem⟩ =
        (u_p ^ (e + 1) * ⟨b, le_adjoinSubring _ ξ hb⟩) * π ^ ((e + 1) * D) := by
    have h1 : (⟨zmodAt F ξ, hFmem⟩ : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) *
        ⟨zmodAt K ξ, hKmem⟩ =
          (p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) ^ (e + 1) *
            ⟨b, le_adjoinSubring _ ξ hb⟩ := by
      refine Subtype.ext ?_
      rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast]
      exact hprod
    rw [h1, hp_assoc, mul_pow, ← pow_mul, mul_comm D (e + 1)]
    ring
  have hunit : IsUnit (u_p ^ (e + 1) * (⟨b, le_adjoinSubring _ ξ hb⟩ :
      adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ)) := (hu_p.pow _).mul hbξ
  have hprod_ne : (⟨zmodAt F ξ, hFmem⟩ :
      adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) * ⟨zmodAt K ξ, hKmem⟩ ≠ 0 := by
    rw [hz_prod]
    exact mul_ne_zero hunit.ne_zero (pow_ne_zero _ hπ0)
  have hzF0 := left_ne_zero_of_mul hprod_ne
  have hzK0 := right_ne_zero_of_mul hprod_ne
  have hord : plndOrd π hmax ⟨zmodAt F ξ, hFmem⟩ + plndOrd π hmax ⟨zmodAt K ξ, hKmem⟩ =
      (e + 1) * D := by
    rw [← plndOrd_mul hπ0 hmax hzF0 hzK0]
    exact plndOrd_eq_of_unit_mul_pow hπ0 hmax hunit hz_prod
  have hcase : D ≤ plndOrd π hmax ⟨zmodAt F ξ, hFmem⟩ ∨
      D ≤ plndOrd π hmax ⟨zmodAt K ξ, hKmem⟩ := by
    by_contra hcon
    rw [not_or, not_le, not_le] at hcon
    have h2 : 2 * D ≤ (e + 1) * D := Nat.mul_le_mul_right D (by omega)
    omega
  have hdvd_of : ∀ z : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, z ≠ 0 →
      D ≤ plndOrd π hmax z →
        ∃ w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, (z : ℂ) = p * w := by
    intro z hz hle
    obtain ⟨c, hc⟩ := (plnd_pow_dvd_iff_le_ord hπ0 hmax hz D).mpr hle
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu_p
    refine ⟨((v * c : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) : ℂ), (v * c).2, ?_⟩
    have h1 : z = (p : adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ) * (v * c) := by
      rw [hp_assoc, hc]
      linear_combination (-(π ^ D * c)) * hv
    have h2 := congrArg Subtype.val h1
    rwa [Subring.coe_mul, Subring.coe_natCast] at h2
  rcases hcase with h | h
  · exact Or.inl (hdvd_of _ hzF0 h)
  · exact Or.inr (hdvd_of _ hzK0 h)

/-- The descent step: a factor with `p ∣ F(ξ)` is projected and divided by `p`. -/
theorem ratioResidueOne_step [NeZero p] (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (hρ : IsPrimitiveRoot ρ p)
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal] (e : ℕ) (he : 1 ≤ e) {ξ : ℂ}
    (hξ : IsPrimitiveRoot ξ (p ^ (e + 1))) {b : ℂ}
    (ih : ∀ F K : ZMod (p ^ e) → ℂ, (∀ x, F x ∈ localSubring (cycloIntSubring η) m₀) →
      (∀ x, K x ∈ localSubring (cycloIntSubring η) m₀) →
      zmodConv F K = zmodScalar ((p : ℂ) ^ e * b) →
        RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ F ∧
          RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ K)
    (F K : ZMod (p ^ (e + 1)) → ℂ) (hF : ∀ x, F x ∈ localSubring (cycloIntSubring η) m₀)
    (hK : ∀ x, K x ∈ localSubring (cycloIntSubring η) m₀)
    (hFK : zmodConv F K = zmodScalar ((p : ℂ) ^ (e + 1) * b))
    (hdvd : ∃ w ∈ adjoinSubring (localSubring (cycloIntSubring η) m₀) ξ, zmodAt F ξ = p * w) :
    RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ F ∧
      RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ K := by
  have hdiv : p ^ e ∣ p ^ (e + 1) := Dvd.intro p (pow_succ p e).symm
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hproj := zmodProj_dvd_of_zmodAt_dvd hp hL hpL hη hξ m₀ F hF hdvd hdiv
  have hF' : ∀ y, zmodProj hdiv F y / p ∈ localSubring (cycloIntSubring η) m₀ := by
    intro y
    obtain ⟨a, ha, hya⟩ := hproj y
    rw [hya, mul_div_cancel_left₀ _ hp0]
    exact ha
  have hK' : ∀ y, zmodProj hdiv K y ∈ localSubring (cycloIntSubring η) m₀ :=
    zmodProj_mem_subring hdiv _ hK
  have hconv : zmodConv (fun y => zmodProj hdiv F y / p) (zmodProj hdiv K) =
      zmodScalar ((p : ℂ) ^ e * b) := by
    funext a
    have h1 : zmodConv (fun y => zmodProj hdiv F y / p) (zmodProj hdiv K) a =
        zmodConv (zmodProj hdiv F) (zmodProj hdiv K) a / p := by
      unfold zmodConv
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => div_mul_eq_mul_div _ _ _
    rw [h1, ← zmodProj_conv, hFK, zmodProj_scalar]
    unfold zmodScalar
    split_ifs
    · rw [pow_succ]
      field_simp
    · rw [zero_div]
  obtain ⟨⟨hF1, w, hw, hFw⟩, ⟨hK1, w', hw', hKw⟩⟩ :=
    ih (fun y => zmodProj hdiv F y / p) (zmodProj hdiv K) hF' hK' hconv
  have hρe : ρ ^ (p ^ e) = 1 := (hρ.pow_eq_one_iff_dvd _).mpr (dvd_pow_self p (by omega))
  have h1e : (1 : ℂ) ^ (p ^ e) = 1 := one_pow _
  have hdivAt : ∀ θ : ℂ, θ ^ (p ^ e) = 1 →
      zmodAt (fun y => zmodProj hdiv F y / p) θ = zmodAt F θ / p := by
    intro θ hθ
    rw [← zmodAt_proj hdiv F hθ]
    unfold zmodAt zmodEval
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun y _ => div_mul_eq_mul_div _ _ _
  rw [hdivAt 1 h1e] at hF1 hFw
  rw [hdivAt ρ hρe] at hFw
  rw [zmodAt_proj hdiv K h1e] at hK1 hKw
  rw [zmodAt_proj hdiv K hρe] at hKw
  refine ⟨⟨fun h0 => hF1 (by rw [h0, zero_div]), w, hw, ?_⟩, ⟨hK1, w', hw', hKw⟩⟩
  rw [div_mul_eq_mul_div, div_left_inj₀ hp0] at hFw
  exact hFw

/-- **Lemma 3.1 (character comparison).** Let `A = ℤ[η]_{m₀}` with `η` a primitive `L`-th root of
unity, `p ∤ L`, and `m₀` a maximal ideal above the prime `p`.  If `F, K ∈ A[C_{p^e}]`, `e ≥ 1`,
satisfy `F K = p^e b` with `b ∈ Aˣ`, then for a primitive `p`-th root `ρ` both `F(ρ) / F(1)` and
`K(ρ) / K(1)` are units of `A[ρ]` with residue one. -/
theorem character_comparison [NeZero p] (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L)
    (hη : IsPrimitiveRoot η L) (hρ : IsPrimitiveRoot ρ p)
    (m₀ : Ideal (cycloIntSubring η)) [hm₀ : m₀.IsMaximal]
    (hp_mem : (p : cycloIntSubring η) ∈ m₀) {b : ℂ}
    (hb : b ∈ localSubring (cycloIntSubring η) m₀)
    (hb_unit : ∃ b' ∈ localSubring (cycloIntSubring η) m₀, b * b' = 1) :
    ∀ e : ℕ, 1 ≤ e → ∀ F K : ZMod (p ^ e) → ℂ,
      (∀ x, F x ∈ localSubring (cycloIntSubring η) m₀) →
      (∀ x, K x ∈ localSubring (cycloIntSubring η) m₀) →
      zmodConv F K = zmodScalar ((p : ℂ) ^ e * b) →
        RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ F ∧
          RatioResidueOne (localSubring (cycloIntSubring η) m₀) ρ K := by
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    intro F K hF hK hFK
    have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    obtain ⟨b', hb', hbb'⟩ := hb_unit
    have hb0 : b ≠ 0 := left_ne_zero_of_mul_eq_one hbb'
    have hρ1 : ρ ^ (p ^ 1) = 1 := by rw [pow_one]; exact hρ.pow_eq_one
    have h1 : zmodAt F 1 * zmodAt K 1 = (p : ℂ) ^ 1 * b :=
      zmodAt_mul_of_conv_eq_scalar (one_pow _) hFK
    have h2 : zmodAt F ρ * zmodAt K ρ = (p : ℂ) ^ 1 * b :=
      zmodAt_mul_of_conv_eq_scalar hρ1 hFK
    have hpb : (p : ℂ) ^ 1 * b ≠ 0 := mul_ne_zero (pow_ne_zero _ hp0) hb0
    have hF1mem : zmodAt F 1 ∈ localSubring (cycloIntSubring η) m₀ :=
      zmodAt_mem_subring _ hF (one_mem _)
    have hK1mem : zmodAt K 1 ∈ localSubring (cycloIntSubring η) m₀ :=
      zmodAt_mem_subring _ hK (one_mem _)
    by_cases hFu : IsUnit (⟨zmodAt F 1, hF1mem⟩ : localSubring (cycloIntSubring η) m₀)
    · obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hFu
      exact ratioResidueOne_of_inv hp hL hpL hη hρ m₀ hp_mem F K hF c.2
        (congrArg Subtype.val hc) (h2.trans h1.symm) (right_ne_zero_of_mul (h1 ▸ hpb))
    · have hKu : IsUnit (⟨zmodAt K 1, hK1mem⟩ : localSubring (cycloIntSubring η) m₀) := by
        by_contra hKu
        obtain ⟨a1, ha1⟩ := exists_eq_prime_mul_of_not_isUnit hp hL hpL hη m₀ hp_mem _ hFu
        obtain ⟨a2, ha2⟩ := exists_eq_prime_mul_of_not_isUnit hp hL hpL hη m₀ hp_mem _ hKu
        have ha1' : zmodAt F 1 = p * (a1 : ℂ) := ha1
        have ha2' : zmodAt K 1 = p * (a2 : ℂ) := ha2
        have hbeq : b = p * ((a1 : ℂ) * (a2 : ℂ)) := by
          apply mul_left_cancel₀ hp0
          have h1' : zmodAt F 1 * zmodAt K 1 = (p : ℂ) * b := by rw [h1, pow_one]
          rw [ha1', ha2'] at h1'
          linear_combination -h1'
        apply natCast_prime_not_isUnit hp hL hpL hη m₀ hp_mem
        refine isUnit_iff_exists_inv.mpr ⟨a1 * a2 * ⟨b', hb'⟩, Subtype.ext ?_⟩
        rw [Subring.coe_mul, Subring.coe_natCast, Subring.coe_mul, Subring.coe_mul,
          Subring.coe_one]
        rw [hbeq] at hbb'
        linear_combination hbb'
      obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp hKu
      exact (ratioResidueOne_of_inv hp hL hpL hη hρ m₀ hp_mem K F hK c.2
        (congrArg Subtype.val hc) (by rw [mul_comm, h2, ← h1, mul_comm])
        (left_ne_zero_of_mul (h1 ▸ hpb))).symm
  | succ e he ih =>
    intro F K hF hK hFK
    have hpe : p ^ (e + 1) ≠ 0 := (pow_pos hp.pos _).ne'
    have hξ : IsPrimitiveRoot
        (Complex.exp (2 * Real.pi * Complex.I / ((p ^ (e + 1) : ℕ) : ℂ))) (p ^ (e + 1)) :=
      Complex.isPrimitiveRoot_exp _ hpe
    rcases exists_eq_prime_mul_zmodAt hp hL hpL hη m₀ hp_mem e he hξ hb hb_unit F K hF hK hFK
      with h | h
    · exact ratioResidueOne_step hp hL hpL hη hρ m₀ e he hξ ih F K hF hK hFK h
    · exact (ratioResidueOne_step hp hL hpL hη hρ m₀ e he hξ
        (fun F' K' hF' hK' h' => ih F' K' hF' hK' h') K F hK hF
        (by rw [zmodConv_comm]; exact hFK) h).symm

end Comparison

end CirculantHadamardProof

end Graphplay
