/-
# Graphplay.PST.CirculantHadamard

**The circulant Hadamard theorem.**  A real circulant Hadamard matrix of order `n > 0` exists if
and only if `n = 1` or `n = 4` (`existsRealCirculantHadamard_iff`), following "The circulant
Hadamard conjecture" (OpenAI, 2026).

The proof is spread over four modules.

* `Graphplay.PST.CirculantHadamardDescent`: definitions, the bridge from real uniform mixing,
  cyclotomic divisibility (Lemma 2.1) and the order restriction `n = 4 u²`, `u` odd
  (Proposition 2.2).
* `Graphplay.PST.CirculantHadamardCompare`: the comparison of two character values (Lemma 3.1).
* `Graphplay.PST.CirculantHadamardAlternating`: alternating character products are roots of
  unity with residue one above the primes of comparison (Proposition 3.4).
* This module: the binary coefficient identity and the final contradiction (§4).

Let `u > 1` be odd, `n = 4 u²`, `ζ` a primitive `n`-th root of unity and `B = ℤ[ζ]`.  A sign row
`h` with `h h* = n` is written `h = 1 + 2ℓ`.  For a set `S` of primes dividing `u` put
`ρ_S = ∏_{q ∈ S} ζ^(n/q)`, and let `c_S, d_S, g_S ∈ B` be half the values of `h` at `ρ_S`,
`-ρ_S` and `i ρ_S`, where `i = ζ^(u²)`.  Each family has norm `u²`, and Proposition 3.4 makes its
alternating product a root of unity of odd order.  Modulo a maximal ideal above `2` the ratios
`d_S / c_S` and `g_S / c_S` have residue one, so the alternating products of the three families
coincide; comparing first-order terms with respect to `2` and `1 + i` then yields
`∑_S (-1)^|S| J_S / c_S ≡ 0`, where `J_S = u²` for `S = ∅` and `J_S = 0` otherwise.  The left side
is a unit, a contradiction.

Consequences: no circulant `WeightedGraph (ZMod n)` with `n > 4` admits real-valued instantaneous
uniform mixing (`not_real_uniformMixing_of_gt_four`; the full classification, including the
chiral/real-symmetric dichotomy at `n = 4`, is `Graphplay.PST.CirculantUniformMixing`), and a sign
Barker sequence of even length `n` exists iff `n ∈ {2, 4}` (`existsEvenBarker_iff`).
-/

import Graphplay.PST.CirculantHadamardAlternating

open scoped BigOperators

namespace Graphplay

namespace CirculantHadamardProof

/-! ## Exponents of the characters `ρ_S` -/

/-- The exponent `∑_{q ∈ S} n / q` of the root of unity `ρ_S = ∏_{q ∈ S} ζ ^ (n / q)`. -/
def sexp (n : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ q ∈ S, n / q

theorem ordProj_dvd_div_of_ne {n p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hqn : q ∣ n) : p ^ n.factorization p ∣ n / q := by
  have h1 : p ^ n.factorization p ∣ q * (n / q) := by
    rw [Nat.mul_div_cancel' hqn]
    exact Nat.ordProj_dvd n p
  have hcop : Nat.Coprime (p ^ n.factorization p) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes hp hq).mpr hpq)
  exact (Nat.Coprime.dvd_mul_left hcop).mp h1

theorem dvd_four_mul_sq_of_mem_primeFactors {u q : ℕ} (hq : q ∈ u.primeFactors) :
    q ∣ 4 * u ^ 2 :=
  Dvd.dvd.mul_left (dvd_pow (Nat.dvd_of_mem_primeFactors hq) two_ne_zero) 4

theorem ordProj_dvd_sq {u p : ℕ} (hu : Odd u) (hp : p ∈ u.primeFactors) :
    p ^ (4 * u ^ 2).factorization p ∣ u ^ 2 := by
  have hpP := Nat.prime_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hu.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have hcop : Nat.Coprime (p ^ (4 * u ^ 2).factorization p) 4 := by
    have h : Nat.Coprime p (2 ^ 2) :=
      Nat.Coprime.pow_right 2 ((Nat.coprime_primes hpP Nat.prime_two).mpr hp2)
    exact Nat.Coprime.pow_left _ h
  exact (Nat.Coprime.dvd_mul_left hcop).mp (Nat.ordProj_dvd _ p)

theorem ordProj_dvd_sexp {u p : ℕ} (hp : p ∈ u.primeFactors) {S : Finset ℕ}
    (hS : S ⊆ u.primeFactors.erase p) :
    p ^ (4 * u ^ 2).factorization p ∣ sexp (4 * u ^ 2) S :=
  Finset.dvd_sum fun q hq => by
    have hq' := Finset.mem_erase.mp (hS hq)
    exact ordProj_dvd_div_of_ne (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq'.2) hq'.1.symm (dvd_four_mul_sq_of_mem_primeFactors hq'.2)

theorem four_dvd_sexp {u : ℕ} {S : Finset ℕ} (hS : S ⊆ u.primeFactors) :
    4 ∣ sexp (4 * u ^ 2) S :=
  Finset.dvd_sum fun q hq => by
    rw [Nat.mul_div_assoc 4 (dvd_pow (Nat.dvd_of_mem_primeFactors (hS hq)) two_ne_zero)]
    exact dvd_mul_right 4 _

/-- The character `ρ_S` is trivial exactly for `S = ∅`. -/
theorem dvd_sexp_iff {u : ℕ} (hu : Odd u) {S : Finset ℕ} (hS : S ⊆ u.primeFactors) :
    4 * u ^ 2 ∣ sexp (4 * u ^ 2) S ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨p, hpS⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hp := hS hpS
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hn0 : 4 * u ^ 2 ≠ 0 := Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 hu.pos.ne')
    have hpn : p ∣ 4 * u ^ 2 := dvd_four_mul_sq_of_mem_primeFactors hp
    have h1 : p ^ (4 * u ^ 2).factorization p ∣ sexp (4 * u ^ 2) S :=
      (Nat.ordProj_dvd _ p).trans h
    have h2 : p ^ (4 * u ^ 2).factorization p ∣ sexp (4 * u ^ 2) (S.erase p) :=
      ordProj_dvd_sexp hp (Finset.erase_subset_erase p hS)
    have hsplit : sexp (4 * u ^ 2) S = 4 * u ^ 2 / p + sexp (4 * u ^ 2) (S.erase p) :=
      (Finset.add_sum_erase S _ hpS).symm
    rw [hsplit] at h1
    have h3 : p ^ (4 * u ^ 2).factorization p ∣ 4 * u ^ 2 / p := (Nat.dvd_add_left h2).mp h1
    have h4 := Nat.mul_dvd_mul_left p h3
    rw [Nat.mul_div_cancel' hpn, ← pow_succ'] at h4
    exact Nat.pow_succ_factorization_not_dvd hn0 hpP h4
  · rintro rfl
    simp [sexp]

theorem not_dvd_two_mul_sq_add_sexp {u : ℕ} (hu : Odd u) {S : Finset ℕ}
    (hS : S ⊆ u.primeFactors) : ¬ 4 * u ^ 2 ∣ 2 * u ^ 2 + sexp (4 * u ^ 2) S := by
  intro h
  have h4 : 4 ∣ 2 * u ^ 2 + sexp (4 * u ^ 2) S := (dvd_mul_right 4 _).trans h
  obtain ⟨c, hc⟩ := four_dvd_sexp hS
  obtain ⟨k, rfl⟩ := hu
  rw [hc] at h4
  have he : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [he] at h4
  omega

theorem not_dvd_sq_add_sexp {u : ℕ} (hu : Odd u) {S : Finset ℕ} (hS : S ⊆ u.primeFactors) :
    ¬ 4 * u ^ 2 ∣ u ^ 2 + sexp (4 * u ^ 2) S := by
  intro h
  have h4 : 4 ∣ u ^ 2 + sexp (4 * u ^ 2) S := (dvd_mul_right 4 _).trans h
  obtain ⟨c, hc⟩ := four_dvd_sexp hS
  obtain ⟨k, rfl⟩ := hu
  rw [hc] at h4
  have he : (2 * k + 1) ^ 2 = 4 * (k * k + k) + 1 := by ring
  rw [he] at h4
  omega

/-! ## Half character values -/

/-- Half the character value of `h = 1 + 2ℓ` at `ζ ^ k`:
`½ ∑ x, h x ζ^(k x) = ∑ x, ℓ x ζ^(k x) + ½ ∑ x, ζ^(k x)`, the last sum being `n = 4 u²` or `0`. -/
noncomputable def halfValue {n : ℕ} [NeZero n] (ℓ : ZMod n → ℤ) (ζ : ℂ) (u k : ℕ) : ℂ :=
  zmodAt (fun x => (ℓ x : ℂ)) (ζ ^ k) + if n ∣ k then ((2 * u ^ 2 : ℕ) : ℂ) else 0

theorem zmodAt_one_fun {n : ℕ} [NeZero n] {θ : ℂ} (hθ : θ ^ n = 1) :
    zmodAt (fun _ : ZMod n => (1 : ℂ)) θ = if θ = 1 then (n : ℂ) else 0 := by
  rw [zmodAt_eq_sum_range]
  simp only [one_mul]
  split_ifs with h
  · rw [h]
    simp
  · have hg := mul_geom_sum θ n
    rw [hθ, sub_self] at hg
    exact (mul_eq_zero.mp hg).resolve_left (sub_ne_zero.mpr h)

theorem halfValue_mem {n : ℕ} [NeZero n] (ℓ : ZMod n → ℤ) (ζ : ℂ) (u k : ℕ) :
    halfValue ℓ ζ u k ∈ cycloIntSubring ζ := by
  unfold halfValue
  refine add_mem (zmodAt_mem_subring _ (fun x => intCast_mem _ _)
    (pow_mem (mem_cycloIntSubring_self ζ) k)) ?_
  split_ifs
  · exact natCast_mem _ _
  · exact zero_mem _

section HalfValue

variable {u : ℕ} [NeZero (4 * u ^ 2)] {ζ : ℂ}

omit [NeZero (4 * u ^ 2)] in
theorem pow_pow_eq_one (hζ : IsPrimitiveRoot ζ (4 * u ^ 2)) (k : ℕ) :
    (ζ ^ k) ^ (4 * u ^ 2) = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

theorem two_mul_halfValue (hζ : IsPrimitiveRoot ζ (4 * u ^ 2)) (z ℓ : ZMod (4 * u ^ 2) → ℤ)
    (hℓ : ∀ x, z x = 1 + 2 * ℓ x) (k : ℕ) :
    2 * halfValue ℓ ζ u k = zmodAt (fun x => (z x : ℂ)) (ζ ^ k) := by
  have hdecomp : zmodAt (fun x : ZMod (4 * u ^ 2) => (z x : ℂ)) (ζ ^ k) =
      zmodAt (fun _ : ZMod (4 * u ^ 2) => (1 : ℂ)) (ζ ^ k) +
        2 * zmodAt (fun x : ZMod (4 * u ^ 2) => (ℓ x : ℂ)) (ζ ^ k) := by
    simp only [zmodAt, zmodEval, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hℓ x]
    push_cast
    ring
  rw [hdecomp, zmodAt_one_fun (pow_pow_eq_one hζ k), halfValue]
  by_cases hk : 4 * u ^ 2 ∣ k
  · rw [ite_eq_left hk, ite_eq_left ((hζ.pow_eq_one_iff_dvd k).mpr hk)]
    push_cast
    ring
  · rw [ite_eq_right hk, ite_eq_right (fun h => hk ((hζ.pow_eq_one_iff_dvd k).mp h))]
    ring

/-- Each half character value has norm `u²`. -/
theorem halfValue_mul_star (hζ : IsPrimitiveRoot ζ (4 * u ^ 2)) (z ℓ : ZMod (4 * u ^ 2) → ℤ)
    (hℓ : ∀ x, z x = 1 + 2 * ℓ x)
    (hz_norm : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((4 * u ^ 2 : ℕ) : ℂ)) (k : ℕ) :
    halfValue ℓ ζ u k * star (halfValue ℓ ζ u k) = ((u ^ 2 : ℕ) : ℂ) := by
  have hθ := pow_pow_eq_one hζ k
  have h1 := zmodAt_mul_of_conv_eq_scalar hθ hz_norm
  rw [zmodAt_star _ hθ, ← two_mul_halfValue hζ z ℓ hℓ k, star_mul',
    show star (2 : ℂ) = 2 by simp] at h1
  push_cast at h1 ⊢
  linear_combination (1 / 4 : ℂ) * h1

/-- If a half character value lies in a prime ideal `m` of `ℤ[ζ]`, so does `u`. -/
theorem natCast_mem_of_halfValue_mem (hζ : IsPrimitiveRoot ζ (4 * u ^ 2))
    (z ℓ : ZMod (4 * u ^ 2) → ℤ) (hℓ : ∀ x, z x = 1 + 2 * ℓ x)
    (hz_norm : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((4 * u ^ 2 : ℕ) : ℂ))
    (m : Ideal (cycloIntSubring ζ)) [hm : m.IsPrime] {k : ℕ}
    (hk : (⟨halfValue ℓ ζ u k, halfValue_mem ℓ ζ u k⟩ : cycloIntSubring ζ) ∈ m) :
    (u : cycloIntSubring ζ) ∈ m := by
  have hn0 : 0 < 4 * u ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
  have he : ((u ^ 2 : ℕ) : cycloIntSubring ζ) =
      ⟨halfValue ℓ ζ u k, halfValue_mem ℓ ζ u k⟩ *
        ⟨star (halfValue ℓ ζ u k),
          star_mem_cycloIntSubring hn0 hζ.pow_eq_one (halfValue_mem ℓ ζ u k)⟩ :=
    Subtype.ext (by
      rw [Subring.coe_natCast, Subring.coe_mul]
      exact (halfValue_mul_star hζ z ℓ hℓ hz_norm k).symm)
  have hu2 : ((u ^ 2 : ℕ) : cycloIntSubring ζ) ∈ m := by
    rw [he]
    exact m.mul_mem_right _ hk
  rw [Nat.cast_pow] at hu2
  exact hm.mem_of_pow_mem 2 hu2

/-- **The comparison (3.4) for half character values.** Above a prime `p ∣ u`, multiplying the
character by `ζ^(n/p)` changes the half value by a unit of residue one. -/
theorem resOne_halfValue_ratio (hu_odd : Odd u) (hζ : IsPrimitiveRoot ζ (4 * u ^ 2))
    (z ℓ : ZMod (4 * u ^ 2) → ℤ) (hℓ : ∀ x, z x = 1 + 2 * ℓ x)
    (hz_norm : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((4 * u ^ 2 : ℕ) : ℂ))
    {a : ℕ} (ha : u ^ 2 ∣ a) {p : ℕ} (hp : p ∈ u.primeFactors)
    (m : Ideal (cycloIntSubring ζ)) [hm : m.IsMaximal] (hpm : (p : cycloIntSubring ζ) ∈ m)
    {S : Finset ℕ} (hS : S ∈ (u.primeFactors.erase p).powerset) :
    ResOne (cycloIntSubring ζ) m
      (halfValue ℓ ζ u (a + sexp (4 * u ^ 2) (insert p S)) /
        halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S)) := by
  have hpP := Nat.prime_of_mem_primeFactors hp
  have : NeZero p := ⟨hpP.ne_zero⟩
  have hn0 : 4 * u ^ 2 ≠ 0 := NeZero.ne _
  have hnpos : 0 < 4 * u ^ 2 := Nat.pos_of_ne_zero hn0
  have hpn : p ∣ 4 * u ^ 2 := dvd_four_mul_sq_of_mem_primeFactors hp
  have hSsub : S ⊆ u.primeFactors.erase p := Finset.mem_powerset.mp hS
  have hpS : p ∉ S := fun h => Finset.notMem_erase p _ (hSsub h)
  have hdvd_k : p ^ (4 * u ^ 2).factorization p ∣ a + sexp (4 * u ^ 2) S :=
    dvd_add ((ordProj_dvd_sq hu_odd hp).trans ha) (ordProj_dvd_sexp hp hSsub)
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (4 * u ^ 2).factorization p := ⟨_, rfl⟩
  obtain ⟨L, hLdef⟩ : ∃ L : ℕ, L = 4 * u ^ 2 / p ^ e := ⟨_, rfl⟩
  have hne : p ^ e * L = 4 * u ^ 2 := by
    rw [hLdef, he]
    exact Nat.ordProj_mul_ordCompl_eq_self _ p
  have he1 : 1 ≤ e := by
    rw [he]
    exact hpP.factorization_pos_of_dvd hn0 hpn
  have hpL : ¬ p ∣ L := by
    rw [hLdef, he]
    exact Nat.not_dvd_ordCompl hpP hn0
  have hL : 0 < L := by
    rw [hLdef, he]
    exact Nat.ordCompl_pos p hn0
  rw [← he] at hdvd_k
  have hη : IsPrimitiveRoot (ζ ^ p ^ e) L := hζ.pow hnpos hne.symm
  have hρ : IsPrimitiveRoot (ζ ^ (4 * u ^ 2 / p)) p :=
    hζ.pow hnpos (Nat.div_mul_cancel hpn).symm
  have hθ : ζ ^ (a + sexp (4 * u ^ 2) S) ∈ cycloIntSubring (ζ ^ p ^ e) := by
    obtain ⟨c, hc⟩ := hdvd_k
    rw [hc, pow_mul]
    exact pow_mem (mem_cycloIntSubring_self _) c
  have hnC : ((4 * u ^ 2 : ℕ) : ℂ) = (p : ℂ) ^ e * (L : ℂ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℂ) hne.symm
  have hnorm' : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((p : ℂ) ^ e * (L : ℂ)) := by
    rw [hz_norm, hnC]
  obtain ⟨-, hres⟩ := resOne_zmodAt_ratio hnpos hζ.pow_eq_one hpP hL hpL hη
    (pow_mem (mem_cycloIntSubring_self ζ) _) m hpm hρ (pow_mem (mem_cycloIntSubring_self ζ) _)
    he1 (Dvd.intro L hne) hpL (fun x => (z x : ℂ)) (fun x => intCast_mem _ _) hnorm' hθ
    (pow_pow_eq_one hζ _)
  have hexp : a + sexp (4 * u ^ 2) (insert p S) = a + sexp (4 * u ^ 2) S + 4 * u ^ 2 / p := by
    unfold sexp
    rw [Finset.sum_insert hpS]
    ring
  rw [← mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0), two_mul_halfValue hζ z ℓ hℓ,
    two_mul_halfValue hζ z ℓ hℓ, hexp, pow_add]
  exact hres

end HalfValue

/-- A prime ideal containing the natural number `u ≠ 0` contains a prime factor of `u`. -/
theorem exists_prime_mem_of_natCast_mem {B : Type*} [CommRing B] (m : Ideal B) [hm : m.IsPrime] :
    ∀ u : ℕ, u ≠ 0 → (u : B) ∈ m → ∃ p ∈ u.primeFactors, (p : B) ∈ m := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hu0 hum
    have hu1 : u ≠ 1 := by
      rintro rfl
      rw [Nat.cast_one] at hum
      exact hm.ne_top ((Ideal.eq_top_iff_one m).mpr hum)
    obtain ⟨q, hqP, hqu⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ u :=
      ⟨u.minFac, Nat.minFac_prime hu1, Nat.minFac_dvd u⟩
    obtain ⟨v, rfl⟩ := hqu
    have hv0 : v ≠ 0 := right_ne_zero_of_mul hu0
    rw [Nat.cast_mul] at hum
    rcases hm.mul_mem_iff_mem_or_mem.mp hum with h | h
    · exact ⟨q, Nat.mem_primeFactors.mpr ⟨hqP, dvd_mul_right q v, hu0⟩, h⟩
    · have hlt : v < q * v := by
        have h2 := hqP.two_le
        have hvpos := Nat.pos_of_ne_zero hv0
        nlinarith
      obtain ⟨p, hp, hpm⟩ := ih v hlt hv0 h
      exact ⟨p, Nat.primeFactors_mono (dvd_mul_left v q) hu0 hp, hpm⟩

/-- **Proposition 3.4 for the half character values.** For `u² ∣ a` the alternating product of
the values `½ h(ζ^(a + s_S))` over the sets `S` of primes dividing `u` lies in `ℤ[ζ]` and is a
root of unity of odd order. -/
theorem exists_alternating_root {u : ℕ} [NeZero (4 * u ^ 2)] (hu_odd : Odd u) (hu1 : 1 < u)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (4 * u ^ 2)) (z ℓ : ZMod (4 * u ^ 2) → ℤ)
    (hℓ : ∀ x, z x = 1 + 2 * ℓ x)
    (hz_norm : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((4 * u ^ 2 : ℕ) : ℂ))
    {a : ℕ} (ha : u ^ 2 ∣ a) :
    ∃ δ : cycloIntSubring ζ,
      (δ : ℂ) = ∏ S ∈ u.primeFactors.powerset,
        halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S) ^ ((-1 : ℤ) ^ S.card) ∧
      ∃ k : ℕ, Odd k ∧ δ ^ k = 1 := by
  have hn0 : 0 < 4 * u ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
  have hζn := hζ.pow_eq_one
  have hI : u.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hu1
  have hnorm : ∀ S ∈ u.primeFactors.powerset,
      ((⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
        cycloIntSubring ζ) : ℂ) *
        star ((⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
          cycloIntSubring ζ) : ℂ) = ((u ^ 2 : ℕ) : ℂ) :=
    fun S _ => halfValue_mul_star hζ z ℓ hℓ hz_norm _
  have hloc : ∀ m : Ideal (cycloIntSubring ζ), m.IsMaximal →
      (∀ S ∈ u.primeFactors.powerset,
        (⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
          cycloIntSubring ζ) ∉ m) ∨
      ∃ p ∈ u.primeFactors, ∀ S ∈ (u.primeFactors.erase p).powerset,
        ResOne (cycloIntSubring ζ) m
          (((⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) (insert p S)), halfValue_mem ℓ ζ u _⟩ :
            cycloIntSubring ζ) : ℂ) /
            ((⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
              cycloIntSubring ζ) : ℂ)) := by
    intro m hm
    by_cases h : ∃ p ∈ u.primeFactors, (p : cycloIntSubring ζ) ∈ m
    · obtain ⟨p, hp, hpm⟩ := h
      exact Or.inr ⟨p, hp, fun S hS =>
        resOne_halfValue_ratio hu_odd hζ z ℓ hℓ hz_norm ha hp m hpm hS⟩
    · refine Or.inl fun S _ hxm => h ?_
      have := hm.isPrime
      exact exists_prime_mem_of_natCast_mem m u (by omega)
        (natCast_mem_of_halfValue_mem hζ z ℓ hℓ hz_norm m hxm)
  obtain ⟨δ, hδ, ⟨k, hk, hδk⟩, hres⟩ := alternating_product_root_of_unity hn0 hζn hI
    (fun S => (⟨halfValue ℓ ζ u (a + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
      cycloIntSubring ζ)) (pow_pos (by omega : 0 < u) 2) hnorm hloc
  obtain ⟨p₁, hp₁⟩ := hI
  have hp₁P := Nat.prime_of_mem_primeFactors hp₁
  have hp₁2 : p₁ ≠ 2 := by
    rintro rfl
    exact hu_odd.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp₁)
  have hnt : Ideal.span ({(p₁ : cycloIntSubring ζ)} : Set (cycloIntSubring ζ)) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    exact nat_not_isUnit_of_isIntegral (isIntegral_mem_cycloIntSubring hn0 hζn) hp₁P.two_le
  obtain ⟨m₁, hm₁, hle⟩ := Ideal.exists_le_maximal _ hnt
  have hp₁m : (p₁ : cycloIntSubring ζ) ∈ m₁ := hle (Ideal.mem_span_singleton_self _)
  have hδ1 : δ - 1 ∈ m₁ := hres m₁ hm₁ p₁ hp₁ fun S hS =>
    resOne_halfValue_ratio hu_odd hζ z ℓ hℓ hz_norm ha hp₁ m₁ hp₁m hS
  exact ⟨δ, hδ, p₁ ^ k.factorization p₁, (hp₁P.odd_of_ne_two hp₁2).pow,
    CirculantHadamardAux.pow_ordProj_eq_one hm₁.ne_top hp₁P hp₁m hk hδk hδ1⟩

/-! ## Splitting a character value along the residues modulo four -/

/-- The part of `∑ x, f x ρ ^ x` supported on `x ≡ j (mod 4)`. -/
noncomputable def lamPart {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (ρ : ℂ) (j : ℕ) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : ZMod n => x.val % 4 = j), f x * ρ ^ x.val

theorem lamPart_mem {n : ℕ} [NeZero n] (R : Subring ℂ) {f : ZMod n → ℂ} (hf : ∀ x, f x ∈ R)
    {ρ : ℂ} (hρ : ρ ∈ R) (j : ℕ) : lamPart f ρ j ∈ R :=
  sum_mem fun x _ => mul_mem (hf x) (pow_mem hρ _)

theorem zmodAt_mul_eq_lamPart {n : ℕ} [NeZero n] (f : ZMod n → ℂ) {ω : ℂ} (hω : ω ^ 4 = 1)
    (ρ : ℂ) :
    zmodAt f (ω * ρ) =
      lamPart f ρ 0 + ω * lamPart f ρ 1 + ω ^ 2 * lamPart f ρ 2 + ω ^ 3 * lamPart f ρ 3 := by
  have h : zmodAt f (ω * ρ) = ∑ j ∈ Finset.range 4, ω ^ j * lamPart f ρ j := by
    unfold zmodAt zmodEval zmodChar lamPart
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range 4)
      (g := fun x : ZMod n => x.val % 4)
      (fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [mul_pow, pow_eq_pow_mod x.val hω, (Finset.mem_filter.mp hx).2]
    ring
  rw [h]
  simp [Finset.sum_range_succ]

/-- **The three half values in terms of the residues modulo four** (the partial evaluations (4.1)
at `Z = 1, -1, i`). -/
theorem halfValue_eq_lamPart {u : ℕ} [NeZero (4 * u ^ 2)] (hu_odd : Odd u) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (4 * u ^ 2)) (ℓ : ZMod (4 * u ^ 2) → ℤ) {S : Finset ℕ}
    (hS : S ⊆ u.primeFactors) :
    halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S) =
        lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 0 +
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 +
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 +
          2 * (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0) ∧
    halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S) =
        lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 0 -
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 -
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 ∧
    halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S) =
        lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 0 +
          ζ ^ u ^ 2 * lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 -
          lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 -
          ζ ^ u ^ 2 * lamPart (fun x => (ℓ x : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 := by
  have hupos : 0 < u ^ 2 := pow_pos hu_odd.pos 2
  have hneg : ζ ^ (2 * u ^ 2) = -1 := by
    have hsq : (ζ ^ (2 * u ^ 2)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * u ^ 2 * 2 = 4 * u ^ 2 by ring, hζ.pow_eq_one]
    have hne1 : ζ ^ (2 * u ^ 2) ≠ 1 := by
      intro h1
      have hdvd := (hζ.pow_eq_one_iff_dvd _).mp h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hι2 : (ζ ^ u ^ 2) ^ 2 = -1 := by rw [← pow_mul, mul_comm, hneg]
  have hι4 : (ζ ^ u ^ 2) ^ 4 = 1 := by
    have he : (ζ ^ u ^ 2) ^ 4 = ((ζ ^ u ^ 2) ^ 2) ^ 2 := by ring
    rw [he, hι2]
    norm_num
  have hι3 : (ζ ^ u ^ 2) ^ 3 = -(ζ ^ u ^ 2) := by
    have he : (ζ ^ u ^ 2) ^ 3 = (ζ ^ u ^ 2) ^ 2 * ζ ^ u ^ 2 := by ring
    rw [he, hι2]
    ring
  refine ⟨?_, ?_, ?_⟩
  · unfold halfValue
    rw [zero_add]
    have h1 := zmodAt_mul_eq_lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (one_pow 4)
      (ζ ^ sexp (4 * u ^ 2) S)
    simp only [one_mul, one_pow] at h1
    rw [h1]
    by_cases hSe : S = ∅
    · rw [ite_eq_left ((dvd_sexp_iff hu_odd hS).mpr hSe), ite_eq_left hSe]
      push_cast
      ring
    · rw [ite_eq_right (fun h => hSe ((dvd_sexp_iff hu_odd hS).mp h)), ite_eq_right hSe]
      ring
  · unfold halfValue
    rw [ite_eq_right (not_dvd_two_mul_sq_add_sexp hu_odd hS), add_zero, pow_add, hneg,
      zmodAt_mul_eq_lamPart _ (by norm_num : (-1 : ℂ) ^ 4 = 1)]
    ring
  · unfold halfValue
    rw [ite_eq_right (not_dvd_sq_add_sexp hu_odd hS), add_zero, pow_add,
      zmodAt_mul_eq_lamPart _ hι4, hι2, hι3]
    ring

/-! ## Exact alternating products above two -/

/-- Two families `c, d` in `B` with `d_S ≡ c_S` modulo a maximal ideal above `2`, all `c_S` units
there, and alternating products of odd order have equal alternating products ((4.10)), stated in
cross-multiplied form. -/
theorem alternating_eq_of_congr {B : Subring ℂ} (m₂ : Ideal B) [hm₂ : m₂.IsMaximal]
    (h2 : (2 : B) ∈ m₂) (I : Finset ℕ) (c d : Finset ℕ → ℂ) (hcB : ∀ S, c S ∈ B)
    (hdB : ∀ S, d S ∈ B) (hcm : ∀ S, (⟨c S, hcB S⟩ : B) ∉ m₂)
    (hdc : ∀ S ∈ I.powerset, (⟨d S, hdB S⟩ - ⟨c S, hcB S⟩ : B) ∈ m₂)
    (δc δd : B) (hδc : (δc : ℂ) = ∏ S ∈ I.powerset, c S ^ ((-1 : ℤ) ^ S.card))
    (hδd : (δd : ℂ) = ∏ S ∈ I.powerset, d S ^ ((-1 : ℤ) ^ S.card))
    {kc kd : ℕ} (hkc : Odd kc) (hδck : δc ^ kc = 1) (hkd : Odd kd) (hδdk : δd ^ kd = 1) :
    (∏ S ∈ I.powerset with Even S.card, d S) * ∏ S ∈ I.powerset with ¬ Even S.card, c S =
      (∏ S ∈ I.powerset with ¬ Even S.card, d S) * ∏ S ∈ I.powerset with Even S.card, c S := by
  have hm₂p := hm₂.isPrime
  have hc0 : ∀ S, c S ≠ 0 := fun S => denom_ne_zero_of_notMem (hcm S)
  have hd0 : ∀ S ∈ I.powerset, d S ≠ 0 := by
    intro S hS h0
    apply hcm S
    have h := hdc S hS
    have he : (⟨d S, hdB S⟩ - ⟨c S, hcB S⟩ : B) = -⟨c S, hcB S⟩ := by
      refine Subtype.ext ?_
      rw [AddSubgroupClass.coe_sub, Subring.coe_neg]
      change d S - c S = -c S
      rw [h0, zero_sub]
    rw [he] at h
    exact (Ideal.neg_mem_iff m₂).mp h
  have hres : ResOne B m₂ ((δd : ℂ) / (δc : ℂ)) := by
    rw [hδd, hδc, ← Finset.prod_div_distrib]
    refine ResOne.prod _ _ fun S hS => ?_
    rw [← div_zpow]
    exact ResOne.zpow_neg_one_pow
      ⟨⟨d S, hdB S⟩, ⟨c S, hcB S⟩, hcm S, hdc S hS, div_mul_cancel₀ _ (hc0 S)⟩ S.card
  have hRc : δd * δc ^ (kc - 1) * δc = δd := by
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hkc.pos, hδck, mul_one]
  have hRodd : (δd * δc ^ (kc - 1)) ^ (kd * kc) = 1 :=
    CirculantHadamardAux.pow_mul_eq_one_of_mul_eq hRc hδdk hδck
  have hδc0 : (δc : ℂ) ≠ 0 := by
    intro h0
    have h1 := congrArg Subtype.val hδck
    rw [Subring.coe_pow, h0, zero_pow hkc.pos.ne', Subring.coe_one] at h1
    exact zero_ne_one h1
  have hRcoe : ((δd * δc ^ (kc - 1) : B) : ℂ) = (δd : ℂ) / (δc : ℂ) := by
    rw [eq_div_iff hδc0, ← Subring.coe_mul, hRc]
  have hR1 : δd * δc ^ (kc - 1) - 1 ∈ m₂ := ResOne.sub_one_mem (by rw [hRcoe]; exact hres)
  have hR : δd * δc ^ (kc - 1) = 1 :=
    CirculantHadamardAux.eq_one_of_odd_pow_eq_one hm₂.ne_top h2 (hkd.mul hkc) hRodd hR1
  have hδ : δd = δc := by rw [← hRc, hR, one_mul]
  have hΔ : ∏ S ∈ I.powerset, d S ^ ((-1 : ℤ) ^ S.card) =
      ∏ S ∈ I.powerset, c S ^ ((-1 : ℤ) ^ S.card) := by rw [← hδd, ← hδc, hδ]
  have h1 := altProd_mul I d hd0
  have h2' := altProd_mul I c fun S _ => hc0 S
  rw [← h1, ← h2', hΔ]
  ring

/-! ## First-order terms and the contradiction -/

/-- **The first-order comparison (§4).** Let `m₂` be a maximal ideal of `B ⊆ ℂ` above `2`, let
`i ∈ B` with `i² = -1`, and let `c, d, g, b, U` be families in `B` indexed by finite sets, with
all `c_S` units at `m₂`, satisfying the binary coefficient identities
`d - c = -2 b` and `g - c = (i - 1) b - ((1 + i) J + 2 U)`, where `J_S = N` for `S = ∅` and
`J_S = 0` otherwise, `N` a unit at `m₂`.  Then the alternating products of `d` and `c`, and of
`g` and `c`, cannot both agree. -/
theorem first_order_contradiction {B : Subring ℂ} (m₂ : Ideal B) [hm₂ : m₂.IsMaximal]
    (h2 : (2 : B) ∈ m₂) {ι : ℂ} (hιB : ι ∈ B) (hι : ι ^ 2 = -1) (I : Finset ℕ) {N : ℕ}
    (hN : (N : B) ∉ m₂) (c d g b U : Finset ℕ → ℂ) (hcB : ∀ S, c S ∈ B) (hdB : ∀ S, d S ∈ B)
    (hgB : ∀ S, g S ∈ B) (hbB : ∀ S, b S ∈ B) (hUB : ∀ S, U S ∈ B)
    (hcm : ∀ S, (⟨c S, hcB S⟩ : B) ∉ m₂)
    (hd : ∀ S ∈ I.powerset, d S - c S = -2 * b S)
    (hg : ∀ S ∈ I.powerset, g S - c S =
      (ι - 1) * b S - ((1 + ι) * (if S = ∅ then (N : ℂ) else 0) + 2 * U S))
    (hcross_d : (∏ S ∈ I.powerset with Even S.card, d S) *
        ∏ S ∈ I.powerset with ¬ Even S.card, c S =
      (∏ S ∈ I.powerset with ¬ Even S.card, d S) * ∏ S ∈ I.powerset with Even S.card, c S)
    (hcross_g : (∏ S ∈ I.powerset with Even S.card, g S) *
        ∏ S ∈ I.powerset with ¬ Even S.card, c S =
      (∏ S ∈ I.powerset with ¬ Even S.card, g S) * ∏ S ∈ I.powerset with Even S.card, c S) :
    False := by
  have hm₂p := hm₂.isPrime
  have hn₂max := localMaxIdeal_isMaximal B m₂
  have hn₂p := hn₂max.isPrime
  have hBO := le_localSubring B m₂
  have h1m : (1 : B) ∉ m₂ := (Ideal.ne_top_iff_one m₂).mp hm₂.ne_top
  have hc0 : ∀ S, c S ≠ 0 := fun S => denom_ne_zero_of_notMem (hcm S)
  -- Coercions of the numeral two.
  have hcoe2B : ((2 : B) : ℂ) = 2 := by
    rw [← Nat.cast_ofNat (R := B), Subring.coe_natCast]
    norm_num
  have hcoe2 : ((2 : localSubring B m₂) : ℂ) = 2 := by
    rw [← Nat.cast_ofNat (R := localSubring B m₂), Subring.coe_natCast]
    norm_num
  -- The elements of the localization.
  obtain ⟨cO, hcO⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, (f S : ℂ) = c S :=
    ⟨fun S => ⟨c S, hBO (hcB S)⟩, fun _ => rfl⟩
  obtain ⟨dO, hdO⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, (f S : ℂ) = d S :=
    ⟨fun S => ⟨d S, hBO (hdB S)⟩, fun _ => rfl⟩
  obtain ⟨gO, hgO⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, (f S : ℂ) = g S :=
    ⟨fun S => ⟨g S, hBO (hgB S)⟩, fun _ => rfl⟩
  obtain ⟨bO, hbO⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, (f S : ℂ) = b S :=
    ⟨fun S => ⟨b S, hBO (hbB S)⟩, fun _ => rfl⟩
  obtain ⟨UO, hUO⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, (f S : ℂ) = U S :=
    ⟨fun S => ⟨U S, hBO (hUB S)⟩, fun _ => rfl⟩
  obtain ⟨ιO, hιO⟩ : ∃ y : localSubring B m₂, (y : ℂ) = ι := ⟨⟨ι, hBO hιB⟩, rfl⟩
  obtain ⟨ιB, hιBc⟩ : ∃ y : B, (y : ℂ) = ι := ⟨⟨ι, hιB⟩, rfl⟩
  obtain ⟨cinvO, hcinv⟩ : ∃ f : Finset ℕ → localSubring B m₂, ∀ S, cO S * f S = 1 :=
    ⟨fun S => ⟨(c S)⁻¹, ⟨1, ⟨c S, hcB S⟩, hcm S, by
        simp only [Subring.coe_one, one_div]⟩⟩,
      fun S => Subtype.ext (by
        simp only [Subring.coe_mul, Subring.coe_one, hcO]
        exact mul_inv_cancel₀ (hc0 S))⟩
  obtain ⟨JO, hJO⟩ : ∃ f : Finset ℕ → localSubring B m₂,
      ∀ S, f S = if S = ∅ then (N : localSubring B m₂) else 0 := ⟨_, fun _ => rfl⟩
  have hJOc : ∀ S, (JO S : ℂ) = if S = ∅ then (N : ℂ) else 0 := by
    intro S
    rw [hJO]
    split_ifs
    · rw [Subring.coe_natCast]
    · rw [Subring.coe_zero]
  have hιO2 : ιO ^ 2 = -1 :=
    Subtype.ext (by rw [Subring.coe_pow, Subring.coe_neg, Subring.coe_one, hιO]; exact hι)
  have hιB2 : ιB ^ 2 = -1 :=
    Subtype.ext (by rw [Subring.coe_pow, Subring.coe_neg, Subring.coe_one, hιBc]; exact hι)
  -- Membership in the maximal ideal of the localization.
  have htrans : ∀ (a : B) (y : localSubring B m₂), (y : ℂ) = (a : ℂ) →
      (y ∈ localMaxIdeal B m₂ ↔ a ∈ m₂) := fun a y hy =>
    div_mem_localMaxIdeal_iff h1m y (by rw [hy, Subring.coe_one, div_one])
  have h2O : (2 : localSubring B m₂) ∈ localMaxIdeal B m₂ :=
    (htrans 2 2 (by rw [hcoe2, hcoe2B])).mpr h2
  have h1ιB : 1 + ιB ∈ m₂ := by
    apply hm₂p.mem_of_pow_mem 2
    have he : (1 + ιB) ^ 2 = 2 * ιB := by linear_combination hιB2
    rw [he]
    exact m₂.mul_mem_right _ h2
  have h1ιO : 1 + ιO ∈ localMaxIdeal B m₂ :=
    (htrans (1 + ιB) (1 + ιO) (by
      rw [Subring.coe_add, Subring.coe_add, Subring.coe_one, Subring.coe_one, hιO, hιBc])).mpr
      h1ιB
  have h1mιO : 1 - ιO ∈ localMaxIdeal B m₂ := by
    have he : 1 - ιO = (1 + ιO) - 2 * ιO := by ring
    rw [he]
    exact Ideal.sub_mem _ h1ιO (Ideal.mul_mem_right _ _ h2O)
  have h2O0 : (2 : localSubring B m₂) ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    rw [hcoe2, Subring.coe_zero] at h'
    exact two_ne_zero h'
  have h1ιO0 : 1 + ιO ≠ 0 := by
    intro h
    have h' := congrArg Subtype.val h
    rw [Subring.coe_add, Subring.coe_one, hιO, Subring.coe_zero] at h'
    have h11 : (1 : ℂ) = -1 := by linear_combination hι - (ι - 1) * h'
    norm_num at h11
  have hcO0 : ∀ S, cO S ≠ 0 := fun S h => by
    have h' := hcinv S
    rw [h, zero_mul] at h'
    exact zero_ne_one h'
  -- The binary coefficient identities in the localization.
  have hdO' : ∀ S ∈ I.powerset, dO S - cO S = -2 * bO S := by
    intro S hS
    refine Subtype.ext ?_
    rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_neg, hcoe2, hdO, hcO, hbO]
    exact hd S hS
  have hgO' : ∀ S ∈ I.powerset, gO S - cO S =
      (ιO - 1) * bO S - ((1 + ιO) * JO S + 2 * UO S) := by
    intro S hS
    refine Subtype.ext ?_
    simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_add, Subring.coe_one,
      hcoe2, hgO, hcO, hbO, hUO, hιO, hJOc]
    exact hg S hS
  have hd1 : ∀ S ∈ I.powerset, dO S = cO S * (1 + 2 * -(bO S * cinvO S)) := by
    intro S hS
    linear_combination hdO' S hS + 2 * bO S * hcinv S
  have hg1 : ∀ S ∈ I.powerset, gO S = cO S * (1 + (1 + ιO) *
      (ιO * bO S * cinvO S - JO S * cinvO S - (1 - ιO) * UO S * cinvO S)) := by
    intro S hS
    linear_combination hgO' S hS - (bO S + UO S) * hιO2 -
      ((1 + ιO) * (ιO * bO S - JO S - (1 - ιO) * UO S)) * hcinv S
  -- The exact products.
  have hfe : (I.powerset.filter fun S => (-1 : ℤˣ) ^ S.card = 1) =
      I.powerset.filter fun S => Even S.card :=
    Finset.filter_congr fun S _ => neg_one_pow_eq_one_iff_even (by decide)
  have hfo : (I.powerset.filter fun S => (-1 : ℤˣ) ^ S.card = -1) =
      I.powerset.filter fun S => ¬ Even S.card :=
    Finset.filter_congr fun S _ => by
      rw [neg_one_pow_eq_neg_one_iff_odd (by decide), Nat.not_even_iff_odd]
  have hcoeprod : ∀ (f : Finset ℕ → localSubring B m₂) (T : Finset (Finset ℕ)),
      ((∏ S ∈ T, f S : localSubring B m₂) : ℂ) = ∏ S ∈ T, (f S : ℂ) :=
    fun f T => map_prod (localSubring B m₂).subtype f T
  have hprod_d : (∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = 1, dO S) *
      ∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = -1, cO S =
      (∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = -1, dO S) *
        ∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = 1, cO S := by
    rw [hfe, hfo]
    refine Subtype.ext ?_
    rw [Subring.coe_mul, Subring.coe_mul, hcoeprod, hcoeprod, hcoeprod, hcoeprod]
    simp only [hdO, hcO]
    exact hcross_d
  have hprod_g : (∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = 1, gO S) *
      ∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = -1, cO S =
      (∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = -1, gO S) *
        ∏ S ∈ I.powerset with (-1 : ℤˣ) ^ S.card = 1, cO S := by
    rw [hfe, hfo]
    refine Subtype.ext ?_
    rw [Subring.coe_mul, Subring.coe_mul, hcoeprod, hcoeprod, hcoeprod, hcoeprod]
    simp only [hgO, hcO]
    exact hcross_g
  -- First-order terms sum to zero in the residue field.
  have hsum_r := CirculantHadamardAux.sum_sign_mul_mem_of_prod_mul_eq h2O h2O0 I.powerset
    (fun S => (-1 : ℤˣ) ^ S.card) cO dO (fun S => -(bO S * cinvO S))
    (fun S _ => hcO0 S) hd1 hprod_d
  have hsum_w := CirculantHadamardAux.sum_sign_mul_mem_of_prod_mul_eq h1ιO h1ιO0 I.powerset
    (fun S => (-1 : ℤˣ) ^ S.card) cO gO
    (fun S => ιO * bO S * cinvO S - JO S * cinvO S - (1 - ιO) * UO S * cinvO S)
    (fun S _ => hcO0 S) hg1 hprod_g
  have hterm : ∀ S : Finset ℕ, -(bO S * cinvO S) +
      (ιO * bO S * cinvO S - JO S * cinvO S - (1 - ιO) * UO S * cinvO S) -
        JO S * cinvO S ∈ localMaxIdeal B m₂ := fun S =>
    CirculantHadamardAux.binary_first_order_add_sub_mem h2O h1mιO
  have hsumJ : ∑ S ∈ I.powerset,
      ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) * (JO S * cinvO S) ∈
        localMaxIdeal B m₂ := by
    have he : ∑ S ∈ I.powerset,
        ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) * (JO S * cinvO S) =
        ∑ S ∈ I.powerset,
          ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) * -(bO S * cinvO S) +
        ∑ S ∈ I.powerset, ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) *
          (ιO * bO S * cinvO S - JO S * cinvO S - (1 - ιO) * UO S * cinvO S) -
        ∑ S ∈ I.powerset, ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) *
          (-(bO S * cinvO S) +
            (ιO * bO S * cinvO S - JO S * cinvO S - (1 - ιO) * UO S * cinvO S) -
              JO S * cinvO S) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    rw [he]
    exact Ideal.sub_mem _ (Ideal.add_mem _ hsum_r hsum_w)
      (Ideal.sum_mem _ fun S _ => Ideal.mul_mem_left _ _ (hterm S))
  have hsingle : ∑ S ∈ I.powerset,
      ((((-1 : ℤˣ) ^ S.card : ℤˣ) : ℤ) : localSubring B m₂) * (JO S * cinvO S) =
        (N : localSubring B m₂) * cinvO ∅ := by
    rw [Finset.sum_eq_single ∅]
    · rw [hJO]
      simp
    · intro S _ hS
      rw [hJO, ite_eq_right hS, zero_mul, mul_zero]
    · intro h
      exact absurd (Finset.empty_mem_powerset I) h
  rw [hsingle] at hsumJ
  rcases hn₂p.mul_mem_iff_mem_or_mem.mp hsumJ with h | h
  · exact hN ((htrans (N : B) (N : localSubring B m₂)
      (by rw [Subring.coe_natCast, Subring.coe_natCast])).mp h)
  · apply hn₂max.ne_top
    rw [Ideal.eq_top_iff_one, ← hcinv ∅]
    exact Ideal.mul_mem_left _ _ h

/-- **No sign row of order `4 u²`.** For odd `u > 1` there is no `h ∈ ℤ[C_{4u²}]` with sign
coefficients and `h h* = 4 u²`. -/
theorem no_circulant_sign_row {u : ℕ} [NeZero (4 * u ^ 2)] (hu_odd : Odd u) (hu1 : 1 < u)
    (z : ZMod (4 * u ^ 2) → ℤ) (hz_sign : ∀ x, z x = 1 ∨ z x = -1)
    (hz_norm : zmodConv (fun x => (z x : ℂ)) (zmodStar fun x => (z x : ℂ)) =
      zmodScalar ((4 * u ^ 2 : ℕ) : ℂ)) : False := by
  have hn0 : 0 < 4 * u ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (4 * u ^ 2) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hn0.ne'⟩
  have hζn := hζ.pow_eq_one
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ZMod (4 * u ^ 2) → ℤ, ∀ x, z x = 1 + 2 * ℓ x :=
    ⟨fun x => (z x - 1) / 2, fun x => by
      rcases hz_sign x with h | h <;> simp [h]⟩
  obtain ⟨δc, hδc, kc, hkc, hδck⟩ :=
    exists_alternating_root hu_odd hu1 hζ z ℓ hℓ hz_norm (dvd_zero (u ^ 2))
  obtain ⟨δd, hδd, kd, hkd, hδdk⟩ :=
    exists_alternating_root hu_odd hu1 hζ z ℓ hℓ hz_norm (dvd_mul_left (u ^ 2) 2)
  obtain ⟨δg, hδg, kg, hkg, hδgk⟩ :=
    exists_alternating_root hu_odd hu1 hζ z ℓ hℓ hz_norm (dvd_refl (u ^ 2))
  -- A maximal ideal above two.
  have hnt : Ideal.span ({((2 : ℕ) : cycloIntSubring ζ)} : Set (cycloIntSubring ζ)) ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one]
    exact nat_not_isUnit_of_isIntegral (isIntegral_mem_cycloIntSubring hn0 hζn) le_rfl
  obtain ⟨m₂, hm₂, hle⟩ := Ideal.exists_le_maximal _ hnt
  have hm₂p := hm₂.isPrime
  have h2 : (2 : cycloIntSubring ζ) ∈ m₂ := by
    have h := hle (Ideal.mem_span_singleton_self _)
    rwa [Nat.cast_ofNat] at h
  have hcoe2B : ((2 : cycloIntSubring ζ) : ℂ) = 2 := by
    rw [← Nat.cast_ofNat (R := cycloIntSubring ζ), Subring.coe_natCast]
    norm_num
  have hNm : ((u ^ 2 : ℕ) : cycloIntSubring ζ) ∉ m₂ := by
    intro hu2
    obtain ⟨q, hq⟩ := hu_odd.pow (n := 2)
    apply hm₂.ne_top
    rw [Ideal.eq_top_iff_one]
    have he : (1 : cycloIntSubring ζ) =
        ((u ^ 2 : ℕ) : cycloIntSubring ζ) - 2 * (q : cycloIntSubring ζ) := by
      rw [hq]
      push_cast
      ring
    rw [he]
    exact m₂.sub_mem hu2 (m₂.mul_mem_right _ h2)
  have hcm : ∀ k, (⟨halfValue ℓ ζ u k, halfValue_mem ℓ ζ u k⟩ : cycloIntSubring ζ) ∉ m₂ := by
    intro k hk
    apply hNm
    rw [Nat.cast_pow]
    exact Ideal.pow_mem_of_mem _ (natCast_mem_of_halfValue_mem hζ z ℓ hℓ hz_norm m₂ hk) 2
      (by norm_num)
  -- The auxiliary families `b` and `U`.
  have hιB : ζ ^ u ^ 2 ∈ cycloIntSubring ζ := pow_mem (mem_cycloIntSubring_self ζ) _
  have hι2 : (ζ ^ u ^ 2) ^ 2 = -1 := by
    have hsq : (ζ ^ (2 * u ^ 2)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * u ^ 2 * 2 = 4 * u ^ 2 by ring, hζn]
    have hne1 : ζ ^ (2 * u ^ 2) ≠ 1 := by
      intro h1
      have hdvd := (hζ.pow_eq_one_iff_dvd _).mp h1
      have hupos : 0 < u ^ 2 := pow_pos hu_odd.pos 2
      have hle' := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [← pow_mul, mul_comm]
    exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  have hLB : ∀ (S : Finset ℕ) (j : ℕ),
      lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) j ∈ cycloIntSubring ζ :=
    fun S j => lamPart_mem _ (fun x => intCast_mem _ _)
      (pow_mem (mem_cycloIntSubring_self ζ) _) j
  have hJB : ∀ S : Finset ℕ,
      (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0) ∈ cycloIntSubring ζ := by
    intro S
    split_ifs
    · exact natCast_mem _ _
    · exact zero_mem _
  have hbB : ∀ S : Finset ℕ,
      lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
        lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 +
        (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0) ∈ cycloIntSubring ζ :=
    fun S => add_mem (add_mem (hLB S 1) (hLB S 3)) (hJB S)
  have hUB : ∀ S : Finset ℕ,
      lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 +
        ζ ^ u ^ 2 * lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 ∈
          cycloIntSubring ζ :=
    fun S => add_mem (hLB S 2) (mul_mem hιB (hLB S 3))
  have hd : ∀ S ∈ u.primeFactors.powerset,
      halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S) -
        halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S) =
        -2 * (lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
          lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 +
          (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0)) := by
    intro S hS
    obtain ⟨hc', hd', -⟩ := halfValue_eq_lamPart hu_odd hζ ℓ (Finset.mem_powerset.mp hS)
    rw [hc', hd']
    ring
  have hg : ∀ S ∈ u.primeFactors.powerset,
      halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S) -
        halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S) =
        (ζ ^ u ^ 2 - 1) * (lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
          lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 +
          (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0)) -
        ((1 + ζ ^ u ^ 2) * (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0) +
          2 * (lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 +
            ζ ^ u ^ 2 * lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3)) := by
    intro S hS
    obtain ⟨hc', -, hg'⟩ := halfValue_eq_lamPart hu_odd hζ ℓ (Finset.mem_powerset.mp hS)
    rw [hc', hg']
    ring
  -- Congruences modulo the ideal above two.
  have hιB2 : (⟨ζ ^ u ^ 2, hιB⟩ : cycloIntSubring ζ) ^ 2 = -1 :=
    Subtype.ext (by rw [Subring.coe_pow, Subring.coe_neg, Subring.coe_one]; exact hι2)
  have h1ι : (1 : cycloIntSubring ζ) + ⟨ζ ^ u ^ 2, hιB⟩ ∈ m₂ := by
    apply hm₂p.mem_of_pow_mem 2
    have he : ((1 : cycloIntSubring ζ) + ⟨ζ ^ u ^ 2, hιB⟩) ^ 2 = 2 * ⟨ζ ^ u ^ 2, hιB⟩ := by
      linear_combination hιB2
    rw [he]
    exact m₂.mul_mem_right _ h2
  have hdc : ∀ S ∈ u.primeFactors.powerset,
      ((⟨halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
        cycloIntSubring ζ) - ⟨halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩)
        ∈ m₂ := by
    intro S hS
    have he : ((⟨halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
        cycloIntSubring ζ) -
          ⟨halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩) =
        -2 * ⟨_, hbB S⟩ := by
      refine Subtype.ext ?_
      rw [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_neg, hcoe2B]
      exact hd S hS
    rw [he]
    exact m₂.mul_mem_right _ (m₂.neg_mem h2)
  have hgc : ∀ S ∈ u.primeFactors.powerset,
      ((⟨halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
        cycloIntSubring ζ) - ⟨halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩)
        ∈ m₂ := by
    intro S hS
    have he : ((⟨halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩ :
        cycloIntSubring ζ) -
          ⟨halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S), halfValue_mem ℓ ζ u _⟩) =
        ((1 + ⟨ζ ^ u ^ 2, hιB⟩) - 2) * ⟨_, hbB S⟩ -
          ((1 + ⟨ζ ^ u ^ 2, hιB⟩) * ⟨_, hJB S⟩ + 2 * ⟨_, hUB S⟩) := by
      refine Subtype.ext ?_
      simp only [AddSubgroupClass.coe_sub, Subring.coe_mul, Subring.coe_add, Subring.coe_one,
        hcoe2B]
      rw [hg S hS]
      ring
    rw [he]
    exact m₂.sub_mem (m₂.mul_mem_right _ (m₂.sub_mem h1ι h2))
      (m₂.add_mem (m₂.mul_mem_right _ h1ι) (m₂.mul_mem_right _ h2))
  -- The alternating products agree, and the first-order terms give the contradiction.
  have hcross_d := alternating_eq_of_congr m₂ h2 u.primeFactors
    (fun S => halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S))
    (fun S => halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S))
    (fun S => halfValue_mem ℓ ζ u _) (fun S => halfValue_mem ℓ ζ u _) (fun S => hcm _) hdc
    δc δd hδc hδd hkc hδck hkd hδdk
  have hcross_g := alternating_eq_of_congr m₂ h2 u.primeFactors
    (fun S => halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S))
    (fun S => halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S))
    (fun S => halfValue_mem ℓ ζ u _) (fun S => halfValue_mem ℓ ζ u _) (fun S => hcm _) hgc
    δc δg hδc hδg hkc hδck hkg hδgk
  exact first_order_contradiction m₂ h2 hιB hι2 u.primeFactors hNm
    (fun S => halfValue ℓ ζ u (0 + sexp (4 * u ^ 2) S))
    (fun S => halfValue ℓ ζ u (2 * u ^ 2 + sexp (4 * u ^ 2) S))
    (fun S => halfValue ℓ ζ u (u ^ 2 + sexp (4 * u ^ 2) S))
    (fun S => lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 1 +
      lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3 +
      (if S = ∅ then ((u ^ 2 : ℕ) : ℂ) else 0))
    (fun S => lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 2 +
      ζ ^ u ^ 2 * lamPart (fun x => ((ℓ x : ℤ) : ℂ)) (ζ ^ sexp (4 * u ^ 2) S) 3)
    (fun S => halfValue_mem ℓ ζ u _) (fun S => halfValue_mem ℓ ζ u _)
    (fun S => halfValue_mem ℓ ζ u _) hbB hUB (fun S => hcm _) hd hg hcross_d hcross_g

end CirculantHadamardProof

/-! ## The circulant Hadamard theorem -/

/-- There is no real circulant Hadamard matrix of order `4 u²` with `u > 1` odd. -/
theorem not_existsRealCirculantHadamard_four_mul_sq {u : ℕ} (hu_odd : Odd u) (hu1 : 1 < u) :
    ¬ ExistsRealCirculantHadamard (4 * u ^ 2) := by
  intro hex
  have : NeZero (4 * u ^ 2) := ⟨Nat.mul_ne_zero (by norm_num) (pow_ne_zero 2 (by omega))⟩
  obtain ⟨z, hz_sign, hz_norm⟩ := CirculantHadamardProof.exists_sign_zmodConv_eq_scalar hex
  exact CirculantHadamardProof.no_circulant_sign_row hu_odd hu1 z hz_sign hz_norm

/-- **The circulant Hadamard theorem (Theorem 1.1).** For a positive integer `n`, a real
circulant Hadamard matrix of order `n` exists if and only if `n = 1` or `n = 4`. -/
theorem existsRealCirculantHadamard_iff (n : ℕ) (hn : 0 < n) :
    ExistsRealCirculantHadamard n ↔ n = 1 ∨ n = 4 := by
  constructor
  · intro hex
    by_cases hn1 : n = 1
    · exact Or.inl hn1
    · obtain ⟨u, hu_odd, hu1, rfl⟩ :=
        turyn_odd_sq_of_existsRealCirculantHadamard (by omega) hex
      by_cases hu : u = 1
      · subst hu
        exact Or.inr (by norm_num)
      · exact absurd hex (not_existsRealCirculantHadamard_four_mul_sq hu_odd (by omega))
  · rintro (rfl | rfl)
    · exact existsRealCirculantHadamard_one
    · exact existsRealCirculantHadamard_four

/-- **No real uniform mixing on circulants of order greater than four.** No circulant
`WeightedGraph (ZMod n)` of order `n > 4` admits real-valued instantaneous uniform mixing at any
time `τ`. -/
theorem not_real_uniformMixing_of_gt_four {n : ℕ} [NeZero n]
    (hn4 : 4 < n) (G : WeightedGraph (ZMod n)) (τ : ℝ)
    (hcirc : ∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u))
    (hreal : ∀ u v : ZMod n, (G.evolve τ u v).im = 0) :
    ¬ IsUniformMixing G τ := by
  intro hum
  have hex := existsRealCirculantHadamard_of_real_uniformMixing G τ hcirc hum hreal
  have h14 := (existsRealCirculantHadamard_iff n (by omega)).mp hex
  omega

/-! ## Barker sequences of even length -/

/-- A sign sequence whose nontrivial periodic autocorrelations vanish is the first row of a real
circulant Hadamard matrix. -/
theorem existsRealCirculantHadamard_of_periodicAutocorr_eq_zero {n : ℕ} [NeZero n]
    (a : Fin n → ℤ) (hsign : ∀ j, a j = 1 ∨ a j = -1)
    (hP : ∀ t, 1 ≤ t → t < n → CirculantHadamardAux.periodicAutocorr a t = 0) :
    ExistsRealCirculantHadamard n := by
  have hn : 0 < n := NeZero.pos n
  have hint : ∀ i k : Fin n,
      ∑ j : Fin n, a (j - i) * a (j - k) = if i = k then (n : ℤ) else 0 := by
    intro i k
    have hre : ∑ j : Fin n, a (j - i) * a (j - k) = ∑ m : Fin n, a m * a (m + (i - k)) := by
      rw [← Equiv.sum_comp (Equiv.addRight i) (fun j => a (j - i) * a (j - k))]
      refine Finset.sum_congr rfl fun m _ => ?_
      change a (m + i - i) * a (m + i - k) = a m * a (m + (i - k))
      rw [add_sub_cancel_right, add_sub_assoc]
    rw [hre]
    by_cases hik : i = k
    · subst hik
      have hsq : ∀ m : Fin n, a m * a (m + (i - i)) = 1 := fun m => by
        rw [sub_self, add_zero]
        rcases hsign m with h | h <;> rw [h] <;> norm_num
      rw [Finset.sum_congr rfl fun m _ => hsq m]
      simp
    · rw [ite_eq_right hik]
      have ht1 : 1 ≤ (i - k).val := by
        rcases Nat.eq_zero_or_pos (i - k).val with h0 | h
        · exact absurd (sub_eq_zero.mp (Fin.ext (h0.trans (Fin.val_zero n).symm))) hik
        · exact h
      have h0 := hP (i - k).val ht1 (i - k).isLt
      rw [CirculantHadamardAux.periodicAutocorr_eq_sum_fin hn] at h0
      refine Eq.trans ?_ h0
      refine Finset.sum_congr rfl fun m _ => ?_
      exact congrArg (fun w => a m * a w) (Fin.ext (Fin.val_add m (i - k)))
  refine ⟨fun i j => (a (j - i) : ℝ), ⟨fun k => (a k : ℝ), fun _ _ => rfl⟩,
    ⟨fun i j => ?_, ?_⟩⟩
  · rcases hsign (j - i) with h | h
    · left; show (a (j - i) : ℝ) = 1; simp [h]
    · right; show (a (j - i) : ℝ) = -1; simp [h]
  · ext i k
    show (∑ j : Fin n, (a (j - i) : ℝ) * (a (j - k) : ℝ)) =
      (n : ℝ) * if i = k then 1 else 0
    have hcast := congrArg (Int.cast : ℤ → ℝ) (hint i k)
    push_cast at hcast
    rw [hcast]
    split_ifs <;> ring

/-- **No Barker sequence of even length greater than four** (Corollary 1.2, even case). A sign
sequence of even length `n > 4` is not a Barker sequence. -/
theorem not_isBarker_of_even_of_four_lt {n : ℕ} (heven : Even n) (hn : 4 < n) (a : Fin n → ℤ)
    (hsign : ∀ j, a j = 1 ∨ a j = -1) : ¬ CirculantHadamardAux.IsBarker a := by
  intro hB
  have : NeZero n := ⟨by omega⟩
  obtain ⟨-, hP⟩ :=
    CirculantHadamardAux.periodicAutocorr_eq_zero_of_isBarker a hsign heven (by omega) hB
  have h14 := (existsRealCirculantHadamard_iff n (by omega)).mp
    (existsRealCirculantHadamard_of_periodicAutocorr_eq_zero a hsign hP)
  omega

/-- A sign Barker sequence of length `2` exists: `[+1, +1]`. -/
theorem exists_isBarker_two :
    ∃ a : Fin 2 → ℤ, (∀ j, a j = 1 ∨ a j = -1) ∧ CirculantHadamardAux.IsBarker a :=
  ⟨_, CirculantHadamardAux.barkerSeq2_sign, CirculantHadamardAux.isBarker_two⟩

/-- A sign Barker sequence of length `4` exists: `[+1, +1, +1, -1]`. -/
theorem exists_isBarker_four :
    ∃ a : Fin 4 → ℤ, (∀ j, a j = 1 ∨ a j = -1) ∧ CirculantHadamardAux.IsBarker a :=
  ⟨_, CirculantHadamardAux.barkerSeq4_sign, CirculantHadamardAux.isBarker_four⟩

/-- **Even-length Barker sequence classification.** For even `n > 0`, a sign Barker sequence of
length `n` exists if and only if `n = 2` or `n = 4`. -/
theorem existsEvenBarker_iff {n : ℕ} (hn : 0 < n) (heven : Even n) :
    (∃ a : Fin n → ℤ, (∀ j, a j = 1 ∨ a j = -1) ∧ CirculantHadamardAux.IsBarker a) ↔
      n = 2 ∨ n = 4 := by
  constructor
  · intro ⟨a, hsign, hB⟩
    by_contra h
    push Not at h
    obtain ⟨h2, h4⟩ := h
    have h5 : 4 < n := by obtain ⟨k, rfl⟩ := heven; omega
    exact not_isBarker_of_even_of_four_lt heven h5 a hsign hB
  · rintro (rfl | rfl)
    · exact exists_isBarker_two
    · exact exists_isBarker_four

end Graphplay
