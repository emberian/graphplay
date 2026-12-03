/-
# Graphplay.PST.CirculantHadamardAlternating

**Alternating character products (§3 of "The circulant Hadamard conjecture").**

Let `B = ℤ[ζ]` for a root of unity `ζ`.

* `resOne_zmodAt_ratio`: the local comparison (3.4).  For a group-ring element `h` on `ZMod n`
  with coefficients in `ℤ[η] ⊆ B` and `h h* = p^e N'`, where `p^e ∣ n`, `e ≥ 1`, `p ∤ N'` and
  `η` has order prime to `p`, the ratio `h(θ ρ) / h(θ)` of two character values differing by a
  primitive `p`-th root `ρ` is a unit of residue one in the localization of `B` at every maximal
  ideal containing `p`.  This is Lemma 3.1 applied to the partial evaluation of `h` and its
  conjugate.
* `alternating_product_root_of_unity`: Proposition 3.4.  For a family `x_S ∈ B` indexed by the
  subsets `S` of a nonempty finite set `I`, with constant norm `x_S conj(x_S) = N`, such that at
  every maximal ideal of `B` either all `x_S` are units or all ratios `x_{S ∪ {p}} / x_S` in one
  direction `p ∈ I` have residue one, the alternating product `Δ = ∏_S x_S ^ ((-1)^|S|)` belongs
  to `B`, is a root of unity (Kronecker), and has residue one at every maximal ideal of the second
  kind.
-/

import Graphplay.PST.CirculantHadamardCompare
import Graphplay.PST.CirculantHadamardAux

open scoped BigOperators Polynomial

namespace Graphplay

namespace CirculantHadamardProof

/-! ## The cyclotomic ring `ℤ[ζ]` -/

theorem cycloIntSubring_eq_closure (ζ : ℂ) : cycloIntSubring ζ = Subring.closure {ζ} := by
  unfold cycloIntSubring
  rw [Algebra.adjoin_int]
  exact Subring.ext fun x => Iff.rfl

theorem cycloIntSubring_le {η : ℂ} {R : Subring ℂ} (h : η ∈ R) : cycloIntSubring η ≤ R := by
  rw [cycloIntSubring_eq_closure]
  exact Subring.closure_le.mpr (Set.singleton_subset_iff.mpr h)

/-- `ℤ[ζ]` is stable under complex conjugation. -/
theorem star_mem_cycloIntSubring {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1) {z : ℂ}
    (hz : z ∈ cycloIntSubring ζ) : star z ∈ cycloIntSubring ζ := by
  have hle : cycloIntSubring ζ ≤ (cycloIntSubring ζ).comap (starRingEnd ℂ) := by
    apply cycloIntSubring_le
    rw [Subring.mem_comap]
    change star ζ ∈ cycloIntSubring ζ
    rw [star_eq_pow_pred_of_pow_eq_one hM hζ]
    exact pow_mem (mem_cycloIntSubring_self ζ) _
  exact hle hz

/-- Ring homomorphisms out of `ℤ[ζ]` are determined by the image of `ζ`. -/
theorem ringHom_ext_cycloIntSubring {ζ : ℂ} {f g : cycloIntSubring ζ →+* ℂ}
    (h : f ⟨ζ, mem_cycloIntSubring_self ζ⟩ = g ⟨ζ, mem_cycloIntSubring_self ζ⟩) : f = g := by
  ext x
  obtain ⟨P, rfl⟩ := exists_aeval_eq_cycloIntSubring x
  have hc : f.comp (algebraMap ℤ (cycloIntSubring ζ)) = g.comp (algebraMap ℤ (cycloIntSubring ζ)) :=
    RingHom.ext_int _ _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, h, hc]

/-- Every ring homomorphism `ℤ[ζ] → ℂ` commutes with complex conjugation. -/
theorem map_star_cycloIntSubring {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    (σ : cycloIntSubring ζ →+* ℂ) (a : cycloIntSubring ζ)
    (ha : star (a : ℂ) ∈ cycloIntSubring ζ) : σ ⟨star (a : ℂ), ha⟩ = star (σ a) := by
  let conjB : cycloIntSubring ζ →+* cycloIntSubring ζ :=
    (starRingEnd ℂ).restrict _ _ fun x hx => star_mem_cycloIntSubring hM hζ hx
  have hfg : σ.comp conjB = (starRingEnd ℂ).comp σ := by
    apply ringHom_ext_cycloIntSubring
    change σ (conjB ⟨ζ, mem_cycloIntSubring_self ζ⟩) = star (σ ⟨ζ, mem_cycloIntSubring_self ζ⟩)
    have h1 : conjB ⟨ζ, mem_cycloIntSubring_self ζ⟩ =
        (⟨ζ, mem_cycloIntSubring_self ζ⟩ : cycloIntSubring ζ) ^ (M - 1) :=
      Subtype.ext (by
        rw [Subring.coe_pow]
        exact star_eq_pow_pred_of_pow_eq_one hM hζ)
    have h2 : (σ ⟨ζ, mem_cycloIntSubring_self ζ⟩) ^ M = 1 := by
      have h3 : (⟨ζ, mem_cycloIntSubring_self ζ⟩ : cycloIntSubring ζ) ^ M = 1 :=
        Subtype.ext (by rw [Subring.coe_pow, Subring.coe_one]; exact hζ)
      rw [← map_pow, h3, map_one]
    rw [h1, map_pow, star_eq_pow_pred_of_pow_eq_one hM h2]
  exact RingHom.congr_fun hfg a

/-- An element of `ℤ[ζ]` of norm `a conj(a) = N` has absolute value `√N` under every ring
homomorphism `ℤ[ζ] → ℂ`. -/
theorem norm_map_of_mul_star {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    (σ : cycloIntSubring ζ →+* ℂ) (a : cycloIntSubring ζ) {N : ℕ}
    (h : (a : ℂ) * star (a : ℂ) = N) : ‖σ a‖ = Real.sqrt N := by
  have hmem := star_mem_cycloIntSubring hM hζ a.2
  have h1 : a * ⟨star (a : ℂ), hmem⟩ = (N : cycloIntSubring ζ) :=
    Subtype.ext (by rw [Subring.coe_mul, Subring.coe_natCast]; exact h)
  have h2 := congrArg σ h1
  rw [map_mul, map_natCast, map_star_cycloIntSubring hM hζ σ a hmem] at h2
  have h3 : ((‖σ a‖ : ℝ) : ℂ) ^ 2 = (N : ℂ) := (RCLike.mul_conj (σ a)).symm.trans h2
  have h4 : ‖σ a‖ ^ 2 = (N : ℝ) := by exact_mod_cast h3
  rw [← h4, Real.sqrt_sq (norm_nonneg _)]

/-- `ℤ[ζ]` is integral over each of its subrings `ℤ[η]`. -/
theorem inclusion_isIntegral {ζ η : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    (hle : cycloIntSubring η ≤ cycloIntSubring ζ) : (Subring.inclusion hle).IsIntegral := by
  intro x
  obtain ⟨P, hPm, hP⟩ := isIntegral_mem_cycloIntSubring hM hζ x
  refine ⟨P.map (Int.castRingHom (cycloIntSubring η)), hPm.map _, Subtype.ext ?_⟩
  have h := Polynomial.hom_eval₂ (P.map (Int.castRingHom (cycloIntSubring η)))
    (Subring.inclusion hle) (cycloIntSubring ζ).subtype x
  have hc : ((cycloIntSubring ζ).subtype.comp (Subring.inclusion hle)).comp
      (Int.castRingHom (cycloIntSubring η)) = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine h.trans ?_
  rw [Polynomial.eval₂_map, hc]
  exact hP

/-- **Kronecker's criterion** in `ℤ[ζ]`: a quotient `a / b` of elements of `ℤ[ζ]` which is an
algebraic integer and satisfies `‖σ a‖ = ‖σ b‖` for every ring homomorphism `σ : ℤ[ζ] → ℂ` is a
root of unity. -/
theorem exists_pow_eq_one_of_div_cycloIntSubring {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    (a b : cycloIntSubring ζ) (hb : (b : ℂ) ≠ 0) (hint : IsIntegral ℤ ((a : ℂ) / (b : ℂ)))
    (hnorm : ∀ σ : cycloIntSubring ζ →+* ℂ, ‖σ a‖ = ‖σ b‖) :
    ∃ n : ℕ, 0 < n ∧ ((a : ℂ) / (b : ℂ)) ^ n = 1 := by
  have key := @CirculantHadamardAux.exists_pow_eq_one_of_div_closure_singleton ζ M hM hζ
  rw [← cycloIntSubring_eq_closure ζ] at key
  exact key a b hb hint hnorm

/-! ## Units of residue one in a localization -/

/-- `z ∈ Frac B` is a unit of the localization `B_m` with residue one: `z = a / s` with
`a, s ∈ B`, `s ∉ m` and `a ≡ s (mod m)`. -/
def ResOne (B : Subring ℂ) (m : Ideal B) (z : ℂ) : Prop :=
  ∃ a s : B, s ∉ m ∧ a - s ∈ m ∧ z * (s : ℂ) = (a : ℂ)

namespace ResOne

variable {B : Subring ℂ} {m : Ideal B}

theorem one (hm : m ≠ ⊤) : ResOne B m 1 :=
  ⟨1, 1, (Ideal.ne_top_iff_one m).mp hm, by rw [sub_self]; exact m.zero_mem, by simp⟩

theorem mul [hm : m.IsPrime] {z w : ℂ} (hz : ResOne B m z) (hw : ResOne B m w) :
    ResOne B m (z * w) := by
  obtain ⟨a, s, hs, has, hz⟩ := hz
  obtain ⟨a', s', hs', has', hw⟩ := hw
  refine ⟨a * a', s * s', fun h => (hm.mul_mem_iff_mem_or_mem.mp h).elim hs hs', ?_, ?_⟩
  · have he : a * a' - s * s' = a * (a' - s') + (a - s) * s' := by ring
    rw [he]
    exact m.add_mem (m.mul_mem_left _ has') (m.mul_mem_right _ has)
  · rw [Subring.coe_mul, Subring.coe_mul, ← hz, ← hw]
    ring

theorem inv {z : ℂ} (hz : ResOne B m z) : ResOne B m z⁻¹ := by
  obtain ⟨a, s, hs, has, hz⟩ := hz
  have ha : a ∉ m := fun ha => hs (by
    have h := m.sub_mem ha has
    rwa [sub_sub_cancel] at h)
  have ha0 : (a : ℂ) ≠ 0 := denom_ne_zero_of_notMem ha
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hz
    exact ha0 hz.symm
  refine ⟨s, a, ha, ?_, ?_⟩
  · have he : s - a = -(a - s) := by ring
    rw [he]
    exact m.neg_mem has
  · rw [← hz, inv_mul_cancel_left₀ hz0]

theorem prod [hm : m.IsPrime] {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ s, ResOne B m (f i)) : ResOne B m (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact one hm.ne_top
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem zpow_neg_one_pow {z : ℂ} (hz : ResOne B m z) (k : ℕ) :
    ResOne B m (z ^ ((-1 : ℤ) ^ k)) := by
  rcases neg_one_pow_eq_or ℤ k with h | h
  · rw [h, zpow_one]
    exact hz
  · rw [h, zpow_neg_one]
    exact hz.inv

/-- An element of `B` which is a unit of residue one in `B_m` is congruent to `1` modulo `m`. -/
theorem sub_one_mem [hm : m.IsPrime] {b : B} (h : ResOne B m (b : ℂ)) : b - 1 ∈ m := by
  obtain ⟨a, s, hs, has, hz⟩ := h
  have hbs : b * s = a := Subtype.ext (by rw [Subring.coe_mul]; exact hz)
  have hmem : (b - 1) * s ∈ m := by
    have he : (b - 1) * s = a - s := by rw [sub_mul, one_mul, hbs]
    rw [he]
    exact has
  exact (hm.mul_mem_iff_mem_or_mem.mp hmem).resolve_right hs

end ResOne

/-! ## The local comparison in `ℤ[ζ]` -/

/-- A root of unity of prime order `p` is congruent to `1` modulo every prime ideal containing
`p`. -/
theorem sub_one_mem_of_pow_prime_eq_one {B : Type*} [CommRing B] {p : ℕ} (hp : p.Prime)
    (m : Ideal B) [hm : m.IsMaximal] (hpm : (p : B) ∈ m) {r : B} (hr : r ^ p = 1) :
    r - 1 ∈ m := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : Field (B ⧸ m) := Ideal.Quotient.field m
  have hchar : CharP (B ⧸ m) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    have h : Ideal.Quotient.mk m (p : B) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpm
    rwa [map_natCast] at h)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
  have hpow : (Ideal.Quotient.mk m r - 1) ^ p = 0 := by
    rw [sub_pow_char, one_pow, ← map_pow, hr, map_one, sub_self]
  exact (pow_eq_zero_iff hp.ne_zero).mp hpow

/-- The localization of `ℤ[η]` at the contraction of `m` and its extension by `ρ ∈ B` lie in the
localization of `B` at `m`. -/
theorem adjoinSubring_le_localSubring {B A₀ : Subring ℂ} (hle : A₀ ≤ B) (m : Ideal B)
    [hm : m.IsPrime] (m₀ : Ideal A₀) [hm₀ : m₀.IsPrime]
    (hm₀m : ∀ s : A₀, s ∉ m₀ → Subring.inclusion hle s ∉ m) {ρ : ℂ} (hρ : ρ ∈ B) :
    adjoinSubring (localSubring A₀ m₀) ρ ≤ localSubring B m := by
  have hA : localSubring A₀ m₀ ≤ localSubring B m := by
    rintro z ⟨a, s, hs, rfl⟩
    exact ⟨Subring.inclusion hle a, Subring.inclusion hle s, hm₀m s hs, rfl⟩
  intro z hz
  have hz' : z ∈ Algebra.adjoin (localSubring A₀ m₀) ({ρ} : Set ℂ) := hz
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
  obtain ⟨P, hP⟩ := hz'
  have hP' : Polynomial.aeval ρ P = z := hP
  rw [← hP', aeval_eq_sum_fin ρ (Nat.lt_succ_self P.natDegree)]
  exact sum_mem fun j _ => mul_mem (hA (P.coeff j).2) (pow_mem (le_localSubring B m hρ) _)

/-- **The local comparison (3.4).** Let `B = ℤ[ζ]`, `p` a prime, `m` a maximal ideal of `B`
containing `p`, and `η ∈ B` a primitive `L`-th root of unity with `p ∤ L`.  Let `h` be an element
of the group ring of `ZMod n` with coefficients in `ℤ[η]` and `h h* = p^e N'`, where `p^e ∣ n`,
`e ≥ 1` and `p ∤ N'`.  For a character value `θ ∈ ℤ[η]` and a primitive `p`-th root `ρ ∈ B`, the
ratio `h(θ ρ) / h(θ)` is a unit of residue one in `B_m`. -/
theorem resOne_zmodAt_ratio {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    {p L : ℕ} [NeZero p] (hp : p.Prime) (hL : 0 < L) (hpL : ¬ p ∣ L) {η : ℂ}
    (hη : IsPrimitiveRoot η L) (hηB : η ∈ cycloIntSubring ζ)
    (m : Ideal (cycloIntSubring ζ)) [hm : m.IsMaximal] (hpm : (p : cycloIntSubring ζ) ∈ m)
    {ρ : ℂ} (hρ : IsPrimitiveRoot ρ p) (hρB : ρ ∈ cycloIntSubring ζ)
    {n e N' : ℕ} [NeZero n] (he : 1 ≤ e) (hdiv : p ^ e ∣ n) (hN' : ¬ p ∣ N')
    (h : ZMod n → ℂ) (hh : ∀ x, h x ∈ cycloIntSubring η)
    (hnorm : zmodConv h (zmodStar h) = zmodScalar ((p : ℂ) ^ e * N'))
    {θ : ℂ} (hθ : θ ∈ cycloIntSubring η) (hθn : θ ^ n = 1) :
    zmodAt h θ ≠ 0 ∧ ResOne (cycloIntSubring ζ) m (zmodAt h (θ * ρ) / zmodAt h θ) := by
  have hle : cycloIntSubring η ≤ cycloIntSubring ζ := cycloIntSubring_le hηB
  have hmax₀ : (m.comap (Subring.inclusion hle)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal _ (inclusion_isIntegral hM hζ hle) m
  have hp_mem₀ : (p : cycloIntSubring η) ∈ m.comap (Subring.inclusion hle) := by
    rw [Ideal.mem_comap, map_natCast]
    exact hpm
  -- The partial evaluation `F` of `h` and its conjugate `K`.
  have hG : ∀ x, h x * zmodChar θ x ∈ cycloIntSubring η := fun x =>
    mul_mem (hh x) (pow_mem hθ _)
  have hF₀ : ∀ y, zmodProj hdiv (fun x => h x * zmodChar θ x) y ∈ cycloIntSubring η :=
    zmodProj_mem_subring hdiv _ hG
  have hK₀ : ∀ y, zmodStar (zmodProj hdiv (fun x => h x * zmodChar θ x)) y ∈ cycloIntSubring η :=
    fun y => star_mem_cycloIntSubring hL hη.pow_eq_one (hF₀ _)
  have hFK : zmodConv (zmodProj hdiv (fun x => h x * zmodChar θ x))
      (zmodStar (zmodProj hdiv (fun x => h x * zmodChar θ x))) =
        zmodScalar ((p : ℂ) ^ e * N') := by
    rw [← zmodProj_star, ← zmodProj_conv, zmodStar_twist h (zmodChar_neg hθn),
      zmodConv_twist h (zmodStar h) (zmodChar_add hθn), hnorm,
      zmodScalar_twist _ (zmodChar_zero θ), zmodProj_scalar]
  -- `N'` is a unit of the localization.
  have hN'm : (N' : cycloIntSubring η) ∉ m.comap (Subring.inclusion hle) := by
    intro hmem
    have hcop : Nat.Coprime N' p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hN').symm
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have h1 : (u : cycloIntSubring η) * (N' : cycloIntSubring η) +
        (v : cycloIntSubring η) * (p : cycloIntSubring η) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → cycloIntSubring η) huv
    exact hmax₀.ne_top ((Ideal.eq_top_iff_one _).mpr
      (h1 ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hmem) (Ideal.mul_mem_left _ _ hp_mem₀)))
  have hN'0 : (N' : ℂ) ≠ 0 := by
    have h0 := denom_ne_zero_of_notMem hN'm
    rwa [Subring.coe_natCast] at h0
  have hb : (N' : ℂ) ∈ localSubring (cycloIntSubring η) (m.comap (Subring.inclusion hle)) :=
    natCast_mem _ N'
  have hb_unit : ∃ b' ∈ localSubring (cycloIntSubring η) (m.comap (Subring.inclusion hle)),
      (N' : ℂ) * b' = 1 :=
    ⟨1 / (N' : ℂ), ⟨1, N', hN'm, by rw [Subring.coe_one, Subring.coe_natCast]⟩,
      mul_one_div_cancel hN'0⟩
  obtain ⟨⟨hF1, w, hw, hFw⟩, -⟩ := character_comparison hp hL hpL hη hρ
    (m.comap (Subring.inclusion hle)) hp_mem₀ hb hb_unit e he _ _
    (fun y => le_localSubring _ _ (hF₀ y)) (fun y => le_localSubring _ _ (hK₀ y)) hFK
  have hρe : ρ ^ (p ^ e) = 1 := (hρ.pow_eq_one_iff_dvd _).mpr (dvd_pow_self p (by omega))
  rw [zmodAt_proj hdiv _ (one_pow _), zmodAt_twist, mul_one] at hF1 hFw
  rw [zmodAt_proj hdiv _ hρe, zmodAt_twist] at hFw
  -- Transport to the localization of `B` at `m`.
  have hwB : w ∈ localSubring (cycloIntSubring ζ) m :=
    adjoinSubring_le_localSubring hle m (m.comap (Subring.inclusion hle))
      (fun s hs => hs) hρB hw
  obtain ⟨a, s, hs, hwas⟩ := hwB
  have hs0 : (s : ℂ) ≠ 0 := denom_ne_zero_of_notMem hs
  have hρm : (⟨ρ, hρB⟩ : cycloIntSubring ζ) - 1 ∈ m :=
    sub_one_mem_of_pow_prime_eq_one hp m hpm
      (Subtype.ext (by rw [Subring.coe_pow, Subring.coe_one]; exact hρ.pow_eq_one))
  refine ⟨hF1, s + (⟨ρ, hρB⟩ - 1) * a, s, hs, ?_, ?_⟩
  · have he' : s + ((⟨ρ, hρB⟩ : cycloIntSubring ζ) - 1) * a - s = (⟨ρ, hρB⟩ - 1) * a := by ring
    rw [he']
    exact m.mul_mem_right _ hρm
  · rw [hFw, mul_div_cancel_left₀ _ hF1, hwas, Subring.coe_add, Subring.coe_mul,
      AddSubgroupClass.coe_sub, Subring.coe_one]
    calc (1 + (ρ - 1) * ((a : ℂ) / (s : ℂ))) * (s : ℂ)
        = (s : ℂ) + (ρ - 1) * ((a : ℂ) / (s : ℂ) * (s : ℂ)) := by ring
      _ = (s : ℂ) + (ρ - 1) * (a : ℂ) := by rw [div_mul_cancel₀ _ hs0]

/-! ## Alternating products -/

/-- The alternating product splits into the even subsets over the odd subsets. -/
theorem altProd_mul (I : Finset ℕ) (x : Finset ℕ → ℂ) (hx : ∀ S ∈ I.powerset, x S ≠ 0) :
    (∏ S ∈ I.powerset, x S ^ ((-1 : ℤ) ^ S.card)) *
        ∏ S ∈ I.powerset with ¬ Even S.card, x S =
      ∏ S ∈ I.powerset with Even S.card, x S := by
  rw [← Finset.prod_filter_mul_prod_filter_not I.powerset (fun S => Even S.card)
    (fun S => x S ^ ((-1 : ℤ) ^ S.card))]
  have h1 : ∏ S ∈ I.powerset with Even S.card, x S ^ ((-1 : ℤ) ^ S.card) =
      ∏ S ∈ I.powerset with Even S.card, x S :=
    Finset.prod_congr rfl fun S hS => by
      rw [(Finset.mem_filter.mp hS).2.neg_one_pow, zpow_one]
  have h2 : ∏ S ∈ I.powerset with ¬ Even S.card, x S ^ ((-1 : ℤ) ^ S.card) =
      (∏ S ∈ I.powerset with ¬ Even S.card, x S)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun S hS => by
      rw [(Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2).neg_one_pow, zpow_neg_one]
  rw [h1, h2, mul_assoc, inv_mul_cancel₀, mul_one]
  exact Finset.prod_ne_zero_iff.mpr fun S hS => hx S (Finset.mem_filter.mp hS).1

/-- Pairing `S` with `S ∪ {p}`: identity (3.5). -/
theorem altProd_pair {I : Finset ℕ} {p : ℕ} (hp : p ∈ I) (x : Finset ℕ → ℂ) :
    ∏ S ∈ I.powerset, x S ^ ((-1 : ℤ) ^ S.card) =
      ∏ S ∈ (I.erase p).powerset, (x S / x (insert p S)) ^ ((-1 : ℤ) ^ S.card) := by
  conv_lhs => rw [← Finset.insert_erase hp]
  rw [Finset.prod_powerset_insert (Finset.notMem_erase p I), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun S hS => ?_
  have hpS : p ∉ S := fun h => Finset.notMem_erase p I (Finset.mem_powerset.mp hS h)
  rw [Finset.card_insert_of_notMem hpS, pow_succ, mul_neg_one, zpow_neg, div_zpow,
    div_eq_mul_inv]

/-- A nonempty finite set has as many subsets of even as of odd cardinality. -/
theorem card_even_powerset_eq_card_odd {I : Finset ℕ} (hI : I.Nonempty) :
    (I.powerset.filter fun S => Even S.card).card =
      (I.powerset.filter fun S => ¬ Even S.card).card := by
  have h := Finset.sum_powerset_neg_one_pow_card_of_nonempty hI
  rw [← Finset.sum_filter_add_sum_filter_not I.powerset (fun S => Even S.card)] at h
  have he : ∑ S ∈ I.powerset with Even S.card, (-1 : ℤ) ^ S.card =
      ∑ S ∈ I.powerset with Even S.card, (1 : ℤ) :=
    Finset.sum_congr rfl fun S hS => (Finset.mem_filter.mp hS).2.neg_one_pow
  have ho : ∑ S ∈ I.powerset with ¬ Even S.card, (-1 : ℤ) ^ S.card =
      ∑ S ∈ I.powerset with ¬ Even S.card, (-1 : ℤ) :=
    Finset.sum_congr rfl fun S hS =>
      (Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hS).2).neg_one_pow
  rw [he, ho] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg] at h
  omega

/-- **Proposition 3.4 (alternating character products).** Let `B = ℤ[ζ]` for a root of unity
`ζ`, let `I` be a nonempty finite set and `x_S ∈ B`, `S ⊆ I`, a family of constant norm
`x_S conj(x_S) = N > 0`.  Suppose that at every maximal ideal `m` of `B` either no `x_S` lies in
`m`, or there is a direction `p ∈ I` in which every ratio `x_{S ∪ {p}} / x_S`, `p ∉ S`, is a unit
of residue one in `B_m`.  Then the alternating product `Δ = ∏_{S ⊆ I} x_S ^ ((-1)^|S|)` belongs
to `B` and is a root of unity, and `Δ ≡ 1 (mod m)` at every maximal ideal `m` admitting such a
direction. -/
theorem alternating_product_root_of_unity {ζ : ℂ} {M : ℕ} (hM : 0 < M) (hζ : ζ ^ M = 1)
    {I : Finset ℕ} (hI : I.Nonempty) (x : Finset ℕ → cycloIntSubring ζ) {N : ℕ} (hN : 0 < N)
    (hnorm : ∀ S ∈ I.powerset, (x S : ℂ) * star (x S : ℂ) = N)
    (hloc : ∀ m : Ideal (cycloIntSubring ζ), m.IsMaximal →
      (∀ S ∈ I.powerset, x S ∉ m) ∨
      ∃ p ∈ I, ∀ S ∈ (I.erase p).powerset,
        ResOne (cycloIntSubring ζ) m ((x (insert p S) : ℂ) / (x S : ℂ))) :
    ∃ δ : cycloIntSubring ζ,
      (δ : ℂ) = ∏ S ∈ I.powerset, (x S : ℂ) ^ ((-1 : ℤ) ^ S.card) ∧
      (∃ k : ℕ, 0 < k ∧ δ ^ k = 1) ∧
      ∀ m : Ideal (cycloIntSubring ζ), m.IsMaximal → ∀ p ∈ I,
        (∀ S ∈ (I.erase p).powerset,
          ResOne (cycloIntSubring ζ) m ((x (insert p S) : ℂ) / (x S : ℂ))) →
        δ - 1 ∈ m := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hx0 : ∀ S ∈ I.powerset, (x S : ℂ) ≠ 0 := fun S hS h0 =>
    hNC (by rw [← hnorm S hS, h0, zero_mul])
  have hres : ∀ m : Ideal (cycloIntSubring ζ), m.IsMaximal → ∀ p ∈ I,
      (∀ S ∈ (I.erase p).powerset,
        ResOne (cycloIntSubring ζ) m ((x (insert p S) : ℂ) / (x S : ℂ))) →
      ResOne (cycloIntSubring ζ) m (∏ S ∈ I.powerset, (x S : ℂ) ^ ((-1 : ℤ) ^ S.card)) := by
    intro m hm p hp h
    have := hm.isPrime
    rw [altProd_pair hp]
    refine ResOne.prod _ _ fun S hS => ?_
    have h1 := (h S hS).inv
    rw [inv_div] at h1
    exact h1.zpow_neg_one_pow S.card
  have hsplit := altProd_mul I (fun S => (x S : ℂ)) hx0
  have hcoe : ∀ T : Finset (Finset ℕ),
      ((∏ S ∈ T, x S : cycloIntSubring ζ) : ℂ) = ∏ S ∈ T, (x S : ℂ) :=
    fun T => map_prod (cycloIntSubring ζ).subtype x T
  have hmem : (∏ S ∈ I.powerset, (x S : ℂ) ^ ((-1 : ℤ) ^ S.card)) ∈ cycloIntSubring ζ := by
    refine CirculantHadamardAux.mem_subring_of_forall_isMaximal _ _ fun m hm => ?_
    rcases hloc m hm with h | ⟨p, hp, h⟩
    · refine ⟨∏ S ∈ I.powerset with Even S.card, x S,
        ∏ S ∈ I.powerset with ¬ Even S.card, x S, ?_, ?_⟩
      · have := hm.isPrime
        rw [Ideal.IsPrime.prod_mem_iff]
        rintro ⟨S, hS, hSm⟩
        exact h S (Finset.mem_filter.mp hS).1 hSm
      · rw [hcoe, hcoe]
        exact hsplit
    · obtain ⟨a, s, hs, -, hz⟩ := hres m hm p hp h
      exact ⟨a, s, hs, hz⟩
  have hQ0 : ((∏ S ∈ I.powerset with ¬ Even S.card, x S : cycloIntSubring ζ) : ℂ) ≠ 0 := by
    rw [hcoe]
    exact Finset.prod_ne_zero_iff.mpr fun S hS => hx0 S (Finset.mem_filter.mp hS).1
  have hΔ : ∏ S ∈ I.powerset, (x S : ℂ) ^ ((-1 : ℤ) ^ S.card) =
      ((∏ S ∈ I.powerset with Even S.card, x S : cycloIntSubring ζ) : ℂ) /
        ((∏ S ∈ I.powerset with ¬ Even S.card, x S : cycloIntSubring ζ) : ℂ) := by
    rw [eq_div_iff hQ0, hcoe, hcoe]
    exact hsplit
  have hprodnorm : ∀ (σ : cycloIntSubring ζ →+* ℂ) (T : Finset (Finset ℕ)), T ⊆ I.powerset →
      ‖σ (∏ S ∈ T, x S)‖ = Real.sqrt N ^ T.card := by
    intro σ T hT
    rw [map_prod, norm_prod]
    exact (Finset.prod_congr rfl fun S hS =>
      norm_map_of_mul_star hM hζ σ (x S) (hnorm S (hT hS))).trans (Finset.prod_const _)
  obtain ⟨k, hk, hkpow⟩ := exists_pow_eq_one_of_div_cycloIntSubring hM hζ
    (∏ S ∈ I.powerset with Even S.card, x S) (∏ S ∈ I.powerset with ¬ Even S.card, x S) hQ0
    (by rw [← hΔ]; exact isIntegral_mem_cycloIntSubring hM hζ ⟨_, hmem⟩)
    (fun σ => by
      rw [hprodnorm σ _ (Finset.filter_subset _ _), hprodnorm σ _ (Finset.filter_subset _ _),
        card_even_powerset_eq_card_odd hI])
  refine ⟨⟨_, hmem⟩, rfl, ⟨k, hk, Subtype.ext ?_⟩, ?_⟩
  · rw [Subring.coe_pow, Subring.coe_one]
    change (∏ S ∈ I.powerset, (x S : ℂ) ^ ((-1 : ℤ) ^ S.card)) ^ k = 1
    rw [hΔ]
    exact hkpow
  · intro m hm p hp h
    have := hm.isPrime
    exact ResOne.sub_one_mem (b := ⟨_, hmem⟩) (hres m hm p hp h)

end CirculantHadamardProof

end Graphplay
