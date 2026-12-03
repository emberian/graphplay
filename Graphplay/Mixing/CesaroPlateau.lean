/-
# Graphplay.Mixing.CesaroPlateau

**Uniform spectral-gap Cesàro rates and the two-timescale metastable plateau.**

For a continuous-time quantum walk `U(t) = exp(-itA)` the time-averaged mixing
matrix converges to Godsil's average mixing matrix `M̂ = ∑_λ E_λ ∘ E_λ`.  This
module makes the rate uniform in the vertex pair and in the size of the graph,
and transports it through an approximate intertwiner.

1. **Uniform rates.**  Since `∑_λ |(E_λ)_{uv}| ≤ 1` (Cauchy–Schwarz on
   `(E_λ)_{uv} = ⟨E_λ e_u, E_λ e_v⟩` and `∑_λ (E_λ)_{uu} = 1`),
   * `|T⁻¹ ∫₀ᵀ M(t)_{uv} dt - M̂_{uv}| ≤ 2 / (T · Δ)` with
     `Δ = min_{λ ≠ μ} |λ - μ|` (`spectralGap`), and
   * `|K⁻¹ ∑_{k<K} M(kΔt)_{uv} - M̂_{uv}| ≤ 2 / (K · γ)` with
     `γ = min_{λ ≠ μ} |e^{-iΔt(λ-μ)} - 1|` (`phaseGap`).
2. **Nyquist condition.**  `0 < |Δt|` and `|Δt| · (λ_max - λ_min) < 2π` make the
   step `Δt` non-resonant.
3. **Hermitian matrices.**  The discrete Cesàro bound holds for an arbitrary
   Hermitian matrix `K`, with `matrixAvgMixing` the Schur square sum of its
   spectral idempotents; `WeightedGraph`s are the loopless special case.
4. **Metastable plateau.**  If `B` is an isometry with `‖H B - B K‖ ≤ ε`, the
   depth-`N` Cesàro average of the compressed host transition probabilities
   `|(Bᴴ e^{-ikΔtH} B)_{ji}|²` lies within
   `2 / (N γ) + (N - 1) |Δt| ε` of the average mixing matrix of the quotient `K`,
   and some depth `N` attains `2 √(2 |Δt| ε / γ)`.

## References

* Godsil, *Average mixing of continuous quantum walks*, J. Comb. Theory Ser. A
  120 (2013), 1649–1662.
* Aharonov, Ambainis, Kempe, Vazirani, *Quantum walks on graphs*, STOC 2001
  (arXiv:quant-ph/0012090).
-/

import Graphplay.PST.PeakStateTransfer
import Graphplay.Integrations.MetastableSinkAttention
import Graphplay.Integrations.EpsIntertwiner

open scoped BigOperators Matrix

namespace Graphplay
namespace CesaroPlateau

open MetastableSinkAttention (loopedCesaroMixing cesaroErrorConst cesaroIntegralConst
  IsNonResonantStep)

/-! ## §1. Step phases and gaps of a finite set of frequencies -/

/-- The phase `e^{-iΔtθ}` acquired over one step `Δt` at frequency `θ`. -/
noncomputable def stepPhase (Δt θ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (Δt : ℂ)) * (θ : ℂ))

theorem norm_stepPhase (Δt θ : ℝ) : ‖stepPhase Δt θ‖ = 1 := by
  have harg : -(Complex.I * (Δt : ℂ)) * (θ : ℂ) = ((-(Δt * θ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [stepPhase, harg, Complex.norm_exp_ofReal_mul_I]

theorem stepPhase_zero_right (Δt : ℝ) : stepPhase Δt 0 = 1 := by
  simp [stepPhase]

theorem stepPhase_pow (Δt θ : ℝ) (k : ℕ) :
    stepPhase Δt θ ^ k = stepPhase ((k : ℝ) * Δt) θ := by
  rw [stepPhase, stepPhase, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem exp_mul_stepPhase (Δt θ : ℝ) :
    Complex.exp (Complex.I * (Δt : ℂ) * (θ : ℂ)) * stepPhase Δt θ = 1 := by
  rw [stepPhase, ← Complex.exp_add,
    show Complex.I * (Δt : ℂ) * (θ : ℂ) + -(Complex.I * (Δt : ℂ)) * (θ : ℂ) = 0 by ring,
    Complex.exp_zero]

theorem stepPhase_eq_one_iff (Δt θ : ℝ) :
    stepPhase Δt θ = 1 ↔ Complex.exp (Complex.I * (Δt : ℂ) * (θ : ℂ)) = 1 := by
  have h := exp_mul_stepPhase Δt θ
  constructor
  · intro h1
    rwa [h1, mul_one] at h
  · intro h1
    rwa [h1, one_mul] at h

/-- The step phase is trivial exactly when `Δt · θ` is an integer multiple of `2π`. -/
theorem stepPhase_eq_one_iff_exists_int (Δt θ : ℝ) :
    stepPhase Δt θ = 1 ↔ ∃ n : ℤ, Δt * θ = n * (2 * Real.pi) := by
  rw [stepPhase_eq_one_iff, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((Δt * θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      push_cast
      linear_combination hn
    exact_mod_cast h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : ((Δt * θ : ℝ) : ℂ) = ((n * (2 * Real.pi) : ℝ) : ℂ) := by rw [hn]
    push_cast at h
    linear_combination Complex.I * h

/-- A step `Δt` is non-resonant on a set `S` of frequencies when no two distinct
elements of `S` alias modulo `2π / Δt`. -/
def IsNonResonantOn (S : Finset ℝ) (Δt : ℝ) : Prop :=
  ∀ lam ∈ S, ∀ mu ∈ S, lam ≠ mu →
    Complex.exp (Complex.I * (Δt : ℂ) * ((lam - mu : ℝ) : ℂ)) ≠ 1

/-- **Nyquist condition.**  A nonzero step shorter than `2π` over every
frequency difference is non-resonant. -/
theorem isNonResonantOn_of_nyquist {S : Finset ℝ} {Δt : ℝ} (hΔt : 0 < |Δt|)
    (h : ∀ lam ∈ S, ∀ mu ∈ S, |Δt| * |lam - mu| < 2 * Real.pi) :
    IsNonResonantOn S Δt := by
  intro lam hlam mu hmu hne hres
  obtain ⟨n, hn⟩ := (stepPhase_eq_one_iff_exists_int Δt (lam - mu)).mp
    ((stepPhase_eq_one_iff Δt (lam - mu)).mpr hres)
  have habs := h lam hlam mu hmu
  rw [← abs_mul, hn, abs_mul, abs_of_pos Real.two_pi_pos] at habs
  have hn1 : |(n : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_right hc Real.two_pi_pos.le
    linarith
  have hn0 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast hn1
    exact Int.abs_lt_one_iff.mp this
  rw [hn0, Int.cast_zero, zero_mul] at hn
  rcases mul_eq_zero.mp hn with h0 | h0
  · exact (abs_pos.mp hΔt) h0
  · exact hne (sub_eq_zero.mp h0)

/-- Nyquist condition for frequencies confined to an interval `[a, b]`:
`0 < |Δt|` and `|Δt| · (b - a) < 2π`. -/
theorem isNonResonantOn_of_subset_Icc {S : Finset ℝ} {Δt a b : ℝ} (hΔt : 0 < |Δt|)
    (hab : ∀ lam ∈ S, a ≤ lam ∧ lam ≤ b) (h : |Δt| * (b - a) < 2 * Real.pi) :
    IsNonResonantOn S Δt := by
  refine isNonResonantOn_of_nyquist hΔt fun lam hlam mu hmu => lt_of_le_of_lt ?_ h
  have h1 := hab lam hlam
  have h2 := hab mu hmu
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)

/-- A set with at most one frequency has no resonances. -/
theorem isNonResonantOn_of_card_le_one {S : Finset ℝ} (hS : S.card ≤ 1) (Δt : ℝ) :
    IsNonResonantOn S Δt :=
  fun lam hlam mu hmu hne _ => hne (Finset.card_le_one.mp hS lam hlam mu hmu)

/-- The gap `min_{λ ≠ μ} |λ - μ|` of a finite set of reals.  A set with at most
one element has no pair to separate, and the value is then `1`. -/
noncomputable def finsetGap (S : Finset ℝ) : ℝ :=
  if h : S.offDiag.Nonempty then S.offDiag.inf' h (fun p => |p.1 - p.2|) else 1

theorem finsetGap_pos (S : Finset ℝ) : 0 < finsetGap S := by
  unfold finsetGap
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2)
  · exact one_pos

theorem finsetGap_le {S : Finset ℝ} {lam mu : ℝ} (hlam : lam ∈ S) (hmu : mu ∈ S)
    (hne : lam ≠ mu) : finsetGap S ≤ |lam - mu| := by
  have hp : (lam, mu) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hlam, hmu, hne⟩
  unfold finsetGap
  rw [dite_eq_left ⟨_, hp⟩]
  exact Finset.inf'_le (fun p : ℝ × ℝ => |p.1 - p.2|) hp

/-- The phase gap `min_{λ ≠ μ} |e^{-iΔt(λ-μ)} - 1|` of a finite set of
frequencies at step `Δt`.  A set with at most one element has no pair to
separate, and the value is then `2`, the diameter of the unit circle. -/
noncomputable def finsetPhaseGap (S : Finset ℝ) (Δt : ℝ) : ℝ :=
  if h : S.offDiag.Nonempty then
    S.offDiag.inf' h (fun p => ‖stepPhase Δt (p.1 - p.2) - 1‖)
  else 2

theorem finsetPhaseGap_le {S : Finset ℝ} {Δt lam mu : ℝ} (hlam : lam ∈ S) (hmu : mu ∈ S)
    (hne : lam ≠ mu) : finsetPhaseGap S Δt ≤ ‖stepPhase Δt (lam - mu) - 1‖ := by
  have hp : (lam, mu) ∈ S.offDiag := Finset.mem_offDiag.mpr ⟨hlam, hmu, hne⟩
  unfold finsetPhaseGap
  rw [dite_eq_left ⟨_, hp⟩]
  exact Finset.inf'_le (fun p : ℝ × ℝ => ‖stepPhase Δt (p.1 - p.2) - 1‖) hp

/-- The phase gap is positive exactly at non-resonant steps. -/
theorem finsetPhaseGap_pos_iff {S : Finset ℝ} {Δt : ℝ} :
    0 < finsetPhaseGap S Δt ↔ IsNonResonantOn S Δt := by
  constructor
  · intro hpos lam hlam mu hmu hne hres
    have hle := finsetPhaseGap_le (Δt := Δt) hlam hmu hne
    rw [(stepPhase_eq_one_iff Δt (lam - mu)).mpr hres, sub_self, norm_zero] at hle
    linarith
  · intro hnr
    unfold finsetPhaseGap
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      intro p hp
      obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.mp hp
      exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h1' =>
        hnr p.1 h1 p.2 h2 h3 ((stepPhase_eq_one_iff _ _).mp h1'))
    · exact two_pos

theorem finsetPhaseGap_pos {S : Finset ℝ} {Δt : ℝ} (hnr : IsNonResonantOn S Δt) :
    0 < finsetPhaseGap S Δt :=
  finsetPhaseGap_pos_iff.mpr hnr

/-- An off-diagonal double sum with weights bounded by `C` is at most
`C · (∑ x)²`. -/
theorem sum_offDiag_mul_le (S : Finset ℝ) (c : ℝ → ℝ → ℝ) (x : ℝ → ℝ) {C : ℝ}
    (hx : ∀ lam, 0 ≤ x lam) (hc : ∀ lam ∈ S, ∀ mu ∈ S, lam ≠ mu → c lam mu ≤ C)
    (hC : 0 ≤ C) :
    ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu), c lam mu * x lam * x mu
      ≤ C * (∑ lam ∈ S, x lam) ^ 2 := by
  calc ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu), c lam mu * x lam * x mu
      ≤ ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu), C * x lam * x mu := by
        refine Finset.sum_le_sum fun lam hlam => Finset.sum_le_sum fun mu hmu => ?_
        obtain ⟨hmu, hne⟩ := Finset.mem_filter.mp hmu
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hc lam hlam mu hmu hne) (hx lam)) (hx mu)
    _ ≤ ∑ lam ∈ S, ∑ mu ∈ S, C * x lam * x mu := by
        refine Finset.sum_le_sum fun lam _ => ?_
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun mu _ _ => mul_nonneg (mul_nonneg hC (hx lam)) (hx mu)
    _ = C * (∑ lam ∈ S, x lam) ^ 2 := by
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mu _ => ?_
        ring

theorem sum_offDiag_eq_zero_of_card_le_one {S : Finset ℝ} (hS : S.card ≤ 1)
    (f : ℝ → ℝ → ℝ) :
    ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu), f lam mu = 0 :=
  Finset.sum_eq_zero fun lam hlam => Finset.sum_eq_zero fun mu hmu =>
    absurd (Finset.card_le_one.mp hS lam hlam mu (Finset.mem_filter.mp hmu).1)
      (Finset.mem_filter.mp hmu).2

/-! ## §2. Cesàro averages of trigonometric polynomials -/

theorem norm_geom_sum_stepPhase_le {Δt θ : ℝ} (h : stepPhase Δt θ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.range N, stepPhase Δt θ ^ k‖ ≤ 2 / ‖stepPhase Δt θ - 1‖ := by
  have hpos : 0 < ‖stepPhase Δt θ - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  rw [le_div_iff₀ hpos, ← norm_mul, geom_sum_mul]
  calc ‖stepPhase Δt θ ^ N - 1‖
      ≤ ‖stepPhase Δt θ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, norm_stepPhase, one_pow, norm_one]
        norm_num

/-- Squared modulus of a trigonometric polynomial `∑_λ e^{-itλ} a_λ` as a double
sum over frequency differences. -/
theorem normSq_trigPoly (S : Finset ℝ) (a : ℝ → ℂ) (t : ℝ) :
    ‖∑ lam ∈ S, Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ)) * a lam‖ ^ 2
      = (∑ lam ∈ S, ∑ mu ∈ S,
          Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
            * (a lam * star (a mu))).re := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq, star_sum]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun mu _ => ?_
  rw [star_mul']
  have hexp_conj :
      star (Complex.exp (-(Complex.I * (t : ℂ)) * (mu : ℂ)))
        = Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  rw [hexp_conj]
  calc (Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ)) * a lam)
          * (Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)) * star (a mu))
      = (Complex.exp (-(Complex.I * (t : ℂ)) * (lam : ℂ))
          * Complex.exp ((Complex.I * (t : ℂ)) * (mu : ℂ)))
          * (a lam * star (a mu)) := by ring
    _ = Complex.exp (-(Complex.I * (t : ℂ)) * ((lam - mu : ℝ) : ℂ))
          * (a lam * star (a mu)) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring

/-- **Discrete Cesàro average of a trigonometric polynomial.**  For
`f(t) = ∑_{λ ∈ S} e^{-itλ} a_λ` and a step `Δt` whose phases on distinct
frequencies stay at distance `γ > 0` from `1`,

  `|N⁻¹ ∑_{k<N} |f(kΔt)|² - ∑_λ |a_λ|²| ≤ 2 (∑_λ |a_λ|)² / (N γ)`. -/
theorem cesaro_trigPoly_sub_le (S : Finset ℝ) (a : ℝ → ℂ) (Δt : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ lam ∈ S, ∀ mu ∈ S, lam ≠ mu → γ ≤ ‖stepPhase Δt (lam - mu) - 1‖)
    {N : ℕ} (hN : 1 ≤ N) :
    |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖∑ lam ∈ S,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * (lam : ℂ)) * a lam‖ ^ 2
        - ∑ lam ∈ S, ‖a lam‖ ^ 2|
      ≤ 2 * (∑ lam ∈ S, ‖a lam‖) ^ 2 / ((N : ℝ) * γ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_split :
      (∑ k ∈ Finset.range N,
          ‖∑ lam ∈ S,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * (lam : ℂ)) * a lam‖ ^ 2)
        = (N : ℝ) * ∑ lam ∈ S, ‖a lam‖ ^ 2
          + (∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
              (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
                * (a lam * star (a mu))).re := by
    simp_rw [normSq_trigPoly]
    rw [← Complex.re_sum]
    have hswap :
        (∑ k ∈ Finset.range N, ∑ lam ∈ S, ∑ mu ∈ S,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * ((lam - mu : ℝ) : ℂ))
              * (a lam * star (a mu)))
          = ∑ lam ∈ S, ∑ mu ∈ S,
              (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
                * (a lam * star (a mu)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun mu _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [stepPhase_pow, stepPhase]
    rw [hswap]
    have hdiag_off :
        (∑ lam ∈ S, ∑ mu ∈ S,
            (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k) * (a lam * star (a mu)))
          = (∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam = mu),
              (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k) * (a lam * star (a mu)))
            + (∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
                (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
                  * (a lam * star (a mu))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun lam _ => ?_
      exact (Finset.sum_filter_add_sum_filter_not S (fun mu => lam = mu) _).symm
    rw [hdiag_off, Complex.add_re]
    congr 1
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam hlam => ?_
    have hfilt_eq : S.filter (fun mu => lam = mu) = {lam} := by
      ext mu
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hlam, h.symm⟩⟩
    rw [hfilt_eq, Finset.sum_singleton, sub_self, stepPhase_zero_right]
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hdiff :
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖∑ lam ∈ S,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * (lam : ℂ)) * a lam‖ ^ 2
        - ∑ lam ∈ S, ‖a lam‖ ^ 2
        = (N : ℝ)⁻¹ * (∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
              * (a lam * star (a mu))).re := by
    rw [hsum_split, mul_add, inv_mul_cancel_left₀ hN_pos.ne', add_sub_cancel_left]
  have hR :
      |(∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
          (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
            * (a lam * star (a mu))).re|
        ≤ 2 / γ * (∑ lam ∈ S, ‖a lam‖) ^ 2 := by
    calc |(∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
              * (a lam * star (a mu))).re|
        ≤ ‖∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
            (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
              * (a lam * star (a mu))‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
            ‖(∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
              * (a lam * star (a mu))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun lam _ => norm_sum_le _ _)
      _ ≤ ∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu), 2 / γ * ‖a lam‖ * ‖a mu‖ := by
          refine Finset.sum_le_sum fun lam hlam => Finset.sum_le_sum fun mu hmu_f => ?_
          obtain ⟨hmu, hne⟩ := Finset.mem_filter.mp hmu_f
          have hg := hgap lam hlam mu hmu hne
          have hne1 : stepPhase Δt (lam - mu) ≠ 1 := fun h1 => by
            rw [h1, sub_self, norm_zero] at hg
            linarith
          have hgeom := (norm_geom_sum_stepPhase_le hne1 N).trans
            (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hγ hg)
          rw [norm_mul, norm_mul, norm_star, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hgeom (norm_nonneg _)) (norm_nonneg _)
      _ ≤ 2 / γ * (∑ lam ∈ S, ‖a lam‖) ^ 2 :=
          sum_offDiag_mul_le S (fun _ _ => 2 / γ) (fun lam => ‖a lam‖)
            (fun _ => norm_nonneg _) (fun _ _ _ _ _ => le_rfl) (div_pos two_pos hγ).le
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
  calc (N : ℝ)⁻¹ * |(∑ lam ∈ S, ∑ mu ∈ S.filter (fun mu => lam ≠ mu),
          (∑ k ∈ Finset.range N, stepPhase Δt (lam - mu) ^ k)
            * (a lam * star (a mu))).re|
      ≤ (N : ℝ)⁻¹ * (2 / γ * (∑ lam ∈ S, ‖a lam‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hR (inv_pos.mpr hN_pos).le
    _ = 2 * (∑ lam ∈ S, ‖a lam‖) ^ 2 / ((N : ℝ) * γ) := by
        field_simp

/-! ## §3. Weighted graphs: uniform spectral-gap rates -/

section WeightedGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Cauchy–Schwarz for the spectral idempotents**: `∑_λ |(E_λ)_{uv}| ≤ 1`. -/
theorem sum_norm_eigenProjEntry_le_one (G : WeightedGraph V) (u v : V) :
    ∑ lam ∈ MetastableSinkAttention.specFinset G, ‖eigenProjEntry G lam u v‖ ≤ 1 :=
  boundingMatrix_le_one G u v

/-- The spectral gap `min_{λ ≠ μ} |λ - μ|` over the distinct eigenvalues of `G`
(equal to `1` when `G` has a single eigenvalue). -/
noncomputable def spectralGap (G : WeightedGraph V) : ℝ :=
  finsetGap (MetastableSinkAttention.specFinset G)

theorem spectralGap_pos (G : WeightedGraph V) : 0 < spectralGap G :=
  finsetGap_pos _

theorem spectralGap_le (G : WeightedGraph V) {lam mu : ℝ}
    (hlam : lam ∈ MetastableSinkAttention.specFinset G)
    (hmu : mu ∈ MetastableSinkAttention.specFinset G) (hne : lam ≠ mu) :
    spectralGap G ≤ |lam - mu| :=
  finsetGap_le hlam hmu hne

/-- The phase gap `min_{λ ≠ μ} |e^{-iΔt(λ-μ)} - 1|` over the distinct eigenvalues
of `G` (equal to `2` when `G` has a single eigenvalue). -/
noncomputable def phaseGap (G : WeightedGraph V) (Δt : ℝ) : ℝ :=
  finsetPhaseGap (MetastableSinkAttention.specFinset G) Δt

theorem isNonResonantStep_iff (G : WeightedGraph V) (Δt : ℝ) :
    IsNonResonantStep G Δt ↔ IsNonResonantOn (MetastableSinkAttention.specFinset G) Δt :=
  Iff.rfl

theorem phaseGap_pos_iff (G : WeightedGraph V) (Δt : ℝ) :
    0 < phaseGap G Δt ↔ IsNonResonantStep G Δt :=
  finsetPhaseGap_pos_iff

theorem phaseGap_pos {G : WeightedGraph V} {Δt : ℝ} (hnr : IsNonResonantStep G Δt) :
    0 < phaseGap G Δt :=
  (phaseGap_pos_iff G Δt).mpr hnr

theorem phaseGap_le (G : WeightedGraph V) (Δt : ℝ) {lam mu : ℝ}
    (hlam : lam ∈ MetastableSinkAttention.specFinset G)
    (hmu : mu ∈ MetastableSinkAttention.specFinset G) (hne : lam ≠ mu) :
    phaseGap G Δt ≤ ‖stepPhase Δt (lam - mu) - 1‖ :=
  finsetPhaseGap_le hlam hmu hne

/-- The continuous Cesàro constant is at most `2 / Δ` for the spectral gap `Δ`. -/
theorem cesaroIntegralConst_le (G : WeightedGraph V) (u v : V) :
    cesaroIntegralConst G u v ≤ 2 / spectralGap G := by
  have hgap := spectralGap_pos G
  have hs := sum_norm_eigenProjEntry_le_one G u v
  have hs0 : 0 ≤ ∑ lam ∈ MetastableSinkAttention.specFinset G, ‖eigenProjEntry G lam u v‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold cesaroIntegralConst
  refine (sum_offDiag_mul_le (MetastableSinkAttention.specFinset G)
    (fun lam mu => 2 / |lam - mu|) (fun lam => ‖eigenProjEntry G lam u v‖)
    (fun _ => norm_nonneg _)
    (fun lam hlam mu hmu hne => div_le_div_of_nonneg_left (by norm_num) hgap
      (spectralGap_le G hlam hmu hne)) (div_pos two_pos hgap).le).trans ?_
  calc 2 / spectralGap G
        * (∑ lam ∈ MetastableSinkAttention.specFinset G, ‖eigenProjEntry G lam u v‖) ^ 2
      ≤ 2 / spectralGap G * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs) (div_pos two_pos hgap).le
    _ = 2 / spectralGap G := mul_one _

/-- **Uniform `O(1/T)` Cesàro rate.**  For every `T > 0` and every pair of
vertices,

  `|T⁻¹ ∫₀ᵀ M(t)_{uv} dt - M̂_{uv}| ≤ 2 / (T · Δ)`,

where `Δ = spectralGap G` is the least distance between distinct eigenvalues. -/
theorem intervalAverage_mixing_sub_avgMixing_le_spectralGap (G : WeightedGraph V)
    (u v : V) {T : ℝ} (hT : 0 < T) :
    |T⁻¹ * (∫ t in (0 : ℝ)..T, G.mixing t u v) - StdLib.AverageMixing.avgMixing G u v|
      ≤ 2 / (T * spectralGap G) := by
  calc |T⁻¹ * (∫ t in (0 : ℝ)..T, G.mixing t u v) - StdLib.AverageMixing.avgMixing G u v|
      ≤ cesaroIntegralConst G u v / T :=
        MetastableSinkAttention.intervalAverage_mixing_sub_avgMixing_le G u v hT
    _ ≤ 2 / spectralGap G / T :=
        div_le_div_of_nonneg_right (cesaroIntegralConst_le G u v) hT.le
    _ = 2 / (T * spectralGap G) := by rw [div_div, mul_comm]

/-- With a single eigenvalue the time average equals the average mixing matrix
at every `T > 0`. -/
theorem intervalAverage_mixing_eq_avgMixing_of_card_le_one (G : WeightedGraph V)
    (hS : (MetastableSinkAttention.specFinset G).card ≤ 1) (u v : V) {T : ℝ} (hT : 0 < T) :
    T⁻¹ * (∫ t in (0 : ℝ)..T, G.mixing t u v) = StdLib.AverageMixing.avgMixing G u v := by
  have h := MetastableSinkAttention.intervalAverage_mixing_sub_avgMixing_le G u v hT
  have h0 : cesaroIntegralConst G u v = 0 := sum_offDiag_eq_zero_of_card_le_one hS _
  rw [h0, zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- The discrete Cesàro constant is at most `2 / γ` for any `γ > 0` below all
off-diagonal phase distances. -/
theorem cesaroErrorConst_le_of_gap (G : WeightedGraph V) (Δt : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ lam ∈ MetastableSinkAttention.specFinset G,
      ∀ mu ∈ MetastableSinkAttention.specFinset G, lam ≠ mu →
        γ ≤ ‖stepPhase Δt (lam - mu) - 1‖) (u v : V) :
    cesaroErrorConst G Δt u v ≤ 2 / γ := by
  have hs := sum_norm_eigenProjEntry_le_one G u v
  have hs0 : 0 ≤ ∑ lam ∈ MetastableSinkAttention.specFinset G, ‖eigenProjEntry G lam u v‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  unfold cesaroErrorConst
  refine (sum_offDiag_mul_le (MetastableSinkAttention.specFinset G)
    (fun lam mu => 2 / ‖stepPhase Δt (lam - mu) - 1‖) (fun lam => ‖eigenProjEntry G lam u v‖)
    (fun _ => norm_nonneg _)
    (fun lam hlam mu hmu hne => div_le_div_of_nonneg_left (by norm_num) hγ
      (hgap lam hlam mu hmu hne)) (div_pos two_pos hγ).le).trans ?_
  calc 2 / γ
        * (∑ lam ∈ MetastableSinkAttention.specFinset G, ‖eigenProjEntry G lam u v‖) ^ 2
      ≤ 2 / γ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hs0 hs) (div_pos two_pos hγ).le
    _ = 2 / γ := mul_one _

/-- The discrete Cesàro constant is at most `2 / γ_{Δt}` for the phase gap
`γ_{Δt} = phaseGap G Δt`. -/
theorem cesaroErrorConst_le (G : WeightedGraph V) {Δt : ℝ} (hnr : IsNonResonantStep G Δt)
    (u v : V) : cesaroErrorConst G Δt u v ≤ 2 / phaseGap G Δt :=
  cesaroErrorConst_le_of_gap G Δt (phaseGap_pos hnr)
    (fun _ hlam _ hmu hne => phaseGap_le G Δt hlam hmu hne) u v

/-- **Uniform `O(1/K)` looped Cesàro rate.**  For a non-resonant step `Δt`, every
depth `K ≥ 1` and every pair of vertices,

  `|K⁻¹ ∑_{k<K} M(kΔt)_{uv} - M̂_{uv}| ≤ 2 / (K · γ_{Δt})`. -/
theorem loopedCesaroMixing_sub_avgMixing_le_phaseGap (G : WeightedGraph V) {Δt : ℝ}
    (hnr : IsNonResonantStep G Δt) {K : ℕ} (hK : 1 ≤ K) (u v : V) :
    |loopedCesaroMixing G Δt K u v - StdLib.AverageMixing.avgMixing G u v|
      ≤ 2 / ((K : ℝ) * phaseGap G Δt) := by
  calc |loopedCesaroMixing G Δt K u v - StdLib.AverageMixing.avgMixing G u v|
      ≤ cesaroErrorConst G Δt u v / (K : ℝ) :=
        MetastableSinkAttention.loopedCesaroMixing_sub_aakv_le G Δt hnr hK u v
    _ ≤ 2 / phaseGap G Δt / (K : ℝ) :=
        div_le_div_of_nonneg_right (cesaroErrorConst_le G hnr u v) (Nat.cast_nonneg K)
    _ = 2 / ((K : ℝ) * phaseGap G Δt) := by rw [div_div, mul_comm]

/-- With a single eigenvalue the looped Cesàro average equals the average mixing
matrix at every depth `K ≥ 1` and every step. -/
theorem loopedCesaroMixing_eq_avgMixing_of_card_le_one (G : WeightedGraph V)
    (hS : (MetastableSinkAttention.specFinset G).card ≤ 1) (Δt : ℝ) {K : ℕ} (hK : 1 ≤ K)
    (u v : V) :
    loopedCesaroMixing G Δt K u v = StdLib.AverageMixing.avgMixing G u v := by
  have h := MetastableSinkAttention.loopedCesaroMixing_sub_aakv_le G Δt
    (isNonResonantOn_of_card_le_one hS Δt) hK u v
  have h0 : cesaroErrorConst G Δt u v = 0 := sum_offDiag_eq_zero_of_card_le_one hS _
  rw [h0, zero_div] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **Nyquist condition.**  A nonzero step with `|Δt| · |λ - μ| < 2π` for all
eigenvalues `λ, μ` of `G` is non-resonant. -/
theorem isNonResonantStep_of_nyquist (G : WeightedGraph V) {Δt : ℝ} (hΔt : 0 < |Δt|)
    (h : ∀ lam ∈ MetastableSinkAttention.specFinset G,
      ∀ mu ∈ MetastableSinkAttention.specFinset G, |Δt| * |lam - mu| < 2 * Real.pi) :
    IsNonResonantStep G Δt :=
  isNonResonantOn_of_nyquist hΔt h

/-- **Nyquist condition, interval form.**  If the spectrum of `G` lies in
`[a, b]`, then `0 < |Δt|` and `|Δt| · (b - a) < 2π` make `Δt` non-resonant; in
particular this holds with `a = λ_min` and `b = λ_max`. -/
theorem isNonResonantStep_of_spectrum_subset_Icc (G : WeightedGraph V) {Δt a b : ℝ}
    (hΔt : 0 < |Δt|)
    (hab : ∀ lam ∈ MetastableSinkAttention.specFinset G, a ≤ lam ∧ lam ≤ b)
    (h : |Δt| * (b - a) < 2 * Real.pi) :
    IsNonResonantStep G Δt :=
  isNonResonantOn_of_subset_Icc hΔt hab h

end WeightedGraph

/-! ## §4. Hermitian matrices: average mixing and the discrete Cesàro rate -/

section HermitianMatrix

variable {I : Type*} [Fintype I] [DecidableEq I] {K : Matrix I I ℂ}

/-- The distinct eigenvalues of a Hermitian matrix. -/
noncomputable def matrixSpec (hK : K.IsHermitian) : Finset ℝ :=
  Finset.univ.image hK.eigenvalues

/-- The unitary matrix of eigenvectors of a Hermitian matrix. -/
noncomputable def matrixEigU (hK : K.IsHermitian) : Matrix I I ℂ :=
  (hK.eigenvectorUnitary : Matrix I I ℂ)

/-- Entry `(j, i)` of the spectral idempotent `E_λ` of a Hermitian matrix. -/
noncomputable def matrixEigenProjEntry (hK : K.IsHermitian) (lam : ℝ) (j i : I) : ℂ :=
  ∑ k : I, if hK.eigenvalues k = lam then matrixEigU hK j k * star (matrixEigU hK i k) else 0

/-- The average mixing matrix `∑_λ E_λ ∘ E_λ` of a Hermitian matrix: the Schur
square sum of its spectral idempotents. -/
noncomputable def matrixAvgMixing (hK : K.IsHermitian) : Matrix I I ℝ :=
  fun j i => ∑ lam ∈ matrixSpec hK, ‖matrixEigenProjEntry hK lam j i‖ ^ 2

theorem matrixAvgMixing_apply (hK : K.IsHermitian) (j i : I) :
    matrixAvgMixing hK j i = ∑ lam ∈ matrixSpec hK, ‖matrixEigenProjEntry hK lam j i‖ ^ 2 :=
  rfl

/-- The phase gap `min_{λ ≠ μ} |e^{-iΔt(λ-μ)} - 1|` over the distinct eigenvalues
of a Hermitian matrix. -/
noncomputable def matrixPhaseGap (hK : K.IsHermitian) (Δt : ℝ) : ℝ :=
  finsetPhaseGap (matrixSpec hK) Δt

theorem matrixEigU_mul_conjTranspose (hK : K.IsHermitian) :
    matrixEigU hK * (matrixEigU hK)ᴴ = 1 := by
  unfold matrixEigU
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_mul_star_self hK.eigenvectorUnitary

theorem conjTranspose_mul_matrixEigU (hK : K.IsHermitian) :
    (matrixEigU hK)ᴴ * matrixEigU hK = 1 := by
  unfold matrixEigU
  rw [← Matrix.star_eq_conjTranspose]
  exact Unitary.coe_star_mul_self hK.eigenvectorUnitary

/-- Eigenbasis expansion of the entries of `exp (c • K)` for Hermitian `K`. -/
theorem exp_smul_apply_eq_eigU_sum (hK : K.IsHermitian) (c : ℂ) (j i : I) :
    NormedSpace.exp (c • K) j i
      = ∑ k : I, matrixEigU hK j k * Complex.exp (c * (hK.eigenvalues k : ℂ))
          * star (matrixEigU hK i k) := by
  have hspec : K
      = matrixEigU hK * Matrix.diagonal (fun k => (hK.eigenvalues k : ℂ))
          * (matrixEigU hK)ᴴ := by
    have h := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    rw [matrixEigU, ← Matrix.star_eq_conjTranspose,
      show (fun k => (hK.eigenvalues k : ℂ)) = RCLike.ofReal ∘ hK.eigenvalues from rfl]
    exact h
  have hdiagsmul : c • Matrix.diagonal (fun k => (hK.eigenvalues k : ℂ))
      = Matrix.diagonal (fun k => c * (hK.eigenvalues k : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hinv : (matrixEigU hK)⁻¹ = (matrixEigU hK)ᴴ :=
    Matrix.inv_eq_right_inv (matrixEigU_mul_conjTranspose hK)
  have hunit : IsUnit (matrixEigU hK) :=
    isUnit_iff_exists.mpr
      ⟨(matrixEigU hK)ᴴ, matrixEigU_mul_conjTranspose hK, conjTranspose_mul_matrixEigU hK⟩
  have hscale : c • K
      = matrixEigU hK * Matrix.diagonal (fun k => c * (hK.eigenvalues k : ℂ))
          * (matrixEigU hK)⁻¹ := by
    rw [hinv, ← hdiagsmul, mul_smul_comm, smul_mul_assoc]
    exact congrArg (fun M => c • M) hspec
  have hexpdiag :
      NormedSpace.exp (Matrix.diagonal (fun k => c * (hK.eigenvalues k : ℂ)))
        = Matrix.diagonal (fun k => Complex.exp (c * (hK.eigenvalues k : ℂ))) := by
    rw [Matrix.exp_diagonal]
    congr 1
    funext k
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
  rw [hscale, Matrix.exp_conj _ _ hunit, hexpdiag, hinv, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · rw [Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, mul_assoc]
  · intro l _ hl
    rw [Matrix.diagonal_apply_ne _ hl, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- **Spectral expansion** of the entries of `exp (c • K)` over the distinct
eigenvalues: `exp(cK)_{ji} = ∑_λ e^{cλ} (E_λ)_{ji}`. -/
theorem exp_smul_apply_eq_projSum (hK : K.IsHermitian) (c : ℂ) (j i : I) :
    NormedSpace.exp (c • K) j i
      = ∑ lam ∈ matrixSpec hK,
          Complex.exp (c * (lam : ℂ)) * matrixEigenProjEntry hK lam j i := by
  rw [exp_smul_apply_eq_eigU_sum hK]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hK.eigenvalues) (t := matrixSpec hK)
    (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k))]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [matrixEigenProjEntry, Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : hK.eigenvalues k = lam
  · simp only [h, ite_true]
    ring
  · simp only [h, ite_false, mul_zero]

theorem sum_norm_sq_matrixEigU_row (hK : K.IsHermitian) (j : I) :
    ∑ k : I, ‖matrixEigU hK j k‖ ^ 2 = 1 := by
  have h := congrFun (congrFun (matrixEigU_mul_conjTranspose hK) j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ k : I, ‖matrixEigU hK j k‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [← h, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  exact_mod_cast h2

/-- **Cauchy–Schwarz for the spectral idempotents of a Hermitian matrix**:
`∑_λ |(E_λ)_{ji}| ≤ 1`. -/
theorem sum_norm_matrixEigenProjEntry_le_one (hK : K.IsHermitian) (j i : I) :
    ∑ lam ∈ matrixSpec hK, ‖matrixEigenProjEntry hK lam j i‖ ≤ 1 := by
  calc ∑ lam ∈ matrixSpec hK, ‖matrixEigenProjEntry hK lam j i‖
      ≤ ∑ lam ∈ matrixSpec hK, ∑ k : I,
          if hK.eigenvalues k = lam then ‖matrixEigU hK j k‖ * ‖matrixEigU hK i k‖ else 0 := by
        refine Finset.sum_le_sum fun lam _ => ?_
        unfold matrixEigenProjEntry
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
        split_ifs
        · rw [norm_mul, norm_star]
        · exact norm_zero
    _ = ∑ lam ∈ matrixSpec hK, ∑ k ∈ Finset.univ.filter (fun k => hK.eigenvalues k = lam),
          ‖matrixEigU hK j k‖ * ‖matrixEigU hK i k‖ := by
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ k : I, ‖matrixEigU hK j k‖ * ‖matrixEigU hK i k‖ :=
        Finset.sum_fiberwise_of_maps_to
          (fun k _ => Finset.mem_image_of_mem _ (Finset.mem_univ k)) _
    _ ≤ ∑ k : I, (‖matrixEigU hK j k‖ ^ 2 + ‖matrixEigU hK i k‖ ^ 2) / 2 :=
        Finset.sum_le_sum fun k _ => by
          nlinarith [sq_nonneg (‖matrixEigU hK j k‖ - ‖matrixEigU hK i k‖)]
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, sum_norm_sq_matrixEigU_row,
          sum_norm_sq_matrixEigU_row]
        norm_num

/-- **Discrete Cesàro rate for a Hermitian matrix.**  If every pair of distinct
eigenvalues of `K` has step phase at distance at least `γ > 0` from `1`, then

  `|N⁻¹ ∑_{k<N} |(e^{-ikΔtK})_{ji}|² - (M̂_K)_{ji}| ≤ 2 / (N γ)`. -/
theorem matrix_cesaro_sub_avgMixing_le (hK : K.IsHermitian) (Δt : ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ lam ∈ matrixSpec hK, ∀ mu ∈ matrixSpec hK, lam ≠ mu →
      γ ≤ ‖stepPhase Δt (lam - mu) - 1‖)
    {N : ℕ} (hN : 1 ≤ N) (j i : I) :
    |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2
        - matrixAvgMixing hK j i|
      ≤ 2 / ((N : ℝ) * γ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrew : ∀ k : ℕ,
      NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i
        = ∑ lam ∈ matrixSpec hK,
            Complex.exp (-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ)) * (lam : ℂ))
              * matrixEigenProjEntry hK lam j i :=
    fun k => exp_smul_apply_eq_projSum hK _ j i
  simp_rw [hrew, matrixAvgMixing_apply]
  refine (cesaro_trigPoly_sub_le (matrixSpec hK)
    (fun lam => matrixEigenProjEntry hK lam j i) Δt hγ hgap hN).trans ?_
  have hs := sum_norm_matrixEigenProjEntry_le_one hK j i
  have hs0 : 0 ≤ ∑ lam ∈ matrixSpec hK, ‖matrixEigenProjEntry hK lam j i‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine div_le_div_of_nonneg_right ?_ (mul_pos hN_pos hγ).le
  have := pow_le_one₀ (n := 2) hs0 hs
  linarith

/-- **Uniform `O(1/N)` Cesàro rate for a Hermitian matrix** at a non-resonant
step, in terms of the phase gap `γ_{Δt}(K) = matrixPhaseGap hK Δt`. -/
theorem matrix_cesaro_sub_avgMixing_le_phaseGap (hK : K.IsHermitian) {Δt : ℝ}
    (hnr : IsNonResonantOn (matrixSpec hK) Δt) {N : ℕ} (hN : 1 ≤ N) (j i : I) :
    |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2
        - matrixAvgMixing hK j i|
      ≤ 2 / ((N : ℝ) * matrixPhaseGap hK Δt) :=
  matrix_cesaro_sub_avgMixing_le hK Δt (finsetPhaseGap_pos hnr)
    (fun _ hlam _ hmu hne => finsetPhaseGap_le hlam hmu hne) hN j i

/-- The average mixing matrix of a weighted graph is the average mixing matrix
of its adjacency matrix. -/
theorem matrixAvgMixing_herm {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V) :
    matrixAvgMixing G.herm = StdLib.AverageMixing.avgMixing G := by
  ext u v
  rw [MetastableSinkAttention.avgMixing_eq_sum_eigenProjEntry, matrixAvgMixing_apply]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [eigenProjEntry_eq_local]
  rfl

theorem matrixPhaseGap_herm {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (Δt : ℝ) : matrixPhaseGap G.herm Δt = phaseGap G Δt :=
  rfl

end HermitianMatrix

/-! ## §5. The two-timescale metastable plateau -/

section Plateau

open scoped Matrix.Norms.L2Operator
open EpsIntertwiner

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem sum_range_natCast (N : ℕ) :
    ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- **Two-timescale Cesàro plateau.**  Let `H`, `K` be Hermitian and `B` an
isometry with intertwining residual `‖H B - B K‖ ≤ ε`.  For a step `Δt`
non-resonant for the quotient `K`, with phase gap `γ = matrixPhaseGap hK Δt`, and
every depth `N ≥ 1`,

  `|N⁻¹ ∑_{k<N} |(Bᴴ e^{-ikΔtH} B)_{ji}|² - (M̂_K)_{ji}|
      ≤ 2 / (N γ) + (N - 1) |Δt| ε`.

The first term is the Cesàro relaxation of the quotient walk, decaying in `N`;
the second is the leakage out of the range of `B`, growing in `N`. -/
theorem cesaro_plateau {H : Matrix V V ℂ} {B : Matrix V I ℂ} {K : Matrix I I ℂ} {ε : ℝ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : Bᴴ * B = 1)
    (hε : ‖residual H B K‖ ≤ ε) {Δt : ℝ} (hnr : IsNonResonantOn (matrixSpec hK) Δt)
    {N : ℕ} (hN : 1 ≤ N) (i j : I) :
    |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2
        - matrixAvgMixing hK j i|
      ≤ 2 / ((N : ℝ) * matrixPhaseGap hK Δt) + ((N : ℝ) - 1) * |Δt| * ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := matrix_cesaro_sub_avgMixing_le_phaseGap hK hnr hN j i
  have h2 :
      |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2
          - (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2|
        ≤ ((N : ℝ) - 1) * |Δt| * ε := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum :
        |∑ k ∈ Finset.range N,
            (‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2
              - ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2)|
          ≤ ∑ k ∈ Finset.range N, 2 * ((k : ℝ) * |Δt| * ε) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      have h := mixing_stability hH hK hB ((k : ℝ) * Δt) hε i j
      rw [abs_mul (k : ℝ) Δt, abs_of_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℝ))] at h
      exact h
    have hsumk : ∑ k ∈ Finset.range N, 2 * ((k : ℝ) * |Δt| * ε)
        = (N : ℝ) * (((N : ℝ) - 1) * |Δt| * ε) := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_mul, sum_range_natCast]
      ring
    calc (N : ℝ)⁻¹ * |∑ k ∈ Finset.range N,
            (‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2
              - ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2)|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (((N : ℝ) - 1) * |Δt| * ε)) :=
          mul_le_mul_of_nonneg_left (hsum.trans_eq hsumk) (inv_pos.mpr hN_pos).le
      _ = ((N : ℝ) - 1) * |Δt| * ε := inv_mul_cancel_left₀ hN_pos.ne' _
  have htri := abs_sub_le
    ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2)
    ((N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
      ‖NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • K) j i‖ ^ 2)
    (matrixAvgMixing hK j i)
  linarith

/-- **Plateau depth.**  Balancing relaxation against leakage: for `ε > 0` and a
nonzero non-resonant step there is a depth `N ≥ 1` at which the compressed host
Cesàro average is within `2 √(2 |Δt| ε / γ)` of the quotient's average mixing
matrix. -/
theorem exists_depth_cesaro_plateau {H : Matrix V V ℂ} {B : Matrix V I ℂ}
    {K : Matrix I I ℂ} {ε : ℝ}
    (hH : H.IsHermitian) (hK : K.IsHermitian) (hB : Bᴴ * B = 1)
    (hε : ‖residual H B K‖ ≤ ε) (hε0 : 0 < ε) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (hnr : IsNonResonantOn (matrixSpec hK) Δt) (i j : I) :
    ∃ N : ℕ, 1 ≤ N ∧
      |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖(Bᴴ * NormedSpace.exp ((-(Complex.I * (((k : ℝ) * Δt : ℝ) : ℂ))) • H) * B) j i‖ ^ 2
          - matrixAvgMixing hK j i|
        ≤ 2 * Real.sqrt (2 * |Δt| * ε / matrixPhaseGap hK Δt) := by
  have hγ : 0 < matrixPhaseGap hK Δt := finsetPhaseGap_pos hnr
  have hd : 0 < |Δt| := abs_pos.mpr hΔt
  have hprod : 0 < matrixPhaseGap hK Δt * |Δt| * ε := mul_pos (mul_pos hγ hd) hε0
  obtain ⟨x, hxpos, hx2⟩ :
      ∃ x : ℝ, 0 < x ∧ x ^ 2 * (matrixPhaseGap hK Δt * |Δt| * ε) = 2 :=
    ⟨Real.sqrt (2 / (matrixPhaseGap hK Δt * |Δt| * ε)),
      Real.sqrt_pos.mpr (div_pos two_pos hprod), by
        rw [Real.sq_sqrt (div_pos two_pos hprod).le, div_mul_cancel₀ _ hprod.ne']⟩
  have hs : Real.sqrt (2 * |Δt| * ε / matrixPhaseGap hK Δt) = |Δt| * ε * x := by
    have hsq : 2 * |Δt| * ε / matrixPhaseGap hK Δt = (|Δt| * ε * x) ^ 2 := by
      rw [div_eq_iff hγ.ne']
      linear_combination (-(|Δt| * ε)) * hx2
    rw [hsq]
    exact Real.sqrt_sq (mul_pos (mul_pos hd hε0) hxpos).le
  have hN1 : 1 ≤ ⌈x⌉₊ := Nat.ceil_pos.mpr hxpos
  refine ⟨⌈x⌉₊, hN1, (cesaro_plateau hH hK hB hε hnr hN1 i j).trans ?_⟩
  have hle : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hlt : (⌈x⌉₊ : ℝ) - 1 ≤ x := by
    have := Nat.ceil_lt_add_one hxpos.le
    linarith
  have hxγ : 0 < x * matrixPhaseGap hK Δt := mul_pos hxpos hγ
  have h1 : 2 / ((⌈x⌉₊ : ℝ) * matrixPhaseGap hK Δt) ≤ |Δt| * ε * x := by
    have hmono : 2 / ((⌈x⌉₊ : ℝ) * matrixPhaseGap hK Δt) ≤ 2 / (x * matrixPhaseGap hK Δt) :=
      div_le_div_of_nonneg_left (by norm_num) hxγ (mul_le_mul_of_nonneg_right hle hγ.le)
    refine hmono.trans (le_of_eq ?_)
    rw [div_eq_iff hxγ.ne']
    linear_combination (-1 : ℝ) * hx2
  have h2 : ((⌈x⌉₊ : ℝ) - 1) * |Δt| * ε ≤ |Δt| * ε * x := by
    have := mul_le_mul_of_nonneg_left hlt (mul_pos hd hε0).le
    linarith
  rw [hs]
  linarith

/-- **Cesàro plateau for `ε`-equitable graphs.**  If `G` is within `ε` (in
operator norm) of a graph `Geq` carrying an equitable partition `P` with
nonempty cells, the depth-`N` Cesàro average of the cell-to-cell transition
probabilities of `G` is within `2 / (N γ) + (N - 1) |Δt| ε` of the average
mixing matrix of the symmetric quotient of `P`. -/
theorem epsEquitable_cesaro_plateau {G Geq : WeightedGraph V} (P : EquitablePartition Geq I)
    (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ} (hR : ‖G.adj - Geq.adj‖ ≤ ε) {Δt : ℝ}
    (hnr : IsNonResonantOn (matrixSpec P.symmQuotient_isHermitian) Δt)
    {N : ℕ} (hN : 1 ≤ N) (i j : I) :
    |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
          ‖(P.cellEmbedᴴ * G.evolve ((k : ℝ) * Δt) * P.cellEmbed) j i‖ ^ 2
        - matrixAvgMixing P.symmQuotient_isHermitian j i|
      ≤ 2 / ((N : ℝ) * matrixPhaseGap P.symmQuotient_isHermitian Δt)
        + ((N : ℝ) - 1) * |Δt| * ε :=
  cesaro_plateau G.herm P.symmQuotient_isHermitian
    (P.cellEmbed_conjTranspose_mul_cellEmbed hne) (norm_residual_cellEmbed_le P hne hR)
    hnr hN i j

/-- **Plateau depth for `ε`-equitable graphs.** -/
theorem epsEquitable_exists_depth_cesaro_plateau {G Geq : WeightedGraph V}
    (P : EquitablePartition Geq I) (hne : ∀ k, P.cellCard k ≠ 0) {ε : ℝ}
    (hR : ‖G.adj - Geq.adj‖ ≤ ε) (hε0 : 0 < ε) {Δt : ℝ} (hΔt : Δt ≠ 0)
    (hnr : IsNonResonantOn (matrixSpec P.symmQuotient_isHermitian) Δt) (i j : I) :
    ∃ N : ℕ, 1 ≤ N ∧
      |(N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
            ‖(P.cellEmbedᴴ * G.evolve ((k : ℝ) * Δt) * P.cellEmbed) j i‖ ^ 2
          - matrixAvgMixing P.symmQuotient_isHermitian j i|
        ≤ 2 * Real.sqrt (2 * |Δt| * ε / matrixPhaseGap P.symmQuotient_isHermitian Δt) :=
  exists_depth_cesaro_plateau G.herm P.symmQuotient_isHermitian
    (P.cellEmbed_conjTranspose_mul_cellEmbed hne) (norm_residual_cellEmbed_le P hne hR)
    hε0 hΔt hnr i j

end Plateau

end CesaroPlateau
end Graphplay
