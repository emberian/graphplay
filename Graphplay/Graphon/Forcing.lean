/-
# Graphplay.Graphon.Forcing

**A Sidorenko violation disproves forcing** (OpenAI Math `f161`, Corollary 1.3).

A graph `F` is *forcing* if every `[0, 1]`-valued graphon `W` with
`t(F, W) = t(K₂, W) ^ e(F)` is quasirandom, i.e. equal in cut norm to the constant
graphon of its edge density.  We show that if `2 e(F) > |V(F)|` and some
`[0, 1]`-valued graphon violates Sidorenko's inequality for `F`, then `F` is not forcing.

The proof works on the unit interval and needs no product spaces.  Let `p = t(K₂, W)`
and `s = √p`.  The violation forces `0 < p < 1`.  The two planted cliques
`C₁ = 1_{(0, s]²}` and `C₂ = 1_{(1 - s, 1]²}` (punctured on the diagonal) have edge
density `p` and `t(F, C_r) ≥ s ^ |V(F)| > p ^ e(F)`.  Along the segments
`θ ↦ (1 - θ) W + θ C_r` the edge density stays `p` while `t(F, ·)` moves continuously
from below `p ^ e(F)` to above it, so the intermediate value theorem gives `θ_r ∈ (0, 1)`
with `t(F, W_r) = p ^ e(F)`.  On the square `(0, m]²`, `m = min s (1 - s)`, the clique
`C₁` is `1` and `C₂` is `0`; if both `W_r` were cut-equal to the constant `p`, the mass
of `W` on that square would be both below and above `p m²`.

## Main results

* `Graphon.mixGraphon`, `Graphon.constGraphon`, `Graphon.intervalClique`.
* `Graphon.le_graphonHomDensity_intervalClique`: `t(F, 1_{(a, b]²}) ≥ (b - a) ^ |V(F)|`.
* `Sidorenko.exists_nonQuasirandom_of_graphonViolation`: the explicit witness.
* `Sidorenko.not_isForcing_of_graphonViolation`: Sidorenko violation ⇒ not forcing.
-/

import Graphplay.Graphon.SidorenkoBridge
import Graphplay.Graphon.Equitable

open scoped MeasureTheory BigOperators
open MeasureTheory

namespace Graphplay

namespace Graphon

/-! ## Mixtures, constant graphons and planted cliques -/

section Constructions

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The convex mixture `(1 - θ) W + θ U` of two graphons on the same space. -/
noncomputable def mixGraphon (θ : ℝ) (W U : Graphon Ω μ) : Graphon Ω μ where
  kernel x y := ((1 - θ : ℝ) : ℂ) * W.kernel x y + ((θ : ℝ) : ℂ) * U.kernel x y
  measurable := (measurable_const.mul W.measurable).add (measurable_const.mul U.measurable)
  herm x y := by
    rw [W.herm x y, U.herm x y]
    simp [Complex.conj_ofReal]
  essBound := |1 - θ| * max W.essBound 0 + |θ| * max U.essBound 0
  bounded := by
    filter_upwards [W.bounded, U.bounded] with p hW hU
    simp only [Function.uncurry] at hW hU ⊢
    calc ‖((1 - θ : ℝ) : ℂ) * W.kernel p.1 p.2 + ((θ : ℝ) : ℂ) * U.kernel p.1 p.2‖
        ≤ ‖((1 - θ : ℝ) : ℂ) * W.kernel p.1 p.2‖ + ‖((θ : ℝ) : ℂ) * U.kernel p.1 p.2‖ :=
          norm_add_le _ _
      _ = |1 - θ| * ‖W.kernel p.1 p.2‖ + |θ| * ‖U.kernel p.1 p.2‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ |1 - θ| * max W.essBound 0 + |θ| * max U.essBound 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (hW.trans (le_max_left _ _)) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hU.trans (le_max_left _ _)) (abs_nonneg _))
  loopless x := by simp [W.loopless, U.loopless]

theorem mixGraphon_kernel_re (θ : ℝ) (W U : Graphon Ω μ) (x y : Ω) :
    ((mixGraphon θ W U).kernel x y).re
      = (1 - θ) * (W.kernel x y).re + θ * (U.kernel x y).re := by
  simp [mixGraphon, Complex.add_re]

theorem isUnitValued_mixGraphon {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued) : (mixGraphon θ W U).IsUnitValued := by
  intro x y
  obtain ⟨hWi, hW0, hW1⟩ := hW x y
  obtain ⟨hUi, hU0, hU1⟩ := hU x y
  refine ⟨?_, ?_, ?_⟩
  · simp [mixGraphon, Complex.add_im, hWi, hUi]
  · rw [mixGraphon_kernel_re]; nlinarith
  · rw [mixGraphon_kernel_re]; nlinarith

end Constructions

section UnitInterval

variable {μ : Measure ℝ}

/-- The constant graphon of value `p`, punctured on the diagonal. -/
noncomputable def constGraphon (μ : Measure ℝ) (p : ℝ) : Graphon ℝ μ where
  kernel x y := if x = y then 0 else (p : ℂ)
  measurable := Measurable.ite measurableSet_diagonal measurable_const measurable_const
  herm x y := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h, Complex.conj_ofReal]
  essBound := |p|
  bounded := Filter.Eventually.of_forall fun z => by
    simp only [Function.uncurry]
    split_ifs <;> simp
  loopless x := by simp

theorem isUnitValued_constGraphon {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    (constGraphon μ p).IsUnitValued := by
  intro x y
  simp only [constGraphon]
  split_ifs <;> simp [h0, h1]

theorem measurableSet_offDiag_Ioc (a b : ℝ) :
    MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2 ∧ z.1 ∈ Set.Ioc a b ∧ z.2 ∈ Set.Ioc a b} :=
  measurableSet_diagonal.compl.inter
    ((measurable_fst measurableSet_Ioc).inter (measurable_snd measurableSet_Ioc))

/-- The planted clique on the interval `(a, b]`, punctured on the diagonal. -/
noncomputable def intervalClique (μ : Measure ℝ) (a b : ℝ) : Graphon ℝ μ where
  kernel x y := if x ≠ y ∧ x ∈ Set.Ioc a b ∧ y ∈ Set.Ioc a b then 1 else 0
  measurable := Measurable.ite (measurableSet_offDiag_Ioc a b) measurable_const
    measurable_const
  herm x y := by
    have hsw : (y ≠ x ∧ y ∈ Set.Ioc a b ∧ x ∈ Set.Ioc a b)
        ↔ (x ≠ y ∧ x ∈ Set.Ioc a b ∧ y ∈ Set.Ioc a b) :=
      ⟨fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩, fun h => ⟨Ne.symm h.1, h.2.2, h.2.1⟩⟩
    simp only [hsw]
    split_ifs <;> simp
  essBound := 1
  bounded := Filter.Eventually.of_forall fun z => by
    simp only [Function.uncurry]
    split_ifs <;> simp
  loopless x := by simp

theorem intervalClique_kernel_re (a b x y : ℝ) :
    ((intervalClique μ a b).kernel x y).re
      = if x ≠ y ∧ x ∈ Set.Ioc a b ∧ y ∈ Set.Ioc a b then 1 else 0 := by
  simp only [intervalClique]
  split_ifs <;> simp

theorem isUnitValued_intervalClique (a b : ℝ) : (intervalClique μ a b).IsUnitValued := by
  intro x y
  simp only [intervalClique]
  split_ifs <;> simp

end UnitInterval

/-! ## Measure facts on the unit interval -/

section UnitIntervalMeasure

theorem unitIntervalMeasure_singleton (c : ℝ) : unitIntervalMeasure {c} = 0 := by
  unfold unitIntervalMeasure
  rw [Measure.restrict_apply (measurableSet_singleton c)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

theorem ae_ne_unitIntervalMeasure (c : ℝ) : ∀ᵐ y ∂unitIntervalMeasure, y ≠ c := by
  rw [ae_iff]
  simpa using unitIntervalMeasure_singleton c

theorem unitIntervalMeasure_real_Ioc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    unitIntervalMeasure.real (Set.Ioc a b) = b - a := by
  have hsub : Set.Ioc a b ∩ Set.Ioc 0 1 = Set.Ioc a b :=
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc ha hb)
  rw [Measure.real, unitIntervalMeasure, Measure.restrict_apply measurableSet_Ioc, hsub,
    Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- The one-cell partition of the constant graphon on the unit interval is
equitable: singletons are null, so every point sends the same mass `p` into the
cell.  The cell is the whole interval and the coupling is `p`. -/
noncomputable def constGraphonPartition (p : ℝ) :
    @GraphonEquitablePartition ℝ _ unitIntervalMeasure Unit _ _
      (constGraphon unitIntervalMeasure p) where
  cells := fun _ => ()
  measurable_cells := measurable_const
  cell_pos := fun i => by
    have h : ((fun _ : ℝ => ()) ⁻¹' {i}) = Set.univ := by ext; simp
    rw [h, measure_univ]
    exact one_pos
  cell_finite := fun _ => measure_lt_top _ _
  uniform := by
    intro i j x y _ _
    have h : ∀ x : ℝ,
        (∫ z, (if (() : Unit) = j then (constGraphon unitIntervalMeasure p).kernel x z else 0)
          ∂unitIntervalMeasure) = ∫ _z, (p : ℂ) ∂unitIntervalMeasure := by
      intro x
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_unitIntervalMeasure x] with z hz
      simp [constGraphon, Ne.symm hz]
    exact (h x).trans (h y).symm

end UnitIntervalMeasure

/-! ## Homomorphism densities of mixtures and cliques -/

section Densities

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The Weierstrass product inequality `∏ fᵢ ≥ 1 - ∑ (1 - fᵢ)` for `fᵢ ∈ [0, 1]`. -/
theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, (1 - f i) ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have hP1 : ∏ i ∈ s, f i ≤ 1 := Finset.prod_le_one₀
      (fun i hi => h0 i (Finset.mem_insert_of_mem hi)) (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hP1)]

theorem integrable_edgeFactor [IsProbabilityMeasure μ] {k : ℕ} {W : Graphon Ω μ}
    (hW : W.IsUnitValued) (c d : Fin k) :
    Integrable (fun x : Fin k → Ω => (W.kernel (x c) (x d)).re) (Measure.pi fun _ => μ) :=
  integrable_of_measurable_of_abs_le (measurable_edgeFactor W c d) (C := 1) fun x => by
    rw [abs_of_nonneg (hW _ _).2.1]; exact (hW _ _).2.2

/-- The edge density is affine along a mixture. -/
theorem graphonHomDensity_top_mixGraphon [IsProbabilityMeasure μ] (θ : ℝ) {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) (mixGraphon θ W U)
      = (1 - θ) * graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W
        + θ * graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) U := by
  simp only [graphonHomDensity, orderedEdges_top_two, Finset.prod_singleton,
    mixGraphon_kernel_re]
  rw [integral_add ((integrable_edgeFactor hW 0 1).const_mul _)
      ((integrable_edgeFactor hU 0 1).const_mul _), integral_const_mul, integral_const_mul]

theorem graphonHomDensity_mixGraphon_zero {k : ℕ} (F : _root_.SimpleGraph (Fin k))
    [DecidableRel F.Adj] (W U : Graphon Ω μ) :
    graphonHomDensity F (mixGraphon 0 W U) = graphonHomDensity F W := by
  simp only [graphonHomDensity, mixGraphon_kernel_re]
  simp

theorem graphonHomDensity_mixGraphon_one {k : ℕ} (F : _root_.SimpleGraph (Fin k))
    [DecidableRel F.Adj] (W U : Graphon Ω μ) :
    graphonHomDensity F (mixGraphon 1 W U) = graphonHomDensity F U := by
  simp only [graphonHomDensity, mixGraphon_kernel_re]
  simp

/-- The homomorphism density is continuous along a mixture of `[0, 1]`-valued graphons. -/
theorem continuousOn_graphonHomDensity_mixGraphon [IsProbabilityMeasure μ] {k : ℕ}
    (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj] {W U : Graphon Ω μ}
    (hW : W.IsUnitValued) (hU : U.IsUnitValued) :
    ContinuousOn (fun θ => graphonHomDensity F (mixGraphon θ W U)) (Set.Icc 0 1) := by
  simp only [graphonHomDensity, mixGraphon_kernel_re]
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun θ _ => ?_) (fun θ hθ => ?_)
    (integrable_const 1) (Filter.Eventually.of_forall fun x => ?_)
  · exact (Finset.measurable_prod _ fun q _ =>
      (measurable_const.mul (measurable_edgeFactor W q.1 q.2)).add
        (measurable_const.mul (measurable_edgeFactor U q.1 q.2))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun x => ?_
    have hfac : ∀ q ∈ orderedEdges F,
        0 ≤ (1 - θ) * (W.kernel (x q.1) (x q.2)).re + θ * (U.kernel (x q.1) (x q.2)).re ∧
        (1 - θ) * (W.kernel (x q.1) (x q.2)).re + θ * (U.kernel (x q.1) (x q.2)).re ≤ 1 := by
      intro q _
      obtain ⟨-, hW0, hW1⟩ := hW (x q.1) (x q.2)
      obtain ⟨-, hU0, hU1⟩ := hU (x q.1) (x q.2)
      constructor <;> nlinarith [hθ.1, hθ.2]
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun q hq => (hfac q hq).1)]
    exact Finset.prod_le_one₀ (fun q hq => (hfac q hq).1) fun q hq => (hfac q hq).2
  · exact (continuous_finsetProd _ fun q _ => by fun_prop).continuousOn

end Densities

section CliqueDensities

theorem integral_prod_indicator_Ioc (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ x : Fin k → ℝ, ∏ i, (Set.Ioc a b).indicator 1 (x i)
        ∂(Measure.pi fun _ : Fin k => unitIntervalMeasure) = (b - a) ^ k := by
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => (Set.Ioc a b).indicator (1 : ℝ → ℝ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    integral_indicator_one measurableSet_Ioc, unitIntervalMeasure_real_Ioc ha hab hb]

/-- Two distinct coordinates of a unit-interval sample coincide with probability `0`. -/
theorem integral_coincide_eq_zero {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    ∫ x : Fin k → ℝ, (if x i = x j then (1 : ℝ) else 0)
        ∂(Measure.pi fun _ : Fin k => unitIntervalMeasure) = 0 := by
  have hmeas : Measurable fun x : Fin k → ℝ => if x i = x j then (1 : ℝ) else 0 :=
    Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j))
      measurable_const measurable_const
  have hint : Integrable (fun x : Fin k → ℝ => if x i = x j then (1 : ℝ) else 0)
      (Measure.pi fun _ : Fin k => unitIntervalMeasure) :=
    integrable_of_measurable_of_abs_le hmeas (C := 1) fun x => by split_ifs <;> simp
  rw [integral_pi_update i hint]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.update_self, Function.update_of_ne (Ne.symm hij), Pi.zero_apply]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_ne_unitIntervalMeasure (x j)] with t ht
  simp [ht]

/-- **Planted cliques are dense in every graph**: `t(F, 1_{(a, b]²}) ≥ (b - a) ^ |V(F)|`. -/
theorem le_graphonHomDensity_intervalClique {k : ℕ} (F : _root_.SimpleGraph (Fin k))
    [DecidableRel F.Adj] {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (b - a) ^ k ≤ graphonHomDensity F (intervalClique unitIntervalMeasure a b) := by
  classical
  set C := intervalClique unitIntervalMeasure a b
  set I := Set.Ioc a b
  set π := Measure.pi fun _ : Fin k => unitIntervalMeasure
  have hfac : ∀ (x : Fin k → ℝ) (q : Fin k × Fin k), 0 ≤ (C.kernel (x q.1) (x q.2)).re :=
    fun x q => (isUnitValued_intervalClique a b _ _).2.1
  have hpt : ∀ x : Fin k → ℝ,
      (∏ i, I.indicator 1 (x i)) - ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0)
        ≤ ∏ q ∈ orderedEdges F, (C.kernel (x q.1) (x q.2)).re := by
    intro x
    have hP0 : 0 ≤ ∏ q ∈ orderedEdges F, (C.kernel (x q.1) (x q.2)).re :=
      Finset.prod_nonneg fun q _ => hfac x q
    have hc0 : 0 ≤ ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun q _ => by split_ifs <;> norm_num
    by_cases hall : ∀ i, x i ∈ I
    · have hind : ∏ i, I.indicator 1 (x i) = (1 : ℝ) :=
        Finset.prod_eq_one fun i _ => by simp [Set.indicator_of_mem (hall i)]
      by_cases hco : ∃ q ∈ orderedEdges F, x q.1 = x q.2
      · obtain ⟨q, hq, hxq⟩ := hco
        have h1 : (1 : ℝ) ≤ ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun q : Fin k × Fin k =>
            if x q.1 = x q.2 then (1 : ℝ) else 0) (fun q _ => by split_ifs <;> norm_num) hq
          simpa [hxq] using this
        rw [hind]; linarith
      · push Not at hco
        have hprod : ∏ q ∈ orderedEdges F, (C.kernel (x q.1) (x q.2)).re = 1 :=
          Finset.prod_eq_one fun q hq => by
            rw [intervalClique_kernel_re]
            exact ite_eq_left_iff.mpr fun h => absurd ⟨hco q hq, hall q.1, hall q.2⟩ h
        rw [hind, hprod]; linarith
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      have hind : ∏ i, I.indicator 1 (x i) = (0 : ℝ) :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Set.indicator_of_notMem hi])
      rw [hind]; linarith
  have hind_int : Integrable (fun x : Fin k → ℝ => ∏ i, I.indicator 1 (x i)) π :=
    integrable_of_measurable_of_abs_le
      (Finset.measurable_prod _ fun i _ =>
        (measurable_const.indicator measurableSet_Ioc).comp (measurable_pi_apply i)) (C := 1)
      fun x => by
        rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ =>
          zero_le_one) _)]
        exact Finset.prod_le_one₀ (fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _ |>.trans (by simp)
  have hco_int : ∀ q : Fin k × Fin k,
      Integrable (fun x : Fin k → ℝ => if x q.1 = x q.2 then (1 : ℝ) else 0) π := fun q =>
    integrable_of_measurable_of_abs_le
      (Measurable.ite (measurableSet_eq_fun (measurable_pi_apply q.1) (measurable_pi_apply q.2))
        measurable_const measurable_const) (C := 1) fun x => by split_ifs <;> simp
  have hP_int : Integrable (fun x : Fin k → ℝ =>
      ∏ q ∈ orderedEdges F, (C.kernel (x q.1) (x q.2)).re) π :=
    integrable_of_measurable_of_abs_le
      (Finset.measurable_prod _ fun q _ => measurable_edgeFactor C q.1 q.2) (C := 1) fun x => by
        rw [abs_of_nonneg (Finset.prod_nonneg fun q _ => hfac x q)]
        exact Finset.prod_le_one₀ (fun q _ => hfac x q)
          fun q _ => (isUnitValued_intervalClique a b _ _).2.2
  have hco0 : ∫ x, ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0) ∂π = 0 := by
    rw [integral_finsetSum _ fun q _ => hco_int q]
    exact Finset.sum_eq_zero fun q hq =>
      integral_coincide_eq_zero (ne_of_lt (mem_orderedEdges.mp hq).1)
  calc (b - a) ^ k
      = (∫ x, ∏ i, I.indicator 1 (x i) ∂π)
          - ∫ x, ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0) ∂π := by
        rw [integral_prod_indicator_Ioc k ha hab hb, hco0, sub_zero]
    _ = ∫ x, ((∏ i, I.indicator 1 (x i))
          - ∑ q ∈ orderedEdges F, (if x q.1 = x q.2 then (1 : ℝ) else 0)) ∂π :=
        (integral_sub hind_int (integrable_finsetSum _ fun q _ => hco_int q)).symm
    _ ≤ graphonHomDensity F C :=
        integral_mono (hind_int.sub (integrable_finsetSum _ fun q _ => hco_int q)) hP_int hpt

/-- A planted clique on `(a, b]` has edge density `(b - a)²`. -/
theorem graphonHomDensity_top_intervalClique {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) (intervalClique unitIntervalMeasure a b)
      = (b - a) ^ 2 := by
  refine le_antisymm ?_ (le_graphonHomDensity_intervalClique _ ha hab hb)
  rw [← integral_prod_indicator_Ioc 2 ha hab hb]
  have hind0 : ∀ y : ℝ, 0 ≤ (Set.Ioc a b).indicator (1 : ℝ → ℝ) y :=
    fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  refine integral_mono (integrable_edgeFactor (isUnitValued_intervalClique a b) 0 1 |>.congr
      (Filter.Eventually.of_forall fun x => by
        simp [orderedEdges_top_two])) ?_ fun x => ?_
  · exact integrable_of_measurable_of_abs_le
      (Finset.measurable_prod _ fun i _ =>
        (measurable_const.indicator measurableSet_Ioc).comp (measurable_pi_apply i)) (C := 1)
      fun x => by
        rw [Fin.prod_univ_two, abs_of_nonneg (mul_nonneg (hind0 _) (hind0 _))]
        have h1 : ∀ y, (Set.Ioc a b).indicator (1 : ℝ → ℝ) y ≤ 1 := fun y => by
          by_cases hy : y ∈ Set.Ioc a b <;> simp [hy]
        nlinarith [h1 (x 0), h1 (x 1), hind0 (x 0), hind0 (x 1)]
  · simp only [orderedEdges_top_two, Finset.prod_singleton, Fin.prod_univ_two,
      intervalClique_kernel_re]
    split_ifs with h
    · simp [Set.indicator_of_mem h.2.1, Set.indicator_of_mem h.2.2]
    · exact mul_nonneg (hind0 _) (hind0 _)

end CliqueDensities

/-! ## Rectangle masses on the unit square -/

section Rectangles

theorem integrableOn_kernel (K : Graphon ℝ unitIntervalMeasure) (S : Set ℝ) :
    IntegrableOn (fun z : ℝ × ℝ => K.kernel z.1 z.2) (S ×ˢ S)
      (unitIntervalMeasure.prod unitIntervalMeasure) :=
  (Graphplay.ForMathlib.kernel_integrable K.measurable.aestronglyMeasurable K.bounded).integrableOn

theorem setIntegral_iter_eq_prod (K : Graphon ℝ unitIntervalMeasure) (S : Set ℝ) :
    ∫ x in S, ∫ y in S, K.kernel x y ∂unitIntervalMeasure ∂unitIntervalMeasure
      = ∫ z in S ×ˢ S, K.kernel z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure) :=
  (setIntegral_prod (fun z : ℝ × ℝ => K.kernel z.1 z.2) (integrableOn_kernel K S)).symm

theorem setIntegral_prod_mixGraphon (θ : ℝ) (W U : Graphon ℝ unitIntervalMeasure) (S : Set ℝ) :
    ∫ z in S ×ˢ S, (mixGraphon θ W U).kernel z.1 z.2
        ∂(unitIntervalMeasure.prod unitIntervalMeasure)
      = ((1 - θ : ℝ) : ℂ) * ∫ z in S ×ˢ S, W.kernel z.1 z.2
            ∂(unitIntervalMeasure.prod unitIntervalMeasure)
        + ((θ : ℝ) : ℂ) * ∫ z in S ×ˢ S, U.kernel z.1 z.2
            ∂(unitIntervalMeasure.prod unitIntervalMeasure) := by
  simp only [mixGraphon]
  rw [integral_add ((integrableOn_kernel W S).const_mul _) ((integrableOn_kernel U S).const_mul _),
    integral_const_mul, integral_const_mul]

/-- A kernel equal to the constant `c` off the diagonal of `S × S` has mass `μ(S)² c` there. -/
theorem setIntegral_prod_eq_of_offDiag (K : Graphon ℝ unitIntervalMeasure) {S : Set ℝ}
    (hS : MeasurableSet S) (c : ℂ) (h : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → K.kernel x y = c) :
    ∫ z in S ×ˢ S, K.kernel z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure)
      = ((unitIntervalMeasure.real S ^ 2 : ℝ) : ℂ) * c := by
  rw [← setIntegral_iter_eq_prod]
  have hin : Set.EqOn (fun x => ∫ y in S, K.kernel x y ∂unitIntervalMeasure)
      (fun _ => ((unitIntervalMeasure.real S : ℝ) : ℂ) * c) S := by
    intro x hx
    have hc : ∫ y in S, K.kernel x y ∂unitIntervalMeasure = ∫ _ in S, c ∂unitIntervalMeasure := by
      refine integral_congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' hS]
      filter_upwards [ae_ne_unitIntervalMeasure x] with y hyx hy
      exact h x hx y hy (Ne.symm hyx)
    simp only [hc, setIntegral_const, Complex.real_smul]
  rw [setIntegral_congr_fun hS hin, setIntegral_const, Complex.real_smul]
  push_cast; ring

end Rectangles

end Graphon

namespace Sidorenko

open Graphon

section Forcing

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {k : ℕ} (F : _root_.SimpleGraph (Fin k)) [DecidableRel F.Adj]

omit [DecidableRel F.Adj] in
/-- For distinct coordinates, the edge factor integrates to the edge density. -/
theorem integral_edgeFactor_eq [IsProbabilityMeasure μ] (W : Graphon Ω μ) {i j : Fin k}
    (hij : i ≠ j) :
    ∫ x : Fin k → Ω, (W.kernel (x i) (x j)).re ∂(Measure.pi fun _ => μ)
      = graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W := by
  have hφ : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab hij
    · exact absurd hab.symm hij
    · rfl
  rw [← integral_pull_of_injective (⊤ : _root_.SimpleGraph (Fin 2)) W hφ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [pull, orderedEdges_top_two]

theorem integrable_edgeProduct [IsProbabilityMeasure μ] {W : Graphon Ω μ}
    (hW : W.IsUnitValued) :
    Integrable (fun x : Fin k → Ω => ∏ q ∈ orderedEdges F, (W.kernel (x q.1) (x q.2)).re)
      (Measure.pi fun _ => μ) :=
  integrable_of_measurable_of_abs_le
    (Finset.measurable_prod _ fun q _ => measurable_edgeFactor W q.1 q.2) (C := 1) fun x => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun q _ => (hW _ _).2.1)]
      exact Finset.prod_le_one₀ (fun q _ => (hW _ _).2.1) fun q _ => (hW _ _).2.2

/-- A Sidorenko violation forces the edge density strictly between `0` and `1`. -/
theorem edgeDensity_pos_lt_one_of_graphonViolation [IsProbabilityMeasure μ]
    (he : 1 ≤ F.edgeFinset.card) {W : Graphon Ω μ} (hW : W.IsUnitValued)
    (hv : GraphonViolation F W) :
    0 < graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ∧
      graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W < 1 := by
  classical
  unfold GraphonViolation at hv
  have htF0 : 0 ≤ graphonHomDensity F W :=
    integral_nonneg fun x => Finset.prod_nonneg fun q _ => (hW _ _).2.1
  have hp0 : 0 ≤ graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W :=
    integral_nonneg fun x => Finset.prod_nonneg fun q _ => (hW _ _).2.1
  have hp1 : graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ≤ 1 := by
    calc graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W
        ≤ ∫ _x : Fin 2 → Ω, (1 : ℝ) ∂(Measure.pi fun _ => μ) :=
          integral_mono (integrable_edgeProduct _ hW) (integrable_const 1) fun x =>
            Finset.prod_le_one₀ (fun q _ => (hW _ _).2.1) fun q _ => (hW _ _).2.2
      _ = 1 := by simp
  refine ⟨lt_of_le_of_ne hp0 fun h0 => ?_, lt_of_le_of_ne hp1 fun h1 => ?_⟩
  · rw [← h0, zero_pow (by omega)] at hv
    linarith
  · set π := Measure.pi fun _ : Fin k => μ
    have hg : ∀ q : Fin k × Fin k,
        Integrable (fun x : Fin k → Ω => 1 - (W.kernel (x q.1) (x q.2)).re) π :=
      fun q => (integrable_const 1).sub (integrable_edgeFactor hW q.1 q.2)
    have hsub : ∀ q ∈ orderedEdges F, ∫ x, (1 - (W.kernel (x q.1) (x q.2)).re) ∂π = 0 := by
      intro q hq
      rw [integral_sub (integrable_const 1) (integrable_edgeFactor hW q.1 q.2),
        integral_edgeFactor_eq W (ne_of_lt (mem_orderedEdges.mp hq).1), h1]
      simp
    have hlow : 1 ≤ graphonHomDensity F W := by
      calc (1 : ℝ)
          = ∫ x, (1 - ∑ q ∈ orderedEdges F, (1 - (W.kernel (x q.1) (x q.2)).re)) ∂π := by
            rw [integral_sub (integrable_const 1) (integrable_finsetSum _ fun q _ => hg q),
              integral_finsetSum _ fun q _ => hg q, Finset.sum_eq_zero hsub]
            simp
        _ ≤ graphonHomDensity F W :=
            integral_mono ((integrable_const 1).sub (integrable_finsetSum _ fun q _ => hg q))
              (integrable_edgeProduct F hW) fun x =>
              one_sub_sum_le_prod _ _ (fun q _ => (hW _ _).2.1) fun q _ => (hW _ _).2.2
    rw [h1, one_pow] at hv
    linarith

/-- `F` is **forcing** (on the unit interval) if every `[0, 1]`-valued graphon `W` with
`t(F, W) = t(K₂, W) ^ e(F)` is quasirandom: its cut norm distance to the constant graphon of
density `t(K₂, W)` vanishes.  For a constant graphon the labelled cut norm used here agrees
with the cut distance, since the constant graphon is invariant under measure-preserving
relabelling. -/
def IsForcing : Prop :=
  ∀ W : Graphon ℝ unitIntervalMeasure, W.IsUnitValued →
    graphonHomDensity F W
        = graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ F.edgeFinset.card →
      cutNormDiff W
        (constGraphon unitIntervalMeasure (graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W))
        = 0

/-- **A Sidorenko violation produces a non-quasirandom graphon with Sidorenko-extremal
density** (OpenAI Math `f161`, Corollary 1.3).  If `2 e(F) > |V(F)|` and a `[0, 1]`-valued
graphon `W` violates Sidorenko's inequality for `F`, there is a `[0, 1]`-valued graphon `W'`
with the same edge density `p`, with `t(F, W') = p ^ e(F)`, and at positive cut norm distance
from the constant graphon `p`. -/
theorem exists_nonQuasirandom_of_graphonViolation (hk : k < 2 * F.edgeFinset.card)
    {W : Graphon ℝ unitIntervalMeasure} (hW : W.IsUnitValued) (hv : GraphonViolation F W) :
    ∃ W' : Graphon ℝ unitIntervalMeasure, W'.IsUnitValued ∧
      graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W'
        = graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ∧
      graphonHomDensity F W'
        = graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W ^ F.edgeFinset.card ∧
      0 < cutNormDiff W'
        (constGraphon unitIntervalMeasure (graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W)) := by
  classical
  have he : 1 ≤ F.edgeFinset.card := by omega
  obtain ⟨hp0, hp1⟩ := edgeDensity_pos_lt_one_of_graphonViolation F he hW hv
  unfold GraphonViolation at hv
  set p := graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2)) W with hp
  set e := F.edgeFinset.card with he_def
  set s := Real.sqrt p with hs_def
  have hs0 : 0 < s := Real.sqrt_pos.mpr hp0
  have hs1 : s < 1 := (Real.sqrt_lt' one_pos).mpr (by rw [one_pow]; exact hp1)
  have hss : s ^ 2 = p := Real.sq_sqrt hp0.le
  have hpe : p ^ e < s ^ k := by
    rw [← hss, ← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ hs0 hs1 hk
  -- Along the segment from `W` to a clique of side `s`, the edge density stays `p` and
  -- `t(F, ·)` crosses `p ^ e`.
  have key : ∀ a : ℝ, 0 ≤ a → a + s ≤ 1 → ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      graphonHomDensity F (mixGraphon θ W (intervalClique unitIntervalMeasure a (a + s)))
          = p ^ e ∧
        graphonHomDensity (⊤ : _root_.SimpleGraph (Fin 2))
          (mixGraphon θ W (intervalClique unitIntervalMeasure a (a + s))) = p := by
    intro a ha has
    have hC := isUnitValued_intervalClique (μ := unitIntervalMeasure) a (a + s)
    have hlow : graphonHomDensity F
        (mixGraphon 0 W (intervalClique unitIntervalMeasure a (a + s))) < p ^ e := by
      rw [graphonHomDensity_mixGraphon_zero]; exact hv
    have hhigh : p ^ e < graphonHomDensity F
        (mixGraphon 1 W (intervalClique unitIntervalMeasure a (a + s))) := by
      rw [graphonHomDensity_mixGraphon_one]
      have h := le_graphonHomDensity_intervalClique F ha (by linarith) has
      rw [add_sub_cancel_left] at h
      linarith
    obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Icc zero_le_one
      (continuousOn_graphonHomDensity_mixGraphon F hW hC) ⟨hlow.le, hhigh.le⟩
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩, hθv, ?_⟩
    · rintro rfl; exact hlow.ne hθv
    · rintro rfl; exact hhigh.ne' hθv
    · rw [graphonHomDensity_top_mixGraphon θ hW hC,
        graphonHomDensity_top_intervalClique ha (by linarith) has, add_sub_cancel_left, hss]
      ring
  obtain ⟨θ₁, hθ₁, hF₁, hK₁⟩ := key 0 le_rfl (by linarith)
  obtain ⟨θ₂, hθ₂, hF₂, hK₂⟩ := key (1 - s) (by linarith) (by linarith)
  have hU₁ := isUnitValued_mixGraphon hθ₁.1.le hθ₁.2.le hW
    (isUnitValued_intervalClique (μ := unitIntervalMeasure) 0 (0 + s))
  have hU₂ := isUnitValued_mixGraphon hθ₂.1.le hθ₂.2.le hW
    (isUnitValued_intervalClique (μ := unitIntervalMeasure) (1 - s) (1 - s + s))
  by_cases h₁ : 0 < cutNormDiff (mixGraphon θ₁ W (intervalClique unitIntervalMeasure 0 (0 + s)))
      (constGraphon unitIntervalMeasure p)
  · exact ⟨_, hU₁, hK₁, hF₁, h₁⟩
  by_cases h₂ : 0 < cutNormDiff
      (mixGraphon θ₂ W (intervalClique unitIntervalMeasure (1 - s) (1 - s + s)))
      (constGraphon unitIntervalMeasure p)
  · exact ⟨_, hU₂, hK₂, hF₂, h₂⟩
  exfalso
  have hz₁ := le_antisymm (not_lt.mp h₁) (cutNormDiff_nonneg _ _)
  have hz₂ := le_antisymm (not_lt.mp h₂) (cutNormDiff_nonneg _ _)
  -- On the square `(0, m]²` the first clique is `1` and the second is `0`.
  set m := min s (1 - s) with hm_def
  have hm0 : 0 < m := lt_min hs0 (by linarith)
  have hms : m ≤ s := min_le_left _ _
  have hm1s : m ≤ 1 - s := min_le_right _ _
  set S := Set.Ioc (0 : ℝ) m with hS_def
  have hS : MeasurableSet S := measurableSet_Ioc
  have hμS : unitIntervalMeasure.real S = m :=
    (unitIntervalMeasure_real_Ioc le_rfl hm0.le (by linarith)).trans (sub_zero m)
  have rect : ∀ V : Graphon ℝ unitIntervalMeasure,
      cutNormDiff V (constGraphon unitIntervalMeasure p) = 0 →
      ∫ z in S ×ˢ S, V.kernel z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure)
        = ∫ z in S ×ˢ S, (constGraphon unitIntervalMeasure p).kernel z.1 z.2
            ∂(unitIntervalMeasure.prod unitIntervalMeasure) := by
    intro V hV
    have h := norm_setIntegral_sub_le_cutNormDiff V (constGraphon unitIntervalMeasure p) hS hS
    rw [hV] at h
    have h0 := norm_le_zero_iff.mp h
    rw [← setIntegral_prod (fun z : ℝ × ℝ =>
        V.kernel z.1 z.2 - (constGraphon unitIntervalMeasure p).kernel z.1 z.2)
        ((integrableOn_kernel V S).sub (integrableOn_kernel _ S)),
      integral_sub (integrableOn_kernel V S) (integrableOn_kernel _ S)] at h0
    exact sub_eq_zero.mp h0
  have hconst : ∫ z in S ×ˢ S, (constGraphon unitIntervalMeasure p).kernel z.1 z.2
      ∂(unitIntervalMeasure.prod unitIntervalMeasure) = ((m ^ 2 : ℝ) : ℂ) * (p : ℂ) := by
    rw [setIntegral_prod_eq_of_offDiag _ hS (p : ℂ) fun x _ y _ hxy => by
      simp [constGraphon, hxy], hμS]
  have hC₁ : ∫ z in S ×ˢ S, (intervalClique unitIntervalMeasure 0 (0 + s)).kernel z.1 z.2
      ∂(unitIntervalMeasure.prod unitIntervalMeasure) = ((m ^ 2 : ℝ) : ℂ) * 1 := by
    rw [setIntegral_prod_eq_of_offDiag _ hS 1 fun x hx y hy hxy => ?_, hμS]
    simp only [intervalClique]
    exact ite_eq_left_iff.mpr fun hn => absurd
      ⟨hxy, ⟨hx.1, by linarith [hx.2]⟩, ⟨hy.1, by linarith [hy.2]⟩⟩ hn
  have hC₂ : ∫ z in S ×ˢ S, (intervalClique unitIntervalMeasure (1 - s) (1 - s + s)).kernel
      z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure) = ((m ^ 2 : ℝ) : ℂ) * 0 := by
    rw [setIntegral_prod_eq_of_offDiag _ hS 0 fun x hx y _ _ => ?_, hμS]
    simp only [intervalClique]
    exact ite_eq_right_iff.mpr fun hc => absurd hc.2.1.1 (by linarith [hx.2])
  have e₁ := rect _ hz₁
  have e₂ := rect _ hz₂
  rw [setIntegral_prod_mixGraphon, hC₁, hconst] at e₁
  rw [setIntegral_prod_mixGraphon, hC₂, hconst] at e₂
  set a := (∫ z in S ×ˢ S, W.kernel z.1 z.2 ∂(unitIntervalMeasure.prod unitIntervalMeasure)).re
  have r₁ := congrArg Complex.re e₁
  have r₂ := congrArg Complex.re e₂
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, mul_one, mul_zero,
    add_zero] at r₁ r₂
  have hM : 0 < m ^ 2 := by positivity
  have ha : 0 < a := by
    by_contra h
    push Not at h
    have : (1 - θ₂) * a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hθ₂.2]) h
    nlinarith [mul_pos hM hp0]
  have hgap : m ^ 2 * p < a := by linarith [mul_pos hθ₂.1 ha]
  have hpos : 0 < (1 - θ₁) * (a - m ^ 2 * p) := mul_pos (by linarith [hθ₁.2]) (by linarith)
  have hneg : θ₁ * m ^ 2 * (p - 1) < 0 := mul_neg_of_pos_of_neg (mul_pos hθ₁.1 hM) (by linarith)
  nlinarith

/-- **Sidorenko violation implies forcing failure** (OpenAI Math `f161`, Corollary 1.3): if
`2 e(F) > |V(F)|` and some `[0, 1]`-valued graphon violates Sidorenko's inequality for `F`,
then `F` is not forcing. -/
theorem not_isForcing_of_graphonViolation (hk : k < 2 * F.edgeFinset.card)
    {W : Graphon ℝ unitIntervalMeasure} (hW : W.IsUnitValued) (hv : GraphonViolation F W) :
    ¬ IsForcing F := by
  intro hF
  obtain ⟨W', hW', hK, hFW, hpos⟩ := exists_nonQuasirandom_of_graphonViolation F hk hW hv
  have h0 := hF W' hW' (by rw [hFW, hK])
  rw [hK] at h0
  linarith

/-- For the incidence graph of `f161`, any graphon violation of Sidorenko's inequality rules
out forcing.  The existence of such a violation is the main theorem of `f161` and is not
formalised here. -/
theorem not_isForcing_sidorenkoGraphFin35_of_graphonViolation
    {W : Graphon ℝ unitIntervalMeasure} (hW : W.IsUnitValued)
    (hv : GraphonViolation sidorenkoGraphFin35 W) : ¬ IsForcing sidorenkoGraphFin35 := by
  have hk : 35 < 2 * sidorenkoGraphFin35.edgeFinset.card :=
    two_mul_card_edgeFinset_sidorenkoGraphFin35
  apply not_isForcing_of_graphonViolation sidorenkoGraphFin35 hk hW
  exact hv

end Forcing

end Sidorenko

end Graphplay
