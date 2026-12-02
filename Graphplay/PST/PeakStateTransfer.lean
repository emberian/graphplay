/-
# Graphplay.PST.PeakStateTransfer

**Peak State Transfer, Universal Spectral Bounds, Sedentariness Exclusion, and
Single-Qubit Post-Selected Fidelity** for continuous-time quantum walks.

When perfect state transfer (`IsPST`, amplitude `1`) between vertices `u` and `v`
is impossible — for instance because `u` and `v` fail cospectrality or strong
cospectrality — the transition amplitude `‖U(t)_{v,u}‖` is universally bounded
above by the `(v, u)` entry of the spectral **bounding matrix**

  `M_{v,u} = ∑_{λ ∈ spec(G)} ‖(E_λ)_{v,u}‖ ≤ 1`.

**Peak state transfer** (`IsPeakST G u v τ`) occurs when `M_{v,u} > 0` and this
universal spectral upper bound is achieved at time `τ`:
`‖U(τ)_{v,u}‖ = M_{v,u}`.

## Main results

1. **Bounding matrix & universal spectral bounds** (`specFinset`, `boundingMatrix`):
   * `norm_evolve_le_boundingMatrix` : `‖G.evolve t v u‖ ≤ boundingMatrix G v u`.
   * `boundingMatrix_diag` : `boundingMatrix G u u = 1`.
   * `norm_eigenProjEntry_le_sqrt_diag` : Cauchy–Schwarz on each eigenspace
     projector entry `‖(E_λ)_{u,v}‖ ≤ √((E_λ)_{u,u} (E_λ)_{v,v})`.
   * `boundingMatrix_le_one` : `boundingMatrix G v u ≤ 1`.
   * `boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral` and
     `boundingMatrix_eq_one_iff_isStronglyCospectral` : saturation `M_{v,u} = 1`
     holds iff `u` and `v` are cospectral and strongly cospectral.
2. **Phase-alignment characterization** (`isPeakST_iff_phase_aligned`,
   Coutinho–Guo–Schmeits `arXiv:2505.11986`, Lemma 5.2): `IsPeakST G u v τ`
   holds iff `0 < M_{v,u}` and there exists a unit complex phase `γ` such that
   `e^{-iτλ} (E_λ)_{v,u} = γ ‖(E_λ)_{v,u}‖` for every eigenvalue `λ`.
3. **Destructive interference at double peak time**
   (`evolve_two_mul_eq_zero_of_isPeakST`, `arXiv:2505.11986`, Remark 5.6):
   when `G.adj` is symmetric (or `(E_λ)_{v,u}` is real for all `λ`) and `u ≠ v`,
   `IsPeakST G u v τ` forces `G.evolve (2 * τ) v u = 0`.
4. **Sharp post-selected single-qubit fidelity** (`postSelected_arrival_prob_ge`,
   `postSelected_sqFidelity_ge`, `postSelected_sqFidelity_eq_at_worst_case`,
   `arXiv:2505.11986`, Lemma 4.1): arrival probability `≥ b²` and worst-case
   squared fidelity `≥ 4b / (1 + b)²` achieved sharply at `x = b / (1 + b)`.
5. **Sedentariness exclusion** (`IsSedentary`, `isSedentary_of_eigenProjDiag_gt_half`,
   `IsSedentary.norm_evolve_le_and_not_isPGST`, `arXiv:2610.07673`, Thm 2.11 and
   Prop 2.13): if `(E_θ)_{u,u} > 1/2` then `u` is `(2 (E_θ)_{u,u} - 1)`-sedentary,
   and `C`-sedentariness at `u` bounds off-diagonal amplitudes by `√(1 - C²)`
   and rules out `IsPGST G u v` for all `v ≠ u`.
6. **Equitable quotient Peak ST lift (`↔`) and Cartesian product closure**
   (`EquitablePartition.cellUniformPeakST_iff_quotientPeakST`,
   `EquitablePartition.cellUniformPeakST_iff_symmQuotientGraph_isPeakST`,
   `IsPeakST.cartesianProduct`, `arXiv:2610.07673`, Thm 4.2).

## References

* Coutinho, Guo, Schmeits, *Peak State Transfer*, `arXiv:2505.11986` (2025/2026).
* `arXiv:2610.20855` (2026).
* `arXiv:2610.07673` (2026).
-/

import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.Cospectrality
import Graphplay.PST.GodsilRatio
import Graphplay.PST.QuotientIff
import Graphplay.Product
import Graphplay.Product.PST

open scoped Matrix Kronecker
open NormedSpace

universe u v w

namespace Graphplay

section General

variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ## 1. Distinct spectrum, bounding matrix, and universal bounds -/

/-- The finite set of distinct real eigenvalues of `G.adj`. -/
noncomputable def specFinset (G : WeightedGraph V) : Finset ℝ :=
  Finset.univ.image G.herm.eigenvalues

theorem mem_specFinset_iff (G : WeightedGraph V) (lam : ℝ) :
    lam ∈ specFinset G ↔ lam ∈ Set.range G.herm.eigenvalues := by
  simp [specFinset]

/-- Spectral expansion of the propagator entry over `specFinset G`. -/
theorem evolve_eq_sum_specFinset (G : WeightedGraph V) (t : ℝ) (v u : V) :
    G.evolve t v u =
      ∑ lam ∈ specFinset G,
        Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) * eigenProjEntry G lam v u := by
  rw [PST.evolve_eq_projSum G t v u]
  unfold specFinset
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProjEntry_eq_local]
  congr 2
  ring

/-- Completeness of spectral projector entries over `specFinset G`. -/
theorem sum_specFinset_eigenProjEntry (G : WeightedGraph V) (v u : V) :
    ∑ lam ∈ specFinset G, eigenProjEntry G lam v u = (1 : Matrix V V ℂ) v u := by
  have h := congrFun (congrFun (PST.sum_eigenProj G) v) u
  rw [Matrix.sum_apply] at h
  unfold specFinset
  rw [← h]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProjEntry_eq_local, PST.eigenProj_apply]

/-- Completeness of diagonal spectral weights: `∑_{λ ∈ spec(G)} (E_λ)_{u,u} = 1`. -/
theorem sum_specFinset_eigenProjDiag (G : WeightedGraph V) (u : V) :
    ∑ lam ∈ specFinset G, eigenProjDiag G lam u = 1 := by
  unfold specFinset
  rw [← PST.sum_eigenProjDiag G u]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  exact eigenProjDiag_eq_local G lam u

/-- The **bounding matrix** `M(G)` of a weighted graph `G`, with entries
`M_{u,v} = ∑_{λ ∈ spec(G)} ‖(E_λ)_{u,v}‖`. -/
noncomputable def boundingMatrix (G : WeightedGraph V) : Matrix V V ℝ :=
  fun u v => ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖

@[simp]
theorem boundingMatrix_apply (G : WeightedGraph V) (u v : V) :
    boundingMatrix G u v = ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖ :=
  rfl

theorem boundingMatrix_nonneg (G : WeightedGraph V) (u v : V) :
    0 ≤ boundingMatrix G u v :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The bounding matrix is symmetric (`M_{u,v} = M_{v,u}`), since each spectral
projector is Hermitian (`(E_λ)_{v,u} = conj (E_λ)_{u,v}`). -/
theorem boundingMatrix_symm (G : WeightedGraph V) (u v : V) :
    boundingMatrix G u v = boundingMatrix G v u := by
  simp only [boundingMatrix_apply]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProjEntry_conj_symm G lam u v, norm_star]

/-- **Universal upper bound**: at every time `t`, the transition amplitude
`‖U(t)_{v,u}‖` is bounded above by `boundingMatrix G v u`. -/
theorem norm_evolve_le_boundingMatrix (G : WeightedGraph V) (t : ℝ) (v u : V) :
    ‖G.evolve t v u‖ ≤ boundingMatrix G v u := by
  rw [evolve_eq_sum_specFinset, boundingMatrix_apply]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  have hexp : ‖Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, hexp, one_mul]

/-- Diagonal entries of the bounding matrix equal `1`. -/
theorem boundingMatrix_diag (G : WeightedGraph V) (u : V) :
    boundingMatrix G u u = 1 := by
  rw [boundingMatrix_apply, ← sum_specFinset_eigenProjDiag G u]
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProjEntry_diag_eq_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (eigenProjDiag_nonneg G lam u)]

/-- **Squared Cauchy–Schwarz inequality for spectral projectors**:
`‖(E_λ)_{u,v}‖² ≤ (E_λ)_{u,u} · (E_λ)_{v,v}`. -/
theorem norm_eigenProjEntry_sq_le_diag_mul (G : WeightedGraph V) (lam : ℝ) (u v : V) :
    ‖eigenProjEntry G lam u v‖ ^ 2 ≤ eigenProjDiag G lam u * eigenProjDiag G lam v := by
  rw [eigenProjEntry_eq_local, eigenProjDiag_eq_local, eigenProjDiag_eq_local]
  set E := PST.eigenProjEntryLocal G lam u v
  set du := PST.eigenProjDiagLocal G lam u
  set dv := PST.eigenProjDiagLocal G lam v
  by_cases hdv : dv = 0
  · have hzero : ∀ i : V, G.herm.eigenvalues i = lam → PST.eigU G v i = 0 := by
      intro i hi
      have hsum : ∑ j : V, (if G.herm.eigenvalues j = lam then ‖PST.eigU G v j‖ ^ 2 else 0) = 0 :=
        hdv
      have hnn : ∀ j ∈ (Finset.univ : Finset V),
          0 ≤ (if G.herm.eigenvalues j = lam then ‖PST.eigU G v j‖ ^ 2 else 0) := by
        intro j _
        split_ifs
        · positivity
        · exact le_rfl
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte, sq_eq_zero_iff, norm_eq_zero] at hterm
      exact hterm
    have hE0 : E = 0 := by
      unfold E PST.eigenProjEntryLocal
      refine Finset.sum_eq_zero (fun i _ => ?_)
      split_ifs with hi
      · rw [hzero i hi, star_zero, mul_zero]
      · rfl
    rw [hE0, hdv, norm_zero, mul_zero]
    norm_num
  · have hdv_pos : 0 < dv :=
      lt_of_le_of_ne (PST.eigenProjDiagLocal_nonneg G lam v) (Ne.symm hdv)
    have hgram_nonneg :
        0 ≤ ∑ i : V,
          (if G.herm.eigenvalues i = lam
            then Complex.normSq ((dv : ℂ) * PST.eigU G u i - E * PST.eigU G v i)
            else 0) := by
      refine Finset.sum_nonneg (fun i _ => ?_)
      split_ifs
      · exact Complex.normSq_nonneg _
      · exact le_rfl
    have hgram_eq :
        ((∑ i : V,
          (if G.herm.eigenvalues i = lam
            then Complex.normSq ((dv : ℂ) * PST.eigU G u i - E * PST.eigU G v i)
            else 0) : ℝ) : ℂ) =
          (dv : ℂ) * ((du : ℂ) * (dv : ℂ) - E * star E) := by
      have hterm : ∀ i : V,
          ((if G.herm.eigenvalues i = lam
              then Complex.normSq ((dv : ℂ) * PST.eigU G u i - E * PST.eigU G v i)
              else 0 : ℝ) : ℂ) =
            (dv : ℂ) ^ 2 * (if G.herm.eigenvalues i = lam then (‖PST.eigU G u i‖ ^ 2 : ℂ) else 0) -
            (dv : ℂ) * star E *
              (if G.herm.eigenvalues i = lam then PST.eigU G u i * star (PST.eigU G v i) else 0) -
            (dv : ℂ) * E * star
              (if G.herm.eigenvalues i = lam then PST.eigU G u i * star (PST.eigU G v i) else 0) +
            (E * star E) *
              (if G.herm.eigenvalues i = lam then (‖PST.eigU G v i‖ ^ 2 : ℂ) else 0) := by
        intro i
        split_ifs with hi
        · rw [Complex.normSq_eq_conj_mul_self, mul_comm (starRingEnd ℂ _), ← Complex.star_def]
          have hu : PST.eigU G u i * star (PST.eigU G u i) = (‖PST.eigU G u i‖ ^ 2 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          have hv : PST.eigU G v i * star (PST.eigU G v i) = (‖PST.eigU G v i‖ ^ 2 : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
          have hdvstar : star (dv : ℂ) = (dv : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          have hcross_star :
              star (PST.eigU G u i * star (PST.eigU G v i)) =
                PST.eigU G v i * star (PST.eigU G u i) := by
            rw [star_mul', star_star, mul_comm]
          rw [star_sub, star_mul', star_mul', hdvstar, hcross_star]
          linear_combination (dv : ℂ) ^ 2 * hu + (E * star E) * hv
        · simp
      rw [Complex.ofReal_sum, Finset.sum_congr rfl (fun i _ => hterm i)]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← star_sum]
      have hduC : (∑ i : V, if G.herm.eigenvalues i = lam then (‖PST.eigU G u i‖ ^ 2 : ℂ) else 0) =
          (du : ℂ) := by
        unfold du PST.eigenProjDiagLocal
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      have hdvC : (∑ i : V, if G.herm.eigenvalues i = lam then (‖PST.eigU G v i‖ ^ 2 : ℂ) else 0) =
          (dv : ℂ) := by
        unfold dv PST.eigenProjDiagLocal
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        split_ifs <;> simp
      have hEC : (∑ i : V, if G.herm.eigenvalues i = lam
          then PST.eigU G u i * star (PST.eigU G v i) else 0) = E := rfl
      rw [hduC, hdvC, hEC]
      ring
    have hEE : E * star E = ((‖E‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hEE] at hgram_eq
    have hreal :
        (∑ i : V,
          if G.herm.eigenvalues i = lam
            then Complex.normSq ((dv : ℂ) * PST.eigU G u i - E * PST.eigU G v i)
            else 0) = dv * (du * dv - ‖E‖ ^ 2) := by
      exact_mod_cast hgram_eq
    rw [hreal] at hgram_nonneg
    nlinarith [hgram_nonneg, hdv_pos]

/-- **Cauchy–Schwarz inequality for spectral projector entries**:
`‖(E_λ)_{u,v}‖ ≤ √((E_λ)_{u,u} · (E_λ)_{v,v})`. -/
theorem norm_eigenProjEntry_le_sqrt_diag (G : WeightedGraph V) (lam : ℝ) (u v : V) :
    ‖eigenProjEntry G lam u v‖ ≤ Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (norm_eigenProjEntry_sq_le_diag_mul G lam u v)

/-- Every entry of the bounding matrix is at most `1`. -/
theorem boundingMatrix_le_one (G : WeightedGraph V) (v u : V) :
    boundingMatrix G v u ≤ 1 := by
  have hterm : ∀ lam ∈ specFinset G,
      ‖eigenProjEntry G lam v u‖ ≤ (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 := by
    intro lam _
    have hcs := norm_eigenProjEntry_le_sqrt_diag G lam v u
    have hamgm : Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) ≤
        (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 := by
      have hv := eigenProjDiag_nonneg G lam v
      have hu := eigenProjDiag_nonneg G lam u
      have hsq : 0 ≤ (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 :=
        sq_nonneg _
      have hexp :
          (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 =
            eigenProjDiag G lam v + eigenProjDiag G lam u -
              2 * Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) := by
        rw [Real.sqrt_mul hv]
        nlinarith [Real.sq_sqrt hv, Real.sq_sqrt hu]
      linarith
    exact hcs.trans hamgm
  calc boundingMatrix G v u
      ≤ ∑ lam ∈ specFinset G, (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 :=
        Finset.sum_le_sum hterm
    _ = ((∑ lam ∈ specFinset G, eigenProjDiag G lam v) +
          (∑ lam ∈ specFinset G, eigenProjDiag G lam u)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by
        rw [sum_specFinset_eigenProjDiag G v, sum_specFinset_eigenProjDiag G u]
        norm_num

/-- **Saturation of the universal spectral bound (`M_{v,u} = 1`)**:
`boundingMatrix G v u = 1` iff `u` and `v` are both cospectral (`IsCospectral G u v`)
and parallel on every eigenspace (`IsStronglyCospectral G u v`).

Note that in `Graphplay.PST.Cospectrality`, textbook strong cospectrality
(`E_λ e_u = ε_λ E_λ e_v`, `‖ε_λ‖ = 1`) is factored into `IsCospectral` (equal
diagonal weights) and `IsStronglyCospectral` (eigenspace parallelism). -/
theorem boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral
    (G : WeightedGraph V) (u v : V) :
    boundingMatrix G v u = 1 ↔ IsCospectral G u v ∧ IsStronglyCospectral G u v := by
  constructor
  · intro hM
    have hcs_all : ∀ lam ∈ specFinset G,
        ‖eigenProjEntry G lam v u‖ ≤ Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) :=
      fun lam _ => norm_eigenProjEntry_le_sqrt_diag G lam v u
    have hamgm_all : ∀ lam ∈ specFinset G,
        Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) ≤
          (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 := by
      intro lam _
      have hv := eigenProjDiag_nonneg G lam v
      have hu := eigenProjDiag_nonneg G lam u
      have hsq : 0 ≤ (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 :=
        sq_nonneg _
      have hexp :
          (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 =
            eigenProjDiag G lam v + eigenProjDiag G lam u -
              2 * Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) := by
        rw [Real.sqrt_mul hv]
        nlinarith [Real.sq_sqrt hv, Real.sq_sqrt hu]
      linarith
    have hsum_top :
        ∑ lam ∈ specFinset G, (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_specFinset_eigenProjDiag G v, sum_specFinset_eigenProjDiag G u]
      norm_num
    have hdiff_zero :
        ∑ lam ∈ specFinset G,
          ((eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 - ‖eigenProjEntry G lam v u‖) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_top, ← boundingMatrix_apply, hM, sub_self]
    have hdiff_nn : ∀ lam ∈ specFinset G,
        0 ≤ (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 - ‖eigenProjEntry G lam v u‖ := by
      intro lam hlam
      linarith [hcs_all lam hlam, hamgm_all lam hlam]
    have heq_each := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_zero
    have hcosp : IsCospectral G u v := by
      intro lam hlam
      have hmem : lam ∈ specFinset G := (mem_specFinset_iff G lam).mpr hlam
      have heq := heq_each lam hmem
      have h1 := hcs_all lam hmem
      have h2 := hamgm_all lam hmem
      have ham_eq : Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) =
          (eigenProjDiag G lam v + eigenProjDiag G lam u) / 2 := by linarith
      have hv := eigenProjDiag_nonneg G lam v
      have hu := eigenProjDiag_nonneg G lam u
      have hsq_zero :
          (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 = 0 := by
        have hexp :
            (Real.sqrt (eigenProjDiag G lam v) - Real.sqrt (eigenProjDiag G lam u)) ^ 2 =
              eigenProjDiag G lam v + eigenProjDiag G lam u -
                2 * Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) := by
          rw [Real.sqrt_mul hv]
          nlinarith [Real.sq_sqrt hv, Real.sq_sqrt hu]
        linarith
      have hsqrt_eq : Real.sqrt (eigenProjDiag G lam u) = Real.sqrt (eigenProjDiag G lam v) := by
        linarith [sq_eq_zero_iff.mp hsq_zero]
      rw [← Real.sq_sqrt hu, ← Real.sq_sqrt hv, hsqrt_eq]
    refine ⟨hcosp, ?_⟩
    intro lam hlam
    have hmem : lam ∈ specFinset G := (mem_specFinset_iff G lam).mpr hlam
    have heq := heq_each lam hmem
    have h1 := hcs_all lam hmem
    have h2 := hamgm_all lam hmem
    have hnorm_eq : ‖eigenProjEntry G lam u v‖ =
        Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by
      have hvu : ‖eigenProjEntry G lam v u‖ =
          Real.sqrt (eigenProjDiag G lam v * eigenProjDiag G lam u) := by linarith
      rw [eigenProjEntry_conj_symm G lam u v, norm_star,
        mul_comm (eigenProjDiag G lam v)] at hvu
      exact hvu
    set r := Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v)
    by_cases hr : r = 0
    · refine ⟨1, norm_one, ?_⟩
      have hz : eigenProjEntry G lam u v = 0 := norm_eq_zero.mp (hnorm_eq.trans hr)
      simp [hz, hr]
    · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      refine ⟨eigenProjEntry G lam u v / (r : ℂ), ?_, ?_⟩
      · rw [norm_div, hnorm_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos,
          div_self hr]
      · exact (div_mul_cancel₀ _ hrC).symm
  · rintro ⟨hcosp, hsc⟩
    rw [boundingMatrix_apply, ← sum_specFinset_eigenProjDiag G u]
    refine Finset.sum_congr rfl (fun lam hlam => ?_)
    obtain ⟨ε, hε, heq⟩ := hsc lam ((mem_specFinset_iff G lam).mp hlam)
    rw [eigenProjEntry_conj_symm G lam u v, norm_star, heq, ← hcosp lam ((mem_specFinset_iff G lam).mp hlam),
      Real.sqrt_mul_self (eigenProjDiag_nonneg G lam u), norm_mul, hε, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eigenProjDiag_nonneg G lam u)]

theorem boundingMatrix_eq_one_imp_isStronglyCospectral (G : WeightedGraph V) {u v : V}
    (hM : boundingMatrix G v u = 1) : IsStronglyCospectral G u v :=
  ((boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral G u v).mp hM).2

/-- Under cospectrality (`IsCospectral G u v`), `boundingMatrix G v u = 1` is
equivalent to `IsStronglyCospectral G u v` (Coutinho–Guo–Schmeits `arXiv:2505.11986`). -/
theorem boundingMatrix_eq_one_iff_isStronglyCospectral (G : WeightedGraph V) {u v : V}
    (hcosp : IsCospectral G u v) :
    boundingMatrix G v u = 1 ↔ IsStronglyCospectral G u v := by
  rw [boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral]
  exact ⟨fun h => h.2, fun h => ⟨hcosp, h⟩⟩

/-! ## 2. Peak state transfer and phase-alignment characterization (`2505.11986` Lemma 5.2) -/

/-- **Peak state transfer** from `u` to `v` at time `τ`: the universal spectral
upper bound `boundingMatrix G v u` is strictly positive and attained by
`‖G.evolve τ v u‖`. -/
def IsPeakST (G : WeightedGraph V) (u v : V) (τ : ℝ) : Prop :=
  0 < boundingMatrix G v u ∧ ‖G.evolve τ v u‖ = boundingMatrix G v u

/-- Perfect state transfer at time `τ` is equivalent to Peak ST with unit
bounding-matrix entry (after symmetry of `evolve` or matching indices). -/
theorem isPST_iff_isPeakST_and_boundingMatrix_eq_one (G : WeightedGraph V) (u v : V) (τ : ℝ) :
    IsPST G v u τ ↔ IsPeakST G u v τ ∧ boundingMatrix G v u = 1 := by
  unfold IsPST IsPeakST
  constructor
  · intro hpst
    have h1 : 1 ≤ boundingMatrix G v u := by
      rw [← hpst]
      exact norm_evolve_le_boundingMatrix G τ v u
    have hM : boundingMatrix G v u = 1 := le_antisymm (boundingMatrix_le_one G v u) h1
    exact ⟨⟨by linarith, hpst.trans hM.symm⟩, hM⟩
  · rintro ⟨⟨_, heq⟩, hM⟩
    exact heq.trans hM

/-- **Phase-alignment characterization of Peak ST**
(Coutinho–Guo–Schmeits `arXiv:2505.11986`, Lemma 5.2):
`IsPeakST G u v τ` holds iff `0 < boundingMatrix G v u` and all nonzero spectral
summands `e^{-iτλ} (E_λ)_{v,u}` align along a common unit phase `γ`. -/
theorem isPeakST_iff_phase_aligned (G : WeightedGraph V) (u v : V) (τ : ℝ) :
    IsPeakST G u v τ ↔
      0 < boundingMatrix G v u ∧
        ∃ γ : ℂ, ‖γ‖ = 1 ∧
          ∀ lam ∈ specFinset G,
            Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) * eigenProjEntry G lam v u =
              γ * (‖eigenProjEntry G lam v u‖ : ℂ) := by
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨hpos, ?_⟩
    set M := boundingMatrix G v u
    set W := G.evolve τ v u
    have hMne : M ≠ 0 := ne_of_gt hpos
    have hMC : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMne
    set γ : ℂ := W / (M : ℂ) with hγdef
    have hγnorm : ‖γ‖ = 1 := by
      rw [hγdef, norm_div, heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hMne]
    refine ⟨γ, hγnorm, ?_⟩
    have hW : W = γ * (M : ℂ) := (div_mul_cancel₀ W hMC).symm
    have hstarγ : star γ * γ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγnorm]
      norm_num
    have hγγ : γ * star γ = 1 := by
      rw [mul_comm, hstarγ]
    set z : ℝ → ℂ := fun lam =>
      Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) * eigenProjEntry G lam v u
    have hz_norm : ∀ lam, ‖z lam‖ = ‖eigenProjEntry G lam v u‖ := by
      intro lam
      simp only [z, norm_mul]
      have hexp : ‖Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp, one_mul]
    have hsum_re : ∑ lam ∈ specFinset G, (star γ * z lam).re = M := by
      have h1 : star γ * W = (M : ℂ) := by
        rw [hW, ← mul_assoc, hstarγ, one_mul]
      have h2 : W = ∑ lam ∈ specFinset G, z lam := evolve_eq_sum_specFinset G τ v u
      rw [h2, Finset.mul_sum] at h1
      have hre := congrArg Complex.re h1
      rwa [Complex.re_sum, Complex.ofReal_re] at hre
    have hdiff_nn : ∀ lam ∈ specFinset G,
        0 ≤ ‖eigenProjEntry G lam v u‖ - (star γ * z lam).re := by
      intro lam _
      have hle : (star γ * z lam).re ≤ ‖star γ * z lam‖ := Complex.re_le_norm _
      rw [norm_mul, norm_star, hγnorm, one_mul, hz_norm] at hle
      linarith
    have hdiff_zero :
        ∑ lam ∈ specFinset G, (‖eigenProjEntry G lam v u‖ - (star γ * z lam).re) = 0 := by
      rw [Finset.sum_sub_distrib, ← boundingMatrix_apply, hsum_re, sub_self]
    have heq_re := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_zero
    intro lam hlam
    set w := star γ * z lam
    have hw_re : w.re = ‖eigenProjEntry G lam v u‖ := by
      linarith [heq_re lam hlam]
    have hw_norm : ‖w‖ = ‖eigenProjEntry G lam v u‖ := by
      simp only [w, norm_mul, norm_star, hγnorm, one_mul, hz_norm]
    have hw_im : w.im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hw_re, hw_norm] at hsq
      nlinarith
    have hw_eq : w = (‖eigenProjEntry G lam v u‖ : ℂ) := by
      apply Complex.ext
      · simp [hw_re]
      · simp [hw_im]
    calc z lam = 1 * z lam := (one_mul _).symm
      _ = (γ * star γ) * z lam := by rw [hγγ]
      _ = γ * w := by simp only [w, mul_assoc]
      _ = γ * (‖eigenProjEntry G lam v u‖ : ℂ) := by rw [hw_eq]
  · rintro ⟨hpos, γ, hγnorm, halign⟩
    refine ⟨hpos, ?_⟩
    rw [evolve_eq_sum_specFinset, Finset.sum_congr rfl (fun lam hlam => halign lam hlam),
      ← Finset.mul_sum, ← Complex.ofReal_sum, ← boundingMatrix_apply, norm_mul, hγnorm, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]

/-! ## 3. Destructive interference at double peak time (`2505.11986` Remark 5.6) -/

/-- When `G.adj` is symmetric (`Aᵀ = A`), each spectral projector `E_λ` is also
symmetric (`(E_λ)ᵀ = E_λ`). -/
theorem eigenProj_transpose_of_isSymm (G : WeightedGraph V) (hsymm : G.adj.IsSymm)
    (lam : ℝ) : (PST.eigenProj G lam)ᵀ = PST.eigenProj G lam := by
  classical
  set S := specFinset G
  by_cases hlam : lam ∈ S
  · set F : ℝ → Matrix V V ℂ := fun mu => (PST.eigenProj G mu)ᵀ
    have hAF : ∀ mu, G.adj * F mu = (mu : ℂ) • F mu := by
      intro mu
      have h1 := congrArg Matrix.transpose (PST.eigenProj_mul_adj G mu)
      rw [Matrix.transpose_mul, Matrix.transpose_smul, hsymm.eq] at h1
      exact h1
    have hFsum : ∑ mu ∈ S, F mu = 1 := by
      simp only [F, ← Matrix.transpose_sum]
      change (∑ mu ∈ Finset.univ.image G.herm.eigenvalues, PST.eigenProj G mu)ᵀ = 1
      rw [PST.sum_eigenProj, Matrix.transpose_one]
    have hcross : ∀ mu, mu ≠ lam → PST.eigenProj G lam * F mu = 0 := by
      intro mu hne
      have key : ((lam : ℂ) - (mu : ℂ)) • (PST.eigenProj G lam * F mu) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
          hAF, Matrix.mul_smul, sub_self]
      have hneC : (lam : ℂ) - (mu : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hne (Complex.ofReal_inj.mp h).symm
      exact (smul_eq_zero.mp key).resolve_left hneC
    have hEF : PST.eigenProj G lam = PST.eigenProj G lam * F lam := by
      calc PST.eigenProj G lam
          = PST.eigenProj G lam * (∑ mu ∈ S, F mu) := by rw [hFsum, mul_one]
        _ = ∑ mu ∈ S, PST.eigenProj G lam * F mu := by rw [Finset.mul_sum]
        _ = PST.eigenProj G lam * F lam :=
            Finset.sum_eq_single lam (fun mu _ hne => hcross mu hne) (fun h => absurd hlam h)
    have hcross' : ∀ mu, mu ≠ lam → F lam * PST.eigenProj G mu = 0 := by
      intro mu hne
      have hFA : F lam * G.adj = (lam : ℂ) • F lam := by
        have h1 := congrArg Matrix.transpose (PST.adj_mul_eigenProj G lam)
        rw [Matrix.transpose_mul, Matrix.transpose_smul, hsymm.eq] at h1
        exact h1
      have key : ((lam : ℂ) - (mu : ℂ)) • (F lam * PST.eigenProj G mu) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← hFA, Matrix.mul_assoc,
          PST.adj_mul_eigenProj, Matrix.mul_smul, sub_self]
      have hneC : (lam : ℂ) - (mu : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hne (Complex.ofReal_inj.mp h).symm
      exact (smul_eq_zero.mp key).resolve_left hneC
    have hEsum : ∑ mu ∈ S, PST.eigenProj G mu = 1 := PST.sum_eigenProj G
    have hFE_collapse : F lam = F lam * PST.eigenProj G lam := by
      calc F lam
          = F lam * (∑ mu ∈ S, PST.eigenProj G mu) := by rw [hEsum, mul_one]
        _ = ∑ mu ∈ S, F lam * PST.eigenProj G mu := by rw [Finset.mul_sum]
        _ = F lam * PST.eigenProj G lam :=
            Finset.sum_eq_single lam (fun mu _ hne => hcross' mu hne) (fun h => absurd hlam h)
    have hFherm : (F lam)ᴴ = F lam := by
      ext a b
      simp only [F, Matrix.conjTranspose_apply, Matrix.transpose_apply]
      exact (PST.eigenProj_conjTranspose_apply G lam a b).symm
    have hFE : PST.eigenProj G lam = F lam * PST.eigenProj G lam := by
      have h1 := congrArg Matrix.conjTranspose hEF
      rw [Matrix.conjTranspose_mul, PST.eigenProj_conjTranspose, hFherm] at h1
      exact h1
    exact hFE_collapse.trans hFE.symm
  · have hzero : PST.eigenProj G lam = 0 := by
      ext a b
      unfold PST.eigenProj
      refine Finset.sum_eq_zero (fun i _ => ?_)
      have hne : G.herm.eigenvalues i ≠ lam := fun h =>
        hlam (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
      simp [hne]
    rw [hzero, Matrix.transpose_zero]

/-- On a symmetric weighted graph (`G.adj.IsSymm`, equivalently real-valued
adjacency since `G.adj` is Hermitian), every spectral projector entry is real. -/
theorem eigenProjEntry_im_eq_zero_of_isSymm (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) (lam : ℝ) (v u : V) :
    (eigenProjEntry G lam v u).im = 0 := by
  have ht := congrFun (congrFun (eigenProj_transpose_of_isSymm G hsymm lam) v) u
  rw [Matrix.transpose_apply, PST.eigenProj_apply, PST.eigenProj_apply,
    ← eigenProjEntry_eq_local, ← eigenProjEntry_eq_local] at ht
  have hc := eigenProjEntry_conj_symm G lam v u
  have hself : star (eigenProjEntry G lam v u) = eigenProjEntry G lam v u :=
    hc.symm.trans ht
  rw [Complex.ext_iff] at hself
  have him := hself.2
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- If every entry of `G.adj` is real (`im = 0`), then `G.adj` is symmetric and
every spectral projector entry is real. -/
theorem eigenProjEntry_im_eq_zero_of_adj_im_eq_zero (G : WeightedGraph V)
    (hreal : ∀ x y : V, (G.adj x y).im = 0) (lam : ℝ) (v u : V) :
    (eigenProjEntry G lam v u).im = 0 := by
  have hsymm : G.adj.IsSymm := by
    ext x y
    rw [Matrix.transpose_apply]
    have hh := G.herm.apply y x
    have hconj : star (G.adj x y) = G.adj x y := by
      apply Complex.ext
      · simp
      · simp [hreal x y]
    exact hh.symm.trans hconj
  exact eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam v u

/-- **Destructive interference at double peak time (real projector form)**
(Coutinho–Guo–Schmeits `arXiv:2505.11986`, Remark 5.6):
when `(E_λ)_{v,u}` is real for every `λ ∈ specFinset G` and `u ≠ v`,
`IsPeakST G u v τ` forces exact zero amplitude at `2 * τ`: `G.evolve (2 * τ) v u = 0`. -/
theorem evolve_two_mul_eq_zero_of_isPeakST_of_real_proj (G : WeightedGraph V)
    {u v : V} {τ : ℝ}
    (hreal : ∀ lam ∈ specFinset G, (eigenProjEntry G lam v u).im = 0)
    (huv : u ≠ v) (hpeak : IsPeakST G u v τ) :
    G.evolve (2 * τ) v u = 0 := by
  obtain ⟨_, γ, _, halign⟩ := (isPeakST_iff_phase_aligned G u v τ).mp hpeak
  have hstep : ∀ lam ∈ specFinset G,
      Complex.exp (-(Complex.I * ((2 * τ : ℝ) : ℂ) * (lam : ℂ))) * eigenProjEntry G lam v u =
        γ ^ 2 * eigenProjEntry G lam v u := by
    intro lam hlam
    set E := eigenProjEntry G lam v u
    set p := Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ)))
    have hp2 : Complex.exp (-(Complex.I * ((2 * τ : ℝ) : ℂ) * (lam : ℂ))) = p ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hp2]
    by_cases hE : E = 0
    · simp [hE]
    · have hpE : p * E = γ * (‖E‖ : ℂ) := halign lam hlam
      have hEsq : E ^ 2 = ((‖E‖ : ℂ) ^ 2) := by
        have him : E.im = 0 := hreal lam hlam
        have hEre : E = (E.re : ℂ) := by
          apply Complex.ext
          · simp
          · simpa using him
        have hnorm : ‖E‖ ^ 2 = E.re ^ 2 := by
          have hsq := Complex.normSq_eq_norm_sq E
          rw [Complex.normSq_apply, him] at hsq
          linarith
        conv_lhs => rw [hEre]
        rw [← Complex.ofReal_pow, ← hnorm, Complex.ofReal_pow]
      have hsq_both : (p ^ 2 * E) * E = (γ ^ 2 * E) * E := by
        calc (p ^ 2 * E) * E = (p * E) ^ 2 := by ring
          _ = (γ * (‖E‖ : ℂ)) ^ 2 := by rw [hpE]
          _ = γ ^ 2 * ((‖E‖ : ℂ) ^ 2) := by ring
          _ = γ ^ 2 * E ^ 2 := by rw [← hEsq]
          _ = (γ ^ 2 * E) * E := by ring
      exact mul_right_cancel₀ hE hsq_both
  rw [evolve_eq_sum_specFinset, Finset.sum_congr rfl hstep, ← Finset.mul_sum,
    sum_specFinset_eigenProjEntry, Matrix.one_apply_ne huv.symm, mul_zero]

/-- **Destructive interference at double peak time** (`arXiv:2505.11986`, Remark 5.6):
for any symmetric weighted graph (`G.adj.IsSymm`) and distinct vertices `u ≠ v`,
`IsPeakST G u v τ` implies `G.evolve (2 * τ) v u = 0`. -/
theorem evolve_two_mul_eq_zero_of_isPeakST (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} {τ : ℝ}
    (huv : u ≠ v) (hpeak : IsPeakST G u v τ) :
    G.evolve (2 * τ) v u = 0 :=
  evolve_two_mul_eq_zero_of_isPeakST_of_real_proj G
    (fun lam _ => eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam v u) huv hpeak

/-! ## 4. Sharp post-selected single-qubit fidelity (`2505.11986` Lemma 4.1) -/

/-- **Post-selected arrival probability lower bound** (`arXiv:2505.11986`, Lemma 4.1):
for peak amplitude `b ∈ (0, 1]` and ground-population weight `x = |α|² ∈ [0, 1]`,
the post-selection success probability `x + (1 - x) b²` is at least `b²`
(and hence strictly positive). -/
theorem postSelected_arrival_prob_ge {b x : ℝ}
    (_hb0 : 0 < b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (_hx1 : x ≤ 1) :
    b ^ 2 ≤ x + (1 - x) * b ^ 2 := by
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith
  nlinarith

/-- **Sharp worst-case post-selected squared fidelity** (`arXiv:2505.11986`, Lemma 4.1):
for `b ∈ (0, 1]` and `x ∈ [0, 1]`,
`4 * b / (1 + b) ^ 2 ≤ (x + (1 - x) * b) ^ 2 / (x + (1 - x) * b ^ 2)`. -/
theorem postSelected_sqFidelity_ge {b x : ℝ}
    (hb0 : 0 < b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * b / (1 + b) ^ 2 ≤ (x + (1 - x) * b) ^ 2 / (x + (1 - x) * b ^ 2) := by
  have hden1 : 0 < (1 + b) ^ 2 := by positivity
  have hprob : b ^ 2 ≤ x + (1 - x) * b ^ 2 := postSelected_arrival_prob_ge hb0 hb1 hx0 hx1
  have hden2 : 0 < x + (1 - x) * b ^ 2 := lt_of_lt_of_le (by positivity) hprob
  rw [div_le_div_iff₀ hden1 hden2]
  have hid :
      (x + (1 - x) * b) ^ 2 * (1 + b) ^ 2 - 4 * b * (x + (1 - x) * b ^ 2) =
        (1 - b) ^ 2 * ((1 + b) * x - b) ^ 2 := by
    ring
  have hnn : 0 ≤ (1 - b) ^ 2 * ((1 + b) * x - b) ^ 2 := by positivity
  linarith

/-- **Sharpness of the worst-case post-selected fidelity** (`arXiv:2505.11986`, Lemma 4.1):
at `x = b / (1 + b) ∈ (0, 1/2] ⊆ [0, 1]`, equality `4 * b / (1 + b) ^ 2` is achieved. -/
theorem postSelected_sqFidelity_eq_at_worst_case {b : ℝ}
    (hb0 : 0 < b) (_hb1 : b ≤ 1) :
    0 ≤ b / (1 + b) ∧ b / (1 + b) ≤ 1 ∧
      (b / (1 + b) + (1 - b / (1 + b)) * b) ^ 2 /
          (b / (1 + b) + (1 - b / (1 + b)) * b ^ 2) =
        4 * b / (1 + b) ^ 2 := by
  have hb1_pos : 0 < 1 + b := by linarith
  have hb1_ne : 1 + b ≠ 0 := ne_of_gt hb1_pos
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_one hb1_pos]
    linarith
  · have hnum : (b / (1 + b) + (1 - b / (1 + b)) * b) = 2 * b / (1 + b) := by
      field_simp; ring
    have hden : (b / (1 + b) + (1 - b / (1 + b)) * b ^ 2) = b := by
      field_simp; ring
    have hb_ne : b ≠ 0 := ne_of_gt hb0
    rw [hnum, hden]
    field_simp
    ring

/-! ## 5. Sedentariness exclusion (`2610.07673` Theorem 2.11 & Proposition 2.13) -/

/-- A vertex `u` is **`C`-sedentary** (`arXiv:2610.07673`) if `C > 0` and the
return amplitude satisfies `‖G.evolve t u u‖ ≥ C` at all times `t ∈ ℝ`. -/
def IsSedentary (G : WeightedGraph V) (u : V) (C : ℝ) : Prop :=
  0 < C ∧ ∀ t : ℝ, C ≤ ‖G.evolve t u u‖

/-- **Dominant eigenspace implies sedentariness** (`arXiv:2610.07673`, Prop 2.13):
if `(E_θ)_{u,u} > 1/2` for some `θ : ℝ`, then `u` is `(2 (E_θ)_{u,u} - 1)`-sedentary. -/
theorem isSedentary_of_eigenProjDiag_gt_half (G : WeightedGraph V) {θ : ℝ} {u : V}
    (hθ : 1 / 2 < eigenProjDiag G θ u) :
    IsSedentary G u (2 * eigenProjDiag G θ u - 1) := by
  have hmem_range : θ ∈ Set.range G.herm.eigenvalues := by
    by_contra hnot
    rw [eigenProjDiag_eq_zero_of_not_mem_range G θ u hnot] at hθ
    linarith
  have hmem : θ ∈ specFinset G := (mem_specFinset_iff G θ).mpr hmem_range
  refine ⟨by linarith, fun t => ?_⟩
  rw [evolve_eq_sum_specFinset, ← Finset.add_sum_erase _ _ hmem]
  set lead := Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ))) * eigenProjEntry G θ u u
  set rest := ∑ lam ∈ (specFinset G).erase θ,
    Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) * eigenProjEntry G lam u u
  have hlead_norm : ‖lead‖ = eigenProjDiag G θ u := by
    simp only [lead, norm_mul, eigenProjEntry_diag_eq_ofReal]
    have hexp : ‖Complex.exp (-(Complex.I * (t : ℂ) * (θ : ℂ)))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (eigenProjDiag_nonneg G θ u)]
  have hrest_le : ‖rest‖ ≤ 1 - eigenProjDiag G θ u := by
    have h1 : ‖rest‖ ≤ ∑ lam ∈ (specFinset G).erase θ, eigenProjDiag G lam u := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun lam _ => ?_)
      rw [norm_mul, eigenProjEntry_diag_eq_ofReal]
      have hexp : ‖Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (eigenProjDiag_nonneg G lam u)]
    have hsum := sum_specFinset_eigenProjDiag G u
    rw [← Finset.add_sum_erase _ _ hmem] at hsum
    linarith
  have htri : ‖lead‖ - ‖rest‖ ≤ ‖lead + rest‖ := by
    have h := norm_add_le (lead + rest) (-rest)
    rw [add_neg_cancel_right, norm_neg] at h
    linarith
  linarith

/-- **Sedentariness bounds off-diagonal amplitudes and excludes PGST**
(`arXiv:2610.07673`, Thm 2.11): if `IsSedentary G u C` and `u ≠ v`, then
`‖G.evolve t v u‖ ≤ √(1 - C²)` for every `t : ℝ`, and `¬ IsPGST G u v`. -/
theorem IsSedentary.norm_evolve_le_and_not_isPGST {G : WeightedGraph V} {u v : V} {C : ℝ}
    (hsed : IsSedentary G u C) (huv : u ≠ v) :
    (∀ t : ℝ, ‖G.evolve t v u‖ ≤ Real.sqrt (1 - C ^ 2)) ∧ ¬ IsPGST G u v := by
  obtain ⟨hCpos, hC⟩ := hsed
  have hcol_bound : ∀ t : ℝ, ‖G.evolve t v u‖ ≤ Real.sqrt (1 - C ^ 2) := by
    intro t
    have hunit := congrFun (congrFun (G.evolve_unitary t) u) u
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hunit
    have hcol_sum : ∑ w : V, ‖G.evolve t w u‖ ^ 2 = 1 := by
      have hcast : ∑ w : V, (G.evolve t)ᴴ u w * G.evolve t w u =
          ((∑ w : V, ‖G.evolve t w u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      rw [hcast] at hunit
      exact_mod_cast hunit
    have hpair : ‖G.evolve t u u‖ ^ 2 + ‖G.evolve t v u‖ ^ 2 ≤ 1 := by
      calc ‖G.evolve t u u‖ ^ 2 + ‖G.evolve t v u‖ ^ 2
          = ∑ w ∈ ({u, v} : Finset V), ‖G.evolve t w u‖ ^ 2 :=
            (Finset.sum_pair (f := fun w => ‖G.evolve t w u‖ ^ 2) huv).symm
        _ ≤ ∑ w : V, ‖G.evolve t w u‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := hcol_sum
    have hCsq : C ^ 2 ≤ ‖G.evolve t u u‖ ^ 2 :=
      pow_le_pow_left₀ hCpos.le (hC t) 2
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrow_bound : ∀ t : ℝ, ‖G.evolve t u v‖ ≤ Real.sqrt (1 - C ^ 2) := by
    intro t
    have hrow_sum := PST.evolve_row_normSq G t u
    have hpair : ‖G.evolve t u u‖ ^ 2 + ‖G.evolve t u v‖ ^ 2 ≤ 1 := by
      calc ‖G.evolve t u u‖ ^ 2 + ‖G.evolve t u v‖ ^ 2
          = ∑ w ∈ ({u, v} : Finset V), ‖G.evolve t u w‖ ^ 2 :=
            (Finset.sum_pair (f := fun w => ‖G.evolve t u w‖ ^ 2) huv).symm
        _ ≤ ∑ w : V, ‖G.evolve t u w‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ = 1 := hrow_sum
    have hCsq : C ^ 2 ≤ ‖G.evolve t u u‖ ^ 2 :=
      pow_le_pow_left₀ hCpos.le (hC t) 2
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨hcol_bound, ?_⟩
  intro hpgst
  have hCle1 : C ≤ 1 := by
    have h0 := hC 0
    rw [G.evolve_zero, Matrix.one_apply_eq, norm_one] at h0
    exact h0
  have hsqrt_lt : Real.sqrt (1 - C ^ 2) < 1 := by
    have hnn : 0 ≤ 1 - C ^ 2 := by nlinarith
    have hlt : 1 - C ^ 2 < 1 ^ 2 := by nlinarith
    exact (Real.sqrt_lt_sqrt hnn hlt).trans_eq (by norm_num)
  obtain ⟨τ, hτ⟩ := hpgst (1 - Real.sqrt (1 - C ^ 2)) (by linarith)
  have hge : Real.sqrt (1 - C ^ 2) < ‖G.evolve τ u v‖ := by
    linarith [(abs_lt.mp hτ).1]
  linarith [hrow_bound τ]

end General

/-! ## 6. Equitable quotient Peak ST lift (`↔`) and Cartesian product closure (`2610.07673` Thm 4.2) -/

section EquitableAndProduct

variable {V : Type u} [Fintype V] [DecidableEq V]
  {W : Type v} [Fintype W] [DecidableEq W]
  {I : Type w} [Fintype I] [DecidableEq I]

/-- Spectral upper bound for the cell-uniform transition amplitude between cells
`i` and `j` of an equitable partition `P`. -/
noncomputable def cellUniformBound (G : WeightedGraph V)
    (P : EquitablePartition G I) (j i : I) : ℝ :=
  ∑ lam ∈ specFinset G, ‖(P.cellEmbedᴴ * EquitablePartition.hostProj G lam * P.cellEmbed) j i‖

/-- Spectral upper bound on the symmetric quotient `P.symmQuotient` between
quotient indices `i` and `j`. -/
noncomputable def quotientBound {G : WeightedGraph V}
    (P : EquitablePartition G I) (j i : I) : ℝ :=
  ∑ lam ∈ Finset.univ.image P.symmQuotient_isHermitian.eigenvalues,
    ‖P.quotProj lam j i‖

/-- **Cell-uniform Peak ST** between cells `i` and `j` of an equitable partition
`P` at time `τ`. -/
def IsCellUniformPeakST (G : WeightedGraph V) (P : EquitablePartition G I)
    (i j : I) (τ : ℝ) : Prop :=
  0 < cellUniformBound G P j i ∧
    ‖(∑ x, ∑ y, if P.cells x = i ∧ P.cells y = j then G.evolve τ y x else 0) /
        ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ))‖ =
      cellUniformBound G P j i

/-- **Quotient Peak ST** between cells `i` and `j` of the Hermitian symmetric
quotient matrix `P.symmQuotient` at time `τ`. -/
def IsQuotientPeakST {G : WeightedGraph V} (P : EquitablePartition G I)
    (i j : I) (τ : ℝ) : Prop :=
  0 < quotientBound P j i ∧
    ‖(NormedSpace.exp (-(Complex.I * (τ : ℂ)) • P.symmQuotient)) j i‖ =
      quotientBound P j i

namespace EquitablePartition

/-- When every cell of `P` is nonempty, the host cell-uniform spectral bound
coincides with the quotient spectral bound (`Bᴴ E_λ B = quotProj_λ`). -/
theorem cellUniformBound_eq_quotientBound {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) (j i : I) :
    cellUniformBound G P j i = quotientBound P j i := by
  unfold cellUniformBound quotientBound
  have htrans : ∀ lam,
      ‖(P.cellEmbedᴴ * hostProj G lam * P.cellEmbed) j i‖ = ‖P.quotProj lam j i‖ := by
    intro lam
    rw [P.cellEmbedH_hostProj_cellEmbed hne lam]
  simp_rw [htrans]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro lam hlam
    rw [Finset.mem_image] at hlam
    obtain ⟨k, _, rfl⟩ := hlam
    exact (mem_specFinset_iff G _).mpr (P.quot_eigenvalue_mem_host hne k)
  · intro lam _ hnot
    have hnot_range : lam ∉ Set.range P.symmQuotient_isHermitian.eigenvalues := by
      rintro ⟨k, rfl⟩
      exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    rw [P.quotProj_eq_zero_of_not_mem lam hnot_range j i, norm_zero]

/-- **Two-way equitable lift for Peak ST**: when every cell is nonempty,
`IsCellUniformPeakST G P i j τ` holds on `G` iff `IsQuotientPeakST P i j τ`
holds on `P.symmQuotient`. -/
theorem cellUniformPeakST_iff_quotientPeakST {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) (τ : ℝ) :
    IsCellUniformPeakST G P i j τ ↔ IsQuotientPeakST P i j τ := by
  unfold IsCellUniformPeakST IsQuotientPeakST
  rw [P.cellUniformBound_eq_quotientBound hne j i, P.cellUniform_matrixElement (G.evolve τ) i j]
  set s : ℂ := -(Complex.I * (τ : ℂ))
  have hEB : G.evolve τ * P.cellEmbed = P.cellEmbed * NormedSpace.exp (s • P.symmQuotient) :=
    P.exp_smul_adj_mul_cellEmbed s
  have hBEB : P.cellEmbedᴴ * G.evolve τ * P.cellEmbed = NormedSpace.exp (s • P.symmQuotient) := by
    rw [Matrix.mul_assoc, hEB, ← Matrix.mul_assoc,
      P.cellEmbed_conjTranspose_mul_cellEmbed hne, Matrix.one_mul]
  rw [hBEB]

/-- When `P.symmQuotient` is loopless (every cell is an independent set), package
`P.symmQuotient` directly as a `WeightedGraph I`. -/
noncomputable def symmQuotientGraph {G : WeightedGraph V}
    (P : EquitablePartition G I) (hloop : ∀ k, P.symmQuotient k k = 0) : WeightedGraph I where
  adj := P.symmQuotient
  herm := P.symmQuotient_isHermitian
  loopless := hloop

/-- When `P.symmQuotient` is loopless and every cell is nonempty, cell-uniform
Peak ST on `G` is equivalent to vertex `IsPeakST` on `P.symmQuotientGraph hloop`. -/
theorem cellUniformPeakST_iff_symmQuotientGraph_isPeakST {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (hloop : ∀ k, P.symmQuotient k k = 0) (i j : I) (τ : ℝ) :
    IsCellUniformPeakST G P i j τ ↔ IsPeakST (P.symmQuotientGraph hloop) i j τ := by
  rw [P.cellUniformPeakST_iff_quotientPeakST hne i j τ]
  unfold IsQuotientPeakST IsPeakST
  have hbnd : quotientBound P j i = boundingMatrix (P.symmQuotientGraph hloop) j i := rfl
  have hev : (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • P.symmQuotient)) =
      (P.symmQuotientGraph hloop).evolve τ := rfl
  rw [hbnd, hev]

end EquitablePartition

/-- Uniqueness helper: if a finite family `F` of self-adjoint matrices sums to `1`
and satisfies `K.adj * F μ = μ • F μ`, then `PST.eigenProj K θ` equals `F θ`
for `θ ∈ T` and `0` otherwise. -/
private theorem eigenProj_eq_of_decomp {U : Type*} [Fintype U] [DecidableEq U]
    (K : WeightedGraph U) (T : Finset ℝ) (F : ℝ → Matrix U U ℂ)
    (hsum : ∑ mu ∈ T, F mu = 1)
    (hherm : ∀ mu ∈ T, (F mu)ᴴ = F mu)
    (heig : ∀ mu ∈ T, K.adj * F mu = (mu : ℂ) • F mu) (θ : ℝ) :
    PST.eigenProj K θ = if θ ∈ T then F θ else 0 := by
  have hcross : ∀ mu ∈ T, mu ≠ θ → PST.eigenProj K θ * F mu = 0 := by
    intro mu hmu hne
    have key : ((θ : ℂ) - (mu : ℂ)) • (PST.eigenProj K θ * F mu) = 0 := by
      rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
        heig mu hmu, Matrix.mul_smul, sub_self]
    have hneC : (θ : ℂ) - (mu : ℂ) ≠ 0 := by
      rw [sub_ne_zero]
      exact fun h => hne (Complex.ofReal_inj.mp h).symm
    exact (smul_eq_zero.mp key).resolve_left hneC
  have hE_sum : PST.eigenProj K θ = ∑ mu ∈ T, PST.eigenProj K θ * F mu := by
    rw [← Finset.mul_sum, hsum, mul_one]
  by_cases hθ : θ ∈ T
  · simp only [hθ, ↓reduceIte]
    have hEF : PST.eigenProj K θ = PST.eigenProj K θ * F θ := by
      conv_lhs => rw [hE_sum]
      exact Finset.sum_eq_single θ (fun mu hmu hne => hcross mu hmu hne)
        (fun h => absurd hθ h)
    have hFA : F θ * K.adj = (θ : ℂ) • F θ := by
      have h1 := congrArg Matrix.conjTranspose (heig θ hθ)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hherm θ hθ, K.herm.eq,
        Complex.star_def, Complex.conj_ofReal] at h1
      exact h1
    have hcross' : ∀ nu ∈ specFinset K, nu ≠ θ → F θ * PST.eigenProj K nu = 0 := by
      intro nu _ hne
      have key : ((θ : ℂ) - (nu : ℂ)) • (F θ * PST.eigenProj K nu) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← hFA, Matrix.mul_assoc,
          PST.adj_mul_eigenProj, Matrix.mul_smul, sub_self]
      have hneC : (θ : ℂ) - (nu : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact fun h => hne (Complex.ofReal_inj.mp h).symm
      exact (smul_eq_zero.mp key).resolve_left hneC
    have hF_sum : F θ = ∑ nu ∈ specFinset K, F θ * PST.eigenProj K nu := by
      rw [← Finset.mul_sum]
      change F θ = F θ * (∑ nu ∈ Finset.univ.image K.herm.eigenvalues, PST.eigenProj K nu)
      rw [PST.sum_eigenProj, mul_one]
    by_cases hθK : θ ∈ specFinset K
    · have hFE_col : F θ = F θ * PST.eigenProj K θ := by
        conv_lhs => rw [hF_sum]
        exact Finset.sum_eq_single θ (fun nu hnu hne => hcross' nu hnu hne)
          (fun h => absurd hθK h)
      have hFE : PST.eigenProj K θ = F θ * PST.eigenProj K θ := by
        have h1 := congrArg Matrix.conjTranspose hEF
        rw [Matrix.conjTranspose_mul, PST.eigenProj_conjTranspose, hherm θ hθ] at h1
        exact h1
      exact hFE.trans hFE_col.symm
    · have hF0 : F θ = 0 := by
        rw [hF_sum]
        exact Finset.sum_eq_zero (fun nu hnu =>
          hcross' nu hnu (fun h => hθK (h ▸ hnu)))
      rw [hEF, hF0, mul_zero]
  · simp only [hθ, ↓reduceIte]
    rw [hE_sum]
    exact Finset.sum_eq_zero (fun mu hmu => hcross mu hmu (fun h => hθ (h ▸ hmu)))

/-- Spectral projectors of a Cartesian product decompose as sums of Kronecker
products of factor projectors over pairs `(λ, μ)` with `λ + μ = θ`. -/
theorem eigenProj_cartesianProduct (G : WeightedGraph V) (H : WeightedGraph W) (θ : ℝ) :
    PST.eigenProj (G.cartesianProduct H) θ =
      ∑ p ∈ (specFinset G ×ˢ specFinset H).filter (fun p => p.1 + p.2 = θ),
        PST.eigenProj G p.1 ⊗ₖ PST.eigenProj H p.2 := by
  classical
  set Pset := specFinset G ×ˢ specFinset H
  set T := Pset.image (fun p => p.1 + p.2)
  set F : ℝ → Matrix (V × W) (V × W) ℂ := fun mu =>
    ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = mu),
      PST.eigenProj G p.1 ⊗ₖ PST.eigenProj H p.2
  have hsum : ∑ mu ∈ T, F mu = 1 := by
    simp only [F]
    rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp)]
    rw [Finset.sum_product]
    have h1 :
        (∑ lam ∈ specFinset G, ∑ nu ∈ specFinset H, PST.eigenProj G lam ⊗ₖ PST.eigenProj H nu) =
          (∑ lam ∈ specFinset G, PST.eigenProj G lam) ⊗ₖ
            (∑ nu ∈ specFinset H, PST.eigenProj H nu) := by
      ext ⟨v₁, w₁⟩ ⟨v₂, w₂⟩
      simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1]
    change (∑ lam ∈ Finset.univ.image G.herm.eigenvalues, PST.eigenProj G lam) ⊗ₖ
        (∑ nu ∈ Finset.univ.image H.herm.eigenvalues, PST.eigenProj H nu) = 1
    rw [PST.sum_eigenProj, PST.sum_eigenProj, Matrix.one_kronecker_one]
  have hherm : ∀ mu ∈ T, (F mu)ᴴ = F mu := by
    intro mu _
    simp only [F, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.conjTranspose_kronecker, PST.eigenProj_conjTranspose, PST.eigenProj_conjTranspose]
  have heig : ∀ mu ∈ T, (G.cartesianProduct H).adj * F mu = (mu : ℂ) • F mu := by
    intro mu _
    simp only [F, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hp_eq : p.1 + p.2 = mu := (Finset.mem_filter.mp hp).2
    rw [WeightedGraph.cartesianProduct_adj_eq_kroneckerSum, Matrix.add_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.one_mul,
      PST.adj_mul_eigenProj, PST.adj_mul_eigenProj,
      Matrix.smul_kronecker, Matrix.kronecker_smul, ← add_smul, ← hp_eq]
    push_cast
    rfl
  rw [eigenProj_eq_of_decomp (G.cartesianProduct H) T F hsum hherm heig θ]
  by_cases hθ : θ ∈ T
  · simp only [hθ, ↓reduceIte, F]
  · simp only [hθ, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero (fun p hp => ?_)
    exfalso
    have hp_mem := (Finset.mem_filter.mp hp).1
    have hp_eq := (Finset.mem_filter.mp hp).2
    exact hθ (hp_eq ▸ Finset.mem_image_of_mem _ hp_mem)

/-- **Submultiplicativity of the bounding matrix under Cartesian products**:
`M_{G □ H}((v₁,v₂), (u₁,u₂)) ≤ M_G(v₁, u₁) · M_H(v₂, u₂)`. -/
theorem boundingMatrix_cartesianProduct_le (G : WeightedGraph V) (H : WeightedGraph W)
    (v₁ u₁ : V) (v₂ u₂ : W) :
    boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂) ≤
      boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ := by
  classical
  set Pset := specFinset G ×ˢ specFinset H
  set T := Pset.image (fun p => p.1 + p.2)
  have hterm_zero_off_T : ∀ θ ∉ T,
      ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ = 0 := by
    intro θ hθ
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, eigenProj_cartesianProduct]
    have hempty : Pset.filter (fun p => p.1 + p.2 = θ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hθ (heq ▸ Finset.mem_image_of_mem _ hp)
    rw [hempty, Finset.sum_empty, Matrix.zero_apply, norm_zero]
  have hsub_sum :
      boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂) ≤
        ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ := by
    rw [boundingMatrix_apply]
    calc ∑ θ ∈ specFinset (G.cartesianProduct H),
          ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖
        = ∑ θ ∈ specFinset (G.cartesianProduct H) ∩ T,
            ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun θ hθ hnot => ?_)
          have hnotT : θ ∉ T := fun ht => hnot (Finset.mem_inter.mpr ⟨hθ, ht⟩)
          exact hterm_zero_off_T θ hnotT
      _ ≤ ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => norm_nonneg _)
  have htri : ∀ θ ∈ T,
      ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ ≤
        ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = θ),
          ‖eigenProjEntry G p.1 v₁ u₁‖ * ‖eigenProjEntry H p.2 v₂ u₂‖ := by
    intro θ _
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, eigenProj_cartesianProduct,
      Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.kronecker_apply, norm_mul,
      PST.eigenProj_apply, PST.eigenProj_apply,
      ← eigenProjEntry_eq_local, ← eigenProjEntry_eq_local]
  calc boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂)
      ≤ ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (v₁, v₂) (u₁, u₂)‖ := hsub_sum
    _ ≤ ∑ θ ∈ T, ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = θ),
          ‖eigenProjEntry G p.1 v₁ u₁‖ * ‖eigenProjEntry H p.2 v₂ u₂‖ :=
        Finset.sum_le_sum htri
    _ = ∑ p ∈ Pset, ‖eigenProjEntry G p.1 v₁ u₁‖ * ‖eigenProjEntry H p.2 v₂ u₂‖ :=
        Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _
    _ = boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ := by
        rw [Finset.sum_product, boundingMatrix_apply, boundingMatrix_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun lam _ => ?_)
        rw [Finset.mul_sum]

/-- **Cartesian product closure of Peak ST at a common peak time**
(`arXiv:2610.07673`, Thm 4.2): if `IsPeakST G u₁ v₁ τ` and `IsPeakST H u₂ v₂ τ`
occur at the same time `τ`, then `IsPeakST (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) τ`
holds (and the product bounding-matrix entry factors as `M_G · M_H`). -/
theorem IsPeakST.cartesianProduct {G : WeightedGraph V} {H : WeightedGraph W}
    {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : IsPeakST G u₁ v₁ τ) (hH : IsPeakST H u₂ v₂ τ) :
    IsPeakST (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) τ := by
  obtain ⟨hGpos, hGeq⟩ := hG
  obtain ⟨hHpos, hHeq⟩ := hH
  have hev_prod :
      ‖(G.cartesianProduct H).evolve τ (v₁, v₂) (u₁, u₂)‖ =
        boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ := by
    rw [WeightedGraph.evolve_cartesianProduct_apply, norm_mul, hGeq, hHeq]
  have hlow :
      boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ ≤
        boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂) := by
    rw [← hev_prod]
    exact norm_evolve_le_boundingMatrix (G.cartesianProduct H) τ (v₁, v₂) (u₁, u₂)
  have hhigh := boundingMatrix_cartesianProduct_le G H v₁ u₁ v₂ u₂
  have hM_eq :
      boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂) =
        boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ :=
    le_antisymm hhigh hlow
  exact ⟨by rw [hM_eq]; positivity, hev_prod.trans hM_eq.symm⟩

theorem boundingMatrix_cartesianProduct_eq_of_isPeakST
    {G : WeightedGraph V} {H : WeightedGraph W}
    {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : IsPeakST G u₁ v₁ τ) (hH : IsPeakST H u₂ v₂ τ) :
    boundingMatrix (G.cartesianProduct H) (v₁, v₂) (u₁, u₂) =
      boundingMatrix G v₁ u₁ * boundingMatrix H v₂ u₂ := by
  have hprod := hG.cartesianProduct hH
  rw [← hprod.2, WeightedGraph.evolve_cartesianProduct_apply, norm_mul, hG.2, hH.2]

end EquitableAndProduct

end Graphplay
