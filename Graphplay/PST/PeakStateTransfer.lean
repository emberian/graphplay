/-
# Graphplay.PST.PeakStateTransfer

**Peak State Transfer, Universal Spectral Bounds, Quadratic-Parity Classification,
Single-Qubit Post-Selected Quantum Fidelity, Sedentariness Exclusion, and
Asymptotically Unit Peak-Transfer Families** for continuous-time quantum walks.

When perfect state transfer (`IsPST`, amplitude `1`) from vertex `u` to vertex `v`
is impossible — for instance because `u` and `v` fail cospectrality or strong
cospectrality — the transition amplitude `‖G.evolve t u v‖` is universally bounded
above by the `(u, v)` entry of the spectral **bounding matrix**

  `M_{u,v} = ∑_{λ ∈ spec(G)} ‖(E_λ)_{u,v}‖ ≤ 1`.

**Peak state transfer** (`IsPeakST G u v τ`) occurs when `M_{u,v} > 0` and this
universal spectral upper bound is achieved at time `τ`:
`‖G.evolve τ u v‖ = M_{u,v}`.

## Main results

1. **Bounding matrix & universal spectral bounds** (`specFinset`, `boundingMatrix`):
   * `norm_evolve_le_boundingMatrix` : `‖G.evolve t u v‖ ≤ boundingMatrix G u v`, and its
     squared form `normSq_evolve_le_cospectralPeakBound`, for every Hermitian `G`.
   * `eigenProj_mulVec_self`, `eigenProj_mulVec_eq_zero_of_ne` : `E_θ` fixes the
     `θ`-eigenvectors and annihilates eigenvectors of every other eigenvalue;
     `boundingMatrix_eq_sum_of_support` restricts the defining sum to any finite set
     carrying the nonzero projector entries.
   * `boundingMatrix_diag` : `boundingMatrix G u u = 1`.
   * `norm_eigenProjEntry_le_sqrt_diag` : Cauchy–Schwarz on each eigenspace
     projector entry `‖(E_λ)_{u,v}‖ ≤ √((E_λ)_{u,u} (E_λ)_{v,v})`.
   * `boundingMatrix_le_one` : `boundingMatrix G u v ≤ 1`.
   * `boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral` and
     `boundingMatrix_eq_one_iff_isStronglyCospectral` : saturation `M_{u,v} = 1`
     holds iff `u` and `v` are cospectral and strongly cospectral.
2. **Phase-alignment characterization** (`isPeakST_iff_phase_aligned`,
   Coutinho–Guo–Schmeits `arXiv:2505.11986`, Lemma 5.2): `IsPeakST G u v τ`
   holds iff `0 < M_{u,v}` and there exists a unit complex phase `γ` such that
   `e^{-iτλ} (E_λ)_{u,v} = γ ‖(E_λ)_{u,v}‖` for every eigenvalue `λ`.
3. **Destructive interference at double peak time**
   (`evolve_two_mul_eq_zero_of_isPeakST`, `arXiv:2505.11986`, Remark 5.6):
   when `G.adj` is symmetric (or `(E_λ)_{u,v}` is real for all `λ`) and `u ≠ v`,
   `IsPeakST G u v τ` forces `G.evolve (2 * τ) u v = 0`.
4. **Sharp post-selected single-qubit quantum fidelity**
   (`IsPeakST.postSelected_qubit_fidelity_ge`, `postSelected_arrival_prob_ge`,
   `postSelected_sqFidelity_ge`, `postSelected_sqFidelity_eq_at_worst_case`,
   `arXiv:2505.11986`, Lemma 4.1): for any normalized input qubit `(α, β)` with
   `‖α‖² + ‖β‖² = 1`, post-selection arrival probability satisfies
   `p ≥ M_{u,v}² > 0` and state-independent phase-corrected qubit fidelity
   satisfies `|⟨ψ | ϕ'⟩| ≥ 2 √(M_{u,v}) / (1 + M_{u,v})`.
5. **Mutual support parity, ratio condition, eligible triples, and CGS Theorem 5.4**
   (`isPeakST_of_eigenvalueSupport_card_eq_two`: a pair whose mutual eigenvalue support
   has exactly two elements always has peak state transfer at a positive time, on any
   Hermitian graph; `isPeakST_iff_mutualSupport_parity`, `IsPeakST.ratio_rational`,
   `IsEligibleTriple`, `isEligibleTriple_of_int_adj`,
   `isPeakST_exists_iff_quadratic_parity`,
   `isPeakST_pos_iff_odd_mul_fundamental_time`, `isPeakST_iff_odd_mul_fundamental_time`,
   `arXiv:2505.11986`, Cor 5.3 &
   Thm 5.4): full Galois and quadratic-integer classification of Peak ST on
   eligible triples together with exact characterization of all peak
   times `τ = (2m + 1) π / (g √D)`, `m ∈ ℤ`.
6. **Sedentariness exclusion** (`IsSedentary`, `isSedentary_of_eigenProjDiag_gt_half`,
   `IsSedentary.norm_evolve_le_and_not_isPGST`, `arXiv:2610.07673`, Thm 2.11 and
   Prop 2.13): if `(E_θ)_{u,u} > 1/2` then `u` is `(2 (E_θ)_{u,u} - 1)`-sedentary,
   and `C`-sedentariness at `u` bounds off-diagonal amplitudes `‖G.evolve t u v‖`
   by `√(1 - C²)` and rules out `IsPGST G u v` for all `v ≠ u`.
7. **Equitable quotient Peak ST lift (`↔`) and Cartesian product closure**
   (`EquitablePartition.cellUniformPeakST_iff_quotientPeakST`,
   `EquitablePartition.cellUniformPeakST_iff_symmQuotientGraph_isPeakST`,
   `EquitablePartition.cellUniformPeakST_iff_symmQuotientGraph_isPeakST_of_isSymm`,
   `IsPeakST.cartesianProduct`, `arXiv:2610.07673`, Thm 4.2).
8. **Distance-2 unweighted family with Peak ST amplitude converging to `1`**
   (`cgsNearPSTGraph`, `cgsNearPSTGraph_boundingMatrix_eq`,
   `cgsNearPSTGraph_isPeakST`, `cgsNearPSTGraph_not_isPGST`,
   `tendsto_cgsNearPSTGraph_boundingMatrix_one`, `arXiv:2505.11986`, §6.2).

## References

* Coutinho, Guo, Schmeits, *Peak State Transfer*, `arXiv:2505.11986` (2025).
* `arXiv:2610.07673` (2026).
-/

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
import Mathlib.Analysis.Complex.Polynomial.Basic
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.PST.Cospectrality
import Graphplay.PST.GodsilRatio
import Graphplay.PST.QuotientIff
import Graphplay.Product
import Graphplay.Product.PST

open scoped Matrix Kronecker
open NormedSpace Polynomial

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
theorem evolve_eq_sum_specFinset (G : WeightedGraph V) (t : ℝ) (u v : V) :
    G.evolve t u v =
      ∑ lam ∈ specFinset G,
        Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ))) * eigenProjEntry G lam u v := by
  rw [PST.evolve_eq_projSum G t u v]
  unfold specFinset
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  rw [eigenProjEntry_eq_local]
  congr 2
  ring

/-- Completeness of spectral projector entries over `specFinset G`. -/
theorem sum_specFinset_eigenProjEntry (G : WeightedGraph V) (u v : V) :
    ∑ lam ∈ specFinset G, eigenProjEntry G lam u v = (1 : Matrix V V ℂ) u v := by
  have h := congrFun (congrFun (PST.sum_eigenProj G) u) v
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

/-- Outside the spectrum every spectral projector entry vanishes. -/
theorem eigenProjEntry_eq_zero_of_notMem_specFinset (G : WeightedGraph V) {lam : ℝ}
    (hlam : lam ∉ specFinset G) (u v : V) : eigenProjEntry G lam u v = 0 := by
  unfold eigenProjEntry
  refine Finset.sum_eq_zero (fun i _ => ?_)
  have hne : G.herm.eigenvalues i ≠ lam := fun h =>
    hlam (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h⟩)
  rw [ite_eq_right hne]

/-- The `(u, v)` entry of `E_λ` is the `u`-coordinate of `E_λ e_v`. -/
theorem eigenProjEntry_eq_mulVec_single (G : WeightedGraph V) (lam : ℝ) (u v : V) :
    eigenProjEntry G lam u v = (PST.eigenProj G lam *ᵥ Pi.single v 1) u := by
  rw [Matrix.mulVec_single_one, eigenProjEntry_eq_local, ← PST.eigenProj_apply]
  rfl

/-- A spectral projector annihilates every eigenvector belonging to a different eigenvalue. -/
theorem eigenProj_mulVec_eq_zero_of_ne (G : WeightedGraph V) {θ μ : ℝ} {y : V → ℂ}
    (hy : G.adj *ᵥ y = (μ : ℂ) • y) (hne : θ ≠ μ) : PST.eigenProj G θ *ᵥ y = 0 := by
  have key : ((θ : ℂ) - (μ : ℂ)) • (PST.eigenProj G θ *ᵥ y) = 0 := by
    rw [sub_smul, ← Matrix.smul_mulVec, ← PST.eigenProj_mul_adj, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_smul, sub_self]
  have hneC : (θ : ℂ) - (μ : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hne (Complex.ofReal_injective h))
  exact (smul_eq_zero.mp key).resolve_left hneC

/-- A spectral projector fixes every eigenvector of its own eigenvalue. -/
theorem eigenProj_mulVec_self (G : WeightedGraph V) {μ : ℝ} {y : V → ℂ}
    (hy : G.adj *ᵥ y = (μ : ℂ) • y) : PST.eigenProj G μ *ᵥ y = y := by
  have hsum : ∑ lam ∈ specFinset G, PST.eigenProj G lam *ᵥ y = y := by
    rw [← Matrix.sum_mulVec]
    change (∑ lam ∈ Finset.univ.image G.herm.eigenvalues, PST.eigenProj G lam) *ᵥ y = y
    rw [PST.sum_eigenProj, Matrix.one_mulVec]
  by_cases hμ : μ ∈ specFinset G
  · rw [← Finset.sum_eq_single μ
      (fun lam _ hne => eigenProj_mulVec_eq_zero_of_ne G hy hne) (fun h => absurd hμ h)]
    exact hsum
  · have hy0 : y = 0 := by
      rw [← hsum]
      exact Finset.sum_eq_zero
        (fun lam hlam => eigenProj_mulVec_eq_zero_of_ne G hy (fun h => hμ (h ▸ hlam)))
    rw [hy0, Matrix.mulVec_zero]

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
`‖G.evolve t u v‖` is bounded above by `boundingMatrix G u v`. -/
theorem norm_evolve_le_boundingMatrix (G : WeightedGraph V) (t : ℝ) (u v : V) :
    ‖G.evolve t u v‖ ≤ boundingMatrix G u v := by
  rw [evolve_eq_sum_specFinset, boundingMatrix_apply]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl (fun lam _ => ?_)
  have hexp : ‖Complex.exp (-(Complex.I * (t : ℂ) * (lam : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  rw [norm_mul, hexp, one_mul]

/-- **Peak bound in squared form**, valid for every Hermitian weighted graph:
the transition probability `|U(t)_{u,v}|²` never exceeds `M_{u,v}²`. -/
theorem normSq_evolve_le_cospectralPeakBound (G : WeightedGraph V) (t : ℝ) (u v : V) :
    Complex.normSq (G.evolve t u v) ≤ boundingMatrix G u v ^ 2 := by
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_evolve_le_boundingMatrix G t u v) 2

/-- The bounding-matrix entry is the sum of `‖(E_λ)_{u,v}‖` over any finite set of reals
containing every `λ` with `(E_λ)_{u,v} ≠ 0`. -/
theorem boundingMatrix_eq_sum_of_support (G : WeightedGraph V) {u v : V} (T : Finset ℝ)
    (hT : ∀ lam, lam ∉ T → eigenProjEntry G lam u v = 0) :
    boundingMatrix G u v = ∑ lam ∈ T, ‖eigenProjEntry G lam u v‖ := by
  classical
  rw [boundingMatrix_apply]
  have h1 : ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖ =
      ∑ lam ∈ specFinset G ∪ T, ‖eigenProjEntry G lam u v‖ :=
    Finset.sum_subset Finset.subset_union_left (fun lam _ hnot => by
      rw [eigenProjEntry_eq_zero_of_notMem_specFinset G hnot, norm_zero])
  have h2 : ∑ lam ∈ T, ‖eigenProjEntry G lam u v‖ =
      ∑ lam ∈ specFinset G ∪ T, ‖eigenProjEntry G lam u v‖ :=
    Finset.sum_subset Finset.subset_union_right (fun lam _ hnot => by
      rw [hT lam hnot, norm_zero])
  rw [h1, h2]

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
theorem boundingMatrix_le_one (G : WeightedGraph V) (u v : V) :
    boundingMatrix G u v ≤ 1 := by
  have hterm : ∀ lam ∈ specFinset G,
      ‖eigenProjEntry G lam u v‖ ≤ (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 := by
    intro lam _
    have hcs := norm_eigenProjEntry_le_sqrt_diag G lam u v
    have hamgm : Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) ≤
        (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 := by
      have hu := eigenProjDiag_nonneg G lam u
      have hv := eigenProjDiag_nonneg G lam v
      have hsq : 0 ≤ (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 :=
        sq_nonneg _
      have hexp :
          (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 =
            eigenProjDiag G lam u + eigenProjDiag G lam v -
              2 * Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by
        rw [Real.sqrt_mul hu]
        nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith
    exact hcs.trans hamgm
  calc boundingMatrix G u v
      ≤ ∑ lam ∈ specFinset G, (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 :=
        Finset.sum_le_sum hterm
    _ = ((∑ lam ∈ specFinset G, eigenProjDiag G lam u) +
          (∑ lam ∈ specFinset G, eigenProjDiag G lam v)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = 1 := by
        rw [sum_specFinset_eigenProjDiag G u, sum_specFinset_eigenProjDiag G v]
        norm_num

/-- **Saturation of the universal spectral bound (`M_{u,v} = 1`)**:
`boundingMatrix G u v = 1` iff `u` and `v` are both cospectral (`IsCospectral G u v`)
and parallel on every eigenspace (`IsStronglyCospectral G u v`).

Note that in `Graphplay.PST.Cospectrality`, textbook strong cospectrality
(`E_λ e_u = ε_λ E_λ e_v`, `‖ε_λ‖ = 1`) is factored into `IsCospectral` (equal
diagonal weights) and `IsStronglyCospectral` (eigenspace parallelism). -/
theorem boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral
    (G : WeightedGraph V) (u v : V) :
    boundingMatrix G u v = 1 ↔ IsCospectral G u v ∧ IsStronglyCospectral G u v := by
  constructor
  · intro hM
    have hcs_all : ∀ lam ∈ specFinset G,
        ‖eigenProjEntry G lam u v‖ ≤ Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) :=
      fun lam _ => norm_eigenProjEntry_le_sqrt_diag G lam u v
    have hamgm_all : ∀ lam ∈ specFinset G,
        Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) ≤
          (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 := by
      intro lam _
      have hu := eigenProjDiag_nonneg G lam u
      have hv := eigenProjDiag_nonneg G lam v
      have hsq : 0 ≤ (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 :=
        sq_nonneg _
      have hexp :
          (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 =
            eigenProjDiag G lam u + eigenProjDiag G lam v -
              2 * Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by
        rw [Real.sqrt_mul hu]
        nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
      linarith
    have hsum_top :
        ∑ lam ∈ specFinset G, (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 = 1 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib,
        sum_specFinset_eigenProjDiag G u, sum_specFinset_eigenProjDiag G v]
      norm_num
    have hdiff_zero :
        ∑ lam ∈ specFinset G,
          ((eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 - ‖eigenProjEntry G lam u v‖) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_top, ← boundingMatrix_apply, hM, sub_self]
    have hdiff_nn : ∀ lam ∈ specFinset G,
        0 ≤ (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 - ‖eigenProjEntry G lam u v‖ := by
      intro lam hlam
      linarith [hcs_all lam hlam, hamgm_all lam hlam]
    have heq_each := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_zero
    have hcosp : IsCospectral G u v := by
      intro lam hlam
      have hmem : lam ∈ specFinset G := (mem_specFinset_iff G lam).mpr hlam
      have heq := heq_each lam hmem
      have h1 := hcs_all lam hmem
      have h2 := hamgm_all lam hmem
      have ham_eq : Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) =
          (eigenProjDiag G lam u + eigenProjDiag G lam v) / 2 := by linarith
      have hu := eigenProjDiag_nonneg G lam u
      have hv := eigenProjDiag_nonneg G lam v
      have hsq_zero :
          (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 = 0 := by
        have hexp :
            (Real.sqrt (eigenProjDiag G lam u) - Real.sqrt (eigenProjDiag G lam v)) ^ 2 =
              eigenProjDiag G lam u + eigenProjDiag G lam v -
                2 * Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by
          rw [Real.sqrt_mul hu]
          nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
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
        Real.sqrt (eigenProjDiag G lam u * eigenProjDiag G lam v) := by linarith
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
    rw [heq, ← hcosp lam ((mem_specFinset_iff G lam).mp hlam),
      Real.sqrt_mul_self (eigenProjDiag_nonneg G lam u), norm_mul, hε, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (eigenProjDiag_nonneg G lam u)]

theorem boundingMatrix_eq_one_imp_isStronglyCospectral (G : WeightedGraph V) {u v : V}
    (hM : boundingMatrix G u v = 1) : IsStronglyCospectral G u v :=
  ((boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral G u v).mp hM).2

/-- Under cospectrality (`IsCospectral G u v`), `boundingMatrix G u v = 1` is
equivalent to `IsStronglyCospectral G u v` (Coutinho–Guo–Schmeits `arXiv:2505.11986`). -/
theorem boundingMatrix_eq_one_iff_isStronglyCospectral (G : WeightedGraph V) {u v : V}
    (hcosp : IsCospectral G u v) :
    boundingMatrix G u v = 1 ↔ IsStronglyCospectral G u v := by
  rw [boundingMatrix_eq_one_iff_isCospectral_and_isStronglyCospectral]
  exact ⟨fun h => h.2, fun h => ⟨hcosp, h⟩⟩

/-! ## 2. Peak state transfer and phase-alignment characterization (`2505.11986` Lemma 5.2) -/

/-- **Peak state transfer** from `u` to `v` at time `τ`: the universal spectral
upper bound `boundingMatrix G u v` is strictly positive and attained by
`‖G.evolve τ u v‖`. -/
def IsPeakST (G : WeightedGraph V) (u v : V) (τ : ℝ) : Prop :=
  0 < boundingMatrix G u v ∧ ‖G.evolve τ u v‖ = boundingMatrix G u v

/-- For distinct vertices `u ≠ v`, peak state transfer cannot occur at `τ = 0`
(since `G.evolve 0 u v = 0`). -/
theorem IsPeakST.time_ne_zero {G : WeightedGraph V} {u v : V} {τ : ℝ}
    (huv : u ≠ v) (hpeak : IsPeakST G u v τ) : τ ≠ 0 := by
  rintro rfl
  obtain ⟨hpos, heq⟩ := hpeak
  rw [G.evolve_zero, Matrix.one_apply_ne huv, norm_zero] at heq
  linarith

/-- On a symmetric weighted graph (`G.adj.IsSymm`), peak state transfer is
symmetric in `(u, v)`. -/
theorem IsPeakST.symm_of_isSymm {G : WeightedGraph V} (hsymm : G.adj.IsSymm)
    {u v : V} {τ : ℝ} (hpeak : IsPeakST G u v τ) : IsPeakST G v u τ := by
  obtain ⟨hpos, heq⟩ := hpeak
  refine ⟨by rwa [boundingMatrix_symm G v u], ?_⟩
  rw [boundingMatrix_symm G v u, PST.evolve_symm_of_adjSymm G hsymm τ u v]
  exact heq

/-- Perfect state transfer from `u` to `v` at time `τ` is equivalent to Peak ST
together with unit bounding-matrix entry `boundingMatrix G u v = 1`. -/
theorem isPST_iff_isPeakST_and_boundingMatrix_eq_one (G : WeightedGraph V) (u v : V) (τ : ℝ) :
    IsPST G u v τ ↔ IsPeakST G u v τ ∧ boundingMatrix G u v = 1 := by
  unfold IsPST IsPeakST
  constructor
  · intro hpst
    have h1 : 1 ≤ boundingMatrix G u v := by
      rw [← hpst]
      exact norm_evolve_le_boundingMatrix G τ u v
    have hM : boundingMatrix G u v = 1 := le_antisymm (boundingMatrix_le_one G u v) h1
    exact ⟨⟨by linarith, hpst.trans hM.symm⟩, hM⟩
  · rintro ⟨⟨_, heq⟩, hM⟩
    exact heq.trans hM

/-- **Phase-alignment characterization of Peak ST**
(Coutinho–Guo–Schmeits `arXiv:2505.11986`, Lemma 5.2):
`IsPeakST G u v τ` holds iff `0 < boundingMatrix G u v` and all nonzero spectral
summands `e^{-iτλ} (E_λ)_{u,v}` align along a common unit phase `γ`. -/
theorem isPeakST_iff_phase_aligned (G : WeightedGraph V) (u v : V) (τ : ℝ) :
    IsPeakST G u v τ ↔
      0 < boundingMatrix G u v ∧
        ∃ γ : ℂ, ‖γ‖ = 1 ∧
          ∀ lam ∈ specFinset G,
            Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) * eigenProjEntry G lam u v =
              γ * (‖eigenProjEntry G lam u v‖ : ℂ) := by
  constructor
  · rintro ⟨hpos, heq⟩
    refine ⟨hpos, ?_⟩
    set M := boundingMatrix G u v
    set W := G.evolve τ u v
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
      Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) * eigenProjEntry G lam u v
    have hz_norm : ∀ lam, ‖z lam‖ = ‖eigenProjEntry G lam u v‖ := by
      intro lam
      simp only [z, norm_mul]
      have hexp : ‖Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [hexp, one_mul]
    have hsum_re : ∑ lam ∈ specFinset G, (star γ * z lam).re = M := by
      have h1 : star γ * W = (M : ℂ) := by
        rw [hW, ← mul_assoc, hstarγ, one_mul]
      have h2 : W = ∑ lam ∈ specFinset G, z lam := evolve_eq_sum_specFinset G τ u v
      rw [h2, Finset.mul_sum] at h1
      have hre := congrArg Complex.re h1
      rwa [Complex.re_sum, Complex.ofReal_re] at hre
    have hdiff_nn : ∀ lam ∈ specFinset G,
        0 ≤ ‖eigenProjEntry G lam u v‖ - (star γ * z lam).re := by
      intro lam _
      have hle : (star γ * z lam).re ≤ ‖star γ * z lam‖ := Complex.re_le_norm _
      rw [norm_mul, norm_star, hγnorm, one_mul, hz_norm] at hle
      linarith
    have hdiff_zero :
        ∑ lam ∈ specFinset G, (‖eigenProjEntry G lam u v‖ - (star γ * z lam).re) = 0 := by
      rw [Finset.sum_sub_distrib, ← boundingMatrix_apply, hsum_re, sub_self]
    have heq_re := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hdiff_zero
    intro lam hlam
    set w := star γ * z lam
    have hw_re : w.re = ‖eigenProjEntry G lam u v‖ := by
      linarith [heq_re lam hlam]
    have hw_norm : ‖w‖ = ‖eigenProjEntry G lam u v‖ := by
      simp only [w, norm_mul, norm_star, hγnorm, one_mul, hz_norm]
    have hw_im : w.im = 0 := by
      have hsq := Complex.normSq_eq_norm_sq w
      rw [Complex.normSq_apply, hw_re, hw_norm] at hsq
      nlinarith
    have hw_eq : w = (‖eigenProjEntry G lam u v‖ : ℂ) := by
      apply Complex.ext
      · simp [hw_re]
      · simp [hw_im]
    calc z lam = 1 * z lam := (one_mul _).symm
      _ = (γ * star γ) * z lam := by rw [hγγ]
      _ = γ * w := by simp only [w, mul_assoc]
      _ = γ * (‖eigenProjEntry G lam u v‖ : ℂ) := by rw [hw_eq]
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
    (hsymm : G.adj.IsSymm) (lam : ℝ) (u v : V) :
    (eigenProjEntry G lam u v).im = 0 := by
  have ht := congrFun (congrFun (eigenProj_transpose_of_isSymm G hsymm lam) u) v
  rw [Matrix.transpose_apply, PST.eigenProj_apply, PST.eigenProj_apply,
    ← eigenProjEntry_eq_local, ← eigenProjEntry_eq_local] at ht
  have hc := eigenProjEntry_conj_symm G lam u v
  have hself : star (eigenProjEntry G lam u v) = eigenProjEntry G lam u v :=
    hc.symm.trans ht
  rw [Complex.ext_iff] at hself
  have him := hself.2
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- If every entry of `G.adj` is real (`im = 0`), then `G.adj` is symmetric and
every spectral projector entry is real. -/
theorem eigenProjEntry_im_eq_zero_of_adj_im_eq_zero (G : WeightedGraph V)
    (hreal : ∀ x y : V, (G.adj x y).im = 0) (lam : ℝ) (u v : V) :
    (eigenProjEntry G lam u v).im = 0 := by
  have hsymm : G.adj.IsSymm := by
    ext x y
    rw [Matrix.transpose_apply]
    have hh := G.herm.apply y x
    have hconj : star (G.adj x y) = G.adj x y := by
      apply Complex.ext
      · simp
      · simp [hreal x y]
    exact hh.symm.trans hconj
  exact eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam u v

/-- **Destructive interference at double peak time (real projector form)**
(Coutinho–Guo–Schmeits `arXiv:2505.11986`, Remark 5.6):
when `(E_λ)_{u,v}` is real for every `λ ∈ specFinset G` and `u ≠ v`,
`IsPeakST G u v τ` forces exact zero amplitude at `2 * τ`: `G.evolve (2 * τ) u v = 0`. -/
theorem evolve_two_mul_eq_zero_of_isPeakST_of_real_proj (G : WeightedGraph V)
    {u v : V} {τ : ℝ}
    (hreal : ∀ lam ∈ specFinset G, (eigenProjEntry G lam u v).im = 0)
    (huv : u ≠ v) (hpeak : IsPeakST G u v τ) :
    G.evolve (2 * τ) u v = 0 := by
  obtain ⟨_, γ, _, halign⟩ := (isPeakST_iff_phase_aligned G u v τ).mp hpeak
  have hstep : ∀ lam ∈ specFinset G,
      Complex.exp (-(Complex.I * ((2 * τ : ℝ) : ℂ) * (lam : ℂ))) * eigenProjEntry G lam u v =
        γ ^ 2 * eigenProjEntry G lam u v := by
    intro lam hlam
    set E := eigenProjEntry G lam u v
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
    sum_specFinset_eigenProjEntry, Matrix.one_apply_ne huv, mul_zero]

/-- **Destructive interference at double peak time** (`arXiv:2505.11986`, Remark 5.6):
for any symmetric weighted graph (`G.adj.IsSymm`) and distinct vertices `u ≠ v`,
`IsPeakST G u v τ` implies `G.evolve (2 * τ) u v = 0`. -/
theorem evolve_two_mul_eq_zero_of_isPeakST (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} {τ : ℝ}
    (huv : u ≠ v) (hpeak : IsPeakST G u v τ) :
    G.evolve (2 * τ) u v = 0 :=
  evolve_two_mul_eq_zero_of_isPeakST_of_real_proj G
    (fun lam _ => eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam u v) huv hpeak

/-! ## 4. Sharp post-selected single-qubit quantum fidelity (`2505.11986` Lemma 4.1) -/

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

/-- **Quantum single-qubit post-selected state transfer fidelity**
(Coutinho–Guo–Schmeits `arXiv:2505.11986`, Lemma 4.1):
given `IsPeakST G u v τ`, there exists a state-independent unit phase `γ : ℂ`
(`‖γ‖ = 1`, depending only on `(G, u, v, τ)` and independent of the input state)
such that for every normalized input qubit `(α, β : ℂ)` (`‖α‖ ^ 2 + ‖β‖ ^ 2 = 1`):
1. the post-selection arrival probability at `v`,
   `p := ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖G.evolve τ u v‖ ^ 2`
   (which equals `1 - ∑_{w ≠ v} ‖β * G.evolve τ u w‖ ^ 2` by quantum-walk unitarity),
   satisfies `0 < boundingMatrix G u v ^ 2` and `boundingMatrix G u v ^ 2 ≤ p`;
2. the normalized phase-corrected post-selected output qubit
   `ϕ₀ := (Real.sqrt p : ℂ)⁻¹ * α`,
   `ϕ₁ := (Real.sqrt p : ℂ)⁻¹ * (star γ * (β * G.evolve τ u v))`
   satisfies `‖ϕ₀‖ ^ 2 + ‖ϕ₁‖ ^ 2 = 1` and achieves worst-case inner-product fidelity
   `2 * Real.sqrt (boundingMatrix G u v) / (1 + boundingMatrix G u v) ≤ ‖star α * ϕ₀ + star β * ϕ₁‖`. -/
theorem IsPeakST.postSelected_qubit_fidelity_ge {G : WeightedGraph V} {u v : V} {τ : ℝ}
    (hpeak : IsPeakST G u v τ) :
    ∃ γ : ℂ, ‖γ‖ = 1 ∧
      ∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
        let p : ℝ := ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖G.evolve τ u v‖ ^ 2
        let ϕ₀ : ℂ := (Real.sqrt p : ℂ)⁻¹ * α
        let ϕ₁ : ℂ := (Real.sqrt p : ℂ)⁻¹ * (star γ * (β * G.evolve τ u v))
        0 < boundingMatrix G u v ^ 2 ∧
        boundingMatrix G u v ^ 2 ≤ p ∧
        p = 1 - ∑ w ∈ Finset.univ.erase v, ‖β * G.evolve τ u w‖ ^ 2 ∧
        ‖ϕ₀‖ ^ 2 + ‖ϕ₁‖ ^ 2 = 1 ∧
        2 * Real.sqrt (boundingMatrix G u v) / (1 + boundingMatrix G u v) ≤
          ‖star α * ϕ₀ + star β * ϕ₁‖ := by
  obtain ⟨hb0, hev⟩ := hpeak
  set b := boundingMatrix G u v
  have hb1 : b ≤ 1 := boundingMatrix_le_one G u v
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hbC_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_ne
  set γ : ℂ := G.evolve τ u v / (b : ℂ) with hγ_def
  have hγ_norm : ‖γ‖ = 1 := by
    rw [hγ_def, norm_div, hev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb0,
      div_self hb_ne]
  have hU_eq : G.evolve τ u v = γ * (b : ℂ) := (div_mul_cancel₀ _ hbC_ne).symm
  have hstarγ : star γ * γ = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ_norm]
    norm_num
  refine ⟨γ, hγ_norm, fun α β hαβ => ?_⟩
  dsimp only
  set x : ℝ := ‖α‖ ^ 2
  have hx0 : 0 ≤ x := sq_nonneg _
  have hβ_eq : ‖β‖ ^ 2 = 1 - x := by linarith
  have hx1 : x ≤ 1 := by nlinarith [sq_nonneg ‖β‖]
  set p : ℝ := ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖G.evolve τ u v‖ ^ 2
  have hp_eq : p = x + (1 - x) * b ^ 2 := by
    simp only [p, x, hev, hβ_eq]
  have hb2_pos : 0 < b ^ 2 := sq_pos_of_pos hb0
  have hp_ge : b ^ 2 ≤ p := by
    rw [hp_eq]
    exact postSelected_arrival_prob_ge hb0 hb1 hx0 hx1
  have hp_pos : 0 < p := lt_of_lt_of_le hb2_pos hp_ge
  have hsqrtp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hsqrtp_ne : Real.sqrt p ≠ 0 := ne_of_gt hsqrtp_pos
  have hleak : p = 1 - ∑ w ∈ Finset.univ.erase v, ‖β * G.evolve τ u w‖ ^ 2 := by
    have hrow := PST.evolve_row_normSq G τ u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at hrow
    have hsum_β :
        ∑ w ∈ Finset.univ.erase v, ‖β * G.evolve τ u w‖ ^ 2 =
          ‖β‖ ^ 2 * ∑ w ∈ Finset.univ.erase v, ‖G.evolve τ u w‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      rw [norm_mul, mul_pow]
    rw [hsum_β]
    simp only [p]
    nlinarith [hrow, hαβ]
  have hϕ_norm :
      ‖(Real.sqrt p : ℂ)⁻¹ * α‖ ^ 2 +
        ‖(Real.sqrt p : ℂ)⁻¹ * (star γ * (β * G.evolve τ u v))‖ ^ 2 = 1 := by
    simp only [norm_mul, norm_inv, norm_star, hγ_norm, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrtp_pos]
    have hsq_inv : (Real.sqrt p)⁻¹ ^ 2 = p⁻¹ := by
      rw [inv_pow, Real.sq_sqrt hp_pos.le]
    rw [mul_pow, mul_pow, mul_pow, hsq_inv]
    have hp_ne : p ≠ 0 := ne_of_gt hp_pos
    calc p⁻¹ * ‖α‖ ^ 2 + p⁻¹ * (‖β‖ ^ 2 * ‖G.evolve τ u v‖ ^ 2)
        = p⁻¹ * p := by simp only [p]; ring
      _ = 1 := inv_mul_cancel₀ hp_ne
  have hinner_eq :
      star α * ((Real.sqrt p : ℂ)⁻¹ * α) +
          star β * ((Real.sqrt p : ℂ)⁻¹ * (star γ * (β * G.evolve τ u v))) =
        (((x + (1 - x) * b) / Real.sqrt p : ℝ) : ℂ) := by
    have hα_conj : star α * α = (x : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hβ_conj : star β * β = ((1 - x : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hβ_eq]
    rw [hU_eq]
    have h1 : star α * ((Real.sqrt p : ℂ)⁻¹ * α) = (Real.sqrt p : ℂ)⁻¹ * (x : ℂ) := by
      calc star α * ((Real.sqrt p : ℂ)⁻¹ * α)
          = (Real.sqrt p : ℂ)⁻¹ * (star α * α) := by ring
        _ = (Real.sqrt p : ℂ)⁻¹ * (x : ℂ) := by rw [hα_conj]
    have h2 :
        star β * ((Real.sqrt p : ℂ)⁻¹ * (star γ * (β * (γ * (b : ℂ))))) =
          (Real.sqrt p : ℂ)⁻¹ * (((1 - x) * b : ℝ) : ℂ) := by
      calc star β * ((Real.sqrt p : ℂ)⁻¹ * (star γ * (β * (γ * (b : ℂ)))))
          = (Real.sqrt p : ℂ)⁻¹ * ((star γ * γ) * (star β * β) * (b : ℂ)) := by ring
        _ = (Real.sqrt p : ℂ)⁻¹ * (((1 - x) * b : ℝ) : ℂ) := by
            rw [hstarγ, one_mul, hβ_conj]; push_cast; ring
    rw [h1, h2]
    push_cast
    ring
  have hfid_ge :
      2 * Real.sqrt b / (1 + b) ≤
        ‖star α * ((Real.sqrt p : ℂ)⁻¹ * α) +
          star β * ((Real.sqrt p : ℂ)⁻¹ * (star γ * (β * G.evolve τ u v)))‖ := by
    rw [hinner_eq, Complex.norm_real, Real.norm_eq_abs]
    have hnum_nn : 0 ≤ x + (1 - x) * b := by
      have h1x : 0 ≤ 1 - x := by linarith
      positivity
    have hquot_nn : 0 ≤ (x + (1 - x) * b) / Real.sqrt p := div_nonneg hnum_nn hsqrtp_pos.le
    rw [abs_of_nonneg hquot_nn]
    have hsq_bound := postSelected_sqFidelity_ge hb0 hb1 hx0 hx1
    rw [← hp_eq] at hsq_bound
    have hlhs_sq : (2 * Real.sqrt b / (1 + b)) ^ 2 = 4 * b / (1 + b) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt hb0.le]
      ring
    have hrhs_sq : ((x + (1 - x) * b) / Real.sqrt p) ^ 2 = (x + (1 - x) * b) ^ 2 / p := by
      rw [div_pow, Real.sq_sqrt hp_pos.le]
    have h1b_pos : 0 < 1 + b := by linarith
    have hlhs_nn : 0 ≤ 2 * Real.sqrt b / (1 + b) := by positivity
    rw [← Real.sqrt_sq hlhs_nn, ← Real.sqrt_sq hquot_nn]
    apply Real.sqrt_le_sqrt
    linarith [hsq_bound, hlhs_sq, hrhs_sq]
  exact ⟨hb2_pos, hp_ge, hleak, hϕ_norm, hfid_ge⟩

/-! ## 5. Mutual support parity, ratio condition, `IsEligibleTriple`, and CGS Theorem 5.4 -/

/-- The **mutual eigenvalue support** `ev(u, v)` of `(u, v)` in `G`: eigenvalues
`λ ∈ specFinset G` with `(E_λ)_{u,v} ≠ 0` (`arXiv:2505.11986`, §5). -/
noncomputable def mutualSupportFinset (G : WeightedGraph V) (u v : V) : Finset ℝ :=
  (specFinset G).filter (fun lam => eigenProjEntry G lam u v ≠ 0)

/-- The **positive mutual eigenvalue support** `ev⁺(u, v)` of `(u, v)` in `G`:
eigenvalues `λ ∈ specFinset G` with `Re (E_λ)_{u,v} > 0`. -/
noncomputable def mutualSupportPosFinset (G : WeightedGraph V) (u v : V) : Finset ℝ :=
  (specFinset G).filter (fun lam => 0 < (eigenProjEntry G lam u v).re)

/-- The **negative mutual eigenvalue support** `ev⁻(u, v)` of `(u, v)` in `G`:
eigenvalues `λ ∈ specFinset G` with `Re (E_λ)_{u,v} < 0`. -/
noncomputable def mutualSupportNegFinset (G : WeightedGraph V) (u v : V) : Finset ℝ :=
  (specFinset G).filter (fun lam => (eigenProjEntry G lam u v).re < 0)

theorem disjoint_mutualSupportPos_neg (G : WeightedGraph V) (u v : V) :
    Disjoint (mutualSupportPosFinset G u v) (mutualSupportNegFinset G u v) := by
  rw [Finset.disjoint_left]
  intro lam hpos hneg
  linarith [(Finset.mem_filter.mp hpos).2, (Finset.mem_filter.mp hneg).2]

/-- When `G.adj` is symmetric, every projector entry is real, so `mutualSupportFinset`
is the disjoint union of `mutualSupportPosFinset` and `mutualSupportNegFinset`. -/
theorem mutualSupportFinset_eq_union_of_isSymm (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) (u v : V) :
    mutualSupportFinset G u v =
      mutualSupportPosFinset G u v ∪ mutualSupportNegFinset G u v := by
  ext lam
  simp only [mutualSupportFinset, mutualSupportPosFinset, mutualSupportNegFinset,
    Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hspec, hne⟩
    have him := eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam u v
    have hre_ne : (eigenProjEntry G lam u v).re ≠ 0 := by
      intro hre0
      apply hne
      apply Complex.ext <;> simp [hre0, him]
    rcases lt_or_gt_of_ne hre_ne with hlt | hgt
    · exact Or.inr ⟨hspec, hlt⟩
    · exact Or.inl ⟨hspec, hgt⟩
  · rintro (⟨hspec, hgt⟩ | ⟨hspec, hlt⟩)
    · refine ⟨hspec, fun h0 => ?_⟩
      simp [h0] at hgt
    · refine ⟨hspec, fun h0 => ?_⟩
      simp [h0] at hlt

/-- For distinct vertices `u ≠ v` on a symmetric graph with `0 < boundingMatrix G u v`,
completeness `∑_λ (E_λ)_{u,v} = 0` forces **both** `mutualSupportPosFinset G u v`
and `mutualSupportNegFinset G u v` to be nonempty. -/
theorem mutualSupportPos_and_neg_nonempty_of_boundingMatrix_pos (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} (huv : u ≠ v) (hpos : 0 < boundingMatrix G u v) :
    (mutualSupportPosFinset G u v).Nonempty ∧ (mutualSupportNegFinset G u v).Nonempty := by
  have hsum_zero : ∑ lam ∈ specFinset G, (eigenProjEntry G lam u v).re = 0 := by
    have h1 := congrArg Complex.re (sum_specFinset_eigenProjEntry G u v)
    rwa [Complex.re_sum, Matrix.one_apply_ne huv, Complex.zero_re] at h1
  have hex_ne : ∃ lam ∈ specFinset G, (eigenProjEntry G lam u v).re ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hM0 : boundingMatrix G u v = 0 := by
      rw [boundingMatrix_apply]
      refine Finset.sum_eq_zero (fun lam hlam => ?_)
      have him := eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam u v
      have hE0 : eigenProjEntry G lam u v = 0 := by
        apply Complex.ext <;> simp [hall0 lam hlam, him]
      simp [hE0]
    linarith
  obtain ⟨lam₀, hlam₀_mem, hlam₀_ne⟩ := hex_ne
  constructor
  · by_contra hno_pos
    rw [Finset.not_nonempty_iff_eq_empty] at hno_pos
    have hle : ∀ lam ∈ specFinset G, 0 ≤ -(eigenProjEntry G lam u v).re := by
      intro lam hlam
      have hnot : ¬ (0 < (eigenProjEntry G lam u v).re) := by
        intro hgt
        have hmem : lam ∈ mutualSupportPosFinset G u v := Finset.mem_filter.mpr ⟨hlam, hgt⟩
        rw [hno_pos] at hmem
        exact Finset.notMem_empty lam hmem
      linarith
    have hneg_sum : ∑ lam ∈ specFinset G, -(eigenProjEntry G lam u v).re = 0 := by
      rw [Finset.sum_neg_distrib, hsum_zero, neg_zero]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hneg_sum lam₀ hlam₀_mem
    exact hlam₀_ne (by linarith)
  · by_contra hno_neg
    rw [Finset.not_nonempty_iff_eq_empty] at hno_neg
    have hge : ∀ lam ∈ specFinset G, 0 ≤ (eigenProjEntry G lam u v).re := by
      intro lam hlam
      have hnot : ¬ ((eigenProjEntry G lam u v).re < 0) := by
        intro hlt
        have hmem : lam ∈ mutualSupportNegFinset G u v := Finset.mem_filter.mpr ⟨hlam, hlt⟩
        rw [hno_neg] at hmem
        exact Finset.notMem_empty lam hmem
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_zero lam₀ hlam₀_mem
    exact hlam₀_ne h0

private theorem exists_unit_phase {x : ℂ} (hx : x ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ x = z * (‖x‖ : ℂ) := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hnC : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
  refine ⟨x / (‖x‖ : ℂ), ?_, (div_mul_cancel₀ x hnC).symm⟩
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm, div_self hn]

/-- **Two-eigenvalue supports always carry peak state transfer**: if exactly two eigenvalues
`θ₁ ≠ θ₂` have `(E_θ)_{u,v} ≠ 0`, the two spectral summands can be rotated into alignment, so
`IsPeakST G u v τ` holds at some positive time.  No symmetry or realness of `G.adj` is
needed. -/
theorem isPeakST_of_eigenvalueSupport_card_eq_two (G : WeightedGraph V) {u v : V}
    (hcard : (mutualSupportFinset G u v).card = 2) :
    ∃ τ : ℝ, 0 < τ ∧ IsPeakST G u v τ := by
  obtain ⟨θ₁, θ₂, hne, hS⟩ := Finset.card_eq_two.mp hcard
  have hθ₁ : θ₁ ∈ mutualSupportFinset G u v := by
    rw [hS]; exact Finset.mem_insert_self _ _
  have hθ₂ : θ₂ ∈ mutualSupportFinset G u v := by
    rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨hθ₁_spec, hE₁⟩ := Finset.mem_filter.mp hθ₁
  obtain ⟨_, hE₂⟩ := Finset.mem_filter.mp hθ₂
  obtain ⟨z₁, hz₁, hE₁_eq⟩ := exists_unit_phase hE₁
  obtain ⟨z₂, hz₂, hE₂_eq⟩ := exists_unit_phase hE₂
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₂]; exact one_ne_zero)
  have hw_norm : ‖z₂ / z₁‖ = 1 := by rw [norm_div, hz₁, hz₂, div_one]
  have hw_exp : Complex.exp (-(((z₂ / z₁).arg : ℂ) * Complex.I)) = (z₂ / z₁)⁻¹ := by
    have h := Complex.norm_mul_exp_arg_mul_I (z₂ / z₁)
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    rw [Complex.exp_neg, h]
  have hδ : θ₁ - θ₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨k, hk⟩ : ∃ k : ℤ, 0 < (-(z₂ / z₁).arg - 2 * Real.pi * (k : ℝ)) / (θ₁ - θ₂) := by
    rcases lt_or_gt_of_ne hδ with hlt | hgt
    · refine ⟨1, div_pos_of_neg_of_neg ?_ hlt⟩
      have := Complex.neg_pi_lt_arg (z₂ / z₁)
      push_cast
      linarith [Real.pi_pos]
    · refine ⟨-1, div_pos ?_ hgt⟩
      have := Complex.arg_le_pi (z₂ / z₁)
      push_cast
      linarith [Real.pi_pos]
  obtain ⟨τ, hτ_pos, hτδ⟩ : ∃ τ : ℝ, 0 < τ ∧
      τ * (θ₁ - θ₂) = -(z₂ / z₁).arg - 2 * Real.pi * (k : ℝ) :=
    ⟨_, hk, div_mul_cancel₀ _ hδ⟩
  have hphase :
      Complex.exp (-(Complex.I * (τ : ℂ) * (θ₁ : ℂ))) * z₁ =
        Complex.exp (-(Complex.I * (τ : ℂ) * (θ₂ : ℂ))) * z₂ := by
    have harg : -(Complex.I * (τ : ℂ) * (θ₂ : ℂ)) =
        -(Complex.I * (τ : ℂ) * (θ₁ : ℂ)) +
          (-(((z₂ / z₁).arg : ℂ) * Complex.I) +
            ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      have hC : (τ : ℂ) * ((θ₁ : ℂ) - (θ₂ : ℂ)) =
          -((z₂ / z₁).arg : ℂ) - 2 * (Real.pi : ℂ) * (k : ℂ) := by exact_mod_cast hτδ
      push_cast
      linear_combination Complex.I * hC
    have hwz : (z₂ / z₁)⁻¹ * z₂ = z₁ := by rw [inv_div, div_mul_cancel₀ _ hz₂_ne]
    rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      hw_exp, mul_assoc (Complex.exp _) _ z₂, hwz]
  have hM : 0 < boundingMatrix G u v := by
    rw [boundingMatrix_apply]
    exact lt_of_lt_of_le (norm_pos_iff.mpr hE₁)
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) hθ₁_spec)
  refine ⟨τ, hτ_pos, (isPeakST_iff_phase_aligned G u v τ).mpr
    ⟨hM, Complex.exp (-(Complex.I * (τ : ℂ) * (θ₁ : ℂ))) * z₁, ?_, fun lam hlam => ?_⟩⟩
  · rw [norm_mul, hz₁, mul_one, Complex.norm_exp]
    simp
  · by_cases hE : eigenProjEntry G lam u v = 0
    · rw [hE, norm_zero, Complex.ofReal_zero, mul_zero, mul_zero]
    · have hmem : lam ∈ mutualSupportFinset G u v := Finset.mem_filter.mpr ⟨hlam, hE⟩
      rw [hS, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · rw [h]
        conv_lhs => rw [hE₁_eq]
        ring
      · rw [h, hphase]
        conv_lhs => rw [hE₂_eq]
        ring

/-- **Coutinho–Guo–Schmeits Corollary 5.3** (`arXiv:2505.11986`):
on a symmetric weighted graph (`G.adj.IsSymm`), given `θs ∈ mutualSupportPosFinset G u v`,
`IsPeakST G u v τ` holds iff `τ * (θs - θr)` is an even multiple of `π` on
`mutualSupportPosFinset G u v` and an odd multiple of `π` on `mutualSupportNegFinset G u v`. -/
theorem isPeakST_iff_mutualSupport_parity (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} {θs : ℝ}
    (hθs : θs ∈ mutualSupportPosFinset G u v) (τ : ℝ) :
    IsPeakST G u v τ ↔
      (∀ θr ∈ mutualSupportPosFinset G u v,
        ∃ k : ℤ, τ * (θs - θr) = Real.pi * (2 * (k : ℝ))) ∧
      (∀ θr ∈ mutualSupportNegFinset G u v,
        ∃ k : ℤ, τ * (θs - θr) = Real.pi * (2 * (k : ℝ) + 1)) := by
  have hθs_spec : θs ∈ specFinset G := (Finset.mem_filter.mp hθs).1
  have hθs_re : 0 < (eigenProjEntry G θs u v).re := (Finset.mem_filter.mp hθs).2
  have hE_real : ∀ lam : ℝ, eigenProjEntry G lam u v = ((eigenProjEntry G lam u v).re : ℂ) := by
    intro lam
    apply Complex.ext
    · simp
    · simpa using eigenProjEntry_im_eq_zero_of_isSymm G hsymm lam u v
  have hM_pos : 0 < boundingMatrix G u v := by
    rw [boundingMatrix_apply]
    have hnorm_pos : 0 < ‖eigenProjEntry G θs u v‖ := by
      rw [hE_real θs, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_of_pos hθs_re]
    exact lt_of_lt_of_le hnorm_pos
      (Finset.single_le_sum (fun _ _ => norm_nonneg _) hθs_spec)
  rw [isPeakST_iff_phase_aligned]
  constructor
  · rintro ⟨_, γ, _, halign⟩
    have hγ_eq : γ = Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) := by
      have hs := halign θs hθs_spec
      have hEs : eigenProjEntry G θs u v = (‖eigenProjEntry G θs u v‖ : ℂ) := by
        rw [hE_real θs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθs_re]
      have hEs_ne : (‖eigenProjEntry G θs u v‖ : ℂ) ≠ 0 := by
        rw [hE_real θs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθs_re]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hθs_re)
      conv_lhs at hs => rw [hEs]
      exact (mul_right_cancel₀ hEs_ne hs).symm
    constructor
    · intro θr hθr
      have hr_spec := (Finset.mem_filter.mp hθr).1
      have hr_re := (Finset.mem_filter.mp hθr).2
      have hr := halign θr hr_spec
      have hEr : eigenProjEntry G θr u v = (‖eigenProjEntry G θr u v‖ : ℂ) := by
        rw [hE_real θr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_re]
      have hEr_ne : (‖eigenProjEntry G θr u v‖ : ℂ) ≠ 0 := by
        rw [hE_real θr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_re]
        exact Complex.ofReal_ne_zero.mpr (ne_of_gt hr_re)
      rw [hγ_eq] at hr
      conv_lhs at hr => rw [hEr]
      have hexp_eq :
          Complex.exp (-(Complex.I * (τ : ℂ) * (θr : ℂ))) =
            Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) :=
        mul_right_cancel₀ hEr_ne hr
      have hquot : Complex.exp (((τ * (θs - θr) : ℝ) : ℂ) * Complex.I) = 1 := by
        have hmul :
            Complex.exp (Complex.I * (τ : ℂ) * (θs : ℂ)) *
              Complex.exp (-(Complex.I * (τ : ℂ) * (θr : ℂ))) =
            Complex.exp (Complex.I * (τ : ℂ) * (θs : ℂ)) *
              Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) := by
          rw [hexp_eq]
        rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hmul
        convert hmul using 2
        push_cast; ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hquot
      refine ⟨k, ?_⟩
      have hI : ((τ * (θs - θr) : ℝ) : ℂ) * Complex.I =
          ((Real.pi * (2 * (k : ℝ)) : ℝ) : ℂ) * Complex.I := by
        rw [hk]; push_cast; ring
      exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
    · intro θr hθr
      have hr_spec := (Finset.mem_filter.mp hθr).1
      have hr_re := (Finset.mem_filter.mp hθr).2
      have hr := halign θr hr_spec
      have hEr : eigenProjEntry G θr u v = -(‖eigenProjEntry G θr u v‖ : ℂ) := by
        rw [hE_real θr, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr_re]
        push_cast; ring
      have hEr_ne : (‖eigenProjEntry G θr u v‖ : ℂ) ≠ 0 := by
        rw [hE_real θr, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr_re]
        exact Complex.ofReal_ne_zero.mpr (by linarith)
      rw [hγ_eq] at hr
      conv_lhs at hr => rw [hEr]
      have hexp_eq :
          Complex.exp (-(Complex.I * (τ : ℂ) * (θr : ℂ))) =
            -Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) := by
        apply mul_right_cancel₀ hEr_ne
        linear_combination -hr
      have hquot :
          Complex.exp (((τ * (θs - θr) : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((Real.pi : ℂ) * Complex.I) := by
        have hmul :
            Complex.exp (Complex.I * (τ : ℂ) * (θs : ℂ)) *
              Complex.exp (-(Complex.I * (τ : ℂ) * (θr : ℂ))) =
            -(Complex.exp (Complex.I * (τ : ℂ) * (θs : ℂ)) *
              Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ)))) := by
          rw [hexp_eq]; ring
        rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
          ← Complex.exp_pi_mul_I] at hmul
        convert hmul using 2
        push_cast; ring
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hquot
      refine ⟨k, ?_⟩
      have hI : ((τ * (θs - θr) : ℝ) : ℂ) * Complex.I =
          ((Real.pi * (2 * (k : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
        rw [hk]; push_cast; ring
      exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
  · rintro ⟨hpos_par, hneg_par⟩
    set γ : ℂ := Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ)))
    have hγ_norm : ‖γ‖ = 1 := by
      simp only [γ]
      rw [Complex.norm_exp]; simp
    refine ⟨hM_pos, γ, hγ_norm, fun lam hlam => ?_⟩
    by_cases hE0 : eigenProjEntry G lam u v = 0
    · simp [hE0]
    · have hmem_mut : lam ∈ mutualSupportFinset G u v := Finset.mem_filter.mpr ⟨hlam, hE0⟩
      rw [mutualSupportFinset_eq_union_of_isSymm G hsymm u v, Finset.mem_union] at hmem_mut
      rcases hmem_mut with hpos_lam | hneg_lam
      · obtain ⟨k, hk⟩ := hpos_par lam hpos_lam
        have hre_pos := (Finset.mem_filter.mp hpos_lam).2
        have hElam : eigenProjEntry G lam u v = (‖eigenProjEntry G lam u v‖ : ℂ) := by
          rw [hE_real lam, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hre_pos]
        have hexp_eq : Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) = γ := by
          simp only [γ]
          have harg :
              -(Complex.I * (τ : ℂ) * (lam : ℂ)) =
                -(Complex.I * (τ : ℂ) * (θs : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
            have hkC : (τ : ℂ) * ((θs : ℂ) - (lam : ℂ)) = (Real.pi : ℂ) * (2 * (k : ℂ)) := by
              exact_mod_cast hk
            linear_combination Complex.I * hkC
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hexp_eq]
        conv_lhs => rw [hElam]
      · obtain ⟨k, hk⟩ := hneg_par lam hneg_lam
        have hre_neg := (Finset.mem_filter.mp hneg_lam).2
        have hElam : eigenProjEntry G lam u v = -(‖eigenProjEntry G lam u v‖ : ℂ) := by
          rw [hE_real lam, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hre_neg]
          push_cast; ring
        have hexp_eq : Complex.exp (-(Complex.I * (τ : ℂ) * (lam : ℂ))) = -γ := by
          simp only [γ]
          have harg :
              -(Complex.I * (τ : ℂ) * (lam : ℂ)) =
                -(Complex.I * (τ : ℂ) * (θs : ℂ)) +
                  ((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I)) := by
            have hkC : (τ : ℂ) * ((θs : ℂ) - (lam : ℂ)) =
                (Real.pi : ℂ) * (2 * (k : ℂ) + 1) := by
              exact_mod_cast hk
            linear_combination Complex.I * hkC
          rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
            Complex.exp_int_mul_two_pi_mul_I, mul_one, mul_neg_one]
        rw [hexp_eq]
        conv_lhs => rw [hElam]
        ring

/-- Phase-factor formula of Corollary 5.3 (`arXiv:2505.11986`): under `G.adj.IsSymm`
and `θs ∈ mutualSupportPosFinset G u v`, peak state transfer at time `τ` achieves
`G.evolve τ u v = exp(-i τ θs) · boundingMatrix G u v`. -/
theorem IsPeakST.evolve_eq_exp_mul_boundingMatrix_of_mem_pos {G : WeightedGraph V}
    (hsymm : G.adj.IsSymm) {u v : V} {θs τ : ℝ}
    (hθs : θs ∈ mutualSupportPosFinset G u v) (hpeak : IsPeakST G u v τ) :
    G.evolve τ u v =
      Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) * (boundingMatrix G u v : ℂ) := by
  obtain ⟨_, γ, _, halign⟩ := (isPeakST_iff_phase_aligned G u v τ).mp hpeak
  have hθs_spec := (Finset.mem_filter.mp hθs).1
  have hθs_re := (Finset.mem_filter.mp hθs).2
  have hEs : eigenProjEntry G θs u v = (‖eigenProjEntry G θs u v‖ : ℂ) := by
    have him := eigenProjEntry_im_eq_zero_of_isSymm G hsymm θs u v
    have hreal : eigenProjEntry G θs u v = ((eigenProjEntry G θs u v).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθs_re]
  have hEs_ne : (‖eigenProjEntry G θs u v‖ : ℂ) ≠ 0 := by
    intro h0
    have hnorm0 : ‖eigenProjEntry G θs u v‖ = 0 := Complex.ofReal_eq_zero.mp h0
    rw [norm_eq_zero] at hnorm0
    rw [hnorm0, Complex.zero_re] at hθs_re
    exact lt_irrefl _ hθs_re
  have hγ : γ = Complex.exp (-(Complex.I * (τ : ℂ) * (θs : ℂ))) := by
    have hs := halign θs hθs_spec
    conv_lhs at hs => rw [hEs]
    exact (mul_right_cancel₀ hEs_ne hs).symm
  rw [evolve_eq_sum_specFinset, Finset.sum_congr rfl (fun lam hlam => halign lam hlam),
    ← Finset.mul_sum, ← Complex.ofReal_sum, ← boundingMatrix_apply, hγ]

/-- **Eigenvalue ratio condition for Peak ST** (`arXiv:2505.11986`, §5):
for any symmetric graph `G`, `IsPeakST G u v τ` at a nonzero time `τ ≠ 0`
(automatic whenever `u ≠ v` via `IsPeakST.time_ne_zero`) forces
`(θx - θy) / (θw - θz) ∈ ℚ` for all `θx, θy, θw, θz ∈ mutualSupportFinset G u v`
with `θw ≠ θz`. -/
theorem IsPeakST.ratio_rational {G : WeightedGraph V} (hsymm : G.adj.IsSymm)
    {u v : V} {τ : ℝ} (hpeak : IsPeakST G u v τ) (hτ : τ ≠ 0)
    {θx θy θw θz : ℝ}
    (hx : θx ∈ mutualSupportFinset G u v)
    (hy : θy ∈ mutualSupportFinset G u v)
    (hw : θw ∈ mutualSupportFinset G u v)
    (hz : θz ∈ mutualSupportFinset G u v)
    (hwz : θw ≠ θz) :
    ∃ q : ℚ, θx - θy = (q : ℝ) * (θw - θz) := by
  obtain ⟨_, γ, hγ_norm, halign⟩ := (isPeakST_iff_phase_aligned G u v τ).mp hpeak
  have hsq_exp : ∀ θ ∈ mutualSupportFinset G u v,
      Complex.exp (-(Complex.I * ((2 * τ * θ : ℝ) : ℂ))) = γ ^ 2 := by
    intro θ hθ
    obtain ⟨hspec, hne⟩ := Finset.mem_filter.mp hθ
    have hal := halign θ hspec
    have him := eigenProjEntry_im_eq_zero_of_isSymm G hsymm θ u v
    set E := eigenProjEntry G θ u v
    have hE_real : E = (E.re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hE_sq : E ^ 2 = ((‖E‖ : ℂ) ^ 2) := by
      have hnorm : ‖E‖ ^ 2 = E.re ^ 2 := by
        have hsq := Complex.normSq_eq_norm_sq E
        rw [Complex.normSq_apply, him] at hsq
        linarith
      conv_lhs => rw [hE_real]
      rw [← Complex.ofReal_pow, ← hnorm, Complex.ofReal_pow]
    have hE2_ne : E ^ 2 ≠ 0 := pow_ne_zero 2 hne
    apply mul_right_cancel₀ hE2_ne
    have hexp2 :
        Complex.exp (-(Complex.I * ((2 * τ * θ : ℝ) : ℂ))) =
          Complex.exp (-(Complex.I * (τ : ℂ) * (θ : ℂ))) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc Complex.exp (-(Complex.I * ((2 * τ * θ : ℝ) : ℂ))) * E ^ 2
        = (Complex.exp (-(Complex.I * (τ : ℂ) * (θ : ℂ))) * E) ^ 2 := by rw [hexp2]; ring
      _ = (γ * (‖E‖ : ℂ)) ^ 2 := by rw [hal]
      _ = γ ^ 2 * ((‖E‖ : ℂ) ^ 2) := by ring
      _ = γ ^ 2 * E ^ 2 := by rw [← hE_sq]
  have hint_diff : ∀ θ₁ ∈ mutualSupportFinset G u v, ∀ θ₂ ∈ mutualSupportFinset G u v,
      ∃ m : ℤ, τ * (θ₁ - θ₂) = Real.pi * (m : ℝ) := by
    intro θ₁ h₁ θ₂ h₂
    have he1 := hsq_exp θ₁ h₁
    have he2 := hsq_exp θ₂ h₂
    have hγ2_ne : γ ^ 2 ≠ 0 := by
      intro hz0
      have : ‖γ ^ 2‖ = 0 := by rw [hz0, norm_zero]
      rw [norm_pow, hγ_norm, one_pow] at this
      norm_num at this
    have hexp_one : Complex.exp (((2 * τ * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) = 1 := by
      apply mul_right_cancel₀ hγ2_ne
      rw [one_mul]
      calc Complex.exp (((2 * τ * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) * γ ^ 2
          = Complex.exp (((2 * τ * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I) *
              Complex.exp (-(Complex.I * ((2 * τ * θ₁ : ℝ) : ℂ))) := by rw [he1]
        _ = Complex.exp (-(Complex.I * ((2 * τ * θ₂ : ℝ) : ℂ))) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; ring
        _ = γ ^ 2 := he2
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_one
    refine ⟨m, ?_⟩
    have hI : ((2 * τ * (θ₁ - θ₂) : ℝ) : ℂ) * Complex.I =
        ((2 * (Real.pi * (m : ℝ)) : ℝ) : ℂ) * Complex.I := by
      rw [hm]; push_cast; ring
    have hR := Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
    linarith
  obtain ⟨m₁, hm₁⟩ := hint_diff θx hx θy hy
  obtain ⟨m₂, hm₂⟩ := hint_diff θw hw θz hz
  have hm₂_ne : m₂ ≠ 0 := by
    intro hm0
    rw [hm0, Int.cast_zero, mul_zero] at hm₂
    exact hwz (sub_eq_zero.mp ((mul_eq_zero.mp hm₂).resolve_left hτ))
  refine ⟨(m₁ : ℚ) / (m₂ : ℚ), ?_⟩
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm₂R_ne : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₂_ne
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  apply mul_left_cancel₀ hτ
  have hrhs : τ * ((m₁ : ℝ) / (m₂ : ℝ) * (θw - θz)) =
      ((m₁ : ℝ) / (m₂ : ℝ)) * (τ * (θw - θz)) := by ring
  rw [hm₁, hrhs, hm₂]
  field_simp

/-- Convenience specialization of `IsPeakST.ratio_rational` for `u ≠ v`. -/
theorem IsPeakST.ratio_rational_of_ne {G : WeightedGraph V} (hsymm : G.adj.IsSymm)
    {u v : V} {τ : ℝ} (huv : u ≠ v) (hpeak : IsPeakST G u v τ)
    {θx θy θw θz : ℝ}
    (hx : θx ∈ mutualSupportFinset G u v)
    (hy : θy ∈ mutualSupportFinset G u v)
    (hw : θw ∈ mutualSupportFinset G u v)
    (hz : θz ∈ mutualSupportFinset G u v)
    (hwz : θw ≠ θz) :
    ∃ q : ℚ, θx - θy = (q : ℝ) * (θw - θz) :=
  hpeak.ratio_rational hsymm (hpeak.time_ne_zero huv) hx hy hw hz hwz

/-- **Eligible triple** `(G, u, v)` (Coutinho–Guo–Schmeits `arXiv:2505.11986`, Def 5.1):
`G.adj` is symmetric, every eigenvalue in `mutualSupportFinset G u v` is an algebraic
integer (`IsIntegral ℤ θ`), and `mutualSupportFinset G u v` is closed under algebraic
conjugation over `ℚ` (all complex roots of `minpoly ℚ θ` are real and belong to
`mutualSupportFinset G u v`). -/
def IsEligibleTriple (G : WeightedGraph V) (u v : V) : Prop :=
  G.adj.IsSymm ∧
    (∀ θ ∈ mutualSupportFinset G u v, IsIntegral ℤ θ) ∧
    (∀ θ ∈ mutualSupportFinset G u v, ∀ z : ℂ,
      Polynomial.aeval z (minpoly ℚ θ) = 0 →
        z.im = 0 ∧ z.re ∈ mutualSupportFinset G u v)

/-! ### Lagrange projector representation and `isEligibleTriple_of_int_adj` -/

/-- The Lagrange interpolation polynomial of `S` at the node `r`: `1` at `r`, `0` on `S \ {r}`. -/
noncomputable def lagrangeInterpPoly {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : F) : Polynomial F :=
  ∏ s ∈ S.erase r, Polynomial.C ((r - s)⁻¹) * (Polynomial.X - Polynomial.C s)

theorem lagrangeInterpPoly_eval_self {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) (r : F) :
    (lagrangeInterpPoly S r).eval r = 1 := by
  unfold lagrangeInterpPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one (fun s hs => ?_)
  have hrs : r - s ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hs).1)
  simp [hrs]

theorem lagrangeInterpPoly_eval_ne {F : Type*} [Field F] [DecidableEq F]
    (S : Finset F) {r t : F} (htS : t ∈ S) (htr : t ≠ r) :
    (lagrangeInterpPoly S r).eval t = 0 := by
  unfold lagrangeInterpPoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨htr, htS⟩) ?_
  simp

/-- Lagrange polynomials are natural under field homomorphisms. -/
theorem lagrangeInterpPoly_map {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [DecidableEq F₁] [DecidableEq F₂]
    (φ : F₁ →+* F₂) (S : Finset F₁) (r : F₁) :
    (lagrangeInterpPoly S r).map φ = lagrangeInterpPoly (S.image φ) (φ r) := by
  have hinj : Function.Injective φ := φ.injective
  have herase : (S.image φ).erase (φ r) = (S.erase r).image φ := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hne, x, hxS, rfl⟩
      exact ⟨x, ⟨fun hxr => hne (congrArg φ hxr), hxS⟩, rfl⟩
    · rintro ⟨x, ⟨hxr, hxS⟩, rfl⟩
      exact ⟨fun hφ => hxr (hinj hφ), x, hxS, rfl⟩
  unfold lagrangeInterpPoly
  rw [herase, Finset.prod_image (fun a _ b _ hab => hinj hab), Polynomial.map_prod]
  refine Finset.prod_congr rfl (fun s _ => ?_)
  simp [Polynomial.map_mul, Polynomial.map_sub, map_inv₀, map_sub]

/-- Applying a ring homomorphism entrywise commutes with polynomial evaluation at a matrix. -/
theorem mapMatrix_aeval {F₁ F₂ : Type*} [CommRing F₁] [CommRing F₂]
    (φ : F₁ →+* F₂) (M : Matrix V V F₁) (P : Polynomial F₁) :
    φ.mapMatrix (Polynomial.aeval M P) = Polynomial.aeval (φ.mapMatrix M) (P.map φ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      map_mul, map_pow]
    congr 1
    ext x y
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp

theorem aeval_adj_mul_eigenProj (G : WeightedGraph V) (P : Polynomial ℂ) (lam : ℝ) :
    (Polynomial.aeval G.adj P) * PST.eigenProj G lam =
      (P.eval (lam : ℂ)) • PST.eigenProj G lam := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mul, hp, hq, Polynomial.eval_add, add_smul]
  | monomial n a =>
    have hpow : ∀ k : ℕ, G.adj ^ k * PST.eigenProj G lam =
        ((lam : ℂ) ^ k) • PST.eigenProj G lam := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul,
          PST.adj_mul_eigenProj, smul_smul, pow_succ']
        congr 1; ring
    rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hpow n, smul_smul]

/-- **Lagrange form of the spectral idempotent**: `E_μ = L_μ(A)`. -/
theorem eigenProj_eq_aeval_lagrange (G : WeightedGraph V) {μ : ℝ}
    (hμ : μ ∈ specFinset G) :
    PST.eigenProj G μ =
      Polynomial.aeval G.adj
        (lagrangeInterpPoly ((specFinset G).image Complex.ofReal) (μ : ℂ)) := by
  classical
  set SC : Finset ℂ := (specFinset G).image Complex.ofReal
  set P : Polynomial ℂ := lagrangeInterpPoly SC (μ : ℂ)
  calc PST.eigenProj G μ
      = ∑ lam ∈ specFinset G, (P.eval (lam : ℂ)) • PST.eigenProj G lam := by
        rw [Finset.sum_eq_single μ]
        · rw [lagrangeInterpPoly_eval_self, one_smul]
        · intro lam hlam hne
          have hmem : (lam : ℂ) ∈ SC := Finset.mem_image_of_mem _ hlam
          have hneC : (lam : ℂ) ≠ (μ : ℂ) := fun h => hne (Complex.ofReal_inj.mp h)
          rw [lagrangeInterpPoly_eval_ne SC hmem hneC, zero_smul]
        · intro h; exact absurd hμ h
    _ = ∑ lam ∈ specFinset G, (Polynomial.aeval G.adj P) * PST.eigenProj G lam := by
        refine Finset.sum_congr rfl (fun lam _ => (aeval_adj_mul_eigenProj G P lam).symm)
    _ = (Polynomial.aeval G.adj P) * (∑ lam ∈ specFinset G, PST.eigenProj G lam) :=
        (Finset.mul_sum _ _ _).symm
    _ = Polynomial.aeval G.adj P := by
        change (Polynomial.aeval G.adj P) *
          (∑ lam ∈ Finset.univ.image G.herm.eigenvalues, PST.eigenProj G lam) = _
        rw [PST.sum_eigenProj, mul_one]

/-- **Every integer-weighted symmetric graph gives an eligible triple `(G, u, v)`**
(`arXiv:2505.11986`, §5): if `G.adj.IsSymm` and every entry of `G.adj` is an integer,
then `IsEligibleTriple G u v` holds for all `u, v : V`. -/
theorem isEligibleTriple_of_int_adj (G : WeightedGraph V) (hsymm : G.adj.IsSymm)
    (hint : ∀ x y : V, ∃ k : ℤ, G.adj x y = k) (u v : V) :
    IsEligibleTriple G u v := by
  classical
  choose A₀ hA₀ using hint
  set Aℤ : Matrix V V ℤ := Matrix.of A₀
  have hAℤ : ∀ x y : V, G.adj x y = (Aℤ x y : ℂ) := hA₀
  have hAdj_map : G.adj = Aℤ.map (Int.castRingHom ℂ) := by
    ext x y
    exact hAℤ x y
  set pℤ : Polynomial ℤ := Aℤ.charpoly
  have hpℤ_monic : pℤ.Monic := Matrix.charpoly_monic Aℤ
  set pℚ : Polynomial ℚ := pℤ.map (Int.castRingHom ℚ)
  have hpℚ_monic : pℚ.Monic := hpℤ_monic.map _
  have hpℚ_ne : pℚ ≠ 0 := hpℚ_monic.ne_zero
  have hpℚ_map_C : pℚ.map (algebraMap ℚ ℂ) = G.adj.charpoly := by
    rw [hAdj_map, Matrix.charpoly_map]
    simp only [pℚ, Polynomial.map_map]
    congr 1
  have hspec_iff_rootC : ∀ z : ℂ,
      (pℚ.map (algebraMap ℚ ℂ)).IsRoot z ↔ z ∈ (specFinset G).image Complex.ofReal := by
    intro z
    rw [hpℚ_map_C, ← Matrix.mem_spectrum_iff_isRoot_charpoly, G.spectrum_subset_real]
    simp [mem_specFinset_iff]
  have heig_aeval_pℤ : ∀ μ ∈ specFinset G, Polynomial.aeval μ pℤ = 0 := by
    intro μ hμ
    have hrootC : (pℚ.map (algebraMap ℚ ℂ)).IsRoot (μ : ℂ) :=
      (hspec_iff_rootC (μ : ℂ)).mpr (Finset.mem_image_of_mem _ hμ)
    have hevC : (Polynomial.aeval (μ : ℂ) pℤ) = 0 := by
      rw [Polynomial.IsRoot.def, hpℚ_map_C, hAdj_map, Matrix.charpoly_map] at hrootC
      rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    have hcast : ((Polynomial.aeval μ pℤ : ℝ) : ℂ) = Polynomial.aeval (μ : ℂ) pℤ := by
      change (Complex.ofRealHom : ℝ →+* ℂ) (Polynomial.eval₂ (Int.castRingHom ℝ) μ pℤ) = _
      rw [Polynomial.hom_eval₂, Polynomial.aeval_def]
      exact congrArg (fun φ : ℤ →+* ℂ => Polynomial.eval₂ φ (μ : ℂ) pℤ) (Subsingleton.elim _ _)
    exact Complex.ofReal_eq_zero.mp (hcast.trans hevC)
  have heig_int : ∀ θ ∈ mutualSupportFinset G u v, IsIntegral ℤ θ := by
    intro θ hθ
    exact ⟨pℤ, hpℤ_monic, heig_aeval_pℤ θ (Finset.mem_filter.mp hθ).1⟩
  refine ⟨hsymm, heig_int, ?_⟩
  intro θ hθ z hz_min
  have hθ_spec : θ ∈ specFinset G := (Finset.mem_filter.mp hθ).1
  have hθ_ne : eigenProjEntry G θ u v ≠ 0 := (Finset.mem_filter.mp hθ).2
  have hθ_aeval_pℚ : Polynomial.aeval θ pℚ = 0 := by
    simp only [pℚ]
    have h1 := heig_aeval_pℤ θ hθ_spec
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap ℚ ℝ).comp (Int.castRingHom ℚ) = Int.castRingHom ℝ by ext; simp]
  have hdvd_pℚ : minpoly ℚ θ ∣ pℚ := minpoly.dvd ℚ θ hθ_aeval_pℚ
  have hz_rootC : (pℚ.map (algebraMap ℚ ℂ)).IsRoot z := by
    obtain ⟨q, hq⟩ := hdvd_pℚ
    rw [Polynomial.IsRoot.def, hq, Polynomial.map_mul, Polynomial.eval_mul,
      Polynomial.eval_map_algebraMap, hz_min, zero_mul]
  have hz_mem_SC : z ∈ (specFinset G).image Complex.ofReal := (hspec_iff_rootC z).mp hz_rootC
  obtain ⟨θ', hθ'_spec, hθ'_eq⟩ := Finset.mem_image.mp hz_mem_SC
  have hzim : z.im = 0 := by rw [← hθ'_eq]; simp
  have hzre : z.re = θ' := by rw [← hθ'_eq]; simp
  refine ⟨hzim, ?_⟩
  rw [hzre]
  -- Use `L := pℚ.SplittingField` embedded into `ℂ` to conjugate `r_θ` to `r_{θ'}`.
  let L := pℚ.SplittingField
  have : Normal ℚ L := Normal.of_isSplittingField pℚ
  let ι : L →ₐ[ℚ] ℂ := Polynomial.IsSplittingField.lift L pℚ (IsAlgClosed.splits _)
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  set SL : Finset L := (pℚ.map (algebraMap ℚ L)).roots.toFinset
  have hSL_mem_iff : ∀ r : L, r ∈ SL ↔ Polynomial.aeval r pℚ = 0 := by
    intro r
    change r ∈ (pℚ.map (algebraMap ℚ L)).roots.toFinset ↔ _
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hpℚ_ne),
      Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]
  have hSL_image : SL.image ι.toRingHom = (specFinset G).image Complex.ofReal := by
    ext w
    constructor
    · intro hw
      obtain ⟨r, hrSL, rfl⟩ := Finset.mem_image.mp hw
      have hr0 : Polynomial.aeval r pℚ = 0 := (hSL_mem_iff r).mp hrSL
      have hw0 : (pℚ.map (algebraMap ℚ ℂ)).IsRoot (ι r) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap,
          Polynomial.aeval_algHom_apply ι r pℚ, hr0, map_zero]
      exact (hspec_iff_rootC (ι r)).mp hw0
    · intro hwSC
      have hw_root : (pℚ.map (algebraMap ℚ ℂ)).IsRoot w := (hspec_iff_rootC w).mpr hwSC
      have hsplitsL : (pℚ.map (algebraMap ℚ L)).Splits :=
        Polynomial.IsSplittingField.splits L pℚ
      have hprodL := hsplitsL.eq_prod_roots_of_monic (hpℚ_monic.map _)
      have hmap_ι : (pℚ.map (algebraMap ℚ L)).map ι.toRingHom = pℚ.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]
        congr 1
        ext q
        exact ι.commutes q
      have hprodC : pℚ.map (algebraMap ℚ ℂ) =
          (((pℚ.map (algebraMap ℚ L)).roots.map ι.toRingHom).map
            (fun c => Polynomial.X - Polynomial.C c)).prod := by
        rw [← hmap_ι]
        conv_lhs => rw [hprodL]
        rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl (fun r _ => ?_)
        simp
      rw [Polynomial.IsRoot.def, hprodC, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hw_root
      rw [Multiset.map_map, Multiset.map_map, Multiset.mem_map] at hw_root
      obtain ⟨r, hr_roots, hev0⟩ := hw_root
      simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hev0
      exact Finset.mem_image.mpr ⟨r, Multiset.mem_toFinset.mpr hr_roots, hev0.symm⟩
  obtain ⟨rθ, hrθ_SL, hrθ_eq⟩ := Finset.mem_image.mp
    (hSL_image.symm ▸ Finset.mem_image_of_mem Complex.ofReal hθ_spec)
  obtain ⟨rθ', hrθ'_SL, hrθ'_eq⟩ := Finset.mem_image.mp
    (hSL_image.symm ▸ Finset.mem_image_of_mem Complex.ofReal hθ'_spec)
  have hθQ_int : IsIntegral ℚ θ := (heig_int θ hθ).tower_top
  have hrθ_min : Polynomial.aeval rθ (minpoly ℚ θ) = 0 := by
    apply hι_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (ι.toRingHom rθ) (minpoly ℚ θ) = 0
    rw [hrθ_eq]
    have h1 := minpoly.aeval ℚ θ
    have hcast : ((Polynomial.aeval θ (minpoly ℚ θ) : ℝ) : ℂ) =
        Polynomial.aeval (θ : ℂ) (minpoly ℚ θ) := by
      change (Complex.ofRealHom : ℝ →+* ℂ)
        (Polynomial.eval₂ (algebraMap ℚ ℝ) θ (minpoly ℚ θ)) = _
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [← hcast, h1, Complex.ofReal_zero]
  have hrθ'_min : Polynomial.aeval rθ' (minpoly ℚ θ) = 0 := by
    apply hι_inj
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval (ι.toRingHom rθ') (minpoly ℚ θ) = 0
    rwa [hrθ'_eq, hθ'_eq]
  have hmin_eq : minpoly ℚ rθ = minpoly ℚ θ :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hθQ_int)
      hrθ_min (minpoly.monic hθQ_int)).symm
  have hrθ_int : IsIntegral ℚ rθ :=
    ⟨minpoly ℚ θ, minpoly.monic hθQ_int, hrθ_min⟩
  have hconj_r : IsConjRoot ℚ rθ rθ' :=
    isConjRoot_of_aeval_eq_zero hrθ_int (hmin_eq ▸ hrθ'_min)
  obtain ⟨σ, hσ⟩ := hconj_r.symm.exists_algEquiv
  -- `σ rθ = rθ'`, `σ` permutes `SL`, and `σ` fixes `AL := Aℤ.map (Int.castRingHom L)`.
  have hSL_σ : SL.image σ.toRingHom = SL := by
    ext s
    simp only [Finset.mem_image, hSL_mem_iff]
    constructor
    · rintro ⟨t, ht, rfl⟩
      have hmap : Polynomial.aeval (σ t) pℚ = σ (Polynomial.aeval t pℚ) := by
        simpa using (Polynomial.aeval_algHom_apply σ.toAlgHom t pℚ)
      change Polynomial.aeval (σ t) pℚ = 0
      rw [hmap, ht, map_zero]
    · intro hs
      refine ⟨σ.symm s, ?_, σ.apply_symm_apply s⟩
      have hmap : Polynomial.aeval (σ.symm s) pℚ = σ.symm (Polynomial.aeval s pℚ) := by
        simpa using (Polynomial.aeval_algHom_apply σ.symm.toAlgHom s pℚ)
      rw [hmap, hs, map_zero]
  set AL : Matrix V V L := Aℤ.map (Int.castRingHom L)
  have hAL_σ : σ.toRingHom.mapMatrix AL = AL := by
    ext x y
    simp [AL]
  have hAL_ι : ι.toRingHom.mapMatrix AL = G.adj := by
    rw [hAdj_map]
    ext x y
    simp [AL]
  set ML : L → Matrix V V L := fun r => Polynomial.aeval AL (lagrangeInterpPoly SL r)
  have hML_σ : σ.toRingHom.mapMatrix (ML rθ) = ML rθ' := by
    simp only [ML]
    rw [mapMatrix_aeval, hAL_σ, lagrangeInterpPoly_map, hSL_σ]
    change Polynomial.aeval AL (lagrangeInterpPoly SL (σ rθ)) = _
    rw [hσ]
  have hML_ι : ∀ (r : L) (μ : ℝ), μ ∈ specFinset G → ι.toRingHom r = (μ : ℂ) →
      ι.toRingHom (ML r u v) = eigenProjEntry G μ u v := by
    intro r μ hμ hrμ
    have hmat : ι.toRingHom.mapMatrix (ML r) = PST.eigenProj G μ := by
      simp only [ML]
      rw [mapMatrix_aeval, hAL_ι, lagrangeInterpPoly_map, hSL_image, hrμ,
        ← eigenProj_eq_aeval_lagrange G hμ]
    have hentry := congrFun (congrFun hmat u) v
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply,
      PST.eigenProj_apply, ← eigenProjEntry_eq_local] at hentry
    exact hentry
  have hML_rθ_ne : ML rθ u v ≠ 0 := by
    intro h0
    apply hθ_ne
    rw [← hML_ι rθ θ hθ_spec hrθ_eq, h0, map_zero]
  have hML_rθ'_ne : ML rθ' u v ≠ 0 := by
    have hentry := congrFun (congrFun hML_σ u) v
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply] at hentry
    rw [← hentry]
    exact fun h0 => hML_rθ_ne (σ.injective (h0.trans (map_zero σ).symm))
  refine Finset.mem_filter.mpr ⟨hθ'_spec, ?_⟩
  rw [← hML_ι rθ' θ' hθ'_spec hrθ'_eq]
  exact fun h0 => hML_rθ'_ne (hι_inj (h0.trans (map_zero ι).symm))

/-! ### Number-theoretic and Galois helpers for CGS Theorem 5.4 -/

private theorem int_of_rat_of_isIntegral_int {x : ℝ} (hx : IsIntegral ℤ x)
    {q : ℚ} (hq : (q : ℝ) = x) : ∃ k : ℤ, (k : ℚ) = q := by
  have hq_int : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := ℝ)]
    simpa [hq] using hx
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
  exact ⟨k, by simpa using hk⟩

private theorem rat_eq_int_of_sq_mul_squarefree_eq_int {D : ℕ} (hD : Squarefree D)
    {r : ℚ} {k : ℤ} (h : r ^ 2 * (D : ℚ) = (k : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = r := by
  have hk_nn : 0 ≤ k := by
    have hR : (0 : ℚ) ≤ (k : ℚ) := by rw [← h]; positivity
    exact_mod_cast hR
  set K : ℕ := k.toNat
  have hkK : (K : ℤ) = k := Int.toNat_of_nonneg hk_nn
  have hden_ne : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hclearQ : (r.num : ℚ) ^ 2 * (D : ℚ) = (K : ℚ) * (r.den : ℚ) ^ 2 := by
    have hr_def : r = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hr_def, ← hkK] at h
    field_simp at h
    rw [h]
    push_cast
    ring
  have hclearZ : r.num ^ 2 * (D : ℤ) = (K : ℤ) * (r.den : ℤ) ^ 2 := by
    exact_mod_cast hclearQ
  have hclearN : r.num.natAbs ^ 2 * D = K * r.den ^ 2 := by
    have h1 := congrArg Int.natAbs hclearZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
  have hdvd_prod : r.den ^ 2 ∣ r.num.natAbs ^ 2 * D := ⟨K, by linarith⟩
  have hcop : Nat.Coprime (r.den ^ 2) (r.num.natAbs ^ 2) :=
    r.reduced.symm.pow 2 2
  have hdvd_D : r.den * r.den ∣ D := by
    rw [← sq]
    exact hcop.dvd_of_dvd_mul_left hdvd_prod
  have hunit : IsUnit r.den := hD r.den hdvd_D
  have hden1 : r.den = 1 := Nat.isUnit_iff.mp hunit
  refine ⟨r.num, ?_⟩
  conv_rhs => rw [← Rat.num_div_den r, hden1]
  simp

private theorem sqrt_squarefree_ne_rat {D : ℕ} (hD : Squarefree D) (hD1 : 1 < D) (q : ℚ) :
    Real.sqrt D ≠ (q : ℝ) := by
  intro heq
  have hsqR : ((q ^ 2 * 1 : ℚ) : ℝ) = ((D : ℤ) : ℝ) := by
    push_cast
    rw [mul_one, ← heq, Real.sq_sqrt (Nat.cast_nonneg D)]
  have hsqQ : q ^ 2 * ((1 : ℕ) : ℚ) = ((D : ℤ) : ℚ) := by exact_mod_cast hsqR
  obtain ⟨k, hk⟩ := rat_eq_int_of_sq_mul_squarefree_eq_int squarefree_one hsqQ
  have hk_sq : k.natAbs * k.natAbs = D := by
    have h1 : (k : ℚ) ^ 2 = (D : ℚ) := by simpa [hk] using hsqQ
    have h2 : k ^ 2 = (D : ℤ) := by exact_mod_cast h1
    have h3 := congrArg Int.natAbs h2
    simpa [sq, Int.natAbs_mul] using h3
  have hunit : IsUnit k.natAbs := hD k.natAbs ⟨1, by linarith⟩
  have hk1 : k.natAbs = 1 := Nat.isUnit_iff.mp hunit
  rw [hk1] at hk_sq
  omega

/-- Quadratic integer structure in `ℚ(√D)`: if `θ = x + y √D` (`x, y ∈ ℚ`, `y ≠ 0`)
is integral over `ℤ` for squarefree `D > 1`, then `2x = a ∈ ℤ`, `2y = b ∈ ℤ`, and
`Even (a - b)`. -/
private theorem quadratic_integer_coords {D : ℕ} (hD : Squarefree D) (hD1 : 1 < D)
    {x y : ℚ} (hy : y ≠ 0) {θ : ℝ} (hθ : θ = (x : ℝ) + (y : ℝ) * Real.sqrt D)
    (hint : IsIntegral ℤ θ) :
    ∃ a b : ℤ, (a : ℚ) = 2 * x ∧ (b : ℚ) = 2 * y ∧ Even (a - b) := by
  set P : Polynomial ℚ :=
    Polynomial.X ^ 2 - Polynomial.C (2 * x) * Polynomial.X + Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))
  have hP_monic : P.Monic := by
    unfold P
    have hdeg1 :
        (-Polynomial.C (2 * x) * Polynomial.X +
          Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))).degree < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by
      calc (-Polynomial.C (2 * x) * Polynomial.X +
              Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))).degree
          ≤ max ((-Polynomial.C (2 * x) * Polynomial.X).degree)
              ((Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))).degree) := Polynomial.degree_add_le _ _
        _ ≤ 1 := by
            rw [max_le_iff, neg_mul]
            refine ⟨(Polynomial.degree_neg _).le.trans ?_,
              Polynomial.degree_C_le.trans (by norm_num)⟩
            calc (Polynomial.C (2 * x) * Polynomial.X).degree
                ≤ (Polynomial.C (2 * x)).degree + Polynomial.X.degree := Polynomial.degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add Polynomial.degree_C_le Polynomial.degree_X_le
              _ = 1 := zero_add 1
        _ < (Polynomial.X ^ 2 : Polynomial ℚ).degree := by simp
    rw [sub_eq_add_neg, add_assoc]
    exact Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2) (by simpa [neg_mul] using hdeg1)
  have hP_deg : P.natDegree = 2 := by
    apply le_antisymm
    · unfold P
      calc (Polynomial.X ^ 2 - Polynomial.C (2 * x) * Polynomial.X +
              Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))).natDegree
          ≤ max (Polynomial.X ^ 2 - Polynomial.C (2 * x) * Polynomial.X).natDegree
              (Polynomial.C (x ^ 2 - y ^ 2 * (D : ℚ))).natDegree := Polynomial.natDegree_add_le _ _
        _ ≤ max (max (Polynomial.X ^ 2 : Polynomial ℚ).natDegree
              (Polynomial.C (2 * x) * Polynomial.X).natDegree) 0 := by
            gcongr
            · exact Polynomial.natDegree_sub_le _ _
            · exact Polynomial.natDegree_C _ |>.le
        _ ≤ 2 := by
            simp only [Polynomial.natDegree_X_pow, max_le_iff, le_refl, true_and, zero_le, and_true]
            exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · by_contra hlt
      have hle1 : P.natDegree ≤ 1 := by omega
      have hcoeff2 : P.coeff 2 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hcoeff2_one : P.coeff 2 = 1 := by
        unfold P
        rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
        norm_num
      linarith
  have hP_aeval : Polynomial.aeval θ P = 0 := by
    unfold P
    simp only [map_add, map_sub, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_ratCast]
    rw [hθ]
    have hDsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
    push_cast
    linear_combination ((y : ℝ) ^ 2) * hDsq
  have hθQ : IsIntegral ℚ θ := hint.tower_top
  have hdvd : minpoly ℚ θ ∣ P := minpoly.dvd ℚ θ hP_aeval
  have hmin_monic : (minpoly ℚ θ).Monic := minpoly.monic hθQ
  have hmin_deg_pos : 0 < (minpoly ℚ θ).natDegree := minpoly.natDegree_pos hθQ
  have hmin_deg_ne_one : (minpoly ℚ θ).natDegree ≠ 1 := by
    intro hdeg1
    have hq₀ := hmin_monic.eq_X_add_C hdeg1
    set q₀ : ℚ := (minpoly ℚ θ).coeff 0
    have hroot := minpoly.aeval ℚ θ
    rw [hq₀, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
    have hθ_rat : θ = ((-q₀ : ℚ) : ℝ) := by push_cast; linarith
    have hsqrt_rat : Real.sqrt D = (((-q₀ - x) / y : ℚ) : ℝ) := by
      have hyR : (y : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hy
      rw [hθ] at hθ_rat
      push_cast
      field_simp
      linarith
    exact sqrt_squarefree_ne_rat hD hD1 _ hsqrt_rat
  obtain ⟨Q, hPQ⟩ := hdvd
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    rw [hQ0, mul_zero] at hPQ
    exact hP_monic.ne_zero hPQ
  have hdeg_sum : P.natDegree = (minpoly ℚ θ).natDegree + Q.natDegree := by
    rw [hPQ, Polynomial.natDegree_mul hmin_monic.ne_zero hQ_ne]
  have hQ_deg0 : Q.natDegree = 0 := by omega
  have hQ_monic : Q.Monic := by
    have hl : (minpoly ℚ θ * Q).Monic := hPQ ▸ hP_monic
    rwa [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, hmin_monic.leadingCoeff, one_mul] at hl
  have hQ1 : Q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hQ_monic hQ_deg0
  have hP_eq_min : P = minpoly ℚ θ := by rw [hPQ, hQ1, mul_one]
  have hmin_int : minpoly ℚ θ = (minpoly ℤ θ).map (algebraMap ℤ ℚ) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' (R := ℤ) (K := ℚ) hint
  have hP_int : P = (minpoly ℤ θ).map (algebraMap ℤ ℚ) := hP_eq_min.trans hmin_int
  set a : ℤ := -(minpoly ℤ θ).coeff 1
  set c₀ : ℤ := (minpoly ℤ θ).coeff 0
  have ha : (a : ℚ) = 2 * x := by
    have hc1 := congrArg (fun p => p.coeff 1) hP_int
    have hP1 : P.coeff 1 = -(2 * x) := by
      unfold P
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    rw [hP1, Polynomial.coeff_map] at hc1
    simp only [a, Int.cast_neg, eq_intCast] at hc1 ⊢
    linarith [show -(2 * x) = ((minpoly ℤ θ).coeff 1 : ℚ) from hc1]
  have hc₀_eq : (c₀ : ℚ) = x ^ 2 - y ^ 2 * (D : ℚ) := by
    have hc0 := congrArg (fun p => p.coeff 0) hP_int
    have hP0 : P.coeff 0 = x ^ 2 - y ^ 2 * (D : ℚ) := by
      unfold P
      rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
      norm_num
    rw [hP0, Polynomial.coeff_map] at hc0
    exact hc0.symm
  have h2y_sq : (2 * y) ^ 2 * (D : ℚ) = ((a ^ 2 - 4 * c₀ : ℤ) : ℚ) := by
    push_cast
    linear_combination 4 * hc₀_eq - ((a : ℚ) + 2 * x) * ha
  obtain ⟨b, hb⟩ := rat_eq_int_of_sq_mul_squarefree_eq_int hD h2y_sq
  have hbZ : b ^ 2 * (D : ℤ) = a ^ 2 - 4 * c₀ := by
    have hQ : ((b ^ 2 * (D : ℤ) : ℤ) : ℚ) = ((a ^ 2 - 4 * c₀ : ℤ) : ℚ) := by
      rw [← h2y_sq, ← hb, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact Int.cast_injective hQ
  have heven : Even (a - b) := by
    rcases Int.even_or_odd a with ⟨ka, hka⟩ | ⟨ka, hka⟩
    · have h4 : (2 : ℤ) * 2 ∣ (D : ℤ) * b ^ 2 := by
        refine ⟨ka ^ 2 - c₀, ?_⟩
        rw [hka] at hbZ
        linarith
      have hD_sqZ : Squarefree (D : ℤ) := Int.squarefree_natCast.mpr hD
      have h2_b2 : (2 : ℤ) ∣ b ^ 2 :=
        Squarefree.dvd_of_squarefree_of_mul_dvd_mul_right hD_sqZ h4
      have h2_b : (2 : ℤ) ∣ b := Int.prime_two.dvd_of_dvd_pow h2_b2
      obtain ⟨kb, hkb⟩ := h2_b
      exact ⟨ka - kb, by linarith⟩
    · rcases Int.even_or_odd b with ⟨kb, hkb⟩ | ⟨kb, hkb⟩
      · exfalso
        rw [hka, hkb] at hbZ
        have hcon : 2 * (2 * kb ^ 2 * (D : ℤ)) = 2 * (2 * ka ^ 2 + 2 * ka - 2 * c₀) + 1 := by
          linarith
        omega
      · exact ⟨ka - kb, by linarith⟩
  exact ⟨a, b, ha, hb, heven⟩

/-- **Necessity of condition (i) in CGS Theorem 5.4** (`arXiv:2505.11986`):
if `(G, u, v)` is eligible (`u ≠ v`) and `IsPeakST G u v τ` holds, then every
eigenvalue in `mutualSupportFinset G u v` is a quadratic integer `(a + b_θ √D) / 2`
sharing a single squarefree `D ≥ 1` and common integer `a` with `Even (a - b_θ)`. -/
theorem IsPeakST.exists_quadratic_representation {G : WeightedGraph V} {u v : V} {τ : ℝ}
    (huv : u ≠ v) (helig : IsEligibleTriple G u v) (hpeak : IsPeakST G u v τ) :
    ∃ (D : ℕ) (a : ℤ) (b : ℝ → ℤ),
      Squarefree D ∧ 1 ≤ D ∧
      ∀ θ ∈ mutualSupportFinset G u v,
        Even (a - b θ) ∧ θ = ((a : ℝ) + (b θ : ℝ) * Real.sqrt D) / 2 := by
  classical
  obtain ⟨hsymm, hint, hconj⟩ := helig
  set S := mutualSupportFinset G u v
  by_cases hall_int : ∀ θ ∈ S, ∃ k : ℤ, θ = (k : ℝ)
  · choose k hk using hall_int
    refine ⟨1, 0, fun θ => if h : θ ∈ S then 2 * k θ h else 0,
      squarefree_one, le_rfl, fun θ hθ => ?_⟩
    simp only [hθ, ↓reduceDIte, zero_sub]
    refine ⟨⟨-k θ hθ, by ring⟩, ?_⟩
    rw [Nat.cast_one, Real.sqrt_one, mul_one]
    have h := hk θ hθ
    push_cast
    linarith
  · push Not at hall_int
    obtain ⟨θ₁, hθ₁_S, hθ₁_not_int⟩ := hall_int
    have hθ₁_int : IsIntegral ℤ θ₁ := hint θ₁ hθ₁_S
    have hθ₁_Q : IsIntegral ℚ θ₁ := hθ₁_int.tower_top
    have hθ₁_not_rat : ∀ q : ℚ, θ₁ ≠ (q : ℝ) := by
      intro q hq
      obtain ⟨k, hk⟩ := int_of_rat_of_isIntegral_int hθ₁_int hq.symm
      exact hθ₁_not_int k (hq.trans (by exact_mod_cast hk.symm))
    set f : Polynomial ℚ := minpoly ℚ θ₁
    have hf_monic : f.Monic := minpoly.monic hθ₁_Q
    have hf_irr : Irreducible f := minpoly.irreducible hθ₁_Q
    have hf_sep : f.Separable := hf_irr.separable
    have hf_deg_ge2 : 2 ≤ f.natDegree := by
      have hpos : 0 < f.natDegree := minpoly.natDegree_pos hθ₁_Q
      by_contra hlt
      have hdeg1 : f.natDegree = 1 := by omega
      have hq₀ := hf_monic.eq_X_add_C hdeg1
      set q₀ : ℚ := f.coeff 0
      have hroot : Polynomial.aeval θ₁ f = 0 := minpoly.aeval ℚ θ₁
      rw [hq₀, map_add, Polynomial.aeval_X, Polynomial.aeval_C, eq_ratCast] at hroot
      exact hθ₁_not_rat (-q₀) (by push_cast; linarith)
    -- `f` splits over `ℝ` since all complex roots of `f` are real by `IsEligibleTriple`.
    have hf_splits_R : (f.map (algebraMap ℚ ℝ)).Splits := by
      have hsplitsC : (f.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
      have hprodC := hsplitsC.eq_prod_roots_of_monic (hf_monic.map _)
      set mR : Multiset ℝ := (f.map (algebraMap ℚ ℂ)).roots.map Complex.re
      have hm_eq :
          ((mR.map (fun r : ℝ => Polynomial.X - Polynomial.C r)).prod).map Complex.ofRealHom =
            f.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
        conv_rhs => rw [hprodC]
        congr 1
        refine Multiset.map_congr rfl (fun z hz => ?_)
        have hz_aeval : Polynomial.aeval z f = 0 := by
          rw [Polynomial.mem_roots (Polynomial.map_ne_zero hf_monic.ne_zero),
            Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hz
          exact hz
        have hzim : z.im = 0 := (hconj θ₁ hθ₁_S z hz_aeval).1
        have hz_re : ((z.re : ℝ) : ℂ) = z := by apply Complex.ext <;> simp [hzim]
        simp [hz_re]
      have hmap_R_C : (f.map (algebraMap ℚ ℝ)).map Complex.ofRealHom = f.map (algebraMap ℚ ℂ) := by
        rw [Polynomial.map_map]
        congr 1
      have heqR : f.map (algebraMap ℚ ℝ) =
          Polynomial.C (f.map (algebraMap ℚ ℝ)).leadingCoeff *
            (mR.map (fun r : ℝ => Polynomial.X - Polynomial.C r)).prod := by
        rw [(hf_monic.map _).leadingCoeff, Polynomial.C_1, one_mul]
        exact Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
          (hmap_R_C.trans hm_eq.symm)
      exact Polynomial.splits_iff_exists_multiset.mpr ⟨mR, heqR⟩
    -- Build `K := f.SplittingField` (Galois over `ℚ`) and embed `ι : K →ₐ[ℚ] ℝ`.
    let K := f.SplittingField
    have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K f
    have : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf_sep
    let ι : K →ₐ[ℚ] ℝ := Polynomial.IsSplittingField.lift K f hf_splits_R
    have hι_inj : Function.Injective ι := ι.toRingHom.injective
    have hrootK_in_S : ∀ r : K, Polynomial.aeval r f = 0 → ι r ∈ S := by
      intro r hr
      have hC : Polynomial.aeval ((ι r : ℝ) : ℂ) f = 0 := by
        have hR : Polynomial.aeval (ι r) f = 0 := by
          have h1 := Polynomial.aeval_algHom_apply ι r f
          rwa [hr, map_zero] at h1
        have hcast : ((Polynomial.aeval (ι r) f : ℝ) : ℂ) =
            Polynomial.aeval ((ι r : ℝ) : ℂ) f := by
          change (Complex.ofRealHom : ℝ →+* ℂ)
            (Polynomial.eval₂ (algebraMap ℚ ℝ) (ι r) f) = _
          rw [Polynomial.hom_eval₂]
          congr 1
        rw [← hcast, hR, Complex.ofReal_zero]
      simpa using (hconj θ₁ hθ₁_S ((ι r : ℝ) : ℂ) hC).2
    -- Locate `r₁, r₂ ∈ K` (`r₁ ≠ r₂`, `ι r₁ = θ₁`) among the roots of `f` in `K`.
    set RK : Finset K := (f.map (algebraMap ℚ K)).roots.toFinset
    have hsplitsK : (f.map (algebraMap ℚ K)).Splits := Polynomial.IsSplittingField.splits K f
    have hRK_card : RK.card = f.natDegree := by
      simp only [RK]
      rw [Multiset.toFinset_card_of_nodup
        (Polynomial.nodup_roots ((Polynomial.separable_map (algebraMap ℚ K)).mpr hf_sep)),
        ← hsplitsK.natDegree_eq_card_roots, Polynomial.natDegree_map]
    have hr₁_ex : ∃ r₁ ∈ RK, ι r₁ = θ₁ := by
      have hprodK := hsplitsK.eq_prod_roots_of_monic (hf_monic.map _)
      have hmap_ι : (f.map (algebraMap ℚ K)).map ι.toRingHom = f.map (algebraMap ℚ ℝ) := by
        rw [Polynomial.map_map]; congr 1; ext q; exact ι.commutes q
      have hev0 : (f.map (algebraMap ℚ ℝ)).eval θ₁ = 0 := by
        rw [Polynomial.eval_map_algebraMap]
        exact minpoly.aeval ℚ θ₁
      rw [← hmap_ι] at hev0
      conv_lhs at hev0 => rw [hprodK]
      rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod,
        Multiset.prod_eq_zero_iff] at hev0
      rw [Multiset.map_map, Multiset.map_map, Multiset.mem_map] at hev0
      obtain ⟨r₁, hr₁_roots, hr₁_ev⟩ := hev0
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr₁_ev
      exact ⟨r₁, Multiset.mem_toFinset.mpr hr₁_roots, hr₁_ev.symm⟩
    obtain ⟨r₁, hr₁_RK, hr₁_eq⟩ := hr₁_ex
    have herase_card : 0 < (RK.erase r₁).card := by
      rw [Finset.card_erase_of_mem hr₁_RK, hRK_card]
      omega
    obtain ⟨r₂, hr₂_erase⟩ := Finset.card_pos.mp herase_card
    have hr₂_ne : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂_erase).1
    have hr₂_RK : r₂ ∈ RK := (Finset.mem_erase.mp hr₂_erase).2
    have hRK_aeval : ∀ r ∈ RK, Polynomial.aeval r f = 0 := by
      intro r hr
      have hr' : r ∈ (f.map (algebraMap ℚ K)).roots := Multiset.mem_toFinset.mp hr
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hf_monic.ne_zero),
        Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at hr'
      exact hr'
    have hr₁_aeval : Polynomial.aeval r₁ f = 0 := hRK_aeval r₁ hr₁_RK
    have hr₂_aeval : Polynomial.aeval r₂ f = 0 := hRK_aeval r₂ hr₂_RK
    -- Galois action on `α := r₁ - r₂ ≠ 0`: every `σ ∈ Gal(K/ℚ)` scales `α` by `±1`, so `α² ∈ ℚ`.
    set α : K := r₁ - r₂
    have hα_ne : α ≠ 0 := sub_ne_zero.mpr hr₂_ne.symm
    have hα_sq_fixed : ∀ σ : (K ≃ₐ[ℚ] K), σ (α ^ 2) = α ^ 2 := by
      intro σ
      have hσ1_S : ι (σ r₁) ∈ S := by
        apply hrootK_in_S
        have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom r₁ f
        rwa [hr₁_aeval, map_zero] at h1
      have hσ2_S : ι (σ r₂) ∈ S := by
        apply hrootK_in_S
        have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom r₂ f
        rwa [hr₂_aeval, map_zero] at h1
      have h1_S : ι r₁ ∈ S := hrootK_in_S r₁ hr₁_aeval
      have h2_S : ι r₂ ∈ S := hrootK_in_S r₂ hr₂_aeval
      have h12_ne : ι r₁ ≠ ι r₂ := fun h => hr₂_ne (hι_inj h).symm
      obtain ⟨qσ, hqσ⟩ :=
        hpeak.ratio_rational_of_ne hsymm huv hσ1_S hσ2_S h1_S h2_S h12_ne
      have hσα : σ α = (algebraMap ℚ K qσ) * α := by
        apply hι_inj
        simp only [α, map_sub, map_mul, eq_ratCast, map_ratCast]
        exact hqσ
      set nGal : ℕ := Fintype.card (K ≃ₐ[ℚ] K)
      have hnGal_ne : nGal ≠ 0 := Fintype.card_ne_zero
      have hpow_iter : ∀ k : ℕ, (σ ^ k) α = (algebraMap ℚ K (qσ ^ k)) * α := by
        intro k
        induction k with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, AlgEquiv.commutes, hσα,
            ← mul_assoc, ← map_mul, ← pow_succ]
      have hpow_card : (σ ^ nGal) α = α := by
        rw [pow_card_eq_one, AlgEquiv.one_apply]
      have hqn_one : qσ ^ nGal = 1 := by
        have h1 := hpow_iter nGal
        have hmul1 : (algebraMap ℚ K (qσ ^ nGal)) * α = 1 * α := by
          rw [← h1, one_mul, hpow_card]
        have halg1 : algebraMap ℚ K (qσ ^ nGal) = algebraMap ℚ K 1 := by
          rw [map_one]
          exact mul_right_cancel₀ hα_ne hmul1
        exact (algebraMap ℚ K).injective halg1
      have habs_one : |qσ| = 1 := by
        have habs_pow : |qσ| ^ nGal = 1 := by rw [← abs_pow, hqn_one, abs_one]
        exact (pow_eq_one_iff_of_nonneg (abs_nonneg qσ) hnGal_ne).mp habs_pow
      have hqσ_sq : qσ ^ 2 = 1 := by rw [← sq_abs, habs_one, one_pow]
      rw [map_pow, hσα, mul_pow, ← map_pow, hqσ_sq, map_one, one_mul]
    obtain ⟨q₀, hq₀⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) (α ^ 2)).mpr
      hα_sq_fixed
    set θ₂ : ℝ := ι r₂
    have hθ₂_S : θ₂ ∈ S := hrootK_in_S r₂ hr₂_aeval
    have hθ₁₂_ne : θ₁ ≠ θ₂ := by
      rw [← hr₁_eq]
      exact fun h => hr₂_ne (hι_inj h).symm
    have hdiff_sq_Q : (θ₁ - θ₂) ^ 2 = (q₀ : ℝ) := by
      have hι_sq := congrArg ι hq₀
      simp only [α, map_pow, map_sub, eq_ratCast, map_ratCast, hr₁_eq] at hι_sq
      exact hι_sq.symm
    have hdiff_sq_int : IsIntegral ℤ ((θ₁ - θ₂) ^ 2) := by
      exact (hθ₁_int.sub (hint θ₂ hθ₂_S)).pow 2
    obtain ⟨M₀, hM₀⟩ := int_of_rat_of_isIntegral_int hdiff_sq_int hdiff_sq_Q.symm
    have hM₀_pos : 0 < M₀ := by
      have hposR : (0 : ℝ) < ((M₀ : ℤ) : ℝ) := by
        have hcast : ((M₀ : ℤ) : ℝ) = (q₀ : ℝ) := by exact_mod_cast hM₀
        rw [hcast, ← hdiff_sq_Q]
        exact sq_pos_of_ne_zero (sub_ne_zero.mpr hθ₁₂_ne)
      exact_mod_cast hposR
    set N₀ : ℕ := M₀.toNat
    have hN₀_pos : 1 ≤ N₀ := by omega
    have hN₀_eq : (θ₁ - θ₂) ^ 2 = (N₀ : ℝ) := by
      have hMN : (N₀ : ℤ) = M₀ := Int.toNat_of_nonneg hM₀_pos.le
      have hMR : (M₀ : ℝ) = (q₀ : ℝ) := by exact_mod_cast hM₀
      rw [hdiff_sq_Q, ← hMR, ← hMN]
      push_cast; rfl
    obtain ⟨e₀, D, heD, hD_sqfree⟩ := exists_sq_mul_squarefree N₀
    have hD_ge1 : 1 ≤ D := by
      by_contra hD0
      have : D = 0 := by omega
      rw [this, mul_zero] at heD
      omega
    have he₀_ne : e₀ ≠ 0 := by
      intro he0
      rw [he0, zero_pow (by norm_num), zero_mul] at heD
      omega
    have hdiff12_abs : |θ₁ - θ₂| = (e₀ : ℝ) * Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs, hN₀_eq, ← heD]
      push_cast
      rw [Real.sqrt_mul (sq_nonneg (e₀ : ℝ)), Real.sqrt_sq (Nat.cast_nonneg e₀)]
    set m₀ : ℤ := if 0 ≤ θ₁ - θ₂ then (e₀ : ℤ) else -(e₀ : ℤ)
    have hm₀_eq : θ₁ - θ₂ = (m₀ : ℝ) * Real.sqrt D := by
      simp only [m₀]
      split_ifs with hsign
      · rw [← abs_of_nonneg hsign, hdiff12_abs]; push_cast; rfl
      · push Not at hsign
        have habs_neg : |θ₁ - θ₂| = -(θ₁ - θ₂) := abs_of_neg hsign
        push_cast; linarith [hdiff12_abs, habs_neg]
    -- Every difference `θ₁ - θ` (`θ ∈ S`) is an integer multiple of `√D`.
    have hdiff_int_sqrt : ∀ θ ∈ S, ∃ m : ℤ, θ₁ - θ = (m : ℝ) * Real.sqrt D := by
      intro θ hθ
      obtain ⟨q, hq⟩ := hpeak.ratio_rational_of_ne hsymm huv hθ₁_S hθ hθ₁_S hθ₂_S hθ₁₂_ne
      set r : ℚ := q * (m₀ : ℚ)
      have hr_eq : θ₁ - θ = (r : ℝ) * Real.sqrt D := by
        rw [hq, hm₀_eq]; simp only [r]; push_cast; ring
      have hsq_int : IsIntegral ℤ ((θ₁ - θ) ^ 2) := by
        exact (hθ₁_int.sub (hint θ hθ)).pow 2
      have hsq_rat : (((r ^ 2 * (D : ℚ)) : ℚ) : ℝ) = (θ₁ - θ) ^ 2 := by
        have hDsq : Real.sqrt D ^ 2 = (D : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D)
        rw [hr_eq]
        push_cast
        linear_combination (-(r : ℝ) ^ 2) * hDsq
      obtain ⟨k, hk⟩ := int_of_rat_of_isIntegral_int hsq_int hsq_rat
      obtain ⟨m, hm⟩ := rat_eq_int_of_sq_mul_squarefree_eq_int hD_sqfree hk.symm
      exact ⟨m, by rw [hr_eq, ← hm, Rat.cast_intCast]⟩
    -- Average `σ r₁` over `Gal(K/ℚ)` to place `θ₁` in `ℚ + ℚ √D`.
    set sumGal : K := ∑ σ : (K ≃ₐ[ℚ] K), σ r₁
    have hsumGal_fixed : ∀ τg : (K ≃ₐ[ℚ] K), τg sumGal = sumGal := by
      intro τg
      simp only [sumGal, map_sum]
      exact Fintype.sum_bijective (fun σ => τg * σ)
        (Group.mulLeft_bijective τg) _ _ (fun _ => rfl)
    obtain ⟨qtr, hqtr⟩ :=
      (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (E := K) sumGal).mpr hsumGal_fixed
    have hσr₁_S : ∀ σ : (K ≃ₐ[ℚ] K), ι (σ r₁) ∈ S := by
      intro σ
      apply hrootK_in_S
      have h1 := Polynomial.aeval_algHom_apply σ.toAlgHom r₁ f
      rwa [hr₁_aeval, map_zero] at h1
    choose mσ hmσ using fun σ : (K ≃ₐ[ℚ] K) => hdiff_int_sqrt (ι (σ r₁)) (hσr₁_S σ)
    set nG : ℕ := Fintype.card (K ≃ₐ[ℚ] K)
    have hnG_pos : 0 < nG := Fintype.card_pos
    have hnGR_ne : (nG : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnG_pos.ne'
    have hsum_rel :
        (nG : ℝ) * θ₁ - (qtr : ℝ) = (∑ σ : (K ≃ₐ[ℚ] K), (mσ σ : ℝ)) * Real.sqrt D := by
      have hι_tr : ∑ σ : (K ≃ₐ[ℚ] K), ι (σ r₁) = (qtr : ℝ) := by
        have h1 := congrArg ι hqtr
        simp only [sumGal, map_sum, eq_ratCast, map_ratCast] at h1
        exact h1.symm
      have h2 : ∑ σ : (K ≃ₐ[ℚ] K), (θ₁ - ι (σ r₁)) =
          ∑ σ : (K ≃ₐ[ℚ] K), (mσ σ : ℝ) * Real.sqrt D :=
        Finset.sum_congr rfl (fun σ _ => hmσ σ)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hι_tr, ← Finset.sum_mul] at h2
      exact h2
    set x₁ : ℚ := qtr / (nG : ℚ)
    set y₁ : ℚ := ((∑ σ : (K ≃ₐ[ℚ] K), mσ σ : ℤ) : ℚ) / (nG : ℚ)
    have hθ₁_xy : θ₁ = (x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt D := by
      apply mul_left_cancel₀ hnGR_ne
      simp only [x₁, y₁]
      push_cast
      have hnG_mul1 : (nG : ℝ) * ((qtr : ℝ) / (nG : ℝ)) = (qtr : ℝ) :=
        mul_div_cancel₀ _ hnGR_ne
      have hnG_mul2 :
          (nG : ℝ) * (((∑ σ : (K ≃ₐ[ℚ] K), (mσ σ : ℝ)) / (nG : ℝ)) * Real.sqrt D) =
            (∑ σ : (K ≃ₐ[ℚ] K), (mσ σ : ℝ)) * Real.sqrt D := by
        field_simp
      linarith [hsum_rel, hnG_mul1, hnG_mul2]
    have hD_gt1 : 1 < D := by
      by_contra hle1
      have hD1 : D = 1 := by omega
      rw [hD1, Nat.cast_one, Real.sqrt_one, mul_one] at hθ₁_xy
      exact hθ₁_not_rat (x₁ + y₁) (by rw [hθ₁_xy]; push_cast; rfl)
    have hy₁_ne : y₁ ≠ 0 := by
      intro hy0
      rw [hy0, Rat.cast_zero, zero_mul, add_zero] at hθ₁_xy
      exact hθ₁_not_rat x₁ hθ₁_xy
    obtain ⟨a, b₁, ha, hb₁, _⟩ :=
      quadratic_integer_coords hD_sqfree hD_gt1 hy₁_ne hθ₁_xy hθ₁_int
    choose mθ hmθ using hdiff_int_sqrt
    refine ⟨D, a, fun θ => if h : θ ∈ S then b₁ - 2 * mθ θ h else a,
      hD_sqfree, hD_ge1, fun θ hθ => ?_⟩
    simp only [hθ, ↓reduceDIte]
    set yθ : ℚ := y₁ - (mθ θ hθ : ℚ)
    have hθ_xy : θ = (x₁ : ℝ) + (yθ : ℝ) * Real.sqrt D := by
      have hm := hmθ θ hθ
      simp only [yθ]
      push_cast
      linarith [hθ₁_xy, hm]
    have hb_val : ((b₁ - 2 * mθ θ hθ : ℤ) : ℚ) = 2 * yθ := by
      simp only [yθ]
      push_cast
      linarith [hb₁]
    have hformula : θ = ((a : ℝ) + ((b₁ - 2 * mθ θ hθ : ℤ) : ℝ) * Real.sqrt D) / 2 := by
      have haR : (a : ℝ) = 2 * (x₁ : ℝ) := by exact_mod_cast ha
      have hbR : ((b₁ - 2 * mθ θ hθ : ℤ) : ℝ) = 2 * (yθ : ℝ) := by exact_mod_cast hb_val
      linear_combination hθ_xy - (1 / 2 : ℝ) * haR - (Real.sqrt D / 2) * hbR
    refine ⟨?_, hformula⟩
    by_cases hyθ0 : yθ = 0
    · have hx₁_int : ∃ kx : ℤ, (kx : ℚ) = x₁ := by
        rw [hyθ0, Rat.cast_zero, zero_mul, add_zero] at hθ_xy
        exact int_of_rat_of_isIntegral_int (hint θ hθ) hθ_xy.symm
      obtain ⟨kx, hkx⟩ := hx₁_int
      have ha_even : a = 2 * kx := by
        have hQ : (a : ℚ) = ((2 * kx : ℤ) : ℚ) := by push_cast; rw [ha, hkx]
        exact Int.cast_injective hQ
      have hb_zero : b₁ - 2 * mθ θ hθ = 0 := by
        rw [hyθ0, mul_zero] at hb_val
        exact Int.cast_eq_zero.mp hb_val
      rw [hb_zero, sub_zero, ha_even]
      exact ⟨kx, by ring⟩
    · obtain ⟨a', b', ha', hb', hev'⟩ :=
        quadratic_integer_coords hD_sqfree hD_gt1 hyθ0 hθ_xy (hint θ hθ)
      have ha_eq : a' = a := Int.cast_injective (ha'.trans ha.symm)
      have hb_eq : b' = b₁ - 2 * mθ θ hθ := Int.cast_injective (hb'.trans hb_val.symm)
      rwa [← ha_eq, ← hb_eq]

/-- **Exact positive-time & parity-gcd core of CGS Theorem 5.4** (`arXiv:2505.11986`):
given the quadratic-integer representation `(D, a, b)` on `mutualSupportFinset G u v`
and `θs ∈ mutualSupportPosFinset G u v` (`u ≠ v`), setting
`c θ := (b θs - b θ) / 2` and `g := (mutualSupportFinset G u v).gcd (fun θ => (c θ).natAbs)`:
1. `0 < g`;
2. if `IsPeakST G u v τ` holds at `τ > 0`, then `Even (c θ / g) ↔ θ ∈ mutualSupportPosFinset G u v`,
   `Odd (c θ / g) ↔ θ ∈ mutualSupportNegFinset G u v`, and `τ = (2 * m + 1) * (π / (g * √D))`
   for some `m : ℕ`;
3. conversely, if the parity condition holds on `mutualSupportFinset G u v`, then for every
   `τ : ℝ`, `IsPeakST G u v τ` holds iff `∃ m : ℤ, τ = (2 * m + 1) * (π / (g * √D))`
   (and for `0 < τ`, iff `∃ m : ℕ, τ = (2 * m + 1) * (π / (g * √D))`). -/
theorem isPeakST_pos_iff_odd_mul_fundamental_time (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} (huv : u ≠ v)
    {θs : ℝ} (hθs : θs ∈ mutualSupportPosFinset G u v)
    {D : ℕ} {a : ℤ} {b : ℝ → ℤ}
    (_hD_sqfree : Squarefree D) (hD_ge1 : 1 ≤ D)
    (hquad : ∀ θ ∈ mutualSupportFinset G u v,
      Even (a - b θ) ∧ θ = ((a : ℝ) + (b θ : ℝ) * Real.sqrt D) / 2) :
    let c : ℝ → ℤ := fun θ => (b θs - b θ) / 2
    let g : ℕ := (mutualSupportFinset G u v).gcd (fun θ => (c θ).natAbs)
    0 < g ∧
      ((∃ τ : ℝ, 0 < τ ∧ IsPeakST G u v τ) →
        ∀ θ ∈ mutualSupportFinset G u v,
          (Even (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportPosFinset G u v) ∧
          (Odd (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportNegFinset G u v)) ∧
      ((∀ θ ∈ mutualSupportFinset G u v,
          (Even (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportPosFinset G u v) ∧
          (Odd (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportNegFinset G u v)) →
        ∀ τ : ℝ, 0 < τ →
          (IsPeakST G u v τ ↔
            ∃ m : ℕ, τ = (2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D)))) := by
  intro c g
  set S := mutualSupportFinset G u v
  have hS_union : S = mutualSupportPosFinset G u v ∪ mutualSupportNegFinset G u v :=
    mutualSupportFinset_eq_union_of_isSymm G hsymm u v
  have hdisj := disjoint_mutualSupportPos_neg G u v
  have hpos_sub : ∀ θ ∈ mutualSupportPosFinset G u v, θ ∈ S := fun θ hθ => by
    rw [hS_union]
    exact Finset.mem_union_left _ hθ
  have hneg_sub : ∀ θ ∈ mutualSupportNegFinset G u v, θ ∈ S := fun θ hθ => by
    rw [hS_union]
    exact Finset.mem_union_right _ hθ
  have hθs_S : θs ∈ S := hpos_sub θs hθs
  have hM_pos : 0 < boundingMatrix G u v := by
    rw [boundingMatrix_apply]
    have hθs_spec := (Finset.mem_filter.mp hθs).1
    have hθs_re := (Finset.mem_filter.mp hθs).2
    have him := eigenProjEntry_im_eq_zero_of_isSymm G hsymm θs u v
    have hreal : eigenProjEntry G θs u v = ((eigenProjEntry G θs u v).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    have hpos_norm : 0 < ‖eigenProjEntry G θs u v‖ := by
      rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hθs_re]
      exact hθs_re
    exact lt_of_lt_of_le hpos_norm (Finset.single_le_sum (fun _ _ => norm_nonneg _) hθs_spec)
  obtain ⟨_, θneg, hθneg_mem⟩ :=
    mutualSupportPos_and_neg_nonempty_of_boundingMatrix_pos G hsymm huv hM_pos
  have hθneg_S : θneg ∈ S := hneg_sub θneg hθneg_mem
  have hθs_ne_neg : θs ≠ θneg := fun h =>
    Finset.disjoint_left.mp hdisj hθs (h ▸ hθneg_mem)
  have hc_two : ∀ θ ∈ S, 2 * c θ = b θs - b θ := by
    intro θ hθ
    obtain ⟨ks, hks⟩ := (hquad θs hθs_S).1
    obtain ⟨kθ, hkθ⟩ := (hquad θ hθ).1
    have hdiff : b θs - b θ = 2 * (kθ - ks) := by linarith
    simp only [c, hdiff]
    omega
  have hdiff_c : ∀ θ ∈ S, θs - θ = (c θ : ℝ) * Real.sqrt D := by
    intro θ hθ
    have hs := (hquad θs hθs_S).2
    have ht := (hquad θ hθ).2
    have hcR : (b θs : ℝ) - (b θ : ℝ) = 2 * (c θ : ℝ) := by
      exact_mod_cast (hc_two θ hθ).symm
    linear_combination hs - ht + (Real.sqrt D / 2) * hcR
  have hc_neg_ne : (c θneg).natAbs ≠ 0 := by
    intro hz0
    have hc0 : c θneg = 0 := Int.natAbs_eq_zero.mp hz0
    have hd0 := hdiff_c θneg hθneg_S
    rw [hc0, Int.cast_zero, zero_mul] at hd0
    exact hθs_ne_neg (sub_eq_zero.mp hd0)
  have hg_pos : 0 < g := by
    refine Nat.pos_of_ne_zero (fun hg0 => ?_)
    have h0 := (Finset.gcd_eq_zero_iff.mp hg0) θneg hθneg_S
    exact hc_neg_ne h0
  set d : ℝ → ℤ := fun θ => c θ / (g : ℤ)
  have hc_eq_gd : ∀ θ ∈ S, c θ = (g : ℤ) * d θ := by
    intro θ hθ
    have hdvdN : g ∣ (c θ).natAbs := Finset.gcd_dvd hθ
    have hdvdZ : (g : ℤ) ∣ c θ := Int.ofNat_dvd_left.mpr hdvdN
    exact (Int.mul_ediv_cancel' hdvdZ).symm
  have hd_gcd_one : S.gcd (fun θ => (d θ).natAbs) = 1 := by
    have hcongr : S.gcd (fun θ => (d θ).natAbs) = S.gcd (fun θ => (c θ).natAbs / g) := by
      refine Finset.gcd_congr rfl (fun θ hθ => ?_)
      have h1 := congrArg Int.natAbs (hc_eq_gd θ hθ)
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      rw [h1, Nat.mul_div_cancel_left _ hg_pos]
    rw [hcongr]
    exact Finset.gcd_div_eq_one hθneg_S hc_neg_ne
  have hsqrtD_pos : 0 < Real.sqrt D :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < D))
  have hgD_pos : 0 < (g : ℝ) * Real.sqrt D := by positivity
  have hgD_ne : (g : ℝ) * Real.sqrt D ≠ 0 := ne_of_gt hgD_pos
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcancel : Real.pi / ((g : ℝ) * Real.sqrt D) * ((g : ℝ) * Real.sqrt D) = Real.pi :=
    div_mul_cancel₀ _ hgD_ne
  -- Core extraction for any positive peak time `τ > 0`:
  have hforward_tau : ∀ τ : ℝ, 0 < τ → IsPeakST G u v τ →
      (∃ m : ℕ, τ = (2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D))) ∧
      (∀ θ ∈ S,
        (Even (d θ) ↔ θ ∈ mutualSupportPosFinset G u v) ∧
        (Odd (d θ) ↔ θ ∈ mutualSupportNegFinset G u v)) := by
    intro τ hτ hpeak
    obtain ⟨hpos_par, hneg_par⟩ := (isPeakST_iff_mutualSupport_parity G hsymm hθs τ).mp hpeak
    set lamT : ℝ := τ * ((g : ℝ) * Real.sqrt D) / Real.pi
    have hlamT_pos : 0 < lamT := by simp only [lamT]; positivity
    have htau_diff : ∀ θ ∈ S, τ * (θs - θ) = Real.pi * (lamT * (d θ : ℝ)) := by
      intro θ hθ
      rw [hdiff_c θ hθ, hc_eq_gd θ hθ]
      simp only [lamT]
      push_cast
      field_simp
    have hpos_lamT : ∀ θ ∈ mutualSupportPosFinset G u v, ∃ k : ℤ, lamT * (d θ : ℝ) = 2 * (k : ℝ) := by
      intro θ hθ
      have hθS : θ ∈ S := hpos_sub θ hθ
      obtain ⟨k, hk⟩ := hpos_par θ hθ
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hpi_ne
      rw [← htau_diff θ hθS, hk]
    have hneg_lamT : ∀ θ ∈ mutualSupportNegFinset G u v,
        ∃ k : ℤ, lamT * (d θ : ℝ) = 2 * (k : ℝ) + 1 := by
      intro θ hθ
      have hθS : θ ∈ S := hneg_sub θ hθ
      obtain ⟨k, hk⟩ := hneg_par θ hθ
      refine ⟨k, ?_⟩
      apply mul_left_cancel₀ hpi_ne
      rw [← htau_diff θ hθS, hk]
    obtain ⟨kneg, hkneg⟩ := hneg_lamT θneg hθneg_mem
    have hd_neg_ne : d θneg ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, mul_zero] at hkneg
      have hZ : (2 * kneg + 1 : ℤ) = 0 := by exact_mod_cast hkneg.symm
      omega
    set q : ℚ := ((2 * kneg + 1 : ℤ) : ℚ) / (d θneg : ℚ)
    have hlamT_eq_q : lamT = (q : ℝ) := by
      have hdR_ne : (d θneg : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd_neg_ne
      simp only [q]
      rw [Rat.cast_div, Rat.cast_intCast]
      push_cast
      rw [eq_div_iff hdR_ne]
      exact hkneg
    have hq_den_dvd : ∀ θ ∈ S, q.den ∣ (d θ).natAbs := by
      intro θ hθ
      have hexN : ∃ N : ℤ, lamT * (d θ : ℝ) = (N : ℝ) := by
        have hmem_un := hθ
        rw [hS_union, Finset.mem_union] at hmem_un
        rcases hmem_un with hp | hn
        · obtain ⟨k, hk⟩ := hpos_lamT θ hp
          exact ⟨2 * k, by push_cast; exact hk⟩
        · obtain ⟨k, hk⟩ := hneg_lamT θ hn
          exact ⟨2 * k + 1, by push_cast; exact hk⟩
      obtain ⟨N, hN⟩ := hexN
      rw [hlamT_eq_q] at hN
      have hQ : q * (d θ : ℚ) = (N : ℚ) := by exact_mod_cast hN
      have hq_def : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      rw [hq_def] at hQ
      have hclearQ : (q.num : ℚ) * (d θ : ℚ) = (N : ℚ) * (q.den : ℚ) := by
        field_simp at hQ
        linarith
      have hclearZ : q.num * d θ = N * (q.den : ℤ) := by exact_mod_cast hclearQ
      have hclearN := congrArg Int.natAbs hclearZ
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at hclearN
      have hdvd_prod : q.den ∣ q.num.natAbs * (d θ).natAbs := ⟨N.natAbs, by linarith⟩
      exact q.reduced.symm.dvd_of_dvd_mul_left hdvd_prod
    have hq_den1 : q.den = 1 :=
      Nat.dvd_one.mp (hd_gcd_one ▸ Finset.dvd_gcd hq_den_dvd)
    have hlamT_int : lamT = (q.num : ℝ) := by
      rw [hlamT_eq_q, ← Rat.num_div_den q, hq_den1]
      simp
    have hqnum_pos : 0 < q.num := by
      have hR : (0 : ℝ) < (q.num : ℝ) := hlamT_int ▸ hlamT_pos
      exact_mod_cast hR
    have hqnum_odd : Odd q.num := by
      rw [hlamT_int] at hkneg
      have hZ : q.num * d θneg = 2 * kneg + 1 := by exact_mod_cast hkneg
      rcases Int.even_or_odd q.num with ⟨r, hr⟩ | hodd
      · exfalso
        rw [hr] at hZ
        have : 2 * (r * d θneg) = 2 * kneg + 1 := by linarith
        omega
      · exact hodd
    obtain ⟨mZ, hmZ⟩ := hqnum_odd
    have hmZ_nn : 0 ≤ mZ := by omega
    set m : ℕ := mZ.toNat
    have hm_eq : q.num = 2 * (m : ℤ) + 1 := by
      have : (m : ℤ) = mZ := Int.toNat_of_nonneg hmZ_nn
      linarith
    have htau_eq : τ = (2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D)) := by
      have h1 : τ * ((g : ℝ) * Real.sqrt D) / Real.pi = 2 * (m : ℝ) + 1 := by
        calc τ * ((g : ℝ) * Real.sqrt D) / Real.pi = lamT := rfl
          _ = (q.num : ℝ) := hlamT_int
          _ = 2 * (m : ℝ) + 1 := by rw [hm_eq]; push_cast; ring
      field_simp at h1 ⊢
      linarith
    refine ⟨⟨m, htau_eq⟩, fun θ hθ => ?_⟩
    have hθ_un := hθ
    rw [hS_union, Finset.mem_union] at hθ_un
    rcases hθ_un with hp | hn
    · have hnot_neg : θ ∉ mutualSupportNegFinset G u v := Finset.disjoint_left.mp hdisj hp
      obtain ⟨k, hk⟩ := hpos_lamT θ hp
      rw [hlamT_int, hm_eq] at hk
      have hZ : (2 * (m : ℤ) + 1) * d θ = 2 * k := by exact_mod_cast hk
      have hev_d : Even (d θ) := by
        rcases Int.even_or_odd (d θ) with hev | ⟨r, hr⟩
        · exact hev
        · exfalso
          rw [hr] at hZ
          have : 2 * (2 * (m : ℤ) * r + (m : ℤ) + r) + 1 = 2 * k := by linear_combination hZ
          omega
      have hnot_odd : ¬ Odd (d θ) := Int.not_odd_iff_even.mpr hev_d
      exact ⟨⟨fun _ => hp, fun _ => hev_d⟩, ⟨fun ho => absurd ho hnot_odd, fun hn' => absurd hn' hnot_neg⟩⟩
    · have hnot_pos : θ ∉ mutualSupportPosFinset G u v := Finset.disjoint_right.mp hdisj hn
      obtain ⟨k, hk⟩ := hneg_lamT θ hn
      rw [hlamT_int, hm_eq] at hk
      have hZ : (2 * (m : ℤ) + 1) * d θ = 2 * k + 1 := by exact_mod_cast hk
      have hodd_d : Odd (d θ) := by
        rcases Int.even_or_odd (d θ) with ⟨r, hr⟩ | hodd
        · exfalso
          rw [hr] at hZ
          have : 2 * ((2 * (m : ℤ) + 1) * r) = 2 * k + 1 := by linear_combination hZ
          omega
        · exact hodd
      have hnot_even : ¬ Even (d θ) := Int.not_even_iff_odd.mpr hodd_d
      exact ⟨⟨fun he => absurd he hnot_even, fun hp' => absurd hp' hnot_pos⟩,
        ⟨fun _ => hn, fun _ => hodd_d⟩⟩
  refine ⟨hg_pos, ?_, ?_⟩
  · rintro ⟨τ, hτ, hpeak⟩
    exact (hforward_tau τ hτ hpeak).2
  · intro hpar τ hτ
    constructor
    · intro hpeak
      exact (hforward_tau τ hτ hpeak).1
    · rintro ⟨m, rfl⟩
      rw [isPeakST_iff_mutualSupport_parity G hsymm hθs]
      constructor
      · intro θr hθr
        have hθr_S : θr ∈ S := hpos_sub θr hθr
        obtain ⟨k, hk⟩ := (hpar θr hθr_S).1.mpr hθr
        refine ⟨(2 * (m : ℤ) + 1) * k, ?_⟩
        rw [hdiff_c θr hθr_S, hc_eq_gd θr hθr_S]
        have hdk : d θr = k + k := hk
        have hd_2k : (d θr : ℝ) = 2 * (k : ℝ) := by rw [hdk]; push_cast; ring
        push_cast
        linear_combination (2 * (2 * (m : ℝ) + 1) * (k : ℝ)) * hcancel +
          ((2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D)) * (g : ℝ) * Real.sqrt D) * hd_2k
      · intro θr hθr
        have hθr_S : θr ∈ S := hneg_sub θr hθr
        obtain ⟨k, hk⟩ := (hpar θr hθr_S).2.mpr hθr
        refine ⟨2 * (m : ℤ) * k + (m : ℤ) + k, ?_⟩
        rw [hdiff_c θr hθr_S, hc_eq_gd θr hθr_S]
        have hdk : d θr = 2 * k + 1 := hk
        have hd_odd : (d θr : ℝ) = 2 * (k : ℝ) + 1 := by rw [hdk]; push_cast; ring
        push_cast
        linear_combination ((2 * (m : ℝ) + 1) * (2 * (k : ℝ) + 1)) * hcancel +
          ((2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D)) * (g : ℝ) * Real.sqrt D) * hd_odd

/-- **Time reversal.**  On a symmetric graph `‖U(-τ)_{u,v}‖ = ‖U(τ)_{u,v}‖`, so peak state
transfer at `τ` is peak state transfer at `-τ`. -/
theorem IsPeakST.neg_of_isSymm {G : WeightedGraph V} (hsymm : G.adj.IsSymm) {u v : V} {τ : ℝ}
    (hpeak : IsPeakST G u v τ) : IsPeakST G u v (-τ) := by
  obtain ⟨hpos, heq⟩ := hpeak
  refine ⟨hpos, ?_⟩
  rw [← G.evolve_conjTranspose τ, Matrix.conjTranspose_apply, norm_star,
    PST.evolve_symm_of_adjSymm G hsymm τ u v]
  exact heq

/-- **All peak times** (Coutinho–Guo–Schmeits, `arXiv:2505.11986`, Thm 5.4).  Under the
quadratic representation and the parity condition, the peak times of `(u, v)` are exactly the odd
multiples `τ = (2m + 1) π / (g √D)`, `m ∈ ℤ`, of the fundamental time. -/
theorem isPeakST_iff_odd_mul_fundamental_time (G : WeightedGraph V)
    (hsymm : G.adj.IsSymm) {u v : V} (huv : u ≠ v)
    {θs : ℝ} (hθs : θs ∈ mutualSupportPosFinset G u v)
    {D : ℕ} {a : ℤ} {b : ℝ → ℤ}
    (hD_sqfree : Squarefree D) (hD_ge1 : 1 ≤ D)
    (hquad : ∀ θ ∈ mutualSupportFinset G u v,
      Even (a - b θ) ∧ θ = ((a : ℝ) + (b θ : ℝ) * Real.sqrt D) / 2) :
    let c : ℝ → ℤ := fun θ => (b θs - b θ) / 2
    let g : ℕ := (mutualSupportFinset G u v).gcd (fun θ => (c θ).natAbs)
    (∀ θ ∈ mutualSupportFinset G u v,
        (Even (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportPosFinset G u v) ∧
        (Odd (c θ / (g : ℤ)) ↔ θ ∈ mutualSupportNegFinset G u v)) →
      ∀ τ : ℝ, IsPeakST G u v τ ↔
        ∃ m : ℤ, τ = (2 * (m : ℝ) + 1) * (Real.pi / ((g : ℝ) * Real.sqrt D)) := by
  intro c g hpar τ
  obtain ⟨hg, -, hiff⟩ :=
    isPeakST_pos_iff_odd_mul_fundamental_time G hsymm huv hθs hD_sqfree hD_ge1 hquad
  have hiff' := hiff hpar
  set τ₀ : ℝ := Real.pi / ((g : ℝ) * Real.sqrt D) with hτ₀_def
  have hD_pos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hgR : 0 < (g : ℝ) := Nat.cast_pos.mpr hg
  have hτ₀ : 0 < τ₀ := by
    rw [hτ₀_def]
    have := Real.sqrt_pos.mpr hD_pos
    positivity
  -- An integer multiple `(2m + 1) τ₀` has the sign of `2m + 1`.
  have hsign : ∀ m : ℤ, 0 ≤ m ↔ 0 < (2 * (m : ℝ) + 1) * τ₀ := by
    intro m
    rw [mul_pos_iff_of_pos_right hτ₀]
    constructor
    · intro hm
      have : (0 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · intro h
      by_contra hm
      have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      linarith
  have hnat : ∀ m : ℤ, 0 ≤ m → ((m.toNat : ℕ) : ℝ) = (m : ℝ) := fun m hm => by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hm]
  rcases lt_trichotomy τ 0 with hneg | rfl | hposτ
  · constructor
    · intro h
      obtain ⟨m, hm⟩ := (hiff' (-τ) (by linarith)).mp (h.neg_of_isSymm hsymm)
      exact ⟨-(m : ℤ) - 1, by push_cast; linear_combination -hm⟩
    · rintro ⟨m, hm⟩
      have hm0 : ¬ 0 ≤ m := fun h => by linarith [(hsign m).mp h]
      have hk : 0 ≤ -m - 1 := by omega
      have h := (hiff' (-τ) (by linarith)).mpr ⟨(-m - 1).toNat, by
        rw [hnat _ hk]; push_cast; linear_combination -hm⟩
      simpa using h.neg_of_isSymm hsymm
  · constructor
    · intro h
      exact absurd rfl (h.time_ne_zero huv)
    · rintro ⟨m, hm⟩
      have h2m : (2 * (m : ℝ) + 1) ≠ 0 := by
        have : (2 * m + 1 : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      exact absurd hm.symm (mul_ne_zero h2m hτ₀.ne')
  · rw [hiff' τ hposτ]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; push_cast; ring⟩
    · rintro ⟨m, hm⟩
      have hm0 : 0 ≤ m := (hsign m).mpr (hm ▸ hposτ)
      exact ⟨m.toNat, by rw [hnat m hm0, hm]⟩

/-- **Coutinho–Guo–Schmeits Theorem 5.4** (`arXiv:2505.11986`):
for distinct vertices `u ≠ v` with `0 < boundingMatrix G u v` and `IsEligibleTriple G u v`,
peak state transfer `∃ τ > 0, IsPeakST G u v τ` holds if and only if:
(i) there exist squarefree `D ≥ 1`, `a : ℤ`, and `b : ℝ → ℤ` such that every
    `θ ∈ mutualSupportFinset G u v` satisfies `Even (a - b θ)` and
    `θ = (a + b θ · √D) / 2`; and
(ii) for every `θs ∈ mutualSupportPosFinset G u v` (nonempty under `0 < boundingMatrix G u v`),
    with `c θ := (b θs - b θ) / 2` and `g := gcd_{θ ∈ ev(u,v)} |c θ| > 0`, every
    `θ ∈ mutualSupportFinset G u v` satisfies
    `Even (c θ / g) ↔ θ ∈ mutualSupportPosFinset G u v` and
    `Odd (c θ / g) ↔ θ ∈ mutualSupportNegFinset G u v`. -/
theorem isPeakST_exists_iff_quadratic_parity (G : WeightedGraph V) {u v : V}
    (huv : u ≠ v) (hpos : 0 < boundingMatrix G u v) (helig : IsEligibleTriple G u v) :
    (∃ τ : ℝ, 0 < τ ∧ IsPeakST G u v τ) ↔
      ∃ (D : ℕ) (a : ℤ) (b : ℝ → ℤ),
        Squarefree D ∧ 1 ≤ D ∧
        (∀ θ ∈ mutualSupportFinset G u v,
          Even (a - b θ) ∧ θ = ((a : ℝ) + (b θ : ℝ) * Real.sqrt D) / 2) ∧
        (∀ θs ∈ mutualSupportPosFinset G u v,
          let g : ℕ := (mutualSupportFinset G u v).gcd (fun θ => ((b θs - b θ) / 2).natAbs)
          0 < g ∧ ∀ θ ∈ mutualSupportFinset G u v,
            (Even (((b θs - b θ) / 2) / (g : ℤ)) ↔ θ ∈ mutualSupportPosFinset G u v) ∧
            (Odd (((b θs - b θ) / 2) / (g : ℤ)) ↔ θ ∈ mutualSupportNegFinset G u v)) := by
  constructor
  · rintro ⟨τ, hτ, hpeak⟩
    obtain ⟨D, a, b, hD_sqfree, hD_ge1, hquad⟩ :=
      hpeak.exists_quadratic_representation huv helig
    refine ⟨D, a, b, hD_sqfree, hD_ge1, hquad, fun θs hθs => ?_⟩
    have hcore := isPeakST_pos_iff_odd_mul_fundamental_time G helig.1 huv hθs
      hD_sqfree hD_ge1 hquad
    exact ⟨hcore.1, hcore.2.1 ⟨τ, hτ, hpeak⟩⟩
  · rintro ⟨D, a, b, hD_sqfree, hD_ge1, hquad, hpar_all⟩
    obtain ⟨⟨θs, hθs⟩, _⟩ :=
      mutualSupportPos_and_neg_nonempty_of_boundingMatrix_pos G helig.1 huv hpos
    obtain ⟨hg_pos, hpar⟩ := hpar_all θs hθs
    have hcore := isPeakST_pos_iff_odd_mul_fundamental_time G helig.1 huv hθs
      hD_sqfree hD_ge1 hquad
    set g : ℕ := (mutualSupportFinset G u v).gcd (fun θ => ((b θs - b θ) / 2).natAbs)
    set τ₀ : ℝ := Real.pi / ((g : ℝ) * Real.sqrt D)
    have hD_pos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hsqrtD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have hgR_pos : 0 < (g : ℝ) := Nat.cast_pos.mpr hg_pos
    have hτ₀_pos : 0 < τ₀ := by simp only [τ₀]; positivity
    refine ⟨τ₀, hτ₀_pos, (hcore.2.2 hpar τ₀ hτ₀_pos).mpr ⟨0, ?_⟩⟩
    rw [Nat.cast_zero, mul_zero, zero_add, one_mul]

/-! ## 6. Sedentariness exclusion (`2610.07673` Theorem 2.11 & Proposition 2.13) -/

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
`‖G.evolve t u v‖ ≤ √(1 - C²)` for every `t : ℝ`, and `¬ IsPGST G u v`. -/
theorem IsSedentary.norm_evolve_le_and_not_isPGST {G : WeightedGraph V} {u v : V} {C : ℝ}
    (hsed : IsSedentary G u C) (huv : u ≠ v) :
    (∀ t : ℝ, ‖G.evolve t u v‖ ≤ Real.sqrt (1 - C ^ 2)) ∧ ¬ IsPGST G u v := by
  obtain ⟨hCpos, hC⟩ := hsed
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
  refine ⟨hrow_bound, ?_⟩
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

/-! ## 7. Equitable quotient Peak ST lift (`↔`) and Cartesian product closure (`2610.07673` Thm 4.2) -/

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
Peak ST between `(i, j)` on `G` (matrix element `(Bᴴ * evolve τ * B) j i`) is
equivalent to vertex `IsPeakST (P.symmQuotientGraph hloop) j i τ`. -/
theorem cellUniformPeakST_iff_symmQuotientGraph_isPeakST {G : WeightedGraph V}
    (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0)
    (hloop : ∀ k, P.symmQuotient k k = 0) (i j : I) (τ : ℝ) :
    IsCellUniformPeakST G P i j τ ↔ IsPeakST (P.symmQuotientGraph hloop) j i τ := by
  rw [P.cellUniformPeakST_iff_quotientPeakST hne i j τ]
  unfold IsQuotientPeakST IsPeakST
  have hbnd : quotientBound P j i = boundingMatrix (P.symmQuotientGraph hloop) j i := rfl
  have hev : (NormedSpace.exp (-(Complex.I * (τ : ℂ)) • P.symmQuotient)) =
      (P.symmQuotientGraph hloop).evolve τ := rfl
  rw [hbnd, hev]

/-- When `G.adj` is symmetric and every cell is nonempty, `P.symmQuotient` is
also symmetric (`(P.symmQuotient)ᵀ = P.symmQuotient`). -/
theorem symmQuotient_isSymm_of_isSymm {G : WeightedGraph V}
    (P : EquitablePartition G I) (hsymm : G.adj.IsSymm) (hne : ∀ k, P.cellCard k ≠ 0) :
    P.symmQuotient.IsSymm := by
  have hB_real : P.cellEmbedᴴ = (P.cellEmbed)ᵀ := by
    ext k x
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, cellEmbed, cellUniformVec]
    split_ifs
    · rw [Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
    · simp
  have hQ_eq : P.symmQuotient = (P.cellEmbed)ᵀ * (G.adj * P.cellEmbed) := by
    calc P.symmQuotient
        = 1 * P.symmQuotient := (Matrix.one_mul _).symm
      _ = (P.cellEmbedᴴ * P.cellEmbed) * P.symmQuotient := by
          rw [P.cellEmbed_conjTranspose_mul_cellEmbed hne]
      _ = P.cellEmbedᴴ * (P.cellEmbed * P.symmQuotient) := Matrix.mul_assoc _ _ _
      _ = P.cellEmbedᴴ * (G.adj * P.cellEmbed) := by rw [← P.adj_mul_cellEmbed]
      _ = (P.cellEmbed)ᵀ * (G.adj * P.cellEmbed) := by rw [hB_real]
  rw [Matrix.IsSymm]
  conv_lhs => rw [hQ_eq]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsymm.eq, Matrix.mul_assoc, ← hQ_eq]

/-- Symmetric specialization of `cellUniformPeakST_iff_symmQuotientGraph_isPeakST`:
when `G.adj.IsSymm`, cell-uniform Peak ST between `(i, j)` is equivalent to
`IsPeakST (P.symmQuotientGraph hloop) i j τ`. -/
theorem cellUniformPeakST_iff_symmQuotientGraph_isPeakST_of_isSymm {G : WeightedGraph V}
    (P : EquitablePartition G I) (hsymm : G.adj.IsSymm) (hne : ∀ k, P.cellCard k ≠ 0)
    (hloop : ∀ k, P.symmQuotient k k = 0) (i j : I) (τ : ℝ) :
    IsCellUniformPeakST G P i j τ ↔ IsPeakST (P.symmQuotientGraph hloop) i j τ := by
  rw [P.cellUniformPeakST_iff_symmQuotientGraph_isPeakST hne hloop i j τ]
  have hQsymm : (P.symmQuotientGraph hloop).adj.IsSymm :=
    P.symmQuotient_isSymm_of_isSymm hsymm hne
  exact ⟨fun h => h.symm_of_isSymm hQsymm, fun h => h.symm_of_isSymm hQsymm⟩

end EquitablePartition

/-- Uniqueness helper: if a finite family `F` of self-adjoint matrices sums to `1`
and satisfies `K.adj * F μ = μ • F μ`, then `PST.eigenProj K θ` equals `F θ`
for `θ ∈ T` and `0` otherwise. -/
theorem eigenProj_eq_of_decomp {U : Type*} [Fintype U] [DecidableEq U]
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
`M_{G □ H}((u₁, u₂), (v₁, v₂)) ≤ M_G(u₁, v₁) · M_H(u₂, v₂)`. -/
theorem boundingMatrix_cartesianProduct_le (G : WeightedGraph V) (H : WeightedGraph W)
    (u₁ v₁ : V) (u₂ v₂ : W) :
    boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) ≤
      boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ := by
  classical
  set Pset := specFinset G ×ˢ specFinset H
  set T := Pset.image (fun p => p.1 + p.2)
  have hterm_zero_off_T : ∀ θ ∉ T,
      ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ = 0 := by
    intro θ hθ
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, eigenProj_cartesianProduct]
    have hempty : Pset.filter (fun p => p.1 + p.2 = θ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hθ (heq ▸ Finset.mem_image_of_mem _ hp)
    rw [hempty, Finset.sum_empty, Matrix.zero_apply, norm_zero]
  have hsub_sum :
      boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) ≤
        ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ := by
    rw [boundingMatrix_apply]
    calc ∑ θ ∈ specFinset (G.cartesianProduct H),
          ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖
        = ∑ θ ∈ specFinset (G.cartesianProduct H) ∩ T,
            ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun θ hθ hnot => ?_)
          have hnotT : θ ∉ T := fun ht => hnot (Finset.mem_inter.mpr ⟨hθ, ht⟩)
          exact hterm_zero_off_T θ hnotT
      _ ≤ ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => norm_nonneg _)
  have htri : ∀ θ ∈ T,
      ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ ≤
        ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = θ),
          ‖eigenProjEntry G p.1 u₁ v₁‖ * ‖eigenProjEntry H p.2 u₂ v₂‖ := by
    intro θ _
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, eigenProj_cartesianProduct,
      Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Matrix.kronecker_apply, norm_mul,
      PST.eigenProj_apply, PST.eigenProj_apply,
      ← eigenProjEntry_eq_local, ← eigenProjEntry_eq_local]
  calc boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂)
      ≤ ∑ θ ∈ T, ‖eigenProjEntry (G.cartesianProduct H) θ (u₁, u₂) (v₁, v₂)‖ := hsub_sum
    _ ≤ ∑ θ ∈ T, ∑ p ∈ Pset.filter (fun p => p.1 + p.2 = θ),
          ‖eigenProjEntry G p.1 u₁ v₁‖ * ‖eigenProjEntry H p.2 u₂ v₂‖ :=
        Finset.sum_le_sum htri
    _ = ∑ p ∈ Pset, ‖eigenProjEntry G p.1 u₁ v₁‖ * ‖eigenProjEntry H p.2 u₂ v₂‖ :=
        Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_image_of_mem _ hp) _
    _ = boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ := by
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
      ‖(G.cartesianProduct H).evolve τ (u₁, u₂) (v₁, v₂)‖ =
        boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ := by
    rw [WeightedGraph.evolve_cartesianProduct_apply, norm_mul, hGeq, hHeq]
  have hlow :
      boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ ≤
        boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) := by
    rw [← hev_prod]
    exact norm_evolve_le_boundingMatrix (G.cartesianProduct H) τ (u₁, u₂) (v₁, v₂)
  have hhigh := boundingMatrix_cartesianProduct_le G H u₁ v₁ u₂ v₂
  have hM_eq :
      boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) =
        boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ :=
    le_antisymm hhigh hlow
  exact ⟨by rw [hM_eq]; positivity, hev_prod.trans hM_eq.symm⟩

theorem boundingMatrix_cartesianProduct_eq_of_isPeakST
    {G : WeightedGraph V} {H : WeightedGraph W}
    {u₁ v₁ : V} {u₂ v₂ : W} {τ : ℝ}
    (hG : IsPeakST G u₁ v₁ τ) (hH : IsPeakST H u₂ v₂ τ) :
    boundingMatrix (G.cartesianProduct H) (u₁, u₂) (v₁, v₂) =
      boundingMatrix G u₁ v₁ * boundingMatrix H u₂ v₂ := by
  have hprod := hG.cartesianProduct hH
  rw [← hprod.2, WeightedGraph.evolve_cartesianProduct_apply, norm_mul, hG.2, hH.2]

end EquitableAndProduct

/-! ## 8. CGS §6.2 Family `cgsNearPSTGraph n`: Distance-2 Peak ST with `M_{u,v} → 1` -/

section NearPSTFamily

/-- Vertex type `Fin 2 ⊕ (Fin n × Fin 2)` of the Coutinho–Guo–Schmeits graph `G_n`
(`arXiv:2505.11986`, §6.2): `Sum.inl 0` and `Sum.inl 1` are the distance-2 terminal
vertices `u, v`, while `(k, 0)` and `(k, 1)` form the `k`-th `K₂` copy with `(k, 0)`
joined to both `u` and `v`. -/
abbrev CGSNearPSTVert (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 2)

/-- Unweighted `0/1` graph `G_n` on `2n + 2` vertices (`arXiv:2505.11986`, §6.2)
whose terminal vertices `Sum.inl 0` and `Sum.inl 1` exhibit `IsPeakST` with
`boundingMatrix = 2n / (2n + 1) → 1` while never admitting `IsPGST`. -/
def cgsNearPSTGraph (n : ℕ) : WeightedGraph (CGSNearPSTVert n) where
  adj x y :=
    match x, y with
    | Sum.inl _, Sum.inl _ => 0
    | Sum.inl _, Sum.inr (_, c) => if c = 0 then 1 else 0
    | Sum.inr (_, c), Sum.inl _ => if c = 0 then 1 else 0
    | Sum.inr (k, c), Sum.inr (l, d) => if k = l ∧ c ≠ d then 1 else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    rcases x with a | ⟨k, c⟩ <;> rcases y with b | ⟨l, d⟩
    · simp
    · dsimp only; split_ifs <;> simp
    · dsimp only; split_ifs <;> simp
    · dsimp only
      by_cases hkl : k = l
      · subst hkl
        by_cases hcd : c = d
        · subst hcd; simp
        · simp [hcd, Ne.symm hcd]
      · simp [hkl, Ne.symm hkl]
  loopless := by
    rintro (a | ⟨k, c⟩) <;> simp

private theorem cgs_adj_inl_inl (n : ℕ) (a b : Fin 2) :
    (cgsNearPSTGraph n).adj (Sum.inl a) (Sum.inl b) = 0 := rfl

private theorem cgs_adj_inl_inr (n : ℕ) (a : Fin 2) (l : Fin n) (d : Fin 2) :
    (cgsNearPSTGraph n).adj (Sum.inl a) (Sum.inr (l, d)) = if d = 0 then 1 else 0 := rfl

private theorem cgs_adj_inr_inl (n : ℕ) (k : Fin n) (c : Fin 2) (b : Fin 2) :
    (cgsNearPSTGraph n).adj (Sum.inr (k, c)) (Sum.inl b) = if c = 0 then 1 else 0 := rfl

private theorem cgs_adj_inr_inr (n : ℕ) (k l : Fin n) (c d : Fin 2) :
    (cgsNearPSTGraph n).adj (Sum.inr (k, c)) (Sum.inr (l, d)) =
      if k = l ∧ c ≠ d then 1 else 0 := rfl

theorem cgsNearPSTGraph_adj_isSymm (n : ℕ) : (cgsNearPSTGraph n).adj.IsSymm := by
  ext x y
  rw [Matrix.transpose_apply]
  rcases x with a | ⟨k, c⟩ <;> rcases y with b | ⟨l, d⟩
  · rfl
  · rfl
  · rfl
  · rw [cgs_adj_inr_inr, cgs_adj_inr_inr]
    by_cases hkl : k = l
    · subst hkl
      by_cases hcd : c = d
      · subst hcd; simp
      · simp [hcd, Ne.symm hcd]
    · simp [hkl, Ne.symm hkl]

/-- The vector on `CGSNearPSTVert n` with values `p, q` on the two terminals, `r` on every
`(k, 0)` and `t` on every `(k, 1)`. -/
private def cgsVec (n : ℕ) (p q r t : ℂ) : CGSNearPSTVert n → ℂ
  | Sum.inl a => if a = 0 then p else q
  | Sum.inr (_, c) => if c = 0 then r else t

private theorem cgsVec_congr {n : ℕ} {p q r t p' q' r' t' : ℂ}
    (hp : p = p') (hq : q = q') (hr : r = r') (ht : t = t') :
    cgsVec n p q r t = cgsVec n p' q' r' t' := by
  rw [hp, hq, hr, ht]

private theorem cgsVec_smul (n : ℕ) (μ p q r t : ℂ) :
    μ • cgsVec n p q r t = cgsVec n (μ * p) (μ * q) (μ * r) (μ * t) := by
  funext x
  rcases x with a | ⟨k, c⟩ <;> simp only [Pi.smul_apply, smul_eq_mul, cgsVec] <;>
    split_ifs <;> rfl

private theorem cgsVec_add (n : ℕ) (p q r t p' q' r' t' : ℂ) :
    cgsVec n p q r t + cgsVec n p' q' r' t' =
      cgsVec n (p + p') (q + q') (r + r') (t + t') := by
  funext x
  rcases x with a | ⟨k, c⟩ <;> simp only [Pi.add_apply, cgsVec] <;> split_ifs <;> rfl

private theorem cgs_single_inl_one (n : ℕ) :
    (Pi.single (Sum.inl 1) 1 : CGSNearPSTVert n → ℂ) = cgsVec n 0 1 0 0 := by
  funext x
  rcases x with a | ⟨k, c⟩
  · fin_cases a <;> simp [cgsVec]
  · simp [cgsVec]

/-- The adjacency operator of `cgsNearPSTGraph n` preserves the four-parameter family
`cgsVec`. -/
private theorem cgs_adj_mulVec_cgsVec (n : ℕ) (p q r t : ℂ) :
    (cgsNearPSTGraph n).adj *ᵥ cgsVec n p q r t =
      cgsVec n ((n : ℂ) * r) ((n : ℂ) * r) (p + q + t) r := by
  funext x
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]
  rcases x with a | ⟨k, c⟩
  · simp [cgs_adj_inl_inl, cgs_adj_inl_inr, cgsVec, Fin.sum_univ_two]
  · fin_cases c
    · simp [cgs_adj_inr_inl, cgs_adj_inr_inr, cgsVec, Fin.sum_univ_two]
    · simp [cgs_adj_inr_inl, cgs_adj_inr_inr, cgsVec, Fin.sum_univ_two]

/-- Spectral projector entries of `cgsNearPSTGraph n` between its two terminals:
`n / (2 (2n + 1))` at `±√(2n + 1)`, `-n / (2n + 1)` at `0`, and zero elsewhere. -/
private theorem cgsNearPSTGraph_eigenProjEntry {n : ℕ} (hn : 1 ≤ n) (θ : ℝ) :
    eigenProjEntry (cgsNearPSTGraph n) θ (Sum.inl 0) (Sum.inl 1) =
      if θ = Real.sqrt (2 * (n : ℝ) + 1) ∨ θ = -Real.sqrt (2 * (n : ℝ) + 1) then
        (((n : ℝ) / (2 * (2 * (n : ℝ) + 1)) : ℝ) : ℂ)
      else if θ = 0 then ((-((n : ℝ) / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (2 * (n : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hs]
  have hs_pos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr h2n1_pos
  have hs_sq : (s : ℂ) * (s : ℂ) = 2 * (n : ℂ) + 1 := by
    have h : s * s = 2 * (n : ℝ) + 1 := by rw [hs]; exact Real.mul_self_sqrt h2n1_pos.le
    exact_mod_cast h
  have hdC : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast h2n1_pos.ne'
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b = 1 / (2 * (2 * (n : ℂ) + 1)) := ⟨_, rfl⟩
  obtain ⟨a, hab⟩ : ∃ a : ℂ, a = (n : ℂ) * b := ⟨_, rfl⟩
  have hb2 : 2 * (2 * (n : ℂ) + 1) * b = 1 := by
    rw [hb]; field_simp
  have hy₁ : (cgsNearPSTGraph n).adj *ᵥ cgsVec n a a (b * s) b =
      ((s : ℝ) : ℂ) • cgsVec n a a (b * s) b := by
    rw [cgs_adj_mulVec_cgsVec, cgsVec_smul]
    refine cgsVec_congr ?_ ?_ ?_ ?_
    · linear_combination (-(s : ℂ)) * hab
    · linear_combination (-(s : ℂ)) * hab
    · linear_combination 2 * hab - b * hs_sq
    · ring
  have hy₂ : (cgsNearPSTGraph n).adj *ᵥ cgsVec n a a (-(b * s)) b =
      ((-s : ℝ) : ℂ) • cgsVec n a a (-(b * s)) b := by
    rw [cgs_adj_mulVec_cgsVec, cgsVec_smul, Complex.ofReal_neg]
    refine cgsVec_congr ?_ ?_ ?_ ?_
    · linear_combination (s : ℂ) * hab
    · linear_combination (s : ℂ) * hab
    · linear_combination 2 * hab - b * hs_sq
    · ring
  have hy₀ : (cgsNearPSTGraph n).adj *ᵥ cgsVec n (-(1 / 2) + b) (1 / 2 + b) 0 (-(2 * b)) =
      ((0 : ℝ) : ℂ) • cgsVec n (-(1 / 2) + b) (1 / 2 + b) 0 (-(2 * b)) := by
    rw [cgs_adj_mulVec_cgsVec, cgsVec_smul, Complex.ofReal_zero]
    refine cgsVec_congr ?_ ?_ ?_ ?_ <;> ring
  have hsum : (Pi.single (Sum.inl 1) 1 : CGSNearPSTVert n → ℂ) =
      cgsVec n a a (b * s) b + cgsVec n a a (-(b * s)) b +
        cgsVec n (-(1 / 2) + b) (1 / 2 + b) 0 (-(2 * b)) := by
    rw [cgs_single_inl_one, cgsVec_add, cgsVec_add]
    refine cgsVec_congr ?_ ?_ ?_ ?_
    · linear_combination (-2 : ℂ) * hab - (1 / 2 : ℂ) * hb2
    · linear_combination (-2 : ℂ) * hab - (1 / 2 : ℂ) * hb2
    · ring
    · ring
  have ha_val : a = (((n : ℝ) / (2 * (2 * (n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [hab, hb]; push_cast; ring
  have hb_val : -(1 / 2) + b = ((-((n : ℝ) / (2 * (n : ℝ) + 1)) : ℝ) : ℂ) := by
    rw [hb]; push_cast; field_simp; ring
  rw [eigenProjEntry_eq_mulVec_single, hsum, Matrix.mulVec_add, Matrix.mulVec_add]
  by_cases h1 : θ = s
  · rw [h1, eigenProj_mulVec_self _ hy₁,
      eigenProj_mulVec_eq_zero_of_ne _ hy₂ (by linarith : s ≠ -s),
      eigenProj_mulVec_eq_zero_of_ne _ hy₀ hs_pos.ne', ite_eq_left (Or.inl rfl), add_zero, add_zero]
    exact ha_val
  · by_cases h2 : θ = -s
    · rw [h2, eigenProj_mulVec_eq_zero_of_ne _ hy₁ (by linarith : -s ≠ s),
        eigenProj_mulVec_self _ hy₂,
        eigenProj_mulVec_eq_zero_of_ne _ hy₀ (by linarith : -s ≠ 0), ite_eq_left (Or.inr rfl),
        zero_add, add_zero]
      exact ha_val
    · have h12 : ¬ (θ = s ∨ θ = -s) := fun h => h.elim h1 h2
      by_cases h0 : θ = 0
      · rw [h0] at h12 ⊢
        rw [eigenProj_mulVec_eq_zero_of_ne _ hy₁ hs_pos.ne,
          eigenProj_mulVec_eq_zero_of_ne _ hy₂ (by linarith : (0 : ℝ) ≠ -s),
          eigenProj_mulVec_self _ hy₀, ite_eq_right h12, ite_eq_left rfl, zero_add, zero_add]
        exact hb_val
      · rw [eigenProj_mulVec_eq_zero_of_ne _ hy₁ h1, eigenProj_mulVec_eq_zero_of_ne _ hy₂ h2,
          eigenProj_mulVec_eq_zero_of_ne _ hy₀ h0, ite_eq_right h12, ite_eq_right h0, add_zero, add_zero]
        rfl

/-- Spectral bounding matrix entry of `cgsNearPSTGraph n` (`1 ≤ n`) between
`u = Sum.inl 0` and `v = Sum.inl 1`: `M_{u,v} = 2n / (2n + 1)`. -/
theorem cgsNearPSTGraph_boundingMatrix_eq {n : ℕ} (hn : 1 ≤ n) :
    boundingMatrix (cgsNearPSTGraph n) (Sum.inl 0) (Sum.inl 1) =
      (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  have hs_pos : 0 < Real.sqrt (2 * (n : ℝ) + 1) := Real.sqrt_pos.mpr h2n1_pos
  have hT : ∀ lam, lam ∉ ({Real.sqrt (2 * (n : ℝ) + 1), -Real.sqrt (2 * (n : ℝ) + 1), 0} :
      Finset ℝ) → eigenProjEntry (cgsNearPSTGraph n) lam (Sum.inl 0) (Sum.inl 1) = 0 := by
    intro lam hlam
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hlam
    rw [cgsNearPSTGraph_eigenProjEntry hn, ite_eq_right (fun h => h.elim hlam.1 hlam.2.1),
      ite_eq_right hlam.2.2]
  have e1 : ‖(((n : ℝ) / (2 * (2 * (n : ℝ) + 1)) : ℝ) : ℂ)‖ =
      (n : ℝ) / (2 * (2 * (n : ℝ) + 1)) := Complex.norm_of_nonneg (by positivity)
  have e2 : ‖((-((n : ℝ) / (2 * (n : ℝ) + 1)) : ℝ) : ℂ)‖ = (n : ℝ) / (2 * (n : ℝ) + 1) := by
    rw [Complex.ofReal_neg, norm_neg, Complex.norm_of_nonneg (by positivity)]
  have h0 : ¬ ((0 : ℝ) = Real.sqrt (2 * (n : ℝ) + 1) ∨ (0 : ℝ) = -Real.sqrt (2 * (n : ℝ) + 1)) := by
    rintro (h | h) <;> linarith
  rw [boundingMatrix_eq_sum_of_support _ _ hT,
    Finset.sum_insert (by
      rw [Finset.mem_insert, Finset.mem_singleton]
      rintro (h | h) <;> linarith),
    Finset.sum_insert (by
      rw [Finset.mem_singleton]
      intro h; linarith),
    Finset.sum_singleton,
    cgsNearPSTGraph_eigenProjEntry hn (Real.sqrt (2 * (n : ℝ) + 1)), ite_eq_left (Or.inl rfl),
    cgsNearPSTGraph_eigenProjEntry hn (-Real.sqrt (2 * (n : ℝ) + 1)), ite_eq_left (Or.inr rfl),
    cgsNearPSTGraph_eigenProjEntry hn 0, ite_eq_right h0, ite_eq_left rfl, e1, e2,
    show (n : ℝ) / (2 * (2 * (n : ℝ) + 1)) = (n : ℝ) / (2 * (n : ℝ) + 1) / 2 by
      rw [div_div, mul_comm (2 * (n : ℝ) + 1) 2],
    mul_div_assoc]
  ring

/-- **Peak ST on `cgsNearPSTGraph n` (`1 ≤ n`) at `τ = π / √(2n + 1)`**
(`arXiv:2505.11986`, §6.2). -/
theorem cgsNearPSTGraph_isPeakST {n : ℕ} (hn : 1 ≤ n) :
    IsPeakST (cgsNearPSTGraph n) (Sum.inl 0) (Sum.inl 1)
      (Real.pi / Real.sqrt (2 * (n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt (2 * (n : ℝ) + 1) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr h2n1_pos
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hM_pos : 0 < boundingMatrix (cgsNearPSTGraph n) (Sum.inl 0) (Sum.inl 1) := by
    rw [cgsNearPSTGraph_boundingMatrix_eq hn]; positivity
  rw [isPeakST_iff_phase_aligned]
  refine ⟨hM_pos, -1, by simp, fun lam _ => ?_⟩
  rw [cgsNearPSTGraph_eigenProjEntry hn lam, ← hs]
  by_cases h1 : lam = s ∨ lam = -s
  · rw [ite_eq_left h1, Complex.norm_of_nonneg (by positivity)]
    have hexp : Complex.exp (-(Complex.I * ((Real.pi / s : ℝ) : ℂ) * (lam : ℂ))) = -1 := by
      rcases h1 with h | h
      · have harg : -(Complex.I * ((Real.pi / s : ℝ) : ℂ) * (s : ℂ)) =
            -((Real.pi : ℂ) * Complex.I) := by
          rw [Complex.ofReal_div, mul_assoc, div_mul_cancel₀ _ hsC, mul_comm]
        rw [h, harg, Complex.exp_neg, Complex.exp_pi_mul_I]
        norm_num
      · have harg : -(Complex.I * ((Real.pi / s : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) =
            (Real.pi : ℂ) * Complex.I := by
          rw [Complex.ofReal_div, Complex.ofReal_neg, mul_neg, neg_neg, mul_assoc,
            div_mul_cancel₀ _ hsC, mul_comm]
        rw [h, harg, Complex.exp_pi_mul_I]
    rw [hexp]
  · rw [ite_eq_right h1]
    by_cases h0 : lam = 0
    · rw [ite_eq_left h0, h0, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
        Complex.ofReal_neg, norm_neg, Complex.norm_of_nonneg (by positivity), neg_one_mul]
    · rw [ite_eq_right h0, norm_zero, Complex.ofReal_zero, mul_zero, mul_zero]

/-- `cgsNearPSTGraph n` (`1 ≤ n`) never admits `IsPGST` between `Sum.inl 0` and `Sum.inl 1`
(since `boundingMatrix = 2n / (2n + 1) < 1`). -/
theorem cgsNearPSTGraph_not_isPGST {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsPGST (cgsNearPSTGraph n) (Sum.inl 0) (Sum.inl 1) := by
  intro hpgst
  have hM := cgsNearPSTGraph_boundingMatrix_eq hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hgap : 0 < 1 - boundingMatrix (cgsNearPSTGraph n) (Sum.inl 0) (Sum.inl 1) := by
    rw [hM]
    have : (2 * (n : ℝ)) / (2 * (n : ℝ) + 1) < 1 := by
      rw [div_lt_one h2n1_pos]; linarith
    linarith
  obtain ⟨τ, hτ⟩ := hpgst _ hgap
  have hle := norm_evolve_le_boundingMatrix (cgsNearPSTGraph n) τ (Sum.inl 0) (Sum.inl 1)
  linarith [(abs_lt.mp hτ).1]

/-- As `n → ∞`, the Peak ST amplitude `boundingMatrix (cgsNearPSTGraph (n + 1)) (Sum.inl 0) (Sum.inl 1)`
converges to `1` (`arXiv:2505.11986`, §6.2). -/
theorem tendsto_cgsNearPSTGraph_boundingMatrix_one :
    Filter.Tendsto
      (fun n : ℕ => boundingMatrix (cgsNearPSTGraph (n + 1)) (Sum.inl 0) (Sum.inl 1))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn => ?_⟩
  rw [cgsNearPSTGraph_boundingMatrix_eq (Nat.succ_le_succ (Nat.zero_le n)), Real.dist_eq]
  have hden_pos : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have hdiff :
      |((2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) - 1| =
        1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) := by
    have hsub : (2 * ((n + 1 : ℕ) : ℝ)) / (2 * ((n + 1 : ℕ) : ℝ) + 1) - 1 =
        -(1 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) := by field_simp; ring
    rw [hsub, abs_neg, abs_of_pos (by positivity)]
  rw [hdiff]
  have hle : 1 / (2 * ((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    push_cast
    linarith
  exact lt_of_le_of_lt hle hN

end NearPSTFamily

end Graphplay
