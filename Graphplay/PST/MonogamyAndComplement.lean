/-
# Graphplay.PST.MonogamyAndComplement

**Unconditional Monogamy of Real-Symmetric PST, Explicit Non-Monogamy
Counterexamples for Real PGST / Fractional Revival / Peak ST, and Graph
Complementation Propagator Identities.**

## Main results

1. **Unconditional monogamy of real-symmetric PST** (`isPST_monogamous_of_real`,
   `isPST_monogamous_of_isSymm`, Kay 2011; Coutinho–Godsil 2021):
   on *any* weighted graph `G` with real adjacency entries (no simple-spectrum or
   full-support assumption), if `u ≠ v`, `u ≠ w`, `IsPST G u v τ₁`, and
   `IsPST G u w τ₂`, then `v = w`. Proved via the four-quadrant spectral weight
   identity `∑_{λ ∈ supp(u)} (1 + ε₁ s_λ)(1 + ε₂ r_λ) (E_λ)_{u,u} = 1` forcing
   all four sign quadrants `(±1, ±1)` to be inhabited, which contradicts the
   even/odd integer parity of the phase ratios `τ₁(λ - λ₀) / π` and `τ₂(λ - λ₀) / π`.
2. **Explicit finite counterexamples proving non-monogamy of relaxed real transfer**:
   * **Real PGST is not monogamous** (`pgst_non_monogamous_K2_sqrt2`, Kay 2011 /
     Acuaviva et al. `arXiv:2301.01473`): on `K₂(1) □ K₂(√2)` (`Fin 2 × Fin 2`),
     vertex `(0, 0)` simultaneously exhibits `IsPGST` to `(1, 0)`, `(0, 1)`, and `(1, 1)`.
   * **Real Fractional Revival is not monogamous** (`fr_non_monogamous_K2_3_4`,
     Chan–Coutinho–Tamon–Vinet–Zhan `arXiv:2004.01129`): on `K₂(3) □ K₂(4)`
     (`Fin 2 × Fin 2`, integer edge weights `3` and `4`), vertex `(0, 0)` has
     nontrivial `IsFR` (`α ≠ 0 ∧ β ≠ 0`) with `(0, 1)` at `τ₁ = π / 3` and
     nontrivial `IsFR` with `(1, 0)` at `τ₂ = π / 4`.
   * **Real Peak ST is not monogamous** (`completeWeightedGraph_isPeakST`,
     `peakST_non_monogamous_completeGraph`): on unweighted `K_n`, every pair of distinct
     vertices satisfies `IsPeakST` at `τ = π / n` with bounding-matrix entry `2 / n`, so
     for `n ≥ 3` each vertex has peak state transfer to all `n - 1 ≥ 2` others.
3. **Graph complementation walk identity & `2 / n` asymptotic coincidence**
   (`complement_evolve_eq`, `abs_norm_complement_evolve_sub_le`,
   `abs_norm_complement_evolve_sub_le_two_div_card`,
   `norm_complement_evolve_eq_at_lattice_time`, `arXiv:2610.07673`, Prop 5.2,
   Thm 6.4, Cor 6.6): exact propagator formula relating `(Xᶜ).toWeighted.evolve t`
   and `X.toWeighted.evolve (-t)` via `allOnesMatrix V` on any `k`-regular simple
   graph `X`, yielding the uniform `2 / n` amplitude difference bound and exact
   equality at lattice times `t = 2π j / n`.
4. **Connected regular graphs and their complements**
   (`eigenProjEntry_degree_of_connected_regular`,
   `regular_boundingMatrix_ge_two_div_card`, `boundingMatrix_complement_le`,
   `isPeakST_complement_of_lattice_time`, `isPST_complement_of_lattice_time`,
   `isPGST_complement_of_lattice_times`): on a connected `k`-regular simple graph on `n`
   vertices `(E_k)_{u,v} = 1 / n`, hence `2 / n ≤ M_{u,v}` for `u ≠ v`; complementation
   never increases `M_{u,v}`; and `IsPeakST`, `IsPST` and lattice-witnessed `IsPGST` pass
   to the complement at the lattice times `2π j / n`.  The general tools are
   `eigenProjEntry_eq_sum_of_eigen_decomp`, `boundingMatrix_le_sum_of_eigen_decomp` and
   `evolve_mulVec_of_eigenvector`.
5. **Chiral triangle** (`chiralK3`, `chiralK3_isPST_succ`, `chiralK3_isPST_pred`,
   `chiralK3_universal_pst`, `chiralK3_pst_not_monogamous`): the complex Hermitian
   triangle with weights `±i` has perfect state transfer between every ordered pair of
   distinct vertices (at `2π / (3√3)` along the orientation and `4π / (3√3)` against it),
   so the realness hypothesis of `isPST_monogamous_of_real` cannot be dropped.

## References

* Kay, *Basics of perfect communication through quantum networks*, Phys. Rev. A 84
  (2011) 022337.
* Chan, Coutinho, Tamon, Vinet, Zhan, *Quantum fractional revival on graphs*,
  Discrete Appl. Math. 269 (2019) 86–98 / `arXiv:2004.01129`.
* Acuaviva et al., `arXiv:2301.01473` (2023).
* `arXiv:2610.07673` (2026), Proposition 5.2, Theorem 6.4, Corollary 6.6.
-/

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.PST.Cospectrality
import Graphplay.PST.GodsilRatio
import Graphplay.PST.PeakStateTransfer
import Graphplay.Product
import Graphplay.Product.PST
import Graphplay.Frontier.FractionalRevivalNC
import Graphplay.Frontier.BundlePSTLift

open scoped Matrix Kronecker
open NormedSpace

universe u

namespace Graphplay

/-! ## 1. Unconditional monogamy of real-symmetric PST -/

section Monogamy

variable {V : Type u} [Fintype V] [DecidableEq V]

private theorem int_even_or_odd_of_unit_signs (θ : ℝ) (s t : ℝ)
    (_hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hratio : (s : ℂ) * (t : ℂ) = Complex.exp (Complex.I * (θ : ℂ))) :
    (s = t → ∃ a : ℤ, θ = Real.pi * (2 * (a : ℝ))) ∧
    (s = -t → ∃ b : ℤ, θ = Real.pi * (2 * (b : ℝ) + 1)) := by
  constructor
  · intro heq
    have hprod : (s : ℂ) * (t : ℂ) = 1 := by
      rcases ht with rfl | rfl <;> simp [heq]
    have hexp1 : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      rw [mul_comm, ← hratio, hprod]
    obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp hexp1
    refine ⟨a, ?_⟩
    have hI : ((θ : ℝ) : ℂ) * Complex.I = ((Real.pi * (2 * (a : ℝ)) : ℝ) : ℂ) * Complex.I := by
      rw [ha]; push_cast; ring
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)
  · intro hneg
    have hprod : (s : ℂ) * (t : ℂ) = -1 := by
      rcases ht with rfl | rfl <;> simp [hneg]
    have hexp_neg : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
      rw [mul_comm, ← hratio, hprod, Complex.exp_pi_mul_I]
    obtain ⟨b, hb⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_neg
    refine ⟨b, ?_⟩
    have hI : ((θ : ℝ) : ℂ) * Complex.I = ((Real.pi * (2 * (b : ℝ) + 1) : ℝ) : ℂ) * Complex.I := by
      rw [hb]; push_cast; ring
    exact Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero hI)

/-- **Unconditional monogamy of symmetric PST** (no simple-spectrum or
full-support assumption): if `G.adj.IsSymm`, `u ≠ v`, `u ≠ w`,
`IsPST G u v τ₁`, and `IsPST G u w τ₂`, then `v = w`. -/
theorem isPST_monogamous_of_isSymm (G : WeightedGraph V) (hsymm : G.adj.IsSymm)
    {u v w : V} {τ₁ τ₂ : ℝ}
    (huv : u ≠ v) (huw : u ≠ w)
    (hpst1 : IsPST G u v τ₁) (hpst2 : IsPST G u w τ₂) :
    v = w := by
  classical
  by_contra hvw
  set img : Finset ℝ := Finset.univ.image G.herm.eigenvalues
  set S : Finset ℝ := img.filter (fun lam => PST.eigenProjDiagLocal G lam u ≠ 0)
  have hrange : ∀ lam ∈ img, lam ∈ Set.range G.herm.eigenvalues := by
    intro lam hlam
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hlam
    exact ⟨i, hi⟩
  set γ₁ : ℂ := G.evolve τ₁ u v
  set γ₂ : ℂ := G.evolve τ₂ u w
  have hγ₁_norm : ‖γ₁‖ = 1 := hpst1
  have hγ₂_norm : ‖γ₂‖ = 1 := hpst2
  set σ : ℝ → ℂ := fun lam => γ₁ * Complex.exp (Complex.I * (τ₁ : ℂ) * (lam : ℂ))
  set ρ : ℝ → ℂ := fun lam => γ₂ * Complex.exp (Complex.I * (τ₂ : ℂ) * (lam : ℂ))
  have hσ_sign : ∀ lam ∈ S, σ lam = 1 ∨ σ lam = -1 := by
    intro lam hlam
    have hmem := Finset.mem_filter.mp hlam
    exact PST.cross_phase_sign_of_isPST_of_isSymm G hsymm hpst1 lam
      (hrange lam hmem.1) hmem.2
  have hρ_sign : ∀ lam ∈ S, ρ lam = 1 ∨ ρ lam = -1 := by
    intro lam hlam
    have hmem := Finset.mem_filter.mp hlam
    exact PST.cross_phase_sign_of_isPST_of_isSymm G hsymm hpst2 lam
      (hrange lam hmem.1) hmem.2
  set s : ℝ → ℝ := fun lam => (σ lam).re
  set r : ℝ → ℝ := fun lam => (ρ lam).re
  have hs_pm : ∀ lam ∈ S, (s lam = 1 ∨ s lam = -1) ∧ σ lam = (s lam : ℂ) := by
    intro lam hlam
    rcases hσ_sign lam hlam with h1 | hm1
    · exact ⟨Or.inl (by simp [s, h1]), by simp [s, h1]⟩
    · exact ⟨Or.inr (by simp [s, hm1]), by simp [s, hm1]⟩
  have hr_pm : ∀ lam ∈ S, (r lam = 1 ∨ r lam = -1) ∧ ρ lam = (r lam : ℂ) := by
    intro lam hlam
    rcases hρ_sign lam hlam with h1 | hm1
    · exact ⟨Or.inl (by simp [r, h1]), by simp [r, h1]⟩
    · exact ⟨Or.inr (by simp [r, hm1]), by simp [r, hm1]⟩
  -- Off `S`, `d_u = 0`, hence by cospectrality `d_v = 0` and all cross entries vanish.
  have hoff_zero : ∀ lam ∈ img, lam ∉ S →
      ∀ x y : V, (x = u ∨ x = v) → PST.eigenProj G lam x y = 0 := by
    intro lam hlam hnotS x y hx
    have hdu0 : PST.eigenProjDiagLocal G lam u = 0 := by
      by_contra hne
      exact hnotS (Finset.mem_filter.mpr ⟨hlam, hne⟩)
    have hdx0 : PST.eigenProjDiagLocal G lam x = 0 := by
      rcases hx with hxu | hxv
      · rw [hxu]; exact hdu0
      · rw [hxv]
        exact (PST.isPST_imp_cospectral G τ₁ u v hpst1 lam (hrange lam hlam)).symm.trans hdu0
    have heigU0 : ∀ i : V, G.herm.eigenvalues i = lam → PST.eigU G x i = 0 := by
      intro i hi
      have hnn : ∀ j ∈ (Finset.univ : Finset V),
          0 ≤ (if G.herm.eigenvalues j = lam then ‖PST.eigU G x j‖ ^ 2 else 0) := by
        intro j _; split_ifs
        · positivity
        · exact le_rfl
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdx0 i (Finset.mem_univ i)
      simp only [hi, ↓reduceIte, sq_eq_zero_iff, norm_eq_zero] at hterm
      exact hterm
    unfold PST.eigenProj
    refine Finset.sum_eq_zero (fun i _ => ?_)
    split_ifs with hi
    · rw [heigU0 i hi, zero_mul]
    · rfl
  -- On `S`, express `(E_lam)_{u,v}`, `(E_lam)_{u,w}`, `(E_lam)_{v,w}` in terms of `s`, `r`, `d_u`.
  have hE_uv : ∀ lam ∈ S,
      PST.eigenProj G lam u v = ((s lam * PST.eigenProjDiagLocal G lam u : ℝ) : ℂ) := by
    intro lam hlam
    have hmem := (Finset.mem_filter.mp hlam).1
    have h := PST.isPST_imp_cross_eq_phase_diag G τ₁ u v hpst1 lam (hrange lam hmem)
    rw [PST.eigenProj_apply, h]
    change σ lam * (PST.eigenProjDiagLocal G lam u : ℂ) = _
    rw [(hs_pm lam hlam).2]
    push_cast; rfl
  have hE_uw : ∀ lam ∈ S,
      PST.eigenProj G lam u w = ((r lam * PST.eigenProjDiagLocal G lam u : ℝ) : ℂ) := by
    intro lam hlam
    have hmem := (Finset.mem_filter.mp hlam).1
    have h := PST.isPST_imp_cross_eq_phase_diag G τ₂ u w hpst2 lam (hrange lam hmem)
    rw [PST.eigenProj_apply, h]
    change ρ lam * (PST.eigenProjDiagLocal G lam u : ℂ) = _
    rw [(hr_pm lam hlam).2]
    push_cast; rfl
  have hE_vw : ∀ lam ∈ S,
      PST.eigenProj G lam v w = ((s lam * r lam * PST.eigenProjDiagLocal G lam u : ℝ) : ℂ) := by
    intro lam hlam
    have hmem := (Finset.mem_filter.mp hlam).1
    have hcol := PST.eigenProj_col_relation G τ₂ u w hpst2 lam (hrange lam hmem) v
    have hγ₂_unit : γ₂ * star γ₂ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ₂_norm]
      norm_num
    have hvw_eq : PST.eigenProj G lam v w = ρ lam * PST.eigenProj G lam v u := by
      have hmul : γ₂ * (Complex.exp (Complex.I * (τ₂ : ℂ) * (lam : ℂ)) * PST.eigenProj G lam v u) =
          γ₂ * (star γ₂ * PST.eigenProj G lam v w) := by rw [hcol]
      rw [← mul_assoc, ← mul_assoc, hγ₂_unit, one_mul] at hmul
      exact hmul.symm
    have hvu : PST.eigenProj G lam v u = ((s lam * PST.eigenProjDiagLocal G lam u : ℝ) : ℂ) := by
      rw [PST.eigenProj_conjTranspose_apply, hE_uv lam hlam, Complex.star_def, Complex.conj_ofReal]
    rw [hvw_eq, (hr_pm lam hlam).2, hvu]
    push_cast; ring
  -- Four spectral moment sums from completeness `∑_{lam ∈ img} E_lam = 1`.
  have hsum_du : ∑ lam ∈ S, PST.eigenProjDiagLocal G lam u = 1 := by
    rw [← PST.sum_eigenProjDiag G u]
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun lam hlam hnot => ?_)
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hlam, hne⟩)
  have hsum_s : ∑ lam ∈ S, s lam * PST.eigenProjDiagLocal G lam u = 0 := by
    have h1 := congrFun (congrFun (PST.sum_eigenProj G) u) v
    rw [Matrix.sum_apply, Matrix.one_apply_ne huv] at h1
    have h2 : ∑ lam ∈ img, PST.eigenProj G lam u v = ∑ lam ∈ S, PST.eigenProj G lam u v :=
      (Finset.sum_subset (Finset.filter_subset _ _)
        (fun lam hlam hnot => hoff_zero lam hlam hnot u v (Or.inl rfl))).symm
    rw [h2, Finset.sum_congr rfl (fun lam hlam => hE_uv lam hlam), ← Complex.ofReal_sum] at h1
    exact_mod_cast h1
  have hsum_r : ∑ lam ∈ S, r lam * PST.eigenProjDiagLocal G lam u = 0 := by
    have h1 := congrFun (congrFun (PST.sum_eigenProj G) u) w
    rw [Matrix.sum_apply, Matrix.one_apply_ne huw] at h1
    have h2 : ∑ lam ∈ img, PST.eigenProj G lam u w = ∑ lam ∈ S, PST.eigenProj G lam u w :=
      (Finset.sum_subset (Finset.filter_subset _ _)
        (fun lam hlam hnot => hoff_zero lam hlam hnot u w (Or.inl rfl))).symm
    rw [h2, Finset.sum_congr rfl (fun lam hlam => hE_uw lam hlam), ← Complex.ofReal_sum] at h1
    exact_mod_cast h1
  have hsum_sr : ∑ lam ∈ S, s lam * r lam * PST.eigenProjDiagLocal G lam u = 0 := by
    have h1 := congrFun (congrFun (PST.sum_eigenProj G) v) w
    rw [Matrix.sum_apply, Matrix.one_apply_ne hvw] at h1
    have h2 : ∑ lam ∈ img, PST.eigenProj G lam v w = ∑ lam ∈ S, PST.eigenProj G lam v w :=
      (Finset.sum_subset (Finset.filter_subset _ _)
        (fun lam hlam hnot => hoff_zero lam hlam hnot v w (Or.inr rfl))).symm
    rw [h2, Finset.sum_congr rfl (fun lam hlam => hE_vw lam hlam), ← Complex.ofReal_sum] at h1
    exact_mod_cast h1
  -- Every sign quadrant `(ε₁, ε₂) ∈ {(±1, ±1)}` has positive spectral weight (`sum = 1`),
  -- hence is inhabited in `S`.
  have hquad_exists : ∀ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ∃ lam ∈ S, s lam = ε₁ ∧ r lam = ε₂ := by
    intro ε₁ ε₂ hε₁ hε₂
    have hquad_sum :
        ∑ lam ∈ S, (1 + ε₁ * s lam) * (1 + ε₂ * r lam) * PST.eigenProjDiagLocal G lam u = 1 := by
      have hexp :
          ∑ lam ∈ S, (1 + ε₁ * s lam) * (1 + ε₂ * r lam) * PST.eigenProjDiagLocal G lam u =
            (∑ lam ∈ S, PST.eigenProjDiagLocal G lam u) +
            ε₁ * (∑ lam ∈ S, s lam * PST.eigenProjDiagLocal G lam u) +
            ε₂ * (∑ lam ∈ S, r lam * PST.eigenProjDiagLocal G lam u) +
            (ε₁ * ε₂) * (∑ lam ∈ S, s lam * r lam * PST.eigenProjDiagLocal G lam u) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun lam _ => by ring)
      rw [hexp, hsum_du, hsum_s, hsum_r, hsum_sr]
      ring
    by_contra hnone
    push Not at hnone
    have hzero :
        ∑ lam ∈ S, (1 + ε₁ * s lam) * (1 + ε₂ * r lam) * PST.eigenProjDiagLocal G lam u = 0 := by
      refine Finset.sum_eq_zero (fun lam hlam => ?_)
      have hmiss := hnone lam hlam
      have hfac : (1 + ε₁ * s lam) * (1 + ε₂ * r lam) = 0 := by
        by_cases h1 : s lam = ε₁
        · have h2 : r lam ≠ ε₂ := hmiss h1
          rcases hε₂ with rfl | rfl <;> rcases (hr_pm lam hlam).1 with hr1 | hr1
          · exact absurd hr1 h2
          · rw [hr1]; norm_num
          · rw [hr1]; norm_num
          · exact absurd hr1 h2
        · rcases hε₁ with rfl | rfl <;> rcases (hs_pm lam hlam).1 with hs1 | hs1
          · exact absurd hs1 h1
          · rw [hs1]; norm_num
          · rw [hs1]; norm_num
          · exact absurd hs1 h1
      rw [hfac, zero_mul]
    linarith
  obtain ⟨lam00, h00_mem, hs00, hr00⟩ := hquad_exists 1 1 (Or.inl rfl) (Or.inl rfl)
  obtain ⟨lam01, h01_mem, hs01, hr01⟩ := hquad_exists 1 (-1) (Or.inl rfl) (Or.inr rfl)
  obtain ⟨lam10, h10_mem, hs10, hr10⟩ := hquad_exists (-1) 1 (Or.inr rfl) (Or.inl rfl)
  -- Phase-ratio helper for `σ` and `ρ`.
  have hσ_ratio : ∀ lam ∈ S,
      (s lam : ℂ) * (s lam00 : ℂ) =
        Complex.exp (Complex.I * ((τ₁ * (lam - lam00) : ℝ) : ℂ)) := by
    intro lam hlam
    have hγ₁_unit : γ₁ * star γ₁ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ₁_norm]; norm_num
    have hstar0 : star (σ lam00) = (s lam00 : ℂ) := by
      rw [(hs_pm lam00 h00_mem).2, Complex.star_def, Complex.conj_ofReal]
    have hstarexp : star (Complex.exp (Complex.I * (τ₁ : ℂ) * (lam00 : ℂ))) =
        Complex.exp (-(Complex.I * (τ₁ : ℂ) * (lam00 : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      congr 1; ring
    calc (s lam : ℂ) * (s lam00 : ℂ)
        = σ lam * star (σ lam00) := by rw [← (hs_pm lam hlam).2, hstar0]
      _ = (γ₁ * star γ₁) *
            (Complex.exp (Complex.I * (τ₁ : ℂ) * (lam : ℂ)) *
              Complex.exp (-(Complex.I * (τ₁ : ℂ) * (lam00 : ℂ)))) := by
            simp only [σ, star_mul', hstarexp]; ring
      _ = Complex.exp (Complex.I * ((τ₁ * (lam - lam00) : ℝ) : ℂ)) := by
            rw [hγ₁_unit, one_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
  have hρ_ratio : ∀ lam ∈ S,
      (r lam : ℂ) * (r lam00 : ℂ) =
        Complex.exp (Complex.I * ((τ₂ * (lam - lam00) : ℝ) : ℂ)) := by
    intro lam hlam
    have hγ₂_unit : γ₂ * star γ₂ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ₂_norm]; norm_num
    have hstar0 : star (ρ lam00) = (r lam00 : ℂ) := by
      rw [(hr_pm lam00 h00_mem).2, Complex.star_def, Complex.conj_ofReal]
    have hstarexp : star (Complex.exp (Complex.I * (τ₂ : ℂ) * (lam00 : ℂ))) =
        Complex.exp (-(Complex.I * (τ₂ : ℂ) * (lam00 : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_mul,
        Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
      congr 1; ring
    calc (r lam : ℂ) * (r lam00 : ℂ)
        = ρ lam * star (ρ lam00) := by rw [← (hr_pm lam hlam).2, hstar0]
      _ = (γ₂ * star γ₂) *
            (Complex.exp (Complex.I * (τ₂ : ℂ) * (lam : ℂ)) *
              Complex.exp (-(Complex.I * (τ₂ : ℂ) * (lam00 : ℂ)))) := by
            simp only [ρ, star_mul', hstarexp]; ring
      _ = Complex.exp (Complex.I * ((τ₂ * (lam - lam00) : ℝ) : ℂ)) := by
            rw [hγ₂_unit, one_mul, ← Complex.exp_add]
            congr 1; push_cast; ring
  obtain ⟨a₁, ha₁⟩ :=
    (int_even_or_odd_of_unit_signs _ _ _ (hs_pm lam01 h01_mem).1 (hs_pm lam00 h00_mem).1
      (hσ_ratio lam01 h01_mem)).1 (by linarith)
  obtain ⟨b₁, hb₁⟩ :=
    (int_even_or_odd_of_unit_signs _ _ _ (hr_pm lam01 h01_mem).1 (hr_pm lam00 h00_mem).1
      (hρ_ratio lam01 h01_mem)).2 (by linarith)
  obtain ⟨a₂, ha₂⟩ :=
    (int_even_or_odd_of_unit_signs _ _ _ (hs_pm lam10 h10_mem).1 (hs_pm lam00 h00_mem).1
      (hσ_ratio lam10 h10_mem)).2 (by linarith)
  obtain ⟨b₂, hb₂⟩ :=
    (int_even_or_odd_of_unit_signs _ _ _ (hr_pm lam10 h10_mem).1 (hr_pm lam00 h00_mem).1
      (hρ_ratio lam10 h10_mem)).1 (by linarith)
  have hcross_eq :
      (τ₁ * (lam01 - lam00)) * (τ₂ * (lam10 - lam00)) =
        (τ₂ * (lam01 - lam00)) * (τ₁ * (lam10 - lam00)) := by
    ring
  rw [ha₁, hb₂, hb₁, ha₂] at hcross_eq
  have hpi2_ne : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hparityR :
      (((2 * a₁) * (2 * b₂) : ℤ) : ℝ) = (((2 * b₁ + 1) * (2 * a₂ + 1) : ℤ) : ℝ) := by
    apply mul_left_cancel₀ hpi2_ne
    push_cast
    linarith
  have hparityZ : (2 * a₁) * (2 * b₂) = (2 * b₁ + 1) * (2 * a₂ + 1) :=
    Int.cast_injective hparityR
  have hlin : 2 * (2 * a₁ * b₂) = 2 * (2 * b₁ * a₂ + b₁ + a₂) + 1 := by
    linear_combination hparityZ
  omega

/-- **Unconditional monogamy of real-weighted PST** (Kay 2011; Coutinho–Godsil 2021):
for any weighted graph `G` with real entries (`∀ x y, (G.adj x y).im = 0`) and
no simple-spectrum assumption, if `u ≠ v`, `u ≠ w`, `IsPST G u v τ₁`, and
`IsPST G u w τ₂`, then `v = w`. -/
theorem isPST_monogamous_of_real (G : WeightedGraph V)
    (hreal : ∀ x y : V, (G.adj x y).im = 0)
    {u v w : V} {τ₁ τ₂ : ℝ}
    (huv : u ≠ v) (huw : u ≠ w)
    (hpst1 : IsPST G u v τ₁) (hpst2 : IsPST G u w τ₂) :
    v = w := by
  have hsymm : G.adj.IsSymm := by
    ext x y
    rw [Matrix.transpose_apply]
    have hh := G.herm.apply y x
    have hconj : star (G.adj x y) = G.adj x y := by
      apply Complex.ext
      · simp
      · simp [hreal x y]
    exact hh.symm.trans hconj
  exact isPST_monogamous_of_isSymm G hsymm huv huw hpst1 hpst2

end Monogamy

/-! ## 2. Explicit finite counterexamples to monogamy for real PGST, FR, and Peak ST -/

section Counterexamples

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Real-weighted single edge `K₂(c)` on `Fin 2` with coupling weight `c : ℝ`. -/
def weightedK2 (c : ℝ) : WeightedGraph (Fin 2) where
  adj := !![0, (c : ℂ); (c : ℂ), 0]
  herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  loopless := by
    intro v; fin_cases v <;> simp

theorem weightedK2_adj_real (c : ℝ) (x y : Fin 2) : ((weightedK2 c).adj x y).im = 0 := by
  fin_cases x <;> fin_cases y <;> simp [weightedK2]

private def had2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]

private theorem had2_mul_half : had2 * ((1 / 2 : ℂ) • had2) = 1 := by
  unfold had2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem had2_isUnit : IsUnit had2 := by
  refine ⟨⟨had2, (1 / 2 : ℂ) • had2, had2_mul_half, ?_⟩, rfl⟩
  unfold had2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem had2_inv : had2⁻¹ = (1 / 2 : ℂ) • had2 :=
  Matrix.inv_eq_right_inv had2_mul_half

private theorem diag_fin_two (a b : ℂ) :
    Matrix.diagonal ![a, b] = !![a, 0; 0, b] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal, Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem half_smul_had2 :
    ((1 / 2 : ℂ) • had2) = !![(1 : ℂ) / 2, 1 / 2; 1 / 2, -(1 / 2)] := by
  unfold had2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Closed-form propagator of `K₂(c)` at time `t`:
`U(t) = !![cos(ct), -i sin(ct); -i sin(ct), cos(ct)]`. -/
theorem weightedK2_evolve (c t : ℝ) :
    (weightedK2 c).evolve t =
      !![(Real.cos (c * t) : ℂ), -Complex.I * (Real.sin (c * t) : ℂ);
         -Complex.I * (Real.sin (c * t) : ℂ), (Real.cos (c * t) : ℂ)] := by
  set s : ℂ := -(Complex.I * ((c * t : ℝ) : ℂ))
  have hsmul : -(Complex.I * (t : ℂ)) • (weightedK2 c).adj =
      had2 * Matrix.diagonal ![s, -s] * had2⁻¹ := by
    rw [had2_inv, diag_fin_two, half_smul_had2]
    unfold weightedK2 had2
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      ring
  unfold WeightedGraph.evolve
  rw [hsmul, Matrix.exp_conj _ _ had2_isUnit, Matrix.exp_diagonal]
  have hdiag : (fun k => NormedSpace.exp (![s, -s] k)) =
      (![Complex.exp s, Complex.exp (-s)] : Fin 2 → ℂ) := by
    funext k; fin_cases k <;> simp [Complex.exp_eq_exp_ℂ]
  rw [Pi.exp_def, hdiag, had2_inv, diag_fin_two, half_smul_had2]
  have hexp_pos : Complex.exp s = (Real.cos (c * t) : ℂ) - Complex.I * (Real.sin (c * t) : ℂ) := by
    have hs_eq : s = ((-(c * t) : ℝ) : ℂ) * Complex.I := by simp [s]; ring
    rw [hs_eq, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hexp_neg : Complex.exp (-s) = (Real.cos (c * t) : ℂ) + Complex.I * (Real.sin (c * t) : ℂ) := by
    have hs_eq : -s = ((c * t : ℝ) : ℂ) * Complex.I := by simp [s]; ring
    rw [hs_eq, Complex.exp_ofReal_mul_I]
    push_cast; ring
  unfold had2
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two, hexp_pos, hexp_neg]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

@[simp] theorem weightedK2_evolve_00 (c t : ℝ) :
    (weightedK2 c).evolve t 0 0 = (Real.cos (c * t) : ℂ) := by
  rw [weightedK2_evolve]; rfl

@[simp] theorem weightedK2_evolve_01 (c t : ℝ) :
    (weightedK2 c).evolve t 0 1 = -Complex.I * (Real.sin (c * t) : ℂ) := by
  rw [weightedK2_evolve]; rfl

@[simp] theorem weightedK2_evolve_10 (c t : ℝ) :
    (weightedK2 c).evolve t 1 0 = -Complex.I * (Real.sin (c * t) : ℂ) := by
  rw [weightedK2_evolve]; rfl

@[simp] theorem weightedK2_evolve_11 (c t : ℝ) :
    (weightedK2 c).evolve t 1 1 = (Real.cos (c * t) : ℂ) := by
  rw [weightedK2_evolve]; rfl

/-! ### 2a. Real PGST is not monogamous: `K₂(1) □ K₂(√2)` -/

/-- The 4-vertex real-weighted rectangle `K₂(1) □ K₂(√2)` on `Fin 2 × Fin 2`. -/
noncomputable def K2_1_box_K2_sqrt2 : WeightedGraph (Fin 2 × Fin 2) :=
  (weightedK2 1).cartesianProduct (weightedK2 (Real.sqrt 2))

theorem K2_1_box_K2_sqrt2_adj_real (p q : Fin 2 × Fin 2) :
    (K2_1_box_K2_sqrt2.adj p q).im = 0 := by
  simp only [K2_1_box_K2_sqrt2, WeightedGraph.cartesianProduct_adj, Complex.add_im]
  split_ifs <;> simp [weightedK2_adj_real]

private theorem approx_by_two_sqrt2_and_two (target δ : ℝ) (hδ : 0 < δ) :
    ∃ m n : ℤ, |(m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 - target| < δ := by
  have hirr : Irrational ((2 * Real.sqrt 2) / 2) := by
    have heq : (2 * Real.sqrt 2) / 2 = Real.sqrt 2 := by ring
    rw [heq]
    exact irrational_sqrt_two
  have hdense : Dense (AddSubgroup.closure ({2 * Real.sqrt 2, 2} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hirr
  obtain ⟨z, hz_Ioo, hz_mem⟩ :=
    mem_closure_iff.mp (hdense target) (Set.Ioo (target - δ) (target + δ))
      isOpen_Ioo ⟨by linarith, by linarith⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair] at hz_mem
  obtain ⟨m, n, hmn⟩ := hz_mem
  refine ⟨m, n, ?_⟩
  have hz_eq : (m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 = z := by
    simpa [zsmul_eq_mul] using hmn
  rw [hz_eq, abs_lt]
  exact ⟨by linarith [hz_Ioo.1], by linarith [hz_Ioo.2]⟩

private theorem abs_sin_odd_half_pi (m : ℤ) :
    |Real.sin (((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2))| = 1 := by
  have harg : ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2) =
      Real.pi / 2 + (m : ℝ) * Real.pi := by push_cast; ring
  rw [harg, Real.sin_add_int_mul_pi, Real.sin_pi_div_two, abs_mul]
  have h1 : |(-1 : ℝ) ^ m| = 1 := by
    rw [abs_zpow, abs_neg, abs_one, one_zpow]
  rw [h1, abs_one, mul_one]

private theorem abs_abs_cos_sub_one_lt {x ε : ℝ} (hε : 0 < ε)
    (hx : |x| < min (ε / 2) 1) : |(|Real.cos x| - 1)| < ε := by
  have hx1 : |x| < 1 := lt_of_lt_of_le hx (min_le_right _ _)
  have hx_eps : |x| < ε / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  -- `1 - cos x = 2 sin²(x / 2) ≤ 2 (|x| / 2)² ≤ |x|` for `|x| < 1`, and `cos x > 0`.
  have h1_sub_cos : 1 - Real.cos x ≤ |x| := by
    have hid : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      have h2 : 2 * (x / 2) = x := by ring
      rw [h2] at h
      have hsq := Real.sin_sq (x / 2)
      linarith
    have hsin : |Real.sin (x / 2)| ≤ |x| / 2 := by
      have h := Real.abs_sin_le_abs (x := x / 2)
      rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    have hsq_le : Real.sin (x / 2) ^ 2 ≤ (|x| / 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    nlinarith [abs_nonneg x]
  have hcos_pos : 0 < Real.cos x := by linarith
  rw [abs_of_pos hcos_pos, abs_lt]
  exact ⟨by linarith, by linarith [Real.cos_le_one x]⟩

/-- **Real PGST is NOT monogamous**: on the real-weighted 4-vertex graph
`K₂(1) □ K₂(√2)`, vertex `(0, 0)` simultaneously exhibits `IsPGST` to all three
other vertices `(1, 0)`, `(0, 1)`, and `(1, 1)`. -/
theorem pgst_non_monogamous_K2_sqrt2 :
    (∀ p q : Fin 2 × Fin 2, (K2_1_box_K2_sqrt2.adj p q).im = 0) ∧
    IsPGST K2_1_box_K2_sqrt2 (0, 0) (1, 0) ∧
    IsPGST K2_1_box_K2_sqrt2 (0, 0) (0, 1) ∧
    IsPGST K2_1_box_K2_sqrt2 (0, 0) (1, 1) := by
  refine ⟨K2_1_box_K2_sqrt2_adj_real, ?_, ?_, ?_⟩
  · -- (0, 0) ⇝ (1, 0)
    intro ε hε
    set δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
    have hpi2 : 0 < Real.pi / 2 := by positivity
    obtain ⟨m, n, hmn⟩ :=
      approx_by_two_sqrt2_and_two (-Real.sqrt 2) (δ / (Real.pi / 2)) (div_pos hδ hpi2)
    set τ : ℝ := ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2)
    refine ⟨τ, ?_⟩
    rw [K2_1_box_K2_sqrt2, WeightedGraph.evolve_cartesianProduct_apply,
      weightedK2_evolve_01, weightedK2_evolve_00]
    simp only [one_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sin_odd_half_pi m, one_mul]
    set s : ℝ := ((m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 + Real.sqrt 2) * (Real.pi / 2)
    have harg : Real.sqrt 2 * τ = s + ((-n : ℤ) : ℝ) * Real.pi := by
      simp only [τ, s]; push_cast; ring
    have hcos_eq : |Real.cos (Real.sqrt 2 * τ)| = |Real.cos s| := by
      rw [harg, Real.cos_add_int_mul_pi, abs_mul]
      have h1 : |(-1 : ℝ) ^ (-n)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h1, one_mul]
    rw [hcos_eq]
    apply abs_abs_cos_sub_one_lt hε
    have hs_abs : |s| = |(m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 - (-Real.sqrt 2)| * (Real.pi / 2) := by
      simp only [s, sub_neg_eq_add, abs_mul, abs_of_pos hpi2]
    rw [hs_abs]
    exact (lt_div_iff₀ hpi2).mp hmn
  · -- (0, 0) ⇝ (0, 1)
    intro ε hε
    set δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
    have hc_pos : 0 < Real.pi / (2 * Real.sqrt 2) := by positivity
    obtain ⟨m, n, hmn⟩ :=
      approx_by_two_sqrt2_and_two (-1) (δ / (Real.pi / (2 * Real.sqrt 2))) (div_pos hδ hc_pos)
    set τ : ℝ := ((2 * n + 1 : ℤ) : ℝ) * (Real.pi / (2 * Real.sqrt 2))
    refine ⟨τ, ?_⟩
    rw [K2_1_box_K2_sqrt2, WeightedGraph.evolve_cartesianProduct_apply,
      weightedK2_evolve_00, weightedK2_evolve_01]
    simp only [one_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    have hs2_tau : Real.sqrt 2 * τ = ((2 * n + 1 : ℤ) : ℝ) * (Real.pi / 2) := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [τ]; field_simp
    rw [hs2_tau, abs_sin_odd_half_pi n, mul_one]
    set s : ℝ := ((m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 + 1) * (Real.pi / (2 * Real.sqrt 2))
    have harg : τ = s + ((-m : ℤ) : ℝ) * Real.pi := by
      have hs2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      simp only [τ, s]; push_cast; field_simp; ring
    have hcos_eq : |Real.cos τ| = |Real.cos s| := by
      rw [harg, Real.cos_add_int_mul_pi, abs_mul]
      have h1 : |(-1 : ℝ) ^ (-m)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h1, one_mul]
    rw [hcos_eq]
    apply abs_abs_cos_sub_one_lt hε
    have hs_abs :
        |s| = |(m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 - (-1)| *
          (Real.pi / (2 * Real.sqrt 2)) := by
      simp only [s, sub_neg_eq_add, abs_mul, abs_of_pos hc_pos]
    rw [hs_abs]
    have hlt := (lt_div_iff₀ hc_pos).mp hmn
    exact hlt
  · -- (0, 0) ⇝ (1, 1)
    intro ε hε
    set δ := min (ε / 2) 1
    have hδ : 0 < δ := lt_min (by linarith) zero_lt_one
    have hpi2 : 0 < Real.pi / 2 := by positivity
    obtain ⟨m, n, hmn⟩ :=
      approx_by_two_sqrt2_and_two (1 - Real.sqrt 2) (δ / (Real.pi / 2)) (div_pos hδ hpi2)
    set τ : ℝ := ((2 * m + 1 : ℤ) : ℝ) * (Real.pi / 2)
    refine ⟨τ, ?_⟩
    rw [K2_1_box_K2_sqrt2, WeightedGraph.evolve_cartesianProduct_apply,
      weightedK2_evolve_01, weightedK2_evolve_01]
    simp only [one_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sin_odd_half_pi m, one_mul]
    set s : ℝ := ((m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 - (1 - Real.sqrt 2)) * (Real.pi / 2)
    have harg : Real.sqrt 2 * τ = (s + Real.pi / 2) + ((-n : ℤ) : ℝ) * Real.pi := by
      simp only [τ, s]; push_cast; ring
    have hsin_eq : |Real.sin (Real.sqrt 2 * τ)| = |Real.cos s| := by
      rw [harg, Real.sin_add_int_mul_pi, Real.sin_add_pi_div_two, abs_mul]
      have h1 : |(-1 : ℝ) ^ (-n)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h1, one_mul]
    rw [hsin_eq]
    apply abs_abs_cos_sub_one_lt hε
    have hs_abs :
        |s| = |(m : ℝ) * (2 * Real.sqrt 2) + (n : ℝ) * 2 - (1 - Real.sqrt 2)| * (Real.pi / 2) := by
      simp only [s, abs_mul, abs_of_pos hpi2]
    rw [hs_abs]
    exact (lt_div_iff₀ hpi2).mp hmn

/-! ### 2b. Real Fractional Revival is not monogamous: `K₂(3) □ K₂(4)` -/

/-- The 4-vertex integer-weighted rectangle `K₂(3) □ K₂(4)` on `Fin 2 × Fin 2`. -/
def K2_3_box_K2_4 : WeightedGraph (Fin 2 × Fin 2) :=
  (weightedK2 3).cartesianProduct (weightedK2 4)

theorem K2_3_box_K2_4_adj_real (p q : Fin 2 × Fin 2) :
    (K2_3_box_K2_4.adj p q).im = 0 := by
  simp only [K2_3_box_K2_4, WeightedGraph.cartesianProduct_adj, Complex.add_im]
  split_ifs <;> simp [weightedK2_adj_real]

/-- **Real Fractional Revival is NOT monogamous** (`arXiv:2004.01129`):
on the integer-weighted real graph `K₂(3) □ K₂(4)`, vertex `(0, 0)` has
nontrivial `IsFR` (`α ≠ 0 ∧ β ≠ 0`) with `(0, 1)` at `τ₁ = π / 3` and
nontrivial `IsFR` with `(1, 0)` at `τ₂ = π / 4`. -/
theorem fr_non_monogamous_K2_3_4 :
    (∀ p q : Fin 2 × Fin 2, (K2_3_box_K2_4.adj p q).im = 0) ∧
    (∃ α₁ β₁ : ℂ, α₁ ≠ 0 ∧ β₁ ≠ 0 ∧ IsFR K2_3_box_K2_4 (0, 0) (0, 1) (Real.pi / 3) α₁ β₁) ∧
    (∃ α₂ β₂ : ℂ, α₂ ≠ 0 ∧ β₂ ≠ 0 ∧ IsFR K2_3_box_K2_4 (0, 0) (1, 0) (Real.pi / 4) α₂ β₂) := by
  refine ⟨K2_3_box_K2_4_adj_real, ?_, ?_⟩
  · -- τ₁ = π / 3: FR between (0, 0) and (0, 1)
    have h3 : (3 : ℝ) * (Real.pi / 3) = Real.pi := by ring
    have h4 : (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
    have hcos4 : Real.cos (4 * (Real.pi / 3)) = -1 / 2 := by
      rw [h4, Real.cos_add_pi, Real.cos_pi_div_three]; ring
    have hsin4 : Real.sin (4 * (Real.pi / 3)) = -(Real.sqrt 3 / 2) := by
      rw [h4, Real.sin_add_pi, Real.sin_pi_div_three]
    refine ⟨(1 / 2 : ℂ), -Complex.I * ((Real.sqrt 3 / 2 : ℝ) : ℂ),
      by norm_num, ?_, ?_⟩
    · apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      rw [Complex.ofReal_ne_zero]
      positivity
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_mul, Complex.normSq_neg, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
        have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        have hhalf : Complex.normSq (1 / 2 : ℂ) = 1 / 4 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.normSq_ofReal]
          norm_num
        rw [hhalf]
        nlinarith [hs3]
      · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
          weightedK2_evolve_00, weightedK2_evolve_00, h3, Real.cos_pi, hcos4]
        push_cast; ring
      · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
          weightedK2_evolve_00, weightedK2_evolve_10, h3, Real.cos_pi, hsin4]
        push_cast; ring
      · rintro ⟨a, b⟩ h00 h01
        fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *
        · exact absurd rfl h00
        · exact absurd rfl h01
        · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
            weightedK2_evolve_10, h3, Real.sin_pi]
          simp
        · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
            weightedK2_evolve_10, h3, Real.sin_pi]
          simp
  · -- τ₂ = π / 4: FR between (0, 0) and (1, 0)
    have h4 : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
    have h3 : (3 : ℝ) * (Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
    have hcos3 : Real.cos (3 * (Real.pi / 4)) = -(Real.sqrt 2 / 2) := by
      rw [h3, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsin3 : Real.sin (3 * (Real.pi / 4)) = Real.sqrt 2 / 2 := by
      rw [h3, Real.sin_pi_sub, Real.sin_pi_div_four]
    refine ⟨((Real.sqrt 2 / 2 : ℝ) : ℂ), Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ),
      ?_, ?_, ?_⟩
    · rw [Complex.ofReal_ne_zero]; positivity
    · apply mul_ne_zero Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]; positivity
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_mul, Complex.normSq_I, one_mul, Complex.normSq_ofReal]
        have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        nlinarith [hs2]
      · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
          weightedK2_evolve_00, weightedK2_evolve_00, h4, Real.cos_pi, hcos3]
        push_cast; ring
      · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
          weightedK2_evolve_10, weightedK2_evolve_00, h4, Real.cos_pi, hsin3]
        push_cast; ring
      · rintro ⟨a, b⟩ h00 h10
        fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at *
        · exact absurd rfl h00
        · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
            weightedK2_evolve_10 4, h4, Real.sin_pi]
          simp
        · exact absurd rfl h10
        · rw [K2_3_box_K2_4, WeightedGraph.evolve_cartesianProduct_apply,
            weightedK2_evolve_10 4, h4, Real.sin_pi]
          simp

end Counterexamples

/-! ## 3. All-ones exponential, `K_n` Peak ST non-monogamy, and graph complementation -/

section ComplementationAndComplete

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The all-ones matrix `J : Matrix V V ℂ` with `(J)_{u,v} = 1` everywhere. -/
def allOnesMatrix (V : Type u) : Matrix V V ℂ :=
  Matrix.of fun _ _ => (1 : ℂ)

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem allOnesMatrix_apply (u v : V) : allOnesMatrix V u v = 1 :=
  rfl

omit [DecidableEq V] in
theorem allOnesMatrix_mul_self :
    allOnesMatrix V * allOnesMatrix V = (Fintype.card V : ℂ) • allOnesMatrix V := by
  ext u v
  simp [Matrix.mul_apply, allOnesMatrix]

/-- Closed-form matrix exponential of `s • J` on a nonempty finite vertex set `V`:
`exp(s • J) = 1 + ((exp(s · |V|) - 1) / |V|) • J`. -/
theorem exp_smul_allOnesMatrix [Nonempty V] (s : ℂ) :
    NormedSpace.exp (s • allOnesMatrix V) =
      (1 : Matrix V V ℂ) +
        ((Complex.exp (s * (Fintype.card V : ℂ)) - 1) / (Fintype.card V : ℂ)) •
          allOnesMatrix V := by
  set nC : ℂ := (Fintype.card V : ℂ) with hnC_def
  have hn_pos : 0 < Fintype.card V := Fintype.card_pos
  have hn_ne : nC ≠ 0 := by rw [hnC_def]; exact Nat.cast_ne_zero.mpr hn_pos.ne'
  set PJ : Matrix V V ℂ := nC⁻¹ • allOnesMatrix V
  have hPJ_idem : PJ * PJ = PJ := by
    simp only [PJ, Matrix.smul_mul, Matrix.mul_smul, allOnesMatrix_mul_self, smul_smul, ← hnC_def]
    congr 1
    field_simp
  have hsJ : s • allOnesMatrix V = (s * nC) • PJ := by
    simp only [PJ, smul_smul]
    congr 1
    field_simp
  set z : ℂ := s * nC
  have hpow : ∀ k : ℕ, (z • PJ) ^ (k + 1) = (z ^ (k + 1)) • PJ := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (z • PJ), ih, Matrix.smul_mul, Matrix.mul_smul, hPJ_idem,
        smul_smul, ← pow_succ z]
  have hM_series : HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (z • PJ) ^ k)
      (NormedSpace.exp (z • PJ)) := exp_series_hasSum_exp' _
  have hM_shift := (hasSum_nat_add_iff' 1).mpr hM_series
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, one_smul] at hM_shift
  have hz_series : HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • z ^ k)
      (NormedSpace.exp z) := exp_series_hasSum_exp' _
  have hz_shift := (hasSum_nat_add_iff' 1).mpr hz_series
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
    pow_zero, smul_eq_mul, one_mul] at hz_shift
  rw [← Complex.exp_eq_exp_ℂ] at hz_shift
  let ψ : ℂ →+ Matrix V V ℂ :=
    { toFun := fun c => c • PJ
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_smul a b PJ }
  have hψc : Continuous ψ := continuous_id.smul continuous_const
  have hz_mapped := hz_shift.map ψ hψc
  have hterm : (ψ ∘ fun k : ℕ => (Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) =
      fun k : ℕ => (Nat.factorial (k + 1) : ℂ)⁻¹ • (z • PJ) ^ (k + 1) := by
    funext k
    change ((Nat.factorial (k + 1) : ℂ)⁻¹ * z ^ (k + 1)) • PJ = _
    rw [hpow k]
    simp only [PJ, smul_smul, mul_assoc]
  rw [hterm] at hz_mapped
  have hexp_sub : NormedSpace.exp (z • PJ) - 1 = (Complex.exp z - 1) • PJ :=
    hM_shift.unique hz_mapped
  rw [hsJ]
  have hexp_PJ : NormedSpace.exp (z • PJ) = 1 + (Complex.exp z - 1) • PJ := by
    calc NormedSpace.exp (z • PJ) = 1 + (NormedSpace.exp (z • PJ) - 1) := by abel
      _ = 1 + (Complex.exp z - 1) • PJ := by rw [hexp_sub]
  rw [hexp_PJ]
  simp only [PJ, smul_smul, div_eq_mul_inv]

/-- Adjacency matrix of the complement `Xᶜ` of a simple graph `X`:
`(Xᶜ).toWeighted.adj = J - 1 - X.toWeighted.adj`. -/
theorem complement_toWeighted_adj (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj] :
    (SimpleGraph.toWeighted (Xᶜ)).adj =
      allOnesMatrix V - (1 : Matrix V V ℂ) - (SimpleGraph.toWeighted X).adj := by
  ext u v
  simp only [SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, allOnesMatrix_apply, Matrix.one_apply, _root_.SimpleGraph.compl_adj]
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hadj : X.Adj u v <;> simp [huv, hadj]

/-- For a `k`-regular simple graph `X`, the adjacency matrix commutes with `J`
and acts on `J` by scalar multiplication by `k`. -/
theorem regular_toWeighted_mul_allOnesMatrix (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k) :
    (SimpleGraph.toWeighted X).adj * allOnesMatrix V = (k : ℂ) • allOnesMatrix V ∧
      allOnesMatrix V * (SimpleGraph.toWeighted X).adj = (k : ℂ) • allOnesMatrix V := by
  have hisReg := SimpleGraph.toWeighted_isRegular X k hreg
  have hsymm : (SimpleGraph.toWeighted X).adj.IsSymm := by
    ext a b
    simp [SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply, _root_.SimpleGraph.adj_comm]
  constructor
  · ext u v
    rw [Matrix.mul_apply]
    simp only [allOnesMatrix_apply, mul_one, Matrix.smul_apply, smul_eq_mul]
    exact hisReg u
  · ext u v
    rw [Matrix.mul_apply]
    simp only [allOnesMatrix_apply, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
    have hcol : ∑ w : V, (SimpleGraph.toWeighted X).adj w v =
        ∑ w : V, (SimpleGraph.toWeighted X).adj v w := by
      refine Finset.sum_congr rfl (fun w _ => ?_)
      have h := congrFun (congrFun hsymm v) w
      simpa using h
    rw [hcol]
    exact hisReg v

/-- Action of `allOnesMatrix V` against the propagator `(X.toWeighted).evolve s`
of a `k`-regular simple graph `X`: `J * evolve s = exp(-i k s) • J`. -/
theorem allOnesMatrix_mul_evolve_regular (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k) (s : ℝ) :
    allOnesMatrix V * (SimpleGraph.toWeighted X).evolve s =
      Complex.exp (-(Complex.I * (s : ℂ)) * (k : ℂ)) • allOnesMatrix V := by
  set A := (SimpleGraph.toWeighted X).adj
  set c : ℂ := -(Complex.I * (s : ℂ))
  have hJA := (regular_toWeighted_mul_allOnesMatrix X k hreg).2
  have hpow : ∀ m : ℕ, allOnesMatrix V * (c • A) ^ m = ((c * (k : ℂ)) ^ m) • allOnesMatrix V := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      rw [pow_succ (c • A), ← Matrix.mul_assoc, ih, Matrix.smul_mul, Matrix.mul_smul,
        hJA, smul_smul, smul_smul, pow_succ (c * (k : ℂ))]
      congr 1; ring
  let φ : Matrix V V ℂ →+ Matrix V V ℂ :=
    { toFun := fun M => allOnesMatrix V * M
      map_zero' := Matrix.mul_zero _
      map_add' := fun M N => Matrix.mul_add _ M N }
  have hφc : Continuous φ := Continuous.matrix_mul continuous_const continuous_id
  have hA_raw : HasSum (fun m : ℕ => (Nat.factorial m : ℂ)⁻¹ • (c • A) ^ m)
      (NormedSpace.exp (c • A)) := exp_series_hasSum_exp' _
  have hA_sum := hA_raw.map φ hφc
  let ψ : ℂ →+ Matrix V V ℂ :=
    { toFun := fun z => z • allOnesMatrix V
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_smul a b _ }
  have hψc : Continuous ψ := continuous_id.smul continuous_const
  have hc_raw : HasSum (fun m : ℕ => (Nat.factorial m : ℂ)⁻¹ • (c * (k : ℂ)) ^ m)
      (NormedSpace.exp (c * (k : ℂ))) := exp_series_hasSum_exp' _
  rw [← Complex.exp_eq_exp_ℂ] at hc_raw
  have hc_sum := hc_raw.map ψ hψc
  have hterm : (φ ∘ fun m : ℕ => (Nat.factorial m : ℂ)⁻¹ • (c • A) ^ m) =
      (ψ ∘ fun m : ℕ => (Nat.factorial m : ℂ)⁻¹ • (c * (k : ℂ)) ^ m) := by
    funext m
    show allOnesMatrix V * ((Nat.factorial m : ℂ)⁻¹ • (c • A) ^ m) =
      ((Nat.factorial m : ℂ)⁻¹ • (c * (k : ℂ)) ^ m) • allOnesMatrix V
    rw [Matrix.mul_smul, hpow m, smul_smul, smul_eq_mul]
  rw [hterm] at hA_sum
  exact hA_sum.unique hc_sum

/-- **Exact Graph Complementation Propagator Identity**
(`arXiv:2610.07673`, Prop 5.2): for any `k`-regular simple graph `X` on a nonempty
finite vertex type `V` (`n = Fintype.card V ≥ 1`),
`U_{Xᶜ}(t) = e^{it} U_X(-t) + (e^{i(k+1)t} (e^{-int} - 1) / n) • J`. -/
theorem complement_evolve_eq [Nonempty V] (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj]
    (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k) (t : ℝ) :
    (SimpleGraph.toWeighted (Xᶜ)).evolve t =
      Complex.exp (Complex.I * (t : ℂ)) • (SimpleGraph.toWeighted X).evolve (-t) +
        (Complex.exp (Complex.I * (((k : ℝ) + 1) * t : ℂ)) *
          (Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) - 1) /
          (Fintype.card V : ℂ)) • allOnesMatrix V := by
  set A := (SimpleGraph.toWeighted X).adj
  set J := allOnesMatrix V
  set s : ℂ := -(Complex.I * (t : ℂ))
  have hJA_pair := regular_toWeighted_mul_allOnesMatrix X k hreg
  have hcomm_JA : Commute J A := hJA_pair.2.trans hJA_pair.1.symm
  have hdecomp : s • (SimpleGraph.toWeighted (Xᶜ)).adj =
      ((-s) • (1 : Matrix V V ℂ) + s • J) + (-s) • A := by
    rw [complement_toWeighted_adj]
    ext a b
    simp [J, A]
    ring
  have hcomm1 : Commute ((-s) • (1 : Matrix V V ℂ)) (s • J) :=
    ((Commute.one_left J).smul_left (-s)).smul_right s
  have hcomm2 : Commute ((-s) • (1 : Matrix V V ℂ) + s • J) ((-s) • A) :=
    (((Commute.one_left A).smul_left (-s)).smul_right (-s)).add_left
      ((hcomm_JA.smul_left s).smul_right (-s))
  have hexp_id : NormedSpace.exp ((-s) • (1 : Matrix V V ℂ)) =
      Complex.exp (Complex.I * (t : ℂ)) • (1 : Matrix V V ℂ) := by
    have hneg_s : -s = Complex.I * (t : ℂ) := by simp [s]
    have hdiag : ((-s) • (1 : Matrix V V ℂ)) = Matrix.diagonal (fun _ : V => -s) := by
      ext a b
      by_cases hab : a = b <;> simp [hab]
    rw [hdiag, Matrix.exp_diagonal, Pi.exp_def, hneg_s, ← Complex.exp_eq_exp_ℂ]
    ext a b
    by_cases hab : a = b <;> simp [hab]
  have hev_neg : NormedSpace.exp ((-s) • A) = (SimpleGraph.toWeighted X).evolve (-t) := by
    unfold WeightedGraph.evolve
    congr 1
    have : -s = -(Complex.I * ((-t : ℝ) : ℂ)) := by simp [s]
    rw [this]
  conv_lhs => unfold WeightedGraph.evolve
  change NormedSpace.exp (s • (SimpleGraph.toWeighted (Xᶜ)).adj) = _
  rw [hdecomp, Matrix.exp_add_of_commute _ _ hcomm2,
    Matrix.exp_add_of_commute _ _ hcomm1,
    hexp_id, exp_smul_allOnesMatrix, hev_neg]
  rw [Matrix.smul_mul, Matrix.one_mul, smul_add, Matrix.add_mul,
    Matrix.smul_mul, Matrix.one_mul, smul_smul, Matrix.smul_mul]
  have hJ_ev := allOnesMatrix_mul_evolve_regular X k hreg (-t)
  rw [hJ_ev, smul_smul]
  have hexp_prod :
      Complex.exp (Complex.I * (t : ℂ)) *
          ((Complex.exp (s * (Fintype.card V : ℂ)) - 1) / (Fintype.card V : ℂ)) *
          Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * (k : ℂ)) =
        Complex.exp (Complex.I * (((k : ℝ) + 1) * t : ℂ)) *
          (Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) - 1) /
          (Fintype.card V : ℂ) := by
    have hs_arg : s * (Fintype.card V : ℂ) = -(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) := by
      simp [s]; ring
    have hexp_k :
        Complex.exp (Complex.I * (t : ℂ)) *
          Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * (k : ℂ)) =
          Complex.exp (Complex.I * (((k : ℝ) + 1) * t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hs_arg]
    calc Complex.exp (Complex.I * (t : ℂ)) *
          ((Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) - 1) /
              (Fintype.card V : ℂ)) *
            Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * (k : ℂ))
        = (Complex.exp (Complex.I * (t : ℂ)) *
            Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ)) * (k : ℂ))) *
          (Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) - 1) /
            (Fintype.card V : ℂ) := by ring
      _ = Complex.exp (Complex.I * (((k : ℝ) + 1) * t : ℂ)) *
          (Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) - 1) /
            (Fintype.card V : ℂ) := by rw [hexp_k]
  rw [hexp_prod]

/-- **Sharp complement amplitude difference bound**
(`arXiv:2610.07673`, Thm 6.4): for a `k`-regular simple graph `X` on `n = |V| ≥ 1`
vertices,
`|‖U_{Xᶜ}(t)_{u,v}‖ - ‖U_X(t)_{u,v}‖| ≤ ‖1 - exp(-i n t)‖ / n`. -/
theorem abs_norm_complement_evolve_sub_le [Nonempty V] (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj]
    (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k) (t : ℝ) (u v : V) :
    |‖(SimpleGraph.toWeighted (Xᶜ)).evolve t u v‖ - ‖(SimpleGraph.toWeighted X).evolve t u v‖| ≤
      ‖1 - Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)))‖ /
        (Fintype.card V : ℝ) := by
  have hsymm : (SimpleGraph.toWeighted X).adj.IsSymm := by
    ext a b
    simp [SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply, _root_.SimpleGraph.adj_comm]
  have hnorm_neg :
      ‖(SimpleGraph.toWeighted X).evolve (-t) u v‖ =
        ‖(SimpleGraph.toWeighted X).evolve t u v‖ := by
    have hc := congrFun (congrFun ((SimpleGraph.toWeighted X).evolve_conjTranspose t) u) v
    rw [Matrix.conjTranspose_apply] at hc
    rw [← hc, norm_star, PST.evolve_symm_of_adjSymm _ hsymm t u v]
  have hexp_t_norm : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm_scaled :
      ‖Complex.exp (Complex.I * (t : ℂ)) * (SimpleGraph.toWeighted X).evolve (-t) u v‖ =
        ‖(SimpleGraph.toWeighted X).evolve t u v‖ := by
    rw [norm_mul, hexp_t_norm, one_mul, hnorm_neg]
  rw [← hnorm_scaled]
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  have hid := congrFun (congrFun (complement_evolve_eq X k hreg t) u) v
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, mul_one] at hid
  rw [hid, add_sub_cancel_left, norm_div, norm_mul]
  have hexp_k1_norm : ‖Complex.exp (Complex.I * (((k : ℝ) + 1) * t : ℂ))‖ = 1 := by
    have harg : Complex.I * (((k : ℝ) + 1) * t : ℂ) = ((((k : ℝ) + 1) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hcard_norm : ‖(Fintype.card V : ℂ)‖ = (Fintype.card V : ℝ) := Complex.norm_natCast _
  rw [hexp_k1_norm, one_mul, hcard_norm, norm_sub_rev]

/-- **Uniform `2 / n` asymptotic coincidence between `X` and `Xᶜ`**
(`arXiv:2610.07673`, Thm 6.4):
`|‖U_{Xᶜ}(t)_{u,v}‖ - ‖U_X(t)_{u,v}‖| ≤ 2 / |V|`. -/
theorem abs_norm_complement_evolve_sub_le_two_div_card [Nonempty V]
    (X : _root_.SimpleGraph V) [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj]
    (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k) (t : ℝ) (u v : V) :
    |‖(SimpleGraph.toWeighted (Xᶜ)).evolve t u v‖ - ‖(SimpleGraph.toWeighted X).evolve t u v‖| ≤
      2 / (Fintype.card V : ℝ) := by
  refine (abs_norm_complement_evolve_sub_le X k hreg t u v).trans ?_
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
  refine div_le_div_of_nonneg_right ?_ hn_pos.le
  have hexp_norm : ‖Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  calc ‖(1 : ℂ) - Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)))‖
      ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)))‖ :=
        norm_sub_le _ _
    _ = 2 := by rw [norm_one, hexp_norm]; norm_num

/-- **Exact amplitude coincidence at lattice times `t = 2π j / n`**
(`arXiv:2610.07673`, Cor 6.6): for any `k`-regular simple graph `X` on `n = |V| ≥ 1`
vertices and any integer `j : ℤ`, at `t = 2 * Real.pi * (j : ℝ) / n`,
`‖U_{Xᶜ}(t)_{u,v}‖ = ‖U_X(t)_{u,v}‖`. -/
theorem norm_complement_evolve_eq_at_lattice_time [Nonempty V]
    (X : _root_.SimpleGraph V) [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj]
    (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k)
    (j : ℤ) {t : ℝ} (ht : t = 2 * Real.pi * (j : ℝ) / (Fintype.card V : ℝ))
    (u v : V) :
    ‖(SimpleGraph.toWeighted (Xᶜ)).evolve t u v‖ =
      ‖(SimpleGraph.toWeighted X).evolve t u v‖ := by
  have hbound := abs_norm_complement_evolve_sub_le X k hreg t u v
  have hn_ne : (Fintype.card V : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hnC_ne : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast hn_ne
  have hexp_one : Complex.exp (-(Complex.I * (Fintype.card V : ℂ) * (t : ℂ))) = 1 := by
    have harg : -(Complex.I * (Fintype.card V : ℂ) * (t : ℂ)) =
        ((-j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [ht]
      push_cast
      field_simp
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp_one, sub_self, norm_zero, zero_div] at hbound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hbound)

/-! ### Real Peak ST is not monogamous: unweighted `K_n` (`n ≥ 3`) -/

/-- Unweighted complete graph `K_n` on `Fin n`, promoted to `WeightedGraph (Fin n)`. -/
noncomputable def completeWeightedGraph (n : ℕ) : WeightedGraph (Fin n) :=
  SimpleGraph.toWeighted (⊤ : _root_.SimpleGraph (Fin n))

theorem completeWeightedGraph_adj_real (n : ℕ) (u v : Fin n) :
    ((completeWeightedGraph n).adj u v).im = 0 := by
  simp only [completeWeightedGraph, SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

theorem completeWeightedGraph_adj_eq (n : ℕ) :
    (completeWeightedGraph n).adj = allOnesMatrix (Fin n) - 1 := by
  ext u v
  simp only [completeWeightedGraph, SimpleGraph.toWeighted, _root_.SimpleGraph.adjMatrix_apply,
    Matrix.sub_apply, allOnesMatrix_apply, Matrix.one_apply, _root_.SimpleGraph.top_adj]
  by_cases huv : u = v <;> simp [huv]

/-- Propagator of `K_n` (`n ≥ 1`) at off-diagonal vertex pairs `v ≠ u`:
`(K_n.evolve t) v u = e^{it} (e^{-int} - 1) / n`. -/
theorem completeWeightedGraph_evolve_offDiag {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) {u v : Fin n} (hvu : v ≠ u) :
    (completeWeightedGraph n).evolve t v u =
      Complex.exp (Complex.I * (t : ℂ)) *
        (Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))) - 1) / (n : ℂ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set X : _root_.SimpleGraph (Fin n) := ⊥
  have hcompl : (⊤ : _root_.SimpleGraph (Fin n)) = Xᶜ := compl_bot.symm
  have hX_reg : ∀ w : Fin n, (X.neighborFinset w).card = 0 := by
    intro w; simp [X]
  have hK_ev : (completeWeightedGraph n).evolve t = (SimpleGraph.toWeighted (Xᶜ)).evolve t := by
    have hK_adj : (completeWeightedGraph n).adj = (SimpleGraph.toWeighted (Xᶜ)).adj := by
      ext a b
      simp [completeWeightedGraph, X, SimpleGraph.toWeighted]
    unfold WeightedGraph.evolve
    rw [hK_adj]
  have hid := congrFun (congrFun (complement_evolve_eq X 0 hX_reg t) v) u
  have hX_evolve : (SimpleGraph.toWeighted X).evolve (-t) v u = 0 := by
    have hX_adj0 : (SimpleGraph.toWeighted X).adj = 0 := by
      ext a b; simp [X, SimpleGraph.toWeighted]
    unfold WeightedGraph.evolve
    rw [hX_adj0, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_ne hvu]
  rw [hK_ev, hid]
  simp [hX_evolve, Fintype.card_fin]

/-- Spectral bounding sum of `K_n` (`n ≥ 2`) at any off-diagonal pair `v ≠ u`:
`∑_{λ ∈ spec(K_n)} ‖(E_λ)_{v,u}‖ = 2 / n`, matching the peak amplitude attained
simultaneously for all `v ≠ u` at `τ = π / n`. -/
theorem completeWeightedGraph_boundingSum_eq {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n} (hvu : v ≠ u) :
    ∑ lam ∈ Finset.univ.image (completeWeightedGraph n).herm.eigenvalues,
      ‖eigenProjEntry (completeWeightedGraph n) lam v u‖ = 2 / (n : ℝ) := by
  classical
  set K := completeWeightedGraph n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hnC_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
  -- Lower bound `2 / n ≤ boundingSum` from `τ = π / n`:
  have hlow : 2 / (n : ℝ) ≤
      ∑ lam ∈ Finset.univ.image K.herm.eigenvalues, ‖eigenProjEntry K lam v u‖ := by
    have hatt : ‖K.evolve (Real.pi / (n : ℝ)) v u‖ = 2 / (n : ℝ) := by
      rw [completeWeightedGraph_evolve_offDiag hn1 (Real.pi / (n : ℝ)) hvu, norm_div, norm_mul]
      have hexp_t : ‖Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have harg : -(Complex.I * (n : ℂ) * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) =
          ((-Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp
      have hexp_pi : Complex.exp (((-Real.pi : ℝ) : ℂ) * Complex.I) = -1 := by
        rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
        push_cast; ring
      rw [hexp_t, one_mul, Complex.norm_natCast, harg, hexp_pi]
      norm_num
    rw [← hatt, PST.evolve_eq_projSum K (Real.pi / (n : ℝ)) v u]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun lam _ => ?_)
    rw [← eigenProjEntry_eq_local, norm_mul]
    have hexp : ‖Complex.exp (-(Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) * (lam : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [hexp, one_mul]
  -- Upper bound `boundingSum ≤ 2 / n` from explicit two-projector resolution `PJ` and `1 - PJ`:
  set PJ : Matrix (Fin n) (Fin n) ℂ := (n : ℂ)⁻¹ • allOnesMatrix (Fin n)
  set lam1 : ℝ := (n : ℝ) - 1
  set lam2 : ℝ := -1
  have hlam_ne : lam1 ≠ lam2 := by simp [lam1, lam2]; linarith
  have hAK_PJ : K.adj * PJ = (lam1 : ℂ) • PJ := by
    rw [show K.adj = allOnesMatrix (Fin n) - 1 from completeWeightedGraph_adj_eq n,
      Matrix.sub_mul, Matrix.one_mul]
    simp only [PJ, Matrix.mul_smul, allOnesMatrix_mul_self, Fintype.card_fin, smul_smul, ← sub_smul]
    congr 1
    simp only [lam1]
    push_cast
    field_simp
  have hAK_Q : K.adj * (1 - PJ) = (lam2 : ℂ) • (1 - PJ) := by
    rw [Matrix.mul_sub, Matrix.mul_one, hAK_PJ,
      show K.adj = allOnesMatrix (Fin n) - 1 from completeWeightedGraph_adj_eq n]
    ext a b
    simp only [PJ, lam1, lam2, Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply,
      Matrix.one_apply, smul_eq_mul, mul_one]
    push_cast
    field_simp
    by_cases hab : a = b <;> simp [hab]
  have hE_other : ∀ mu : ℝ, mu ≠ lam1 → mu ≠ lam2 → PST.eigenProj K mu = 0 := by
    intro mu h1 h2
    have hc1 : PST.eigenProj K mu * PJ = 0 := by
      have key : ((mu : ℂ) - (lam1 : ℂ)) • (PST.eigenProj K mu * PJ) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
          hAK_PJ, Matrix.mul_smul, sub_self]
      exact (smul_eq_zero.mp key).resolve_left
        (sub_ne_zero.mpr (fun h => h1 (Complex.ofReal_inj.mp h)))
    have hc2 : PST.eigenProj K mu * (1 - PJ) = 0 := by
      have key : ((mu : ℂ) - (lam2 : ℂ)) • (PST.eigenProj K mu * (1 - PJ)) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
          hAK_Q, Matrix.mul_smul, sub_self]
      exact (smul_eq_zero.mp key).resolve_left
        (sub_ne_zero.mpr (fun h => h2 (Complex.ofReal_inj.mp h)))
    calc PST.eigenProj K mu = PST.eigenProj K mu * (PJ + (1 - PJ)) := by simp
      _ = PST.eigenProj K mu * PJ + PST.eigenProj K mu * (1 - PJ) := Matrix.mul_add _ _ _
      _ = 0 := by rw [hc1, hc2, add_zero]
  have hE1_le : ‖eigenProjEntry K lam1 v u‖ ≤ 1 / (n : ℝ) := by
    have hc2 : PST.eigenProj K lam1 * (1 - PJ) = 0 := by
      have key : ((lam1 : ℂ) - (lam2 : ℂ)) • (PST.eigenProj K lam1 * (1 - PJ)) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
          hAK_Q, Matrix.mul_smul, sub_self]
      exact (smul_eq_zero.mp key).resolve_left
        (sub_ne_zero.mpr (fun h => hlam_ne (Complex.ofReal_inj.mp h)))
    have hE1_eq_PJ_or_0 : PST.eigenProj K lam1 = PJ := by
      -- Since `E_{lam1} = E_{lam1} * PJ` and `∑ E_mu = 1 = PJ + (1 - PJ)` with `E_{lam2} * PJ = 0`:
      have hE1 : PST.eigenProj K lam1 = PST.eigenProj K lam1 * PJ := by
        calc PST.eigenProj K lam1 = PST.eigenProj K lam1 * (PJ + (1 - PJ)) := by simp
          _ = PST.eigenProj K lam1 * PJ + PST.eigenProj K lam1 * (1 - PJ) := Matrix.mul_add _ _ _
          _ = PST.eigenProj K lam1 * PJ := by rw [hc2, add_zero]
      have hc2' : PST.eigenProj K lam2 * PJ = 0 := by
        have key : ((lam2 : ℂ) - (lam1 : ℂ)) • (PST.eigenProj K lam2 * PJ) = 0 := by
          rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
            hAK_PJ, Matrix.mul_smul, sub_self]
        exact (smul_eq_zero.mp key).resolve_left
          (sub_ne_zero.mpr (fun h => hlam_ne (Complex.ofReal_inj.mp h).symm))
      have hsumPJ : (∑ mu ∈ Finset.univ.image K.herm.eigenvalues, PST.eigenProj K mu) * PJ = PJ := by
        rw [PST.sum_eigenProj, Matrix.one_mul]
      rw [Finset.sum_mul] at hsumPJ
      by_cases hmem1 : lam1 ∈ Finset.univ.image K.herm.eigenvalues
      · rw [Finset.sum_eq_single lam1] at hsumPJ
        · exact hE1.trans hsumPJ
        · intro mu _ hne1
          by_cases hne2 : mu = lam2
          · rw [hne2, hc2']
          · rw [hE_other mu hne1 hne2, Matrix.zero_mul]
        · intro h; exact absurd hmem1 h
      · exfalso
        have hsum0 : ∑ mu ∈ Finset.univ.image K.herm.eigenvalues, PST.eigenProj K mu * PJ = 0 := by
          refine Finset.sum_eq_zero (fun mu hmu => ?_)
          have hne1 : mu ≠ lam1 := fun h => hmem1 (h ▸ hmu)
          by_cases hne2 : mu = lam2
          · rw [hne2, hc2']
          · rw [hE_other mu hne1 hne2, Matrix.zero_mul]
        rw [hsum0] at hsumPJ
        have h00 := congrFun (congrFun hsumPJ ⟨0, by omega⟩) ⟨0, by omega⟩
        simp [PJ] at h00
        exact hnC_ne h00.symm
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, hE1_eq_PJ_or_0]
    simp only [PJ, Matrix.smul_apply, allOnesMatrix_apply, smul_eq_mul, mul_one,
      norm_inv, Complex.norm_natCast, one_div]
    exact le_rfl
  have hE2_le : ‖eigenProjEntry K lam2 v u‖ ≤ 1 / (n : ℝ) := by
    have hc1 : PST.eigenProj K lam2 * PJ = 0 := by
      have key : ((lam2 : ℂ) - (lam1 : ℂ)) • (PST.eigenProj K lam2 * PJ) = 0 := by
        rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
          hAK_PJ, Matrix.mul_smul, sub_self]
      exact (smul_eq_zero.mp key).resolve_left
        (sub_ne_zero.mpr (fun h => hlam_ne (Complex.ofReal_inj.mp h).symm))
    have hE2_eq : PST.eigenProj K lam2 = 1 - PJ := by
      have hE2 : PST.eigenProj K lam2 = PST.eigenProj K lam2 * (1 - PJ) := by
        calc PST.eigenProj K lam2 = PST.eigenProj K lam2 * (PJ + (1 - PJ)) := by simp
          _ = PST.eigenProj K lam2 * PJ + PST.eigenProj K lam2 * (1 - PJ) := Matrix.mul_add _ _ _
          _ = PST.eigenProj K lam2 * (1 - PJ) := by rw [hc1, zero_add]
      have hc1' : PST.eigenProj K lam1 * (1 - PJ) = 0 := by
        have key : ((lam1 : ℂ) - (lam2 : ℂ)) • (PST.eigenProj K lam1 * (1 - PJ)) = 0 := by
          rw [sub_smul, ← Matrix.smul_mul, ← PST.eigenProj_mul_adj, Matrix.mul_assoc,
            hAK_Q, Matrix.mul_smul, sub_self]
        exact (smul_eq_zero.mp key).resolve_left
          (sub_ne_zero.mpr (fun h => hlam_ne (Complex.ofReal_inj.mp h)))
      have hsumQ : (∑ mu ∈ Finset.univ.image K.herm.eigenvalues, PST.eigenProj K mu) * (1 - PJ) =
          1 - PJ := by
        rw [PST.sum_eigenProj, Matrix.one_mul]
      rw [Finset.sum_mul] at hsumQ
      by_cases hmem2 : lam2 ∈ Finset.univ.image K.herm.eigenvalues
      · rw [Finset.sum_eq_single lam2] at hsumQ
        · exact hE2.trans hsumQ
        · intro mu _ hne2
          by_cases hne1 : mu = lam1
          · rw [hne1, hc1']
          · rw [hE_other mu hne1 hne2, Matrix.zero_mul]
        · intro h; exact absurd hmem2 h
      · exfalso
        have hsum0 : ∑ mu ∈ Finset.univ.image K.herm.eigenvalues, PST.eigenProj K mu * (1 - PJ) = 0 := by
          refine Finset.sum_eq_zero (fun mu hmu => ?_)
          have hne2 : mu ≠ lam2 := fun h => hmem2 (h ▸ hmu)
          by_cases hne1 : mu = lam1
          · rw [hne1, hc1']
          · rw [hE_other mu hne1 hne2, Matrix.zero_mul]
        rw [hsum0] at hsumQ
        have hvu_entry := congrFun (congrFun hsumQ v) u
        simp [PJ, Matrix.one_apply_ne hvu, hnC_ne] at hvu_entry
    rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply, hE2_eq]
    simp only [PJ, Matrix.sub_apply, Matrix.one_apply_ne hvu, Matrix.smul_apply,
      allOnesMatrix_apply, smul_eq_mul, mul_one, zero_sub, norm_neg,
      norm_inv, Complex.norm_natCast, one_div]
    exact le_rfl
  have hhigh :
      ∑ lam ∈ Finset.univ.image K.herm.eigenvalues, ‖eigenProjEntry K lam v u‖ ≤ 2 / (n : ℝ) := by
    calc ∑ lam ∈ Finset.univ.image K.herm.eigenvalues, ‖eigenProjEntry K lam v u‖
        = ∑ lam ∈ Finset.univ.image K.herm.eigenvalues ∩ {lam1, lam2},
            ‖eigenProjEntry K lam v u‖ := by
          symm
          refine Finset.sum_subset Finset.inter_subset_left (fun mu hmu hnot => ?_)
          have hnot12 : mu ∉ ({lam1, lam2} : Finset ℝ) :=
            fun hm => hnot (Finset.mem_inter.mpr ⟨hmu, hm⟩)
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot12
          rw [eigenProjEntry_eq_local, ← PST.eigenProj_apply,
            hE_other mu hnot12.1 hnot12.2, Matrix.zero_apply, norm_zero]
      _ ≤ ∑ lam ∈ ({lam1, lam2} : Finset ℝ), ‖eigenProjEntry K lam v u‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun _ _ _ => norm_nonneg _)
      _ = ‖eigenProjEntry K lam1 v u‖ + ‖eigenProjEntry K lam2 v u‖ :=
          Finset.sum_pair hlam_ne
      _ ≤ 1 / (n : ℝ) + 1 / (n : ℝ) := add_le_add hE1_le hE2_le
      _ = 2 / (n : ℝ) := by ring
  exact le_antisymm hhigh hlow

/-- Bounding-matrix entry of `K_n` (`n ≥ 2`) at distinct vertices: `M_{u,v} = 2 / n`. -/
theorem completeWeightedGraph_boundingMatrix_eq {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    boundingMatrix (completeWeightedGraph n) u v = 2 / (n : ℝ) :=
  completeWeightedGraph_boundingSum_eq hn huv

/-- Transition amplitude of `K_n` at `τ = π / n` between distinct vertices: `2 / n`. -/
theorem completeWeightedGraph_norm_evolve_pi_div {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    ‖(completeWeightedGraph n).evolve (Real.pi / (n : ℝ)) u v‖ = 2 / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hnC_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_ne
  rw [completeWeightedGraph_evolve_offDiag hn (Real.pi / (n : ℝ)) huv, norm_div, norm_mul]
  have hexp_t : ‖Complex.exp (Complex.I * ((Real.pi / (n : ℝ) : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have harg : -(Complex.I * (n : ℂ) * ((Real.pi / (n : ℝ) : ℝ) : ℂ)) =
      -((Real.pi : ℂ) * Complex.I) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, mul_assoc, mul_div_cancel₀ _ hnC_ne, mul_comm]
  rw [hexp_t, one_mul, Complex.norm_natCast, harg, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- **Peak state transfer on `K_n`** (`n ≥ 2`): every pair of distinct vertices attains its
bounding-matrix entry `2 / n` at time `π / n`. -/
theorem completeWeightedGraph_isPeakST {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} (huv : u ≠ v) :
    IsPeakST (completeWeightedGraph n) u v (Real.pi / (n : ℝ)) := by
  have hM := completeWeightedGraph_boundingMatrix_eq hn huv
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine ⟨by rw [hM]; positivity, ?_⟩
  rw [hM]
  exact completeWeightedGraph_norm_evolve_pi_div (by omega) huv

/-- **Real Peak ST is not monogamous**: on the real-weighted graph `K_n` with `n ≥ 3`, every
vertex `u` has peak state transfer to each of its `n - 1 ≥ 2` other vertices, all at the
common time `π / n`. -/
theorem peakST_non_monogamous_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    (∀ x y : Fin n, ((completeWeightedGraph n).adj x y).im = 0) ∧
      ∀ u v : Fin n, u ≠ v →
        IsPeakST (completeWeightedGraph n) u v (Real.pi / (n : ℝ)) :=
  ⟨completeWeightedGraph_adj_real n,
    fun _ _ huv => completeWeightedGraph_isPeakST (by omega) huv⟩

/-! ### Eigenvector decompositions, connected regular graphs, and complements -/

/-- Spectral projector entries read off from any decomposition of `e_v` into eigenvectors. -/
theorem eigenProjEntry_eq_sum_of_eigen_decomp (G : WeightedGraph V) {ι : Type*} (S : Finset ι)
    (μ : ι → ℝ) (y : ι → V → ℂ) {v : V}
    (hy : ∀ j ∈ S, G.adj *ᵥ y j = ((μ j : ℝ) : ℂ) • y j)
    (hsum : ∑ j ∈ S, y j = Pi.single v 1) (θ : ℝ) (u : V) :
    eigenProjEntry G θ u v = ∑ j ∈ S, if μ j = θ then y j u else 0 := by
  rw [eigenProjEntry_eq_mulVec_single, ← hsum, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  by_cases h : μ j = θ
  · rw [ite_eq_left h, ← h, eigenProj_mulVec_self G (hy j hj)]
  · rw [ite_eq_right h, eigenProj_mulVec_eq_zero_of_ne G (hy j hj) (Ne.symm h), Pi.zero_apply]

/-- The bounding matrix is dominated by the entrywise `ℓ¹` mass of any decomposition of
`e_v` into eigenvectors (eigenvalues may repeat). -/
theorem boundingMatrix_le_sum_of_eigen_decomp (G : WeightedGraph V) {ι : Type*} (S : Finset ι)
    (μ : ι → ℝ) (y : ι → V → ℂ) {v : V}
    (hy : ∀ j ∈ S, G.adj *ᵥ y j = ((μ j : ℝ) : ℂ) • y j)
    (hsum : ∑ j ∈ S, y j = Pi.single v 1) (u : V) :
    boundingMatrix G u v ≤ ∑ j ∈ S, ‖y j u‖ := by
  rw [boundingMatrix_apply]
  calc ∑ lam ∈ specFinset G, ‖eigenProjEntry G lam u v‖
      ≤ ∑ lam ∈ specFinset G, ∑ j ∈ S, (if μ j = lam then ‖y j u‖ else 0) := by
        refine Finset.sum_le_sum (fun lam _ => ?_)
        rw [eigenProjEntry_eq_sum_of_eigen_decomp G S μ y hy hsum lam u]
        refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun j _ => ?_)))
        split_ifs
        · rfl
        · exact norm_zero
    _ = ∑ j ∈ S, ∑ lam ∈ specFinset G, (if μ j = lam then ‖y j u‖ else 0) := Finset.sum_comm
    _ ≤ ∑ j ∈ S, ‖y j u‖ := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        rw [Finset.sum_ite_eq]
        split_ifs
        · exact le_rfl
        · exact norm_nonneg _

/-- The propagator acts on an eigenvector of `G.adj` by the scalar `e^{-itμ}`. -/
theorem evolve_mulVec_of_eigenvector (G : WeightedGraph V) {x : V → ℂ} {μ : ℂ}
    (h : G.adj *ᵥ x = μ • x) (t : ℝ) :
    G.evolve t *ᵥ x = Complex.exp (-(Complex.I * (t : ℂ)) * μ) • x := by
  unfold WeightedGraph.evolve
  exact BundlePSTCorollaries.exp_mulVec_eigen _ (by rw [Matrix.smul_mulVec, h, smul_smul])

private theorem const_of_neighbor_sum_eq (X : _root_.SimpleGraph V) [DecidableRel X.Adj]
    (hconn : X.Connected) (k : ℕ) (hreg : ∀ v : V, (X.neighborFinset v).card = k)
    (x : V → ℝ) (hx : ∀ i, ∑ j ∈ X.neighborFinset i, x j = (k : ℝ) * x i) (i j : V) :
    x i = x j := by
  have hlap : X.lapMatrix ℝ *ᵥ x = 0 := by
    funext i
    have hdeg : X.degree i = k := hreg i
    rw [_root_.SimpleGraph.lapMatrix_mulVec_apply, hx i, hdeg, sub_self, Pi.zero_apply]
  exact (_root_.SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable (G := X)).mp hlap i j
    (hconn.preconnected i j)

/-- On a connected `k`-regular simple graph the `k`-eigenspace is the line of constant
vectors, so `E_k e_v = (1 / n) 𝟙`. -/
theorem eigenProj_mulVec_single_of_connected_regular (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] (hconn : X.Connected) (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k) (v : V) :
    PST.eigenProj (SimpleGraph.toWeighted X) (k : ℝ) *ᵥ Pi.single v 1 =
      fun _ => (1 : ℂ) / (Fintype.card V : ℂ) := by
  obtain ⟨w, hw⟩ : ∃ w : V → ℂ,
      w = PST.eigenProj (SimpleGraph.toWeighted X) (k : ℝ) *ᵥ Pi.single v 1 := ⟨_, rfl⟩
  rw [← hw]
  have hAw : (SimpleGraph.toWeighted X).adj *ᵥ w = ((k : ℝ) : ℂ) • w := by
    rw [hw, Matrix.mulVec_mulVec, PST.adj_mul_eigenProj, Matrix.smul_mulVec]
  have hnbr : ∀ i : V, ∑ j ∈ X.neighborFinset i, w j = (k : ℂ) * w i := by
    intro i
    have h := congrFun hAw i
    change (X.adjMatrix ℂ *ᵥ w) i = _ at h
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_natCast] at h
    exact h
  have hre : ∀ i j, (w i).re = (w j).re :=
    const_of_neighbor_sum_eq X hconn k hreg (fun i => (w i).re) (fun i => by
      have h := congrArg Complex.re (hnbr i)
      rw [Complex.re_sum] at h
      rw [h]
      simp)
  have him : ∀ i j, (w i).im = (w j).im :=
    const_of_neighbor_sum_eq X hconn k hreg (fun i => (w i).im) (fun i => by
      have h := congrArg Complex.im (hnbr i)
      rw [Complex.im_sum] at h
      rw [h]
      simp)
  have hall : ∀ i j, w i = w j := fun i j => Complex.ext (hre i j) (him i j)
  have hone : (SimpleGraph.toWeighted X).adj *ᵥ (fun _ => (1 : ℂ)) =
      ((k : ℝ) : ℂ) • (fun _ => (1 : ℂ)) := by
    funext i
    change (X.adjMatrix ℂ *ᵥ fun _ => (1 : ℂ)) i = _
    rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const, hreg i, nsmul_eq_mul,
      Pi.smul_apply, smul_eq_mul, Complex.ofReal_natCast]
  have hE1 := eigenProj_mulVec_self (SimpleGraph.toWeighted X) hone
  have hsumw : ∑ i, w i = 1 := by
    have h1 : ∀ i, w i = star (PST.eigenProj (SimpleGraph.toWeighted X) (k : ℝ) v i) := by
      intro i
      rw [hw, Matrix.mulVec_single_one]
      exact PST.eigenProj_conjTranspose_apply (SimpleGraph.toWeighted X) (k : ℝ) v i
    simp_rw [h1]
    rw [← star_sum]
    have h2 := congrFun hE1 v
    simp only [Matrix.mulVec, dotProduct, mul_one] at h2
    rw [h2, star_one]
  funext u
  have hcard : (Fintype.card V : ℂ) * w u = 1 := by
    rw [← hsumw, Finset.sum_congr rfl (fun i _ => hall i u), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hne : (Fintype.card V : ℂ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcard
    exact zero_ne_one hcard
  exact eq_div_of_mul_eq hne (by rw [mul_comm]; exact hcard)

/-- On a connected `k`-regular simple graph on `n` vertices, `(E_k)_{u,v} = 1 / n`. -/
theorem eigenProjEntry_degree_of_connected_regular (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] (hconn : X.Connected) (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k) (u v : V) :
    eigenProjEntry (SimpleGraph.toWeighted X) (k : ℝ) u v = 1 / (Fintype.card V : ℂ) := by
  rw [eigenProjEntry_eq_mulVec_single,
    eigenProj_mulVec_single_of_connected_regular X hconn k hreg v]

/-- **Universal `2 / n` floor on connected regular graphs**: for distinct vertices of a
connected `k`-regular simple graph on `n` vertices, `2 / n ≤ M_{u,v}`.  The constant
eigenvector contributes `1 / n`, and completeness `∑_λ (E_λ)_{u,v} = 0` forces the remaining
projectors to contribute at least as much.  `K_n` attains the bound. -/
theorem regular_boundingMatrix_ge_two_div_card (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] (hconn : X.Connected) (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k) {u v : V} (huv : u ≠ v) :
    2 / (Fintype.card V : ℝ) ≤ boundingMatrix (SimpleGraph.toWeighted X) u v := by
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have : Nonempty V := hconn.nonempty
    exact_mod_cast Fintype.card_pos (α := V)
  have hEk := eigenProjEntry_degree_of_connected_regular X hconn k hreg u v
  have hnC : (1 : ℂ) / (Fintype.card V : ℂ) ≠ 0 :=
    div_ne_zero one_ne_zero (by exact_mod_cast hn_pos.ne')
  have hk_mem : (k : ℝ) ∈ specFinset (SimpleGraph.toWeighted X) := by
    by_contra hnot
    rw [eigenProjEntry_eq_zero_of_notMem_specFinset _ hnot] at hEk
    exact hnC hEk.symm
  have hsum0 := sum_specFinset_eigenProjEntry (SimpleGraph.toWeighted X) u v
  rw [Matrix.one_apply_ne huv, ← Finset.add_sum_erase _ _ hk_mem, hEk] at hsum0
  have hrest : ∑ lam ∈ (specFinset (SimpleGraph.toWeighted X)).erase (k : ℝ),
      eigenProjEntry (SimpleGraph.toWeighted X) lam u v = -(1 / (Fintype.card V : ℂ)) := by
    linear_combination hsum0
  have hnorm : ‖(1 : ℂ) / (Fintype.card V : ℂ)‖ = 1 / (Fintype.card V : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  have htri := norm_sum_le ((specFinset (SimpleGraph.toWeighted X)).erase (k : ℝ))
    (fun lam => eigenProjEntry (SimpleGraph.toWeighted X) lam u v)
  rw [hrest, norm_neg, hnorm] at htri
  rw [boundingMatrix_apply, ← Finset.add_sum_erase _ _ hk_mem, hEk, hnorm]
  have h2 : (2 : ℝ) / (Fintype.card V : ℝ) =
      1 / (Fintype.card V : ℝ) + 1 / (Fintype.card V : ℝ) := by ring
  linarith

/-- **Complementation never increases the bounding matrix of a connected regular graph**:
`M_{u,v}(Xᶜ) ≤ M_{u,v}(X)`.  Each `E_λ e_v` is an eigenvector of the complement (with
eigenvalue `n - 1 - k` at `λ = k` and `-1 - λ` otherwise), so the spectral resolution of `X`
is an eigenvector decomposition of `e_v` for `Xᶜ`. -/
theorem boundingMatrix_complement_le (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj] (hconn : X.Connected) (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k) (u v : V) :
    boundingMatrix (SimpleGraph.toWeighted (Xᶜ)) u v ≤
      boundingMatrix (SimpleGraph.toWeighted X) u v := by
  have hn_ne : (Fintype.card V : ℂ) ≠ 0 := by
    have : Nonempty V := hconn.nonempty
    exact_mod_cast (Fintype.card_pos (α := V)).ne'
  have hcancel : (Fintype.card V : ℂ) * (1 / (Fintype.card V : ℂ)) = 1 :=
    mul_one_div_cancel hn_ne
  let μ : ℝ → ℝ := fun lam =>
    if lam = (k : ℝ) then (Fintype.card V : ℝ) - 1 - (k : ℝ) else -1 - lam
  let y : ℝ → V → ℂ := fun lam =>
    PST.eigenProj (SimpleGraph.toWeighted X) lam *ᵥ Pi.single v 1
  have hy_def : ∀ lam, y lam =
      PST.eigenProj (SimpleGraph.toWeighted X) lam *ᵥ Pi.single v 1 := fun _ => rfl
  have hJA := regular_toWeighted_mul_allOnesMatrix X k hreg
  have hAc := complement_toWeighted_adj X
  have hAy : ∀ lam, (SimpleGraph.toWeighted X).adj *ᵥ y lam = (lam : ℂ) • y lam := by
    intro lam
    rw [hy_def, Matrix.mulVec_mulVec, PST.adj_mul_eigenProj, Matrix.smul_mulVec]
  have hy : ∀ lam ∈ specFinset (SimpleGraph.toWeighted X),
      (SimpleGraph.toWeighted (Xᶜ)).adj *ᵥ y lam = ((μ lam : ℝ) : ℂ) • y lam := by
    intro lam _
    by_cases hlam : lam = (k : ℝ)
    · have hyk : y lam = fun _ => (1 : ℂ) / (Fintype.card V : ℂ) := by
        rw [hy_def, hlam]
        exact eigenProj_mulVec_single_of_connected_regular X hconn k hreg v
      have hμ : μ lam = (Fintype.card V : ℝ) - 1 - (k : ℝ) := ite_eq_left hlam
      rw [hμ, hyk, hAc, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
      funext i
      have hJ : (allOnesMatrix V *ᵥ fun _ => (1 : ℂ) / (Fintype.card V : ℂ)) i = 1 := by
        change ∑ j, allOnesMatrix V i j * ((1 : ℂ) / (Fintype.card V : ℂ)) = 1
        simp only [allOnesMatrix_apply, one_mul, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
        exact hcancel
      have hA : ((SimpleGraph.toWeighted X).adj *ᵥ
          fun _ => (1 : ℂ) / (Fintype.card V : ℂ)) i =
            (k : ℂ) * (1 / (Fintype.card V : ℂ)) := by
        change (X.adjMatrix ℂ *ᵥ fun _ => (1 : ℂ) / (Fintype.card V : ℂ)) i = _
        rw [_root_.SimpleGraph.adjMatrix_mulVec_apply, Finset.sum_const, hreg i, nsmul_eq_mul]
      rw [Pi.sub_apply, Pi.sub_apply, hJ, hA, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (-1 : ℂ) * hcancel
    · have hμ : μ lam = -1 - lam := ite_eq_right hlam
      have hJE : allOnesMatrix V * PST.eigenProj (SimpleGraph.toWeighted X) lam = 0 := by
        have key : ((k : ℂ) - (lam : ℂ)) •
            (allOnesMatrix V * PST.eigenProj (SimpleGraph.toWeighted X) lam) = 0 := by
          rw [sub_smul, ← Matrix.smul_mul, ← hJA.2, Matrix.mul_assoc, PST.adj_mul_eigenProj,
            Matrix.mul_smul, sub_self]
        refine (smul_eq_zero.mp key).resolve_left (sub_ne_zero.mpr (fun h => hlam ?_))
        have h' : ((k : ℝ) : ℂ) = (lam : ℂ) := by rw [Complex.ofReal_natCast]; exact h
        exact (Complex.ofReal_injective h').symm
      have hJy : allOnesMatrix V *ᵥ y lam = 0 := by
        rw [hy_def, Matrix.mulVec_mulVec, hJE, Matrix.zero_mulVec]
      rw [hμ, hAc, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, hJy, hAy lam]
      funext i
      rw [Pi.sub_apply, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul]
      push_cast
      ring
  have hsum : ∑ lam ∈ specFinset (SimpleGraph.toWeighted X), y lam = Pi.single v 1 := by
    change ∑ lam ∈ Finset.univ.image (SimpleGraph.toWeighted X).herm.eigenvalues,
      PST.eigenProj (SimpleGraph.toWeighted X) lam *ᵥ Pi.single v 1 = Pi.single v 1
    rw [← Matrix.sum_mulVec, PST.sum_eigenProj, Matrix.one_mulVec]
  refine (boundingMatrix_le_sum_of_eigen_decomp _ _ μ y hy hsum u).trans (le_of_eq ?_)
  rw [boundingMatrix_apply]
  exact Finset.sum_congr rfl (fun lam _ =>
    congrArg norm (eigenProjEntry_eq_mulVec_single (SimpleGraph.toWeighted X) lam u v).symm)

/-- **Peak state transfer is inherited by the complement at lattice times**: on a connected
`k`-regular simple graph on `n` vertices, `IsPeakST X u v t` at `t = 2π j / n` implies
`IsPeakST Xᶜ u v t`, with the same bounding-matrix entry. -/
theorem isPeakST_complement_of_lattice_time (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj] (hconn : X.Connected) (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k)
    (j : ℤ) {t : ℝ} (ht : t = 2 * Real.pi * (j : ℝ) / (Fintype.card V : ℝ)) {u v : V}
    (h : IsPeakST (SimpleGraph.toWeighted X) u v t) :
    IsPeakST (SimpleGraph.toWeighted (Xᶜ)) u v t ∧
      boundingMatrix (SimpleGraph.toWeighted (Xᶜ)) u v =
        boundingMatrix (SimpleGraph.toWeighted X) u v := by
  have : Nonempty V := hconn.nonempty
  obtain ⟨hpos, heq⟩ := h
  have hnorm := norm_complement_evolve_eq_at_lattice_time X k hreg j ht u v
  have hle := boundingMatrix_complement_le X hconn k hreg u v
  have hge : boundingMatrix (SimpleGraph.toWeighted X) u v ≤
      boundingMatrix (SimpleGraph.toWeighted (Xᶜ)) u v := by
    rw [← heq, ← hnorm]
    exact norm_evolve_le_boundingMatrix _ t u v
  have hM := le_antisymm hle hge
  exact ⟨⟨by rw [hM]; exact hpos, by rw [hnorm, heq, hM]⟩, hM⟩

/-- **Perfect state transfer passes to the complement at lattice times** `t = 2π j / n` of
a `k`-regular simple graph. -/
theorem isPST_complement_of_lattice_time [Nonempty V] (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj] (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k)
    (j : ℤ) {t : ℝ} (ht : t = 2 * Real.pi * (j : ℝ) / (Fintype.card V : ℝ)) {u v : V}
    (h : IsPST (SimpleGraph.toWeighted X) u v t) :
    IsPST (SimpleGraph.toWeighted (Xᶜ)) u v t := by
  unfold IsPST at h ⊢
  rw [norm_complement_evolve_eq_at_lattice_time X k hreg j ht u v]
  exact h

/-- **Lattice-time PGST transfer**: if a `k`-regular simple graph on `n` vertices has
pretty-good state transfer from `u` to `v` witnessed along the lattice times `2π j / n`,
then so does its complement. -/
theorem isPGST_complement_of_lattice_times [Nonempty V] (X : _root_.SimpleGraph V)
    [DecidableRel X.Adj] [DecidableRel (Xᶜ).Adj] (k : ℕ)
    (hreg : ∀ v : V, (X.neighborFinset v).card = k) {u v : V}
    (h : ∀ ε : ℝ, 0 < ε → ∃ j : ℤ,
      |‖(SimpleGraph.toWeighted X).evolve
        (2 * Real.pi * (j : ℝ) / (Fintype.card V : ℝ)) u v‖ - 1| < ε) :
    IsPGST (SimpleGraph.toWeighted (Xᶜ)) u v := by
  intro ε hε
  obtain ⟨j, hj⟩ := h ε hε
  refine ⟨2 * Real.pi * (j : ℝ) / (Fintype.card V : ℝ), ?_⟩
  rw [norm_complement_evolve_eq_at_lattice_time X k hreg j rfl u v]
  exact hj

end ComplementationAndComplete

/-! ## 4. The chiral triangle: complex Hermitian PST is not monogamous -/

section ChiralTriangle

local notation "s₃" => ((Real.sqrt 3 : ℝ) : ℂ)

/-- The chiral triangle: the oriented 3-cycle `0 → 1 → 2 → 0` with Hermitian weights `±i`. -/
noncomputable def chiralK3 : WeightedGraph (Fin 3) where
  adj := !![0, Complex.I, -Complex.I; -Complex.I, 0, Complex.I; Complex.I, -Complex.I, 0]
  herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  loopless := by
    intro v
    fin_cases v <;> simp

theorem chiralK3_adj :
    chiralK3.adj =
      !![0, Complex.I, -Complex.I; -Complex.I, 0, Complex.I; Complex.I, -Complex.I, 0] :=
  rfl

private theorem s₃_mul_self : s₃ * s₃ = 3 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private noncomputable def chiVec₁ : Fin 3 → ℂ :=
  ![2, -1 + s₃ * Complex.I, -1 - s₃ * Complex.I]

private noncomputable def chiVec₂ : Fin 3 → ℂ :=
  ![2, -1 - s₃ * Complex.I, -1 + s₃ * Complex.I]

private theorem chiralK3_mulVec_one :
    chiralK3.adj *ᵥ (fun _ => (1 : ℂ)) = ((0 : ℝ) : ℂ) • (fun _ => (1 : ℂ)) := by
  funext i
  fin_cases i <;> simp [chiralK3_adj, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private theorem chiralK3_mulVec₁ :
    chiralK3.adj *ᵥ chiVec₁ = ((-Real.sqrt 3 : ℝ) : ℂ) • chiVec₁ := by
  have hs := s₃_mul_self
  have hI := Complex.I_mul_I
  funext i
  fin_cases i <;>
    simp [chiralK3_adj, chiVec₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> grind

private theorem chiralK3_mulVec₂ :
    chiralK3.adj *ᵥ chiVec₂ = ((Real.sqrt 3 : ℝ) : ℂ) • chiVec₂ := by
  have hs := s₃_mul_self
  have hI := Complex.I_mul_I
  funext i
  fin_cases i <;>
    simp [chiralK3_adj, chiVec₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> grind

private theorem chiralK3_single (v : Fin 3) :
    (Pi.single v 1 : Fin 3 → ℂ) =
      (1 / 3 : ℂ) • (fun _ => (1 : ℂ)) + (chiVec₂ v / 12) • chiVec₁ +
        (chiVec₁ v / 12) • chiVec₂ := by
  have hs := s₃_mul_self
  have hI := Complex.I_mul_I
  funext u
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  fin_cases v <;> fin_cases u <;> simp [chiVec₁, chiVec₂] <;> grind

/-- Closed form of the chiral-triangle propagator. -/
private theorem chiralK3_evolve_apply (τ : ℝ) (u v : Fin 3) :
    chiralK3.evolve τ u v =
      1 / 3 +
        chiVec₂ v / 12 *
          (Complex.exp (Complex.I * ((τ * Real.sqrt 3 : ℝ) : ℂ)) * chiVec₁ u) +
        chiVec₁ v / 12 *
          (Complex.exp (-(Complex.I * ((τ * Real.sqrt 3 : ℝ) : ℂ))) * chiVec₂ u) := by
  have key : chiralK3.evolve τ u v = (chiralK3.evolve τ *ᵥ Pi.single v 1) u := by
    rw [Matrix.mulVec_single_one]
    rfl
  have e0 : Complex.exp (-(Complex.I * (τ : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have e1 : Complex.exp (-(Complex.I * (τ : ℂ)) * ((-Real.sqrt 3 : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((τ * Real.sqrt 3 : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have e2 : Complex.exp (-(Complex.I * (τ : ℂ)) * ((Real.sqrt 3 : ℝ) : ℂ)) =
      Complex.exp (-(Complex.I * ((τ * Real.sqrt 3 : ℝ) : ℂ))) := by
    congr 1; push_cast; ring
  rw [key, chiralK3_single v, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul,
    evolve_mulVec_of_eigenvector _ chiralK3_mulVec_one,
    evolve_mulVec_of_eigenvector _ chiralK3_mulVec₁,
    evolve_mulVec_of_eigenvector _ chiralK3_mulVec₂, e0, e1, e2]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem exp_I_two_pi_div_three :
    Complex.exp (Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) = (-1 + s₃ * Complex.I) / 2 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

private theorem exp_neg_I_two_pi_div_three :
    Complex.exp (-(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ))) = (-1 - s₃ * Complex.I) / 2 := by
  rw [show -(Complex.I * ((2 * Real.pi / 3 : ℝ) : ℂ)) =
      ((-(2 * Real.pi / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

/-- Perfect state transfer along the orientation: `u → u + 1` at `τ = 2π / (3√3)`. -/
theorem chiralK3_isPST_succ (u : Fin 3) :
    IsPST chiralK3 u (u + 1) (2 * Real.pi / (3 * Real.sqrt 3)) := by
  have hs := s₃_mul_self
  have hI := Complex.I_mul_I
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hτ : 2 * Real.pi / (3 * Real.sqrt 3) * Real.sqrt 3 = 2 * Real.pi / 3 := by
    field_simp
  have hval : chiralK3.evolve (2 * Real.pi / (3 * Real.sqrt 3)) u (u + 1) = 1 := by
    rw [chiralK3_evolve_apply, hτ, exp_I_two_pi_div_three, exp_neg_I_two_pi_div_three]
    fin_cases u <;> simp [chiVec₁, chiVec₂] <;> grind
  unfold IsPST
  rw [hval, norm_one]

/-- Perfect state transfer against the orientation: `u → u + 2` at `τ = 4π / (3√3)`. -/
theorem chiralK3_isPST_pred (u : Fin 3) :
    IsPST chiralK3 u (u + 2) (4 * Real.pi / (3 * Real.sqrt 3)) := by
  have hs := s₃_mul_self
  have hI := Complex.I_mul_I
  have hsqrt : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hτ : 4 * Real.pi / (3 * Real.sqrt 3) * Real.sqrt 3 = 2 * Real.pi / 3 + 2 * Real.pi / 3 := by
    field_simp
    ring
  have hval : chiralK3.evolve (4 * Real.pi / (3 * Real.sqrt 3)) u (u + 2) = 1 := by
    rw [chiralK3_evolve_apply, hτ, Complex.ofReal_add, mul_add, neg_add, Complex.exp_add,
      Complex.exp_add, exp_I_two_pi_div_three, exp_neg_I_two_pi_div_three]
    fin_cases u <;> simp [chiVec₁, chiVec₂] <;> grind
  unfold IsPST
  rw [hval, norm_one]

/-- **Universal perfect state transfer on the chiral triangle**: every ordered pair of
distinct vertices of `chiralK3` has perfect state transfer at a positive time. -/
theorem chiralK3_universal_pst :
    ∀ u v : Fin 3, u ≠ v → ∃ τ > 0, IsPST chiralK3 u v τ := by
  intro u v huv
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : (0 : ℝ) < 2 * Real.pi / (3 * Real.sqrt 3) := by positivity
  have h2 : (0 : ℝ) < 4 * Real.pi / (3 * Real.sqrt 3) := by positivity
  have hv : v = u + 1 ∨ v = u + 2 := by
    revert u v
    decide
  rcases hv with rfl | rfl
  · exact ⟨_, h1, chiralK3_isPST_succ u⟩
  · exact ⟨_, h2, chiralK3_isPST_pred u⟩

/-- **The realness hypothesis of `isPST_monogamous_of_real` is sharp**: the complex Hermitian
graph `chiralK3` has perfect state transfer from vertex `0` to both `1` and `2`. -/
theorem chiralK3_pst_not_monogamous :
    (∃ x y : Fin 3, (chiralK3.adj x y).im ≠ 0) ∧
      ∃ τ₁ τ₂ : ℝ, IsPST chiralK3 0 1 τ₁ ∧ IsPST chiralK3 0 2 τ₂ :=
  ⟨⟨0, 1, by simp [chiralK3_adj]⟩, _, _, chiralK3_isPST_succ 0, chiralK3_isPST_pred 0⟩

end ChiralTriangle

end Graphplay
