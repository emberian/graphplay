/-
# Graphplay.Information.DephasingBridge

**The dephasing semigroup of a projective measurement is a GKLS semigroup.**

`Information.dephasingSemigroup γ Pr t = exp (t • γ (𝒫 - 1))` and the GKLS semigroup
`gklsSemigroupOf 0 (dephasingJumps γ Pr) t` with zero Hamiltonian and jump operators
`Pr k` at the common rate `γ` are the same family of maps
(`dephasingSemigroup_eq_gklsSemigroupOf`).  Through this identification the dephasing
semigroup inherits trace preservation at all real times (`dephasingSemigroup_trace`)
and the Lumer–Phillips Hilbert–Schmidt contraction bound
(`dephasingSemigroup_hs_contraction`).
-/

import Graphplay.Information
import Graphplay.Information.GKLSContraction

open scoped Matrix ComplexOrder

universe u

namespace Graphplay
namespace Information

section DephasingBridge

variable {V : Type u} [Fintype V] [DecidableEq V] {K : Type*} [Fintype K]

open Classical in
/-- The jump family of projective dephasing: every projection `Pr k` at rate `γ`. -/
noncomputable def dephasingJumps (γ : ℝ) (Pr : K → Matrix V V ℂ) :
    Finset (ℝ × Matrix V V ℂ) :=
  Finset.univ.image fun k => (γ, Pr k)

omit [DecidableEq V] in
theorem mem_dephasingJumps {γ : ℝ} {Pr : K → Matrix V V ℂ} {p : ℝ × Matrix V V ℂ} :
    p ∈ dephasingJumps γ Pr ↔ ∃ k, (γ, Pr k) = p := by
  simp [dephasingJumps]

/-- Summing over the jump family is summing over the outcomes: outcomes with
coinciding projections have the zero projection, whose term vanishes. -/
theorem sum_dephasingJumps {M : Type*} [AddCommMonoid M] {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) (γ : ℝ) (F : ℝ × Matrix V V ℂ → M)
    (h0 : F (γ, 0) = 0) :
    ∑ p ∈ dephasingJumps γ Pr, F p = ∑ k, F (γ, Pr k) := by
  classical
  unfold dephasingJumps
  refine Finset.sum_image' (fun k => F (γ, Pr k)) fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · intro j hj hji
    have hPji : Pr j = Pr i := (Prod.mk.inj (Finset.mem_filter.mp hj).2).2
    have hzero : Pr j = 0 := by
      have h1 := hPr.orthog j j
      have h2 := hPr.orthog j i
      simp only [ite_true] at h1
      simp only [hji, ite_false] at h2
      rw [← hPji, h1] at h2
      exact h2
    rw [hzero, h0]
  · intro hi
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩ :
      i ∈ Finset.univ.filter fun j => (γ, Pr j) = (γ, Pr i)) hi

/-- The dephasing Liouvillian is the GKLS generator with zero Hamiltonian and jumps
`Pr k` at rate `γ`. -/
theorem gklsGeneratorOf_dephasingJumps {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) (γ : ℝ) (ρ : Matrix V V ℂ) :
    gklsGeneratorOf 0 (dephasingJumps γ Pr) ρ = dephasingGenerator γ Pr ρ := by
  rw [gklsGeneratorOf_apply, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, zero_add,
    sum_dephasingJumps hPr γ (fun p => (p.1 : ℂ) • lindbladDissipator p.2 ρ)
      (by simp [lindbladDissipator]),
    dephasingGenerator_eq_lindblad hPr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [lindbladDissipator, Matrix.mul_assoc]

/-- **One dephasing semigroup.**  The dephasing semigroup of a projective measurement
is the GKLS semigroup with zero Hamiltonian and jump operators `Pr k` at rate `γ`. -/
theorem dephasingSemigroup_eq_gklsSemigroupOf {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) (γ t : ℝ) (ρ : Matrix V V ℂ) :
    dephasingSemigroup γ Pr t ρ = gklsSemigroupOf 0 (dephasingJumps γ Pr) t ρ := by
  have hcf : ∀ s : ℝ, dephasingSemigroup γ Pr s ρ =
      ((Real.exp (-(γ * s)) : ℝ) : ℂ) • ρ +
        (1 - ((Real.exp (-(γ * s)) : ℝ) : ℂ)) • pinch Pr ρ := by
    intro s
    rw [dephasingSemigroup_apply hPr]
    ext i j
    simp
  have hpinch : ∀ s : ℝ, pinch Pr (dephasingSemigroup γ Pr s ρ) = pinch Pr ρ := by
    intro s
    rw [hcf, ← pinchL_apply, map_add, map_smul, map_smul, pinchL_apply, pinchL_apply,
      pinch_pinch hPr, ← add_smul]
    simp
  have he : ∀ s : ℝ, HasDerivAt (fun r : ℝ => ((Real.exp (-(γ * r)) : ℝ) : ℂ))
      ((-γ * Real.exp (-(γ * s)) : ℝ) : ℂ) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => Real.exp (-(γ * r))) (-γ * Real.exp (-(γ * s))) s := by
      have hlin : HasDerivAt (fun r : ℝ => -(γ * r)) (-γ) s := by
        have h := (hasDerivAt_id' s).const_mul (-γ)
        rw [mul_one] at h
        exact (show (fun r : ℝ => -γ * r) = fun r => -(γ * r) from
          funext fun r => by ring) ▸ h
      exact hlin.exp.congr_deriv (by ring)
    exact h1.ofReal_comp
  symm
  refine gklsSemigroupOf_apply_eq_of_hasDerivAt 0 (dephasingJumps γ Pr)
    (f := fun s => dephasingSemigroup γ Pr s ρ) (fun s i j => ?_) ?_ t
  · have hfun : (fun r : ℝ => dephasingSemigroup γ Pr r ρ i j) =
        fun r : ℝ => ((Real.exp (-(γ * r)) : ℝ) : ℂ) * ρ i j +
          (1 - ((Real.exp (-(γ * r)) : ℝ) : ℂ)) * pinch Pr ρ i j := by
      funext r
      rw [hcf]
      simp
    rw [hfun]
    refine (((he s).mul_const (ρ i j)).add
      (((hasDerivAt_const s (1 : ℂ)).sub (he s)).mul_const (pinch Pr ρ i j))).congr_deriv ?_
    rw [gklsGeneratorOf_dephasingJumps hPr, dephasingGenerator_apply, hpinch, hcf]
    simp
    ring
  · rw [hcf]
    simp

/-- **Trace preservation of the dephasing semigroup** at every `t : ℝ`. -/
theorem dephasingSemigroup_trace {Pr : K → Matrix V V ℂ} (hPr : IsProjectiveMeasurement Pr)
    (γ t : ℝ) (ρ : Matrix V V ℂ) :
    (dephasingSemigroup γ Pr t ρ).trace = ρ.trace := by
  rw [dephasingSemigroup_eq_gklsSemigroupOf hPr, gklsSemigroupOf_trace]

/-- **Hilbert–Schmidt contraction of the dephasing semigroup**: for `γ ≥ 0` and
`t ≥ 0`, `‖exp (t • 𝓛) ρ‖_HS ≤ ‖ρ‖_HS`, by the Lumer–Phillips bound for the GKLS
generator with Hermitian jumps `Pr k`. -/
theorem dephasingSemigroup_hs_contraction {Pr : K → Matrix V V ℂ}
    (hPr : IsProjectiveMeasurement Pr) {γ : ℝ} (hγ : 0 ≤ γ) {t : ℝ} (ht : 0 ≤ t)
    (ρ : Matrix V V ℂ) :
    Real.sqrt (∑ x, ∑ y, ‖dephasingSemigroup γ Pr t ρ x y‖ ^ 2) ≤
      Real.sqrt (∑ x, ∑ y, ‖ρ x y‖ ^ 2) := by
  rw [dephasingSemigroup_eq_gklsSemigroupOf hPr]
  refine gklsSemigroupOf_hs_contraction Matrix.isHermitian_zero (fun p hp => ?_) ht ρ
  obtain ⟨k, rfl⟩ := mem_dephasingJumps.mp hp
  exact ⟨hγ, hPr.hermitian k⟩

end DephasingBridge

end Information
end Graphplay
