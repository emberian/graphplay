/-
# Graphplay.PST.CirculantUniformMixing

**Real uniform mixing on circulants, classified.**

A continuous-time quantum walk on a circulant `WeightedGraph (ZMod n)` has *real uniform mixing*
at time `τ` when every entry of `U(τ) = exp(-iτA)` is real and has squared modulus `1/n`.  Then
`√n · U(τ)` is a real circulant Hadamard matrix, so by the circulant Hadamard theorem
(`existsRealCirculantHadamard_iff`) only `n ∈ {1, 4}` survive.  The order `4` is decided by
orientation:

* **Chiral witness.**  The oriented 4-cycle with arc weights `i` (and `-i` backwards) has real
  uniform mixing at `τ = π/4`: its adjacency is `2Q₊ - 2Q₋` for two orthogonal Fourier
  idempotents, so `U(π/4) = 1 - (1 + i)Q₊ - (1 - i)Q₋`, whose first row is `½(1, 1, 1, -1)`
  (`chiralC4_evolve_quarter_pi`, `chiralC4_real_uniformMixing`).
* **Real-symmetric obstruction.**  For a real symmetric `A`, `U(τ)` is a symmetric real unitary,
  hence an involution, and `det U(τ) = exp(-iτ tr A) = 1` (`det_evolve_eq_one`).  A symmetric
  circulant involution of order `4` with entries `±½` has first row `½(s, t, -s, t)` and
  determinant `-1` (`not_real_uniformMixing_four_of_real_adj`).

Main results:

* `existsRealCirculantUniformMixing_iff`: a Hermitian circulant on `ZMod n`, `n > 0`, has real
  uniform mixing at some time iff `n = 1` or `n = 4`;
* `existsRealSymmCirculantUniformMixing_iff`: with real adjacency, iff `n = 1`.
-/

import Graphplay.PST.CirculantHadamard
import Graphplay.Chiral

open scoped Matrix
open NormedSpace

namespace Graphplay

namespace CirculantUniformMixing

/-! ## The determinant of the walk -/

/-- **`det U(τ) = 1`.**  Diagonalizing `A = W D W⋆` gives
`det exp(-iτA) = ∏ₖ exp(-iτλₖ) = exp(-iτ tr A)`, and a loopless adjacency has trace `0`. -/
theorem det_evolve_eq_one {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (τ : ℝ) : (G.evolve τ).det = 1 := by
  set W : Matrix V V ℂ := (G.herm.eigenvectorUnitary : Matrix V V ℂ) with hWdef
  set D : Matrix V V ℂ := Matrix.diagonal (RCLike.ofReal ∘ G.herm.eigenvalues) with hDdef
  have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem G.herm.eigenvectorUnitary.2
  have hWW' : star W * W = 1 := Unitary.star_mul_self_of_mem G.herm.eigenvectorUnitary.2
  have hinv : W⁻¹ = star W := Matrix.inv_eq_right_inv hWW
  have hunit : IsUnit W := ⟨⟨W, star W, hWW, hWW'⟩, rfl⟩
  have hA : G.adj = W * D * W⁻¹ := by
    rw [hinv]
    have h := G.herm.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply] at h
  set c : ℂ := -(Complex.I * (τ : ℂ)) with hc
  have hscale : c • G.adj =
      W * Matrix.diagonal (fun k => c * (G.herm.eigenvalues k : ℂ)) * W⁻¹ := by
    calc c • G.adj = c • (W * D * W⁻¹) := congrArg _ hA
      _ = _ := by
        rw [← Matrix.smul_mul, ← Matrix.mul_smul, hDdef, ← Matrix.diagonal_smul]
        rfl
  have htr : ∑ k, (G.herm.eigenvalues k : ℂ) = 0 := by
    have h := G.herm.trace_eq_sum_eigenvalues
    rw [G.trace_eq_zero] at h
    exact h.symm
  unfold WeightedGraph.evolve
  rw [← hc, hscale, Matrix.exp_conj _ _ hunit, Matrix.det_conj hunit, Matrix.exp_diagonal,
    Matrix.det_diagonal]
  simp only [Pi.exp_def, ← Complex.exp_eq_exp_ℂ]
  rw [← Complex.exp_sum, ← Finset.mul_sum, htr, mul_zero, Complex.exp_zero]

/-! ## The chiral 4-cycle -/

section Chiral

/-- The four elements of `ZMod 4`. -/
theorem univ_zmod_four : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide

theorem zmod_four_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  revert x; decide

/-- Adjacency of the **oriented 4-cycle**: arc weight `i` along the orientation `u → u + 1`,
and `-i` against it. -/
noncomputable def chiralC4Adj : Matrix (ZMod 4) (ZMod 4) ℂ := fun u v =>
  if v - u = 1 then Complex.I else if v - u = 3 then -Complex.I else 0

/-- The oriented 4-cycle as a weighted graph on `ZMod 4`. -/
noncomputable def chiralC4 : WeightedGraph (ZMod 4) where
  adj := chiralC4Adj
  herm := by
    refine Matrix.IsHermitian.ext fun u v => ?_
    rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
      rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
      simp +decide [chiralC4Adj]
  loopless := by
    intro v
    simp +decide [chiralC4Adj]

theorem chiralC4_circulant : ∃ c : ZMod 4 → ℂ, ∀ u v : ZMod 4, chiralC4.adj u v = c (v - u) :=
  ⟨fun d => if d = 1 then Complex.I else if d = 3 then -Complex.I else 0, fun _ _ => rfl⟩

/-- The Fourier idempotent of the eigenvalue `2`: `(Q₊)_{u,v} = ¼ · i^(v - u)`. -/
noncomputable def qPlus : Matrix (ZMod 4) (ZMod 4) ℂ := fun u v =>
  if v - u = 0 then 1 / 4 else if v - u = 1 then Complex.I / 4
  else if v - u = 2 then -1 / 4 else -Complex.I / 4

/-- The Fourier idempotent of the eigenvalue `-2`: `(Q₋)_{u,v} = ¼ · (-i)^(v - u)`. -/
noncomputable def qMinus : Matrix (ZMod 4) (ZMod 4) ℂ := fun u v =>
  if v - u = 0 then 1 / 4 else if v - u = 1 then -Complex.I / 4
  else if v - u = 2 then -1 / 4 else Complex.I / 4

/-- Entrywise identities between explicit `ZMod 4` matrices reduce to sixteen numerical
checks. -/
theorem matrix_ext_four {M N : Matrix (ZMod 4) (ZMod 4) ℂ}
    (h : ∀ u v : ZMod 4, (M u v).re = (N u v).re ∧ (M u v).im = (N u v).im) : M = N := by
  ext u v
  exact Complex.ext (h u v).1 (h u v).2

theorem qPlus_mul_qPlus : qPlus * qPlus = qPlus := by
  refine matrix_ext_four fun u v => ?_
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [Matrix.mul_apply, univ_zmod_four, qPlus] <;> norm_num

theorem qMinus_mul_qMinus : qMinus * qMinus = qMinus := by
  refine matrix_ext_four fun u v => ?_
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [Matrix.mul_apply, univ_zmod_four, qMinus] <;> norm_num

theorem qPlus_mul_qMinus : qPlus * qMinus = 0 := by
  refine matrix_ext_four fun u v => ?_
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [Matrix.mul_apply, univ_zmod_four, qPlus, qMinus] <;> norm_num

theorem qMinus_mul_qPlus : qMinus * qPlus = 0 := by
  refine matrix_ext_four fun u v => ?_
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [Matrix.mul_apply, univ_zmod_four, qPlus, qMinus] <;> norm_num

/-- The spectral decomposition `A = 2Q₊ - 2Q₋` of the oriented 4-cycle. -/
theorem chiralC4Adj_eq : chiralC4Adj = (2 : ℂ) • qPlus - (2 : ℂ) • qMinus := by
  refine matrix_ext_four fun u v => ?_
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [chiralC4Adj, qPlus, qMinus] <;> norm_num

/-- **The walk on the oriented 4-cycle**:
`U(τ) = 1 + (e^{-2iτ} - 1) Q₊ + (e^{2iτ} - 1) Q₋`. -/
theorem chiralC4_evolve (τ : ℝ) :
    chiralC4.evolve τ = 1 + (Complex.exp (-(2 * Complex.I * τ)) - 1) • qPlus +
      (Complex.exp (2 * Complex.I * τ) - 1) • qMinus := by
  have hsplit : -(Complex.I * (τ : ℂ)) • chiralC4.adj =
      (-(2 * Complex.I * τ)) • qPlus + (2 * Complex.I * τ) • qMinus := by
    change -(Complex.I * (τ : ℂ)) • chiralC4Adj = _
    rw [chiralC4Adj_eq, smul_sub, smul_smul, smul_smul]
    rw [sub_eq_add_neg, ← neg_smul]
    congr 1 <;> congr 1 <;> ring
  have hcomm : Commute ((-(2 * Complex.I * τ)) • qPlus) ((2 * Complex.I * τ) • qMinus) := by
    refine (Commute.smul_left ?_ _).smul_right _
    change qPlus * qMinus = qMinus * qPlus
    rw [qPlus_mul_qMinus, qMinus_mul_qPlus]
  unfold WeightedGraph.evolve
  rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, chiralExpSmulIdem _ _ qPlus_mul_qPlus,
    chiralExpSmulIdem _ _ qMinus_mul_qMinus]
  simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    qPlus_mul_qMinus, smul_zero, add_zero]

/-- The walk on the oriented 4-cycle at `τ = π/4`: `U(π/4) = 1 - (1 + i)Q₊ - (1 - i)Q₋`. -/
theorem chiralC4_evolve_quarter_pi :
    chiralC4.evolve (Real.pi / 4) = 1 + (-1 - Complex.I) • qPlus + (-1 + Complex.I) • qMinus := by
  have h1 : Complex.exp (-(2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) = -Complex.I := by
    have : -(2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have h2 : Complex.exp (2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = Complex.I := by
    have : 2 * Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  rw [chiralC4_evolve, h1, h2, show -Complex.I - 1 = -1 - Complex.I by ring,
    show Complex.I - 1 = -1 + Complex.I by ring]

/-- The entries of `U(π/4)`: the first row is `½(1, 1, 1, -1)` and the matrix is circulant. -/
theorem chiralC4_evolve_quarter_pi_apply (u v : ZMod 4) :
    chiralC4.evolve (Real.pi / 4) u v = if v - u = 3 then -1 / 2 else 1 / 2 := by
  rw [chiralC4_evolve_quarter_pi]
  apply Complex.ext <;>
  rcases zmod_four_cases u with rfl | rfl | rfl | rfl <;>
    rcases zmod_four_cases v with rfl | rfl | rfl | rfl <;>
    simp +decide [qPlus, qMinus] <;> norm_num

/-- **Real uniform mixing on the oriented 4-cycle at `τ = π/4`.** -/
theorem chiralC4_real_uniformMixing :
    (∀ u v : ZMod 4, (chiralC4.evolve (Real.pi / 4) u v).im = 0) ∧
      IsUniformMixing chiralC4 (Real.pi / 4) := by
  refine ⟨fun u v => ?_, fun u v => ?_⟩
  · rw [chiralC4_evolve_quarter_pi_apply]
    split_ifs <;> norm_num
  · unfold WeightedGraph.mixing
    rw [WeightedGraph.evolve'_eq, ZMod.card, chiralC4_evolve_quarter_pi_apply]
    split_ifs <;> norm_num

end Chiral

/-! ## The real-symmetric obstruction at order four -/

section RealSymmetric

/-- A real adjacency matrix is symmetric. -/
theorem adj_transpose_of_real {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (hadj : ∀ u v, (G.adj u v).im = 0) : G.adjᵀ = G.adj := by
  ext u v
  rw [Matrix.transpose_apply, ← G.herm.apply u v]
  exact (Complex.conj_eq_iff_im.mpr (hadj v u)).symm

/-- The walk of a real symmetric adjacency is symmetric: `U(τ)ᵀ = U(τ)`. -/
theorem evolve_transpose_of_real {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedGraph V)
    (hadj : ∀ u v, (G.adj u v).im = 0) (τ : ℝ) : (G.evolve τ)ᵀ = G.evolve τ := by
  unfold WeightedGraph.evolve
  rw [← Matrix.exp_transpose, Matrix.transpose_smul, adj_transpose_of_real G hadj]

/-- The determinant of the symmetric circulant `½`-sign pattern of order four:
`det circ(a, b, -a, b) = -16 a² b²`. -/
theorem det_symm_circ_four (U : Matrix (ZMod 4) (ZMod 4) ℂ) (a b : ℂ)
    (hU : ∀ u v, U u v = if v - u = 0 then a else if v - u = 2 then -a else b) :
    U.det = -16 * (a ^ 2 * b ^ 2) := by
  let e : ZMod 4 ≃ Fin 4 := (ZMod.finEquiv 4).symm.toEquiv
  have hN : Matrix.reindex e e U = !![a, b, -a, b; b, a, b, -a; -a, b, a, b; b, -a, b, a] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp +decide [e, hU]
  rw [← Matrix.det_reindex_self e U, hN, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- **No real uniform mixing on a real symmetric circulant of order four.**  The walk `U(τ)`
of a real symmetric `A` is a real symmetric unitary, hence an involution; on a circulant of order
four with entries `±½` this forces the first row `(a, b, -a, b)` and `det U(τ) = -16a²b² = -1`,
against `det U(τ) = 1`. -/
theorem not_real_uniformMixing_four_of_real_adj (G : WeightedGraph (ZMod 4)) (τ : ℝ)
    (hcirc : ∃ c : ZMod 4 → ℂ, ∀ u v : ZMod 4, G.adj u v = c (v - u))
    (hadj : ∀ u v : ZMod 4, (G.adj u v).im = 0)
    (hreal : ∀ u v : ZMod 4, (G.evolve τ u v).im = 0) :
    ¬ IsUniformMixing G τ := by
  intro hum
  have hsymm := evolve_transpose_of_real G hadj τ
  have hcircU := isGroupCirculant_evolve G hcirc τ
  have hdet := det_evolve_eq_one G τ
  have hunit := G.evolve_unitary' τ
  set U := G.evolve τ with hUdef
  have hre : ∀ u v, U u v = ((U u v).re : ℂ) := fun u v =>
    Complex.ext rfl (by simp [hreal u v])
  have hsq : ∀ u v, U u v ^ 2 = 1 / 4 := by
    intro u v
    have hm := hum u v
    unfold WeightedGraph.mixing at hm
    rw [WeightedGraph.evolve'_eq, ZMod.card] at hm
    have hnorm : ‖U u v‖ ^ 2 = (U u v).re ^ 2 := by
      conv_lhs => rw [hre u v]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hre u v, ← Complex.ofReal_pow, ← hnorm, hm]
    norm_num
  have hUU : U * U = 1 := by
    have hH : Uᴴ = U := by
      ext u v
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im.mpr (hreal v u)]
      exact congrFun (congrFun hsymm u) v
    rwa [hH] at hunit
  have h03 : U 0 3 = U 0 1 := by
    rw [← congrFun (congrFun hsymm 0) 3, Matrix.transpose_apply, hcircU 3 0]
    rfl
  have ha2 := hsq 0 0
  have hb2 := hsq 0 1
  generalize ha : U 0 0 = a at ha2
  generalize hb : U 0 1 = b at hb2 h03
  generalize hc : U 0 2 = c
  have hentry0 : ∀ u v, U u v = if v - u = 0 then a else if v - u = 2 then c else b := by
    intro u v
    rw [hcircU u v]
    rcases zmod_four_cases (v - u) with h | h | h | h <;> rw [h] <;>
      simp +decide only [↓reduceIte, ha, hb, hc, h03]
  have hb0 : b ≠ 0 := by
    rintro rfl
    norm_num at hb2
  have hca : c = -a := by
    have h01 := congrFun (congrFun hUU 0) 1
    rw [Matrix.mul_apply, univ_zmod_four] at h01
    simp +decide only [hentry0, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Finset.sum_singleton, Matrix.one_apply, ↓reduceIte] at h01
    have hfac : (c + a) * (2 * b) = 0 := by linear_combination h01
    rcases mul_eq_zero.mp hfac with h | h
    · linear_combination h
    · exact absurd (by linear_combination h / 2) hb0
  have hpat : ∀ u v, U u v = if v - u = 0 then a else if v - u = 2 then -a else b := by
    intro u v; rw [hentry0, hca]
  rw [det_symm_circ_four U a b hpat, ha2, hb2] at hdet
  norm_num at hdet

end RealSymmetric

/-! ## The classification -/

/-- The edgeless graph on `ZMod 1`. -/
noncomputable def edgelessOne : WeightedGraph (ZMod 1) where
  adj := 0
  herm := by simp [Matrix.IsHermitian]
  loopless := fun _ => rfl

theorem edgelessOne_real_uniformMixing :
    (∃ c : ZMod 1 → ℂ, ∀ u v : ZMod 1, edgelessOne.adj u v = c (v - u)) ∧
      (∀ u v : ZMod 1, (edgelessOne.adj u v).im = 0) ∧
      (∀ u v : ZMod 1, (edgelessOne.evolve 0 u v).im = 0) ∧ IsUniformMixing edgelessOne 0 := by
  have hev : edgelessOne.evolve 0 = 1 := by
    unfold WeightedGraph.evolve
    simp [edgelessOne]
  have huv : ∀ u v : ZMod 1, u = v := fun u v => Subsingleton.elim u v
  refine ⟨⟨fun _ => 0, fun _ _ => rfl⟩, fun _ _ => rfl, fun u v => ?_, fun u v => ?_⟩
  · rw [hev, huv u v]; simp
  · unfold WeightedGraph.mixing
    rw [WeightedGraph.evolve'_eq, hev, huv u v, ZMod.card]
    simp

/-- **Real uniform mixing on Hermitian circulants.**  For `n > 0`, some Hermitian circulant
`WeightedGraph (ZMod n)` has real uniform mixing at some time iff `n = 1` or `n = 4`. -/
theorem existsRealCirculantUniformMixing_iff (n : ℕ) [NeZero n] :
    (∃ (G : WeightedGraph (ZMod n)) (τ : ℝ),
      (∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u)) ∧
        (∀ u v : ZMod n, (G.evolve τ u v).im = 0) ∧ IsUniformMixing G τ) ↔
      n = 1 ∨ n = 4 := by
  constructor
  · rintro ⟨G, τ, hcirc, hreal, hum⟩
    exact (existsRealCirculantHadamard_iff n (NeZero.pos n)).mp
      (existsRealCirculantHadamard_of_real_uniformMixing G τ hcirc hum hreal)
  · rintro (rfl | rfl)
    · obtain ⟨hcirc, -, hreal, hum⟩ := edgelessOne_real_uniformMixing
      exact ⟨edgelessOne, 0, hcirc, hreal, hum⟩
    · exact ⟨chiralC4, Real.pi / 4, chiralC4_circulant, chiralC4_real_uniformMixing⟩

/-- **Real uniform mixing on real symmetric circulants.**  For `n > 0`, some circulant
`WeightedGraph (ZMod n)` with real adjacency has real uniform mixing at some time iff `n = 1`. -/
theorem existsRealSymmCirculantUniformMixing_iff (n : ℕ) [NeZero n] :
    (∃ (G : WeightedGraph (ZMod n)) (τ : ℝ),
      (∃ c : ZMod n → ℂ, ∀ u v : ZMod n, G.adj u v = c (v - u)) ∧
        (∀ u v : ZMod n, (G.adj u v).im = 0) ∧
        (∀ u v : ZMod n, (G.evolve τ u v).im = 0) ∧ IsUniformMixing G τ) ↔
      n = 1 := by
  constructor
  · rintro ⟨G, τ, hcirc, hadj, hreal, hum⟩
    rcases (existsRealCirculantUniformMixing_iff n).mp ⟨G, τ, hcirc, hreal, hum⟩ with h | rfl
    · exact h
    · exact absurd hum (not_real_uniformMixing_four_of_real_adj G τ hcirc hadj hreal)
  · rintro rfl
    exact ⟨edgelessOne, 0, edgelessOne_real_uniformMixing⟩

end CirculantUniformMixing

end Graphplay
