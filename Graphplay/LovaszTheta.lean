/-
# Graphplay.LovaszTheta

Canonical home of the **Lovász theta function** `ϑ(G)`, the SDP-computable
spectral invariant sitting at the heart of the chain

    α(G) ≤ ϑ(G) ≤ χ(Ḡ).

The Lovász theta function is the canonical spectral upper bound on the
independence number and (equivalently, via complementation) the canonical
spectral lower bound on the clique-cover / chromatic-of-complement number.
On graphs with `α(G) = χ(Ḡ)` the sandwich collapses to equality.

In Graphplay, the LT number is the **Tower 2** representative that bridges
combinatorial bounds (Tower 1: independence, chromatic) to operator-system
bounds (Tower 3: coherent algebra).  The game-based quantum chromatic number
lives in `Graphplay.QuantumCSP`.

The core SDP and spectral-duality layers are proved unconditionally:

* `lovaszTheta` is the `sSup` of the feasible objective set, with structural
  bounds `lovaszThetaFeasible_nonempty`, `one_le_lovaszTheta`,
  `lovaszTheta_le_card`, and `lovaszTheta_bddAbove`;
* the **Lovász sandwich** `alpha_le_theta_le_chiBar` (`α(G) ≤ ϑ(G) ≤ χ(Ḡ)`),
  combining `alpha_le_lovaszTheta` and `lovaszTheta_le_chromaticNumber_compl`;
* **weak orthonormal-representation duality** `lovaszTheta_le_orthonormalRep_value`
  (`ϑ(G) ≤ ρ.value`, Lovász 1979 Lemma 3), the induced clique-cover bound
  `lovaszTheta_le_cliqueCover`, and unconditional sandwich collapse
  `sandwich_collapse_of_alpha_eq_chiBar` (instantiated on complements of bipartite
  graphs `sandwich_collapse_of_compl_colorable_two`, complete graphs, edgeless graphs,
  and complements of complete multipartite graphs `clusterGraph`);
* the **Hoffman–Lovász ratio upper bound** `lovaszTheta_le_ratioBound_of_regular`
  (`ϑ(G) ≤ |V|·(-λ_min)/(d - λ_min)` on nonempty `d`-regular graphs with `d > 0`,
  Lovász 1979 Theorem 9 upper bound), and with it Hoffman's ratio bound on `α(G)`
  (`independenceNumber_le_ratioBound_of_regular`);
* the **pentagon** `lovaszTheta_cycleGraph5` (`ϑ(C₅) = √5`), with primal and dual
  optima certified by exact rank-one sum-of-squares identities over `ℚ(√5)`;
* **equitable-quotient monotonicity** `lovaszTheta_via_equitable_partition`
  (`ϑ(G/P) ≤ ϑ(G)` whenever all cells are nonempty);
* **orbit-algebra Reynolds-averaging invariance** `lovaszTheta_eq_autInvariant`
  (restricting `lovaszThetaFeasible G` to `Aut(G)`-invariant matrices preserves
  `ϑ(G)`, together with `coherentAlgebra_le_orbitalSubmodule`);
* **strong SDP duality** `lovaszTheta_eq_dualSDP`
  (`ϑ(G) = inf λ_max(M)` over dual-feasible `M`), from weak duality
  `lovaszTheta_le_lovaszDualObjective` and the Sion–von Neumann minimax theorem on
  the compact convex `spectraplex`;
* the **refined sandwich** `alpha_le_theta_le_fractionalChiBar_le_chiBar`
  (`α(G) ≤ ϑ(G) ≤ χ_f(Ḡ) ≤ χ(Ḡ)`) through the fractional chromatic number;
* strong duality via Sion's minimax theorem on the spectraplex.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sion
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.QuantumGraph

open scoped Matrix
open Matrix

universe u v w

namespace Graphplay

/-! ## The Lovász theta function

For a finite simple graph `G` on a vertex type `V`, the **Lovász theta
function** is the optimal value of the semidefinite program

    maximize    ∑_{i,j} X i j
    subject to  X ∈ PSD V V ℝ
                tr X = 1
                X i j = 0           whenever i ≠ j and i ~_G j.

This is the *dual* / "feasible-PSD" form of Lovász's original SDP; an
equivalent primal form is

    minimize    λ_max(M)
    subject to  M Hermitian, M i j = 1 whenever i = j or i ≁_G j.

We use the dual form below because it slots most cleanly into Mathlib's
`Matrix.PosSemidef` API.
-/

/-- The **feasible set** for the Lovász θ SDP on a simple graph `G`:
real symmetric PSD matrices on `V × V` of unit trace whose `(i,j)` entry
vanishes on every edge of `G`.

In the language of operator systems (Tower 3), this is the affine slice
through the unit-trace PSD cone cut out by the constraints

    `X = Xᵀ`, `X ≽ 0`, `tr X = 1`, `(i,j) ∈ E(G) → X i j = 0`.

The orientation `i ~_G j` (an edge of `G`) is intentional: feasibility
on `G` corresponds to handshake-compatibility with the *complement* `Ḡ`,
which is the standard convention in the Lovász–Schrijver formulation. -/
def lovaszThetaFeasible {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Matrix V V ℝ) : Prop :=
  X.IsHermitian ∧ X.PosSemidef ∧ (∑ i, X i i = 1) ∧
    ∀ i j : V, G.Adj i j → X i j = 0

/-- The **Lovász theta function** `ϑ(G)` of a finite simple graph `G`.

This is the supremum of `∑_{i,j} X i j` over the SDP feasible set
`lovaszThetaFeasible G`.  In the empty-graph / trivial case the value
collapses to `|V|`; on the complete graph `K_n` it equals `1`; for
`d`-regular graphs with `d > 0` the Hoffman–Lovász upper bound
`ϑ(G) ≤ |V| · (-λ_min(A)) / (d - λ_min(A))` applies.

The supremum is taken over a *non-empty
compact* feasible set (the matrix `(1/|V|) • 1` is always feasible), so it is
attained and finite.

For technical reasons (Mathlib's `sSup` over `ℝ` is `0` on unbounded
sets), we work with the set of admissible objective values rather than a
direct supremum construction. -/
noncomputable def lovaszTheta {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  sSup { v : ℝ | ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j }

/-- The Lovász θ feasible set is non-empty: the scaled all-ones diagonal
matrix `(1/|V|) • 1` (where `1` here is the `V × V` identity) is feasible
whenever `V` is non-empty. -/
theorem lovaszThetaFeasible_nonempty
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X := by
  classical
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ), ?_, ?_, ?_, ?_⟩
  · exact (Matrix.isHermitian_one).smul (IsSelfAdjoint.all _)
  · exact (Matrix.PosSemidef.one).smul (by positivity)
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro i j hadj
    have hij : i ≠ j := G.ne_of_adj hadj
    simp [Matrix.one_apply_ne hij]

/-- The Lovász theta function is non-negative: in fact `ϑ(G) ≥ 1` for
every non-empty graph (witness: the `(1/|V|) • I` matrix above has
objective `1`).  This is the canonical first sanity check. -/
theorem one_le_lovaszTheta
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 : ℝ) ≤ lovaszTheta G := by
  classical
  set S : Set ℝ :=
    { v : ℝ | ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j }
    with hSdef
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hone : (1 : ℝ) ∈ S := by
    refine ⟨(Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ),
      ⟨(Matrix.isHermitian_one).smul (IsSelfAdjoint.all _),
       (Matrix.PosSemidef.one).smul (by positivity), ?_, ?_⟩, ?_⟩
    · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
    · intro i j hadj
      simp [Matrix.one_apply_ne (G.ne_of_adj hadj)]
    · have : ∀ i, ∑ j, ((Fintype.card V : ℝ)⁻¹ • (1 : Matrix V V ℝ)) i j
          = (Fintype.card V : ℝ)⁻¹ := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Matrix.one_apply_ne (Ne.symm hji)]
        · simp
      simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
  have hbdd : BddAbove S := by
    refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro v ⟨X, ⟨hHerm, hPSD, htr, _⟩, rfl⟩
    have hsymm : ∀ i j, X j i = X i j := fun i j => by
      have := hHerm.apply j i; simpa [Matrix.conjTranspose_apply] using this.symm
    have hentry : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
      intro i j
      set w : V → ℝ := Pi.single i (1:ℝ) - Pi.single j (1:ℝ) with hw
      have hge := hPSD.dotProduct_mulVec_nonneg w
      have heval : (star w) ⬝ᵥ (X *ᵥ w) = X i i + X j j - 2 * X i j := by
        have hstar : star w = w := by rw [hw]; simp
        rw [hstar, hw]
        simp only [sub_dotProduct, single_dotProduct, Matrix.mulVec_sub,
          Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply, one_mul]
        rw [hsymm i j]
        ring
      rw [heval] at hge
      linarith
    calc ∑ i, ∑ j, X i j
        ≤ ∑ i, ∑ j, (X i i + X j j) / 2 := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          exact hentry i j
      _ = (Fintype.card V : ℝ) := by
          have hsplit : ∀ i, ∑ j, (X i i + X j j) / 2
              = (Fintype.card V : ℝ) * (X i i) / 2 + (1 / 2) := by
            intro i
            simp only [add_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.sum_div, htr]
            ring
          rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hsum2 : ∑ i, (Fintype.card V : ℝ) * X i i / 2
              = (Fintype.card V : ℝ) / 2 := by
            rw [show (fun i => (Fintype.card V : ℝ) * X i i / 2)
                  = (fun i => (Fintype.card V : ℝ) / 2 * X i i) from
                funext (fun i => by ring)]
            rw [← Finset.mul_sum, htr, mul_one]
          rw [hsum2]
          ring
  exact le_csSup hbdd hone

/-- **Structural upper bound `ϑ(G) ≤ |V|`.**  Every feasible objective is
bounded above by `|V|` (the entrywise PSD bound `X i j ≤ (X i i + X j j)/2`
summed over all pairs gives `∑∑ X i j ≤ |V| · tr X = |V|`), so the supremum
defining `ϑ(G)` is at most `|V|`.  Together with
`one_le_lovaszTheta` this sandwiches `1 ≤ ϑ(G) ≤ |V|` on nonempty graphs. -/
theorem lovaszTheta_le_card
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G ≤ (Fintype.card V : ℝ) := by
  classical
  set S : Set ℝ :=
    { v : ℝ | ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j }
    with hSdef
  have hub : ∀ v ∈ S, v ≤ (Fintype.card V : ℝ) := by
    rintro v ⟨X, ⟨hHerm, hPSD, htr, _⟩, rfl⟩
    have hsymm : ∀ i j, X j i = X i j := fun i j => by
      have := hHerm.apply j i; simpa [Matrix.conjTranspose_apply] using this.symm
    have hentry : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
      intro i j
      set w : V → ℝ := Pi.single i (1:ℝ) - Pi.single j (1:ℝ) with hw
      have hge := hPSD.dotProduct_mulVec_nonneg w
      have heval : (star w) ⬝ᵥ (X *ᵥ w) = X i i + X j j - 2 * X i j := by
        have hstar : star w = w := by rw [hw]; simp
        rw [hstar, hw]
        simp only [sub_dotProduct, single_dotProduct, Matrix.mulVec_sub,
          Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply, one_mul]
        rw [hsymm i j]; ring
      rw [heval] at hge; linarith
    calc ∑ i, ∑ j, X i j
        ≤ ∑ i, ∑ j, (X i i + X j j) / 2 := by
          apply Finset.sum_le_sum; intro i _
          apply Finset.sum_le_sum; intro j _
          exact hentry i j
      _ = (Fintype.card V : ℝ) := by
          have hsplit : ∀ i, ∑ j, (X i i + X j j) / 2
              = (Fintype.card V : ℝ) * (X i i) / 2 + (1 / 2) := by
            intro i
            simp only [add_div, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            rw [← Finset.sum_div, htr]; ring
          rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hsum2 : ∑ i, (Fintype.card V : ℝ) * X i i / 2
              = (Fintype.card V : ℝ) / 2 := by
            rw [show (fun i => (Fintype.card V : ℝ) * X i i / 2)
                  = (fun i => (Fintype.card V : ℝ) / 2 * X i i) from
                funext (fun i => by ring)]
            rw [← Finset.mul_sum, htr, mul_one]
          rw [hsum2]; ring
  unfold lovaszTheta
  rw [← hSdef]
  rcases Set.eq_empty_or_nonempty S with hempty | hne
  · rw [hempty, Real.sSup_empty]; positivity
  · exact Real.sSup_le hub (by positivity)

/-- The feasible-objective set defining `ϑ(G)` is bounded above (by `|V|`),
via the same entrywise PSD bound `Xᵢⱼ ≤ (Xᵢᵢ + Xⱼⱼ)/2` used in
`lovaszTheta_le_card`.  Factored out so the `sSup` of the objective set is
a least upper bound (needed to feed `le_csSup`). -/
theorem lovaszTheta_bddAbove
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    BddAbove { v : ℝ | ∃ X : Matrix V V ℝ,
      lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } := by
  classical
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro v ⟨X, ⟨hHerm, hPSD, htr, _⟩, rfl⟩
  have hsymm : ∀ i j, X j i = X i j := fun i j => by
    have := hHerm.apply j i; simpa [Matrix.conjTranspose_apply] using this.symm
  have hentry : ∀ i j, X i j ≤ (X i i + X j j) / 2 := by
    intro i j
    set w : V → ℝ := Pi.single i (1:ℝ) - Pi.single j (1:ℝ) with hw
    have hge := hPSD.dotProduct_mulVec_nonneg w
    have heval : (star w) ⬝ᵥ (X *ᵥ w) = X i i + X j j - 2 * X i j := by
      have hstar : star w = w := by rw [hw]; simp
      rw [hstar, hw]
      simp only [sub_dotProduct, single_dotProduct, Matrix.mulVec_sub,
        Matrix.mulVec_single_one, Pi.sub_apply, Matrix.col_apply, one_mul]
      rw [hsymm i j]; ring
    rw [heval] at hge; linarith
  calc ∑ i, ∑ j, X i j
      ≤ ∑ i, ∑ j, (X i i + X j j) / 2 := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        exact hentry i j
    _ = (Fintype.card V : ℝ) := by
        have hsplit : ∀ i, ∑ j, (X i i + X j j) / 2
            = (Fintype.card V : ℝ) * (X i i) / 2 + (1 / 2) := by
          intro i
          simp only [add_div, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          rw [← Finset.sum_div, htr]; ring
        rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hsum2 : ∑ i, (Fintype.card V : ℝ) * X i i / 2
            = (Fintype.card V : ℝ) / 2 := by
          rw [show (fun i => (Fintype.card V : ℝ) * X i i / 2)
                = (fun i => (Fintype.card V : ℝ) / 2 * X i i) from
              funext (fun i => by ring)]
          rw [← Finset.mul_sum, htr, mul_one]
        rw [hsum2]; ring

/-- **Trace inner product of two real PSD matrices is nonnegative**:
`0 ≤ (B * M).trace` whenever `B` and `M` are positive semidefinite.
Proved via the spectral diagonalisation `B = U * diagonal d * Uᴴ` (`d ≥ 0`)
and congruence positivity of `Uᴴ * M * U`. -/
theorem posSemidef_trace_mul_nonneg
    {V : Type u} [Fintype V] [DecidableEq V]
    {B M : Matrix V V ℝ} (hB : B.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (B * M).trace := by
  let U : Matrix V V ℝ := hB.isHermitian.eigenvectorUnitary
  let d : V → ℝ := hB.isHermitian.eigenvalues
  have hspec : B = U * Matrix.diagonal d * Uᴴ := by
    have h := hB.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hd_eq : (RCLike.ofReal ∘ hB.isHermitian.eigenvalues : V → ℝ) = d := by
      funext i; simp [d]
    rw [hd_eq] at h
    simpa only [U, Matrix.star_eq_conjTranspose] using h
  have hN : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  have htr : (B * M).trace = ((Uᴴ * M * U) * Matrix.diagonal d).trace := by
    calc (B * M).trace
        = ((U * Matrix.diagonal d) * (Uᴴ * M)).trace := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = ((Uᴴ * M) * (U * Matrix.diagonal d)).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((Uᴴ * M * U) * Matrix.diagonal d).trace := by
            simp only [Matrix.mul_assoc]
  rw [htr, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  have hdiag : ((Uᴴ * M * U) * Matrix.diagonal d).diag i = (Uᴴ * M * U) i i * d i := by
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  exact mul_nonneg hN.diag_nonneg (hB.eigenvalues_nonneg i)

/-- Entrywise sum form of `posSemidef_trace_mul_nonneg`:
`0 ≤ ∑ i, ∑ j, B i j * M j i` whenever `B` and `M` are real PSD matrices. -/
theorem posSemidef_sum_mul_nonneg
    {V : Type u} [Fintype V] [DecidableEq V]
    {B M : Matrix V V ℝ} (hB : B.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ ∑ i, ∑ j, B i j * M j i := by
  simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] using
    posSemidef_trace_mul_nonneg hB hM

/-! ## Dual characterisations and spectral bounds

Lovász's 1979 paper connects `ϑ(G)` to orthonormal representations, the dual
Hermitian-eigenvalue SDP, and the Hoffman–Lovász eigenvalue ratio bound.  Here
we prove unconditionally:

* `lovaszTheta_le_orthonormalRep_value` (`ϑ(G) ≤ ρ.value`, Lovász 1979 Lemma 3)
  and its clique-cover consequence `lovaszTheta_le_cliqueCover`;
* Sion's minimax theorem and the dual feasible set
  `lovaszDualFeasible` with objective `lovaszDualObjective` (strong duality
  `lovaszTheta_eq_dualSDP` is proved after the sandwich theorem);
* `lovaszTheta_le_ratioBound_of_regular` (`ϑ(G) ≤ ratioBound G` on any nonempty
  `d`-regular graph with `d > 0`, Lovász 1979 Theorem 9 upper bound).
-/

/-- **Orthonormal representation.** An *orthonormal representation* of
`G` in `ℝ^d` is an assignment of unit vectors `u_i ∈ ℝ^d` to vertices
such that `⟨u_i, u_j⟩ = 0` whenever `i ≠ j` and `i ≁_G j` (i.e., on
non-edges of `G`).  The Lovász value of an orthonormal representation
is `min_{c : unit vector} max_i 1 / ⟨c, u_i⟩^2`. -/
structure OrthonormalRepresentation
    {V : Type u} [Fintype V] (G : SimpleGraph V) (d : ℕ) where
  /-- The vector assigned to each vertex. -/
  vec : V → (Fin d → ℝ)
  /-- Each `vec i` is a unit vector. -/
  unit : ∀ i, ∑ k, vec i k ^ 2 = 1
  /-- Vectors at non-adjacent (distinct) vertices are orthogonal. -/
  orth : ∀ i j : V, i ≠ j → ¬ G.Adj i j → ∑ k, vec i k * vec j k = 0

/-- The **Lovász value** of an orthonormal representation: the optimal
"handle vector" `c` minimises the worst over vertices of `1/⟨c, u_i⟩²`.
This expresses how tightly the representation can be "viewed" along a
single axis.

Concretely: for each candidate unit "handle" vector
`c : Fin d → ℝ` non-orthogonal to every vertex vector (`∀ i, ⟨c, ρ.vec i⟩ ≠ 0`),
the per-handle cost is `⨆ i, 1 / ⟨c, ρ.vec i⟩²`, and `value` is the infimum of
that cost over all such unit handle vectors. -/
noncomputable def OrthonormalRepresentation.value
    {V : Type u} [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (ρ : OrthonormalRepresentation G d) : ℝ :=
  sInf { t : ℝ | ∃ c : Fin d → ℝ, (∑ k, c k ^ 2 = 1) ∧
    (∀ i : V, (∑ k, c k * ρ.vec i k) ≠ 0) ∧
    t = ⨆ i : V, 1 / (∑ k, c k * ρ.vec i k) ^ 2 }

/-- Any finite family of unit vectors in `ℝ^d` admits a vector having nonzero
inner product with every member of the family (hyperplane avoidance over `ℝ`). -/
private theorem exists_vec_forall_dot_ne_zero
    {α : Type*} {d : ℕ} (s : Finset α) (u : α → Fin d → ℝ)
    (hunit : ∀ i ∈ s, ∑ k, u i k ^ 2 = 1) :
    ∃ x : Fin d → ℝ, ∀ i ∈ s, (∑ k, x k * u i k) ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨x, hx⟩ := ih (fun i hi => hunit i (Finset.mem_insert_of_mem hi))
    have hua : ∑ k, u a k ^ 2 = 1 := hunit a (Finset.mem_insert_self a s)
    by_cases hxa : ∑ k, x k * u a k = 0
    · let t : ℝ := 1 + ∑ j ∈ s, |(∑ k, x k * u j k) / (∑ k, u a k * u j k)|
      have ht_ge : 1 ≤ t := by
        have hsum_nn : 0 ≤ ∑ j ∈ s, |(∑ k, x k * u j k) / (∑ k, u a k * u j k)| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
      have ht_ne : t ≠ 0 := by linarith
      refine ⟨fun k => x k + t * u a k, fun i hi => ?_⟩
      have hexp : ∀ j : α, ∑ k, (x k + t * u a k) * u j k =
          (∑ k, x k * u j k) + t * (∑ k, u a k * u j k) := by
        intro j
        have h1 : ∀ k : Fin d, (x k + t * u a k) * u j k =
            x k * u j k + t * (u a k * u j k) := fun k => by ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      rcases Finset.mem_insert.mp hi with hia | hi'
      · rw [hia, hexp a, hxa, zero_add]
        have huasq : ∑ k, u a k * u a k = 1 := by
          simpa only [sq] using hua
        rw [huasq, mul_one]
        exact ht_ne
      · rw [hexp i]
        intro hzero
        set αi : ℝ := ∑ k, x k * u i k
        set βi : ℝ := ∑ k, u a k * u i k
        have hαi : αi ≠ 0 := hx i hi'
        by_cases hβi : βi = 0
        · rw [hβi, mul_zero, add_zero] at hzero
          exact hαi hzero
        · have ht_eq : t = -αi / βi := by
            have : t * βi = -αi := by linarith
            exact (eq_div_iff hβi).mpr this
          have habs_t : |t| = |αi / βi| := by
            rw [ht_eq, neg_div, abs_neg]
          have hle_sum : |αi / βi| ≤ ∑ j ∈ s, |(∑ k, x k * u j k) / (∑ k, u a k * u j k)| :=
            Finset.single_le_sum
              (f := fun j => |(∑ k, x k * u j k) / (∑ k, u a k * u j k)|)
              (fun _ _ => abs_nonneg _) hi'
          have ht_abs : t ≤ |t| := le_abs_self t
          have ht_def : t = 1 + ∑ j ∈ s, |(∑ k, x k * u j k) / (∑ k, u a k * u j k)| := rfl
          linarith
    · refine ⟨x, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hxa
      · exact hx i hi'

/-- Every orthonormal representation on a nonempty finite graph admits a unit
handle vector non-orthogonal to all vertex vectors. -/
theorem OrthonormalRepresentation.exists_unit_handle
    {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} {d : ℕ}
    (ρ : OrthonormalRepresentation G d) :
    ∃ c : Fin d → ℝ, (∑ k, c k ^ 2 = 1) ∧ ∀ i : V, (∑ k, c k * ρ.vec i k) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_vec_forall_dot_ne_zero (Finset.univ : Finset V) ρ.vec
    (fun i _ => ρ.unit i)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  have hx_nz : ∃ k : Fin d, x k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hx i₀ (Finset.mem_univ i₀)
    simp [hall]
  obtain ⟨k₀, hk₀⟩ := hx_nz
  have hsq_pos : 0 < ∑ k, x k ^ 2 :=
    Finset.sum_pos' (fun k _ => sq_nonneg (x k))
      ⟨k₀, Finset.mem_univ k₀, by positivity⟩
  let r : ℝ := Real.sqrt (∑ k, x k ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_ne : r ≠ 0 := ne_of_gt hr_pos
  refine ⟨fun k => x k / r, ?_, ?_⟩
  · have hdiv : ∀ k : Fin d, (x k / r) ^ 2 = x k ^ 2 / r ^ 2 := fun k => div_pow (x k) r 2
    simp_rw [hdiv, ← Finset.sum_div]
    rw [Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
  · intro i
    have hdiv : ∑ k, (x k / r) * ρ.vec i k = (∑ k, x k * ρ.vec i k) / r := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hdiv]
    exact div_ne_zero (hx i (Finset.mem_univ i)) hr_ne

/-- **Lovász weak orthonormal-representation bound, per handle** (Lovász 1979, Lemma 3).
For any feasible `B` of the Lovász-`ϑ` SDP on `G`, any orthonormal representation `ρ`,
and any unit handle `c` non-orthogonal to every `ρ.vec i`,
`∑ i, ∑ j, B i j ≤ ⨆ i, 1 / (∑ k, c k * ρ.vec i k) ^ 2`.

Proof: set `v_i = ⟨c, u_i⟩⁻¹ • u_i` and `w_i = v_i - c`.  Then
`⟨w_i, w_i⟩ = ‖v_i‖² - 1 ≤ T - 1` and, for `i ≠ j` non-adjacent,
`⟨w_i, w_j⟩ = -1`.  Padding the Gram matrix `Wᴴ W` on the diagonal up to `T - 1`
gives a PSD matrix `M` with `M i i = T - 1` and `M j i = -1` on non-edges, so
`0 ≤ tr(B * M) = T * tr(B) - ∑_{i,j} B_{i,j} = T - ∑_{i,j} B_{i,j}`. -/
theorem lovaszThetaFeasible_le_handle_cost
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {B : Matrix V V ℝ} (hB : lovaszThetaFeasible G B)
    {d : ℕ} (ρ : OrthonormalRepresentation G d)
    (c : Fin d → ℝ) (hc_unit : ∑ k, c k ^ 2 = 1)
    (hc_nz : ∀ i : V, (∑ k, c k * ρ.vec i k) ≠ 0) :
    ∑ i, ∑ j, B i j ≤ ⨆ i : V, 1 / (∑ k, c k * ρ.vec i k) ^ 2 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  obtain ⟨_hBHerm, hBPSD, hBtr, hBedge⟩ := hB
  set T : ℝ := ⨆ i : V, 1 / (∑ k, c k * ρ.vec i k) ^ 2
  have hle_T : ∀ i : V, 1 / (∑ k, c k * ρ.vec i k) ^ 2 ≤ T :=
    fun i => le_ciSup (f := fun i : V => 1 / (∑ k, c k * ρ.vec i k) ^ 2)
      (Finite.bddAbove_range _) i
  let s : V → ℝ := fun i => ∑ k, c k * ρ.vec i k
  let v : V → Fin d → ℝ := fun i k => (s i)⁻¹ * ρ.vec i k
  let w : V → Fin d → ℝ := fun i k => v i k - c k
  have hcv : ∀ i : V, ∑ k, c k * v i k = 1 := by
    intro i
    have h1 : ∀ k : Fin d, c k * v i k = (s i)⁻¹ * (c k * ρ.vec i k) := fun k => by
      dsimp [v]; ring
    simp_rw [h1, ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hc_nz i)
  have hvv_diag : ∀ i : V, ∑ k, v i k * v i k ≤ T := by
    intro i
    have h1 : ∀ k : Fin d, v i k * v i k = ((s i)⁻¹) ^ 2 * ρ.vec i k ^ 2 := fun k => by
      dsimp [v]; ring
    simp_rw [h1, ← Finset.mul_sum, ρ.unit i, mul_one, inv_pow, ← one_div]
    exact hle_T i
  have hvv_orth : ∀ i j : V, i ≠ j → ¬ G.Adj i j → ∑ k, v i k * v j k = 0 := by
    intro i j hij hnotadj
    have h1 : ∀ k : Fin d, v i k * v j k =
        ((s i)⁻¹ * (s j)⁻¹) * (ρ.vec i k * ρ.vec j k) := fun k => by
      dsimp [v]; ring
    simp_rw [h1, ← Finset.mul_sum, ρ.orth i j hij hnotadj, mul_zero]
  have hww_expand : ∀ i j : V,
      ∑ k, w i k * w j k = (∑ k, v i k * v j k) - 1 := by
    intro i j
    have h1 : ∀ k : Fin d, w i k * w j k =
        v i k * v j k - c k * v j k - c k * v i k + c k ^ 2 := fun k => by
      dsimp [w]; ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, hcv i, hcv j, hc_unit]
    ring
  let W : Matrix (Fin d) V ℝ := Matrix.of fun k i => w i k
  have hWW_apply : ∀ i j : V, (Wᴴ * W) i j = ∑ k, w i k * w j k := by
    intro i j
    simp [W, Matrix.mul_apply]
  let slack : V → ℝ := fun i => (T - 1) - (Wᴴ * W) i i
  have hslack_nn : ∀ i : V, 0 ≤ slack i := by
    intro i
    dsimp [slack]
    rw [hWW_apply i i, hww_expand i i]
    linarith [hvv_diag i]
  let M : Matrix V V ℝ := Wᴴ * W + Matrix.diagonal slack
  have hM_psd : M.PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self W).add
      (Matrix.posSemidef_diagonal_iff.mpr hslack_nn)
  have hM_diag : ∀ i : V, M i i = T - 1 := by
    intro i
    simp [M, slack]
  have hM_nonedge : ∀ i j : V, i ≠ j → ¬ G.Adj i j → M j i = -1 := by
    intro i j hij hnotadj
    have hji : j ≠ i := hij.symm
    have hnotadj_ji : ¬ G.Adj j i := fun h => hnotadj h.symm
    simp only [M, Matrix.add_apply, Matrix.diagonal_apply, hji, ↓reduceIte, add_zero,
      hWW_apply j i, hww_expand j i, hvv_orth j i hji hnotadj_ji, zero_sub]
  have htr_nn : 0 ≤ ∑ i, ∑ j, B i j * M j i := posSemidef_sum_mul_nonneg hBPSD hM_psd
  have hterm : ∀ i j : V, B i j * M j i = (if i = j then T * B i i else 0) - B i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [hM_diag i]
      simp only [↓reduceIte]
      ring
    · simp only [hij, ↓reduceIte]
      by_cases hadj : G.Adj i j
      · rw [hBedge i j hadj, zero_mul, zero_sub, neg_zero]
      · rw [hM_nonedge i j hij hadj]
        ring
  simp_rw [hterm, Finset.sum_sub_distrib] at htr_nn
  have hdiag_sum : (∑ i : V, ∑ j : V, if i = j then T * B i i else 0) = T := by
    have hinner : ∀ i : V, (∑ j : V, if i = j then T * B i i else 0) = T * B i i := by
      intro i
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => T * B i i)]
      simp
    simp_rw [hinner, ← Finset.mul_sum, hBtr, mul_one]
  rw [hdiag_sum] at htr_nn
  linarith

/-- **Weak orthonormal-representation duality** (Lovász 1979, Lemma 3):
`ϑ(G) ≤ ρ.value` for every orthonormal representation `ρ` of `G`. -/
theorem lovaszTheta_le_orthonormalRep_value
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (ρ : OrthonormalRepresentation G d) :
    lovaszTheta G ≤ ρ.value := by
  classical
  set H : Set ℝ := { t : ℝ | ∃ c : Fin d → ℝ, (∑ k, c k ^ 2 = 1) ∧
    (∀ i : V, (∑ k, c k * ρ.vec i k) ≠ 0) ∧
    t = ⨆ i : V, 1 / (∑ k, c k * ρ.vec i k) ^ 2 }
  rcases isEmpty_or_nonempty V with hV | hV
  · have hempty : { v : ℝ | ∃ X : Matrix V V ℝ,
        lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨X, ⟨_, _, htr, _⟩, _⟩
      simp at htr
    have hH_nn : ∀ t ∈ H, 0 ≤ t := by
      rintro t ⟨c, _, _, rfl⟩
      simp
    unfold lovaszTheta OrthonormalRepresentation.value
    rw [hempty, Real.sSup_empty]
    exact Real.sInf_nonneg hH_nn
  · obtain ⟨c₀, hc₀_unit, hc₀_nz⟩ := ρ.exists_unit_handle
    have hH_ne : H.Nonempty := ⟨_, c₀, hc₀_unit, hc₀_nz, rfl⟩
    refine le_csInf hH_ne ?_
    rintro t ⟨c, hc_unit, hc_nz, rfl⟩
    obtain ⟨X₀, hX₀⟩ := lovaszThetaFeasible_nonempty G
    refine csSup_le ⟨∑ i, ∑ j, X₀ i j, X₀, hX₀, rfl⟩ ?_
    rintro v ⟨B, hB, rfl⟩
    exact lovaszThetaFeasible_le_handle_cost G hB ρ c hc_unit hc_nz

/-- The standard-basis orthonormal representation of `G` in `ℝ^{|V|}` (sending
each vertex to its own coordinate vector). -/
noncomputable def OrthonormalRepresentation.standard
    {V : Type u} [Fintype V] (G : SimpleGraph V) :
    OrthonormalRepresentation G (Fintype.card V) where
  vec i k := if Fintype.equivFin V i = k then 1 else 0
  unit i := by
    have hsq : ∀ k : Fin (Fintype.card V),
        (if Fintype.equivFin V i = k then (1 : ℝ) else 0) ^ 2 =
          if Fintype.equivFin V i = k then 1 else 0 := by
      intro k; by_cases hk : Fintype.equivFin V i = k <;> simp [hk]
    simp_rw [hsq]
    rw [Finset.sum_ite_eq Finset.univ (Fintype.equivFin V i) (fun _ => (1 : ℝ))]
    simp
  orth i j hij _ := by
    have hne : Fintype.equivFin V i ≠ Fintype.equivFin V j :=
      (Fintype.equivFin V).injective.ne hij
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : Fintype.equivFin V i = k
    · have hj : Fintype.equivFin V j ≠ k := fun h => hne (hi.trans h.symm)
      simp [hi, hj]
    · simp [hi]

/-- `ϑ(G)` is bounded above by the infimum of `ρ.value` over all orthonormal
representations `ρ` of `G` across all dimensions `d`. -/
theorem lovaszTheta_le_sInf_orthonormalRep
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G ≤
      sInf { v : ℝ | ∃ (d : ℕ) (ρ : OrthonormalRepresentation G d), v = ρ.value } := by
  refine le_csInf ⟨_, Fintype.card V, OrthonormalRepresentation.standard G, rfl⟩ ?_
  rintro v ⟨d, ρ, rfl⟩
  exact lovaszTheta_le_orthonormalRep_value G ρ

/-- A proper `k`-colouring of `Gᶜ` (a cover of `G` by `k` cliques) induces an
orthonormal representation of `G` in `ℝ^k` sending vertex `i` to `e_{col i}`. -/
def OrthonormalRepresentation.ofComplColoring
    {V : Type u} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (col : Gᶜ.Coloring (Fin k)) : OrthonormalRepresentation G k where
  vec i a := if col i = a then 1 else 0
  unit i := by
    have hsq : ∀ a : Fin k, (if col i = a then (1 : ℝ) else 0) ^ 2 =
        if col i = a then 1 else 0 := by
      intro a; by_cases h : col i = a <;> simp [h]
    simp_rw [hsq]
    rw [Finset.sum_ite_eq Finset.univ (col i) (fun _ => (1 : ℝ))]
    simp
  orth i j hij hnotadj := by
    have hadjc : Gᶜ.Adj i j := by
      rw [SimpleGraph.compl_adj]; exact ⟨hij, hnotadj⟩
    have hne_col : col i ≠ col j := col.valid hadjc
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hi : col i = a
    · have hj : col j ≠ a := fun h => hne_col (hi.trans h.symm)
      simp [hi, hj]
    · simp [hi]

/-- The orthonormal representation attached to a proper `k`-colouring of `Gᶜ`
has value at most `k` (witnessed by the handle `c = (1/√k)(1, …, 1)`). -/
theorem OrthonormalRepresentation.ofComplColoring_value_le
    {V : Type u} [Fintype V] [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (col : Gᶜ.Coloring (Fin k)) :
    (OrthonormalRepresentation.ofComplColoring col).value ≤ (k : ℝ) := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty V)
  have hk_pos : 0 < k := (col i₀).pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_rpos
  have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := ne_of_gt hsqrt_pos
  let c : Fin k → ℝ := fun _ => (Real.sqrt (k : ℝ))⁻¹
  have hc_unit : ∑ a : Fin k, c a ^ 2 = 1 := by
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow]
    rw [Real.sq_sqrt (le_of_lt hk_rpos), mul_inv_cancel₀ (ne_of_gt hk_rpos)]
  have hc_dot : ∀ i : V,
      ∑ a : Fin k, c a * (OrthonormalRepresentation.ofComplColoring col).vec i a
        = (Real.sqrt (k : ℝ))⁻¹ := by
    intro i
    simp only [OrthonormalRepresentation.ofComplColoring, c, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ (col i) (fun _ => (Real.sqrt (k : ℝ))⁻¹)]
    simp
  have hc_nz : ∀ i : V,
      (∑ a : Fin k, c a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ≠ 0 := by
    intro i; rw [hc_dot i]; exact inv_ne_zero hsqrt_ne
  have hcost : (⨆ i : V, 1 /
      (∑ a : Fin k, c a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ^ 2)
        = (k : ℝ) := by
    have hpt : ∀ i : V, 1 /
        (∑ a : Fin k, c a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ^ 2
          = (k : ℝ) := by
      intro i
      rw [hc_dot i, inv_pow, Real.sq_sqrt (le_of_lt hk_rpos), one_div, inv_inv]
    simp_rw [hpt, ciSup_const]
  have hbdd : BddBelow { t : ℝ | ∃ c' : Fin k → ℝ, (∑ a, c' a ^ 2 = 1) ∧
      (∀ i : V, (∑ a, c' a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ≠ 0) ∧
      t = ⨆ i : V, 1 / (∑ a, c' a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ^ 2 } := by
    refine ⟨0, ?_⟩
    rintro t ⟨c', _, _, rfl⟩
    exact le_trans (by positivity)
      (le_ciSup (Finite.bddAbove_range (fun i : V =>
        1 / (∑ a, c' a * (OrthonormalRepresentation.ofComplColoring col).vec i a) ^ 2)) i₀)
  exact csInf_le hbdd ⟨c, hc_unit, hc_nz, hcost.symm⟩

/-- **Clique-cover bound via orthonormal representations**: for any proper
`k`-colouring of `Gᶜ` (a cover of `G` by `k` cliques), `ϑ(G) ≤ k`. -/
theorem lovaszTheta_le_cliqueCover
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (col : Gᶜ.Coloring (Fin k)) :
    lovaszTheta G ≤ (k : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hempty : { v : ℝ | ∃ X : Matrix V V ℝ,
        lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨X, ⟨_, _, htr, _⟩, _⟩
      simp at htr
    unfold lovaszTheta
    rw [hempty, Real.sSup_empty]
    positivity
  · exact (lovaszTheta_le_orthonormalRep_value G
      (OrthonormalRepresentation.ofComplColoring col)).trans
      (OrthonormalRepresentation.ofComplColoring_value_le col)

/-- The **dual feasible set** of the Lovász θ SDP on `G`: real Hermitian
matrices `M` whose `(i,j)` entry equals `1` whenever `i = j` or `i ≁_G j`
(i.e. off the edges of `G`).  The dual objective is `λ_max(M) = ⨆ i, eig_i(M)`. -/
def lovaszDualFeasible {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (M : Matrix V V ℝ) : Prop :=
  M.IsHermitian ∧ ∀ i j : V, (i = j ∨ ¬ G.Adj i j) → M i j = 1

/-- The dual objective value `λ_max(M)` of a Hermitian dual-feasible matrix:
the largest eigenvalue, `⨆ i, eig_i(M)`. -/
noncomputable def lovaszDualObjective {V : Type u} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) : ℝ :=
  ⨆ i, hM.eigenvalues i

/-- **Hoffman–Lovász spectral ratio expression**:
`|V| · (-λ_min(A)) / (λ_max(A) - λ_min(A))` built from the spectrum of the
real adjacency matrix `G.adjMatrix ℝ`. -/
noncomputable def ratioBound
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  let lam := (G.isHermitian_adjMatrix ℝ).eigenvalues
  (Fintype.card V : ℝ) * (-(⨅ i, lam i)) / ((⨆ i, lam i) - (⨅ i, lam i))

/-- On a nonempty `d`-regular graph `G`, the largest eigenvalue `⨆ i, λ_i(A)` of
the real adjacency matrix equals `d`: `d • I - A` is the PSD graph Laplacian
(giving `λ_i ≤ d`), and the all-ones vector is a nonzero `d`-eigenvector. -/
theorem adjMatrix_iSup_eigenvalues_of_regular
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    (⨆ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i) = (d : ℝ) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let lam : V → ℝ := hA.eigenvalues
  have hrow : ∀ u : V, ∑ w : V, A u w = (d : ℝ) := by
    intro u
    have hu := G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := (1 : ℝ)) (v := u) hreg
    simpa [A, Matrix.mulVec, dotProduct] using hu
  have hAsymm : ∀ u w : V, A u w = A w u := by
    intro u w
    simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
  let L : Matrix V V ℝ := (d : ℝ) • (1 : Matrix V V ℝ) - A
  have hL_herm : L.IsHermitian := by
    ext i j
    simp [L, A, Matrix.conjTranspose_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      G.adj_comm, eq_comm]
  have hL_psd : L.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hL_herm fun x => ?_
    have hstar : star x = x := by ext u; simp [star_trivial]
    rw [hstar]
    have hquad : 2 * (x ⬝ᵥ (L *ᵥ x)) = ∑ u : V, ∑ w : V, A u w * (x u - x w) ^ 2 := by
      have h1 : ∀ u w : V, A u w * (x u - x w) ^ 2 =
          A u w * x u ^ 2 + A u w * x w ^ 2 - 2 * (x u * (A u w * x w)) :=
        fun u w => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ u : V, ∑ w : V, A u w * x u ^ 2) = ∑ u : V, (d : ℝ) * x u ^ 2 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_mul, hrow u]
      have hs2 : (∑ u : V, ∑ w : V, A u w * x w ^ 2) = ∑ w : V, (d : ℝ) * x w ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp_rw [hAsymm _ w]
        rw [← Finset.sum_mul, hrow w]
      have hs3 : (∑ u : V, ∑ w : V, 2 * (x u * (A u w * x w))) = 2 * (x ⬝ᵥ (A *ᵥ x)) := by
        simp only [dotProduct, Matrix.mulVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      have hLx : x ⬝ᵥ (L *ᵥ x) = (∑ u : V, (d : ℝ) * x u ^ 2) - (x ⬝ᵥ (A *ᵥ x)) := by
        simp only [L, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul]
        have hxx : x ⬝ᵥ x = ∑ u : V, x u ^ 2 := by
          simp only [dotProduct, sq]
        rw [hxx, Finset.mul_sum]
      rw [hs1, hs2, hs3, hLx]
      ring
    have hnn : 0 ≤ ∑ u : V, ∑ w : V, A u w * (x u - x w) ^ 2 := by
      refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun w _ => ?_
      have hA_nn : 0 ≤ A u w := by
        by_cases hadj : G.Adj u w <;> simp [A, SimpleGraph.adjMatrix_apply, hadj]
      exact mul_nonneg hA_nn (sq_nonneg _)
    linarith
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU_star : Uᴴ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hd_eq : (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ) = lam := by
      funext i; simp [lam]
    rw [hd_eq] at h
    simpa only [U, Matrix.star_eq_conjTranspose] using h
  have hUAU : Uᴴ * A * U = Matrix.diagonal lam := by
    calc Uᴴ * A * U
        = (Uᴴ * U) * Matrix.diagonal lam * (Uᴴ * U) := by
            rw [hspec]; simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by
            rw [hU_star, Matrix.one_mul, Matrix.mul_one]
  have hULU : Uᴴ * L * U = Matrix.diagonal (fun i => (d : ℝ) - lam i) := by
    have h1 : Uᴴ * L * U = (d : ℝ) • (Uᴴ * U) - Uᴴ * A * U := by
      simp only [L, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one]
    rw [h1, hU_star, hUAU]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hlam_le : ∀ i : V, lam i ≤ (d : ℝ) := by
    intro i
    have hpsd_diag : (Matrix.diagonal (fun j => (d : ℝ) - lam j)).PosSemidef := by
      rw [← hULU]
      exact hL_psd.conjTranspose_mul_mul_same U
    have hnn := Matrix.posSemidef_diagonal_iff.mp hpsd_diag i
    linarith
  let ones : V → ℝ := Function.const V 1
  have hA_ones : A *ᵥ ones = (d : ℝ) • ones := by
    funext u
    simpa [A, ones] using
      G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := (1 : ℝ)) (v := u) hreg
  let w : V → ℝ := Uᴴ *ᵥ ones
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
    have hones0 : ones = 0 := by
      calc ones = (1 : Matrix V V ℝ) *ᵥ ones := (Matrix.one_mulVec ones).symm
        _ = (U * Uᴴ) *ᵥ ones := by rw [hU_mul]
        _ = U *ᵥ w := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hw0, Matrix.mulVec_zero]
    exact one_ne_zero (congrFun hones0 v₀)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  have hDw : Matrix.diagonal lam *ᵥ w = (d : ℝ) • w := by
    dsimp only [w]
    rw [← hUAU, Matrix.mulVec_mulVec, Matrix.mul_assoc (Uᴴ * A) U Uᴴ, hU_mul,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, hA_ones, Matrix.mulVec_smul]
  have hlam_i0 : lam i₀ = (d : ℝ) := by
    have hi := congrFun hDw i₀
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
    exact mul_right_cancel₀ hi₀ hi
  exact le_antisymm (ciSup_le hlam_le) (hlam_i0 ▸ le_ciSup (Finite.bddAbove_range lam) i₀)

/-- Explicit degree form of `ratioBound` on a `d`-regular graph:
`ratioBound G = |V| · (-λ_min) / (d - λ_min)`. -/
theorem ratioBound_eq_of_regular
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ratioBound G =
      (Fintype.card V : ℝ) * (-(⨅ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i)) /
        ((d : ℝ) - (⨅ i, (G.isHermitian_adjMatrix ℝ).eigenvalues i)) := by
  simp only [ratioBound, adjMatrix_iSup_eigenvalues_of_regular G hreg]

/-- **Hoffman–Lovász ratio upper bound** (Lovász 1979, Theorem 9, upper bound):
for any nonempty `d`-regular graph `G` with `0 < d`,
`ϑ(G) ≤ ratioBound G = |V| · (-λ_min(A)) / (d - λ_min(A))`.

Proof: on a `d`-regular graph on `n = |V|` vertices, the matrix
`M := (A - λ_min • I) - ((d - λ_min)/n) • J` annihilates `𝟙` and restricts to
`A - λ_min • I ≽ 0` on `𝟙^⊥`, hence `M` is PSD.  For any Lovász-feasible `B`,
`0 ≤ tr(B * M) = 0 - λ_min - ((d - λ_min)/n) · ∑_{i,j} B_{i,j}`; since
`tr(A) = 0` and `λ_max = d > 0` force `λ_min < 0` (`d - λ_min > 0`), rearranging
yields `∑_{i,j} B_{i,j} ≤ n · (-λ_min) / (d - λ_min) = ratioBound G`. -/
theorem lovaszTheta_le_ratioBound_of_regular
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    lovaszTheta G ≤ ratioBound G := by
  classical
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let lam : V → ℝ := hA.eigenvalues
  set lam_min : ℝ := ⨅ i, lam i
  have hiSup : (⨆ i, lam i) = (d : ℝ) := adjMatrix_iSup_eigenvalues_of_regular G hreg
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  -- `λ_min < 0` because `∑ λ_i = tr(A) = 0` while `⨆ λ_i = d > 0`.
  have hsum_lam : ∑ i : V, lam i = 0 := by
    have htr := hA.trace_eq_sum_eigenvalues
    have htr0 : A.trace = 0 := G.trace_adjMatrix ℝ
    simpa only [htr0, RCLike.ofReal_real_eq_id, id_eq, eq_comm] using htr
  have hlam_min_neg : lam_min < 0 := by
    by_contra hge
    push Not at hge
    have hall_nn : ∀ i : V, 0 ≤ lam i :=
      fun i => le_trans hge (ciInf_le (Finite.bddBelow_range lam) i)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, 0 < lam i₀ := by
      by_contra hle
      push Not at hle
      have hle_sup : (⨆ i, lam i) ≤ 0 := ciSup_le hle
      linarith [hiSup]
    have hsum_pos : 0 < ∑ i : V, lam i :=
      Finset.sum_pos' (fun i _ => hall_nn i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    linarith [hsum_lam]
  have hdenom_pos : 0 < (d : ℝ) - lam_min := by linarith
  let n : ℝ := (Fintype.card V : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : n ≠ 0 := ne_of_gt hn_pos
  -- Step 1: `A - lam_min • 1` is PSD via the spectral theorem.
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  have hU_mul : U * Uᴴ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal lam * Uᴴ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hd_eq : (RCLike.ofReal ∘ hA.eigenvalues : V → ℝ) = lam := by
      funext i; simp [lam]
    rw [hd_eq] at h
    simpa only [U, Matrix.star_eq_conjTranspose] using h
  have hA_sub_psd : (A - lam_min • (1 : Matrix V V ℝ)).PosSemidef := by
    have hdiag_eq : A - lam_min • (1 : Matrix V V ℝ) =
        U * Matrix.diagonal (fun i => lam i - lam_min) * Uᴴ := by
      have hsub : Matrix.diagonal (fun i => lam i - lam_min) =
          Matrix.diagonal lam - lam_min • (1 : Matrix V V ℝ) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hU_mul, ← hspec]
    rw [hdiag_eq]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i => ?_).mul_mul_conjTranspose_same U
    exact sub_nonneg.mpr (ciInf_le (Finite.bddBelow_range lam) i)
  -- Step 2: `M := (A - lam_min • 1) - (((d : ℝ) - lam_min) / n) • J` is PSD.
  let J : Matrix V V ℝ := Matrix.of fun _ _ => 1
  let c : ℝ := ((d : ℝ) - lam_min) / n
  have hc_pos : 0 < c := div_pos hdenom_pos hn_pos
  let M : Matrix V V ℝ := (A - lam_min • (1 : Matrix V V ℝ)) - c • J
  have hM_herm : M.IsHermitian := by
    ext i j
    simp [M, J, A, Matrix.conjTranspose_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply,
      G.adj_comm, eq_comm]
  let ones : V → ℝ := Function.const V 1
  have hA_ones : A *ᵥ ones = (d : ℝ) • ones := by
    funext u
    simpa [A, ones] using
      G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := (1 : ℝ)) (v := u) hreg
  have hJ_ones : J *ᵥ ones = n • ones := by
    funext u
    simp [J, ones, n, Matrix.mulVec, dotProduct]
  have hM_ones : M *ᵥ ones = 0 := by
    funext u
    have hAu := congrFun hA_ones u
    have hJu := congrFun hJ_ones u
    simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hAu, hJu, ones, Function.const_apply,
      smul_eq_mul, mul_one, c]
    field_simp
    ring
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_herm fun x => ?_
    have hstar : star x = x := by ext u; simp [star_trivial]
    rw [hstar]
    let α : ℝ := (∑ u : V, x u) / n
    let y : V → ℝ := x - α • ones
    have hy_sum : ∑ u : V, y u = 0 := by
      simp only [y, Pi.sub_apply, Pi.smul_apply, ones, Function.const_apply, smul_eq_mul,
        mul_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [α, n]
      field_simp
      ring
    have hJ_y : J *ᵥ y = 0 := by
      funext u
      simp [J, Matrix.mulVec, dotProduct, hy_sum]
    have hx_split : x = α • ones + y := by
      funext u; simp [y]
    have hM_x : M *ᵥ x = (A - lam_min • (1 : Matrix V V ℝ)) *ᵥ y := by
      rw [hx_split, Matrix.mulVec_add, Matrix.mulVec_smul, hM_ones, smul_zero, zero_add]
      simp only [M, Matrix.sub_mulVec, Matrix.smul_mulVec, hJ_y, smul_zero, sub_zero]
    have hones_Ay : ones ⬝ᵥ (A *ᵥ y) = 0 := by
      simp only [dotProduct, Matrix.mulVec, ones, Function.const_apply, one_mul]
      rw [Finset.sum_comm]
      have hcol : ∀ w : V, (∑ u : V, A u w * y w) = (d : ℝ) * y w := by
        intro w
        rw [← Finset.sum_mul]
        have hsym : ∀ u : V, A u w = A w u := fun u => by
          simp [A, SimpleGraph.adjMatrix_apply, G.adj_comm]
        simp_rw [hsym]
        have hrow : ∑ u : V, A w u = (d : ℝ) := by
          simpa [Matrix.mulVec, dotProduct, ones] using congrFun hA_ones w
        rw [hrow]
      simp_rw [hcol, ← Finset.mul_sum, hy_sum, mul_zero]
    have hones_orth : ones ⬝ᵥ ((A - lam_min • (1 : Matrix V V ℝ)) *ᵥ y) = 0 := by
      simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, hones_Ay]
      have hones_y : ones ⬝ᵥ y = 0 := by
        simpa [dotProduct, ones] using hy_sum
      rw [hones_y, mul_zero, sub_zero]
    rw [hM_x, hx_split, add_dotProduct, smul_dotProduct, smul_eq_mul, hones_orth,
      mul_zero, zero_add]
    have hstary : star y = y := by ext u; simp [star_trivial]
    rw [← hstary]
    exact hA_sub_psd.dotProduct_mulVec_nonneg y
  -- Step 3: Pair any Lovász-feasible `B` against `M`.
  obtain ⟨X₀, hX₀⟩ := lovaszThetaFeasible_nonempty G
  refine csSup_le ⟨∑ i, ∑ j, X₀ i j, X₀, hX₀, rfl⟩ ?_
  rintro v ⟨B, ⟨_hBHerm, hBPSD, hBtr, hBedge⟩, rfl⟩
  have htr_nn : 0 ≤ ∑ i, ∑ j, B i j * M j i := posSemidef_sum_mul_nonneg hBPSD hM_psd
  have hBA : ∀ i j : V, B i j * A j i = 0 := by
    intro i j
    by_cases hadj : G.Adj j i
    · rw [hBedge i j hadj.symm, zero_mul]
    · simp [A, SimpleGraph.adjMatrix_apply, hadj]
  have hterm : ∀ i j : V,
      B i j * M j i = -(if i = j then lam_min * B i i else 0) - c * B i j := by
    intro i j
    have hMji : M j i = A j i - (if j = i then lam_min else 0) - c := by
      simp [M, J, Matrix.one_apply]
    rw [hMji, mul_sub, mul_sub, hBA i j]
    by_cases hij : i = j
    · subst hij; simp; ring
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at htr_nn
  have hdiag_sum : (∑ i : V, ∑ j : V, if i = j then lam_min * B i i else 0) = lam_min := by
    have hinner : ∀ i : V, (∑ j : V, if i = j then lam_min * B i i else 0) = lam_min * B i i := by
      intro i
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => lam_min * B i i)]
      simp
    simp_rw [hinner, ← Finset.mul_sum, hBtr, mul_one]
  rw [hdiag_sum] at htr_nn
  have hc_le : c * (∑ i : V, ∑ j : V, B i j) ≤ -lam_min := by linarith
  have hobj_le : ∑ i : V, ∑ j : V, B i j ≤ (-lam_min) / c :=
    (le_div_iff₀' hc_pos).mpr hc_le
  have hratio_eq : (-lam_min) / c = ratioBound G := by
    rw [ratioBound_eq_of_regular G hreg]
    dsimp only [c, n, lam_min, lam, A]
    rw [div_div_eq_mul_div, mul_comm]
  rwa [← hratio_eq]

/-! ## The Lovász sandwich theorem

The headline result: `α(G) ≤ ϑ(G) ≤ χ(Ḡ)`.
-/

/-- The independence number of `G`: the size of the largest independent
set.  An independent set of `G` is exactly a clique of the complement
`Gᶜ`, so we define it as the clique number of `Gᶜ` — the value
`sSup {n | ∃ s, Gᶜ.IsNClique n s}` from Mathlib's `SimpleGraph.cliqueNum`. -/
noncomputable def independenceNumber
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  Gᶜ.cliqueNum

/-- The chromatic number of `G`.  A shim around the Mathlib
`SimpleGraph.chromaticNumber`, which lives in `ℕ∞`; we coerce to `ℕ` with
`ENat.toNat`, which sends the (non-finite-colorable) `⊤` case to `0`.  On
a finite vertex type `G` is always colorable, so the `⊤` case never fires
and `chromaticNumber G = G.chromaticNumber.toNat` is the true chromatic
number. -/
noncomputable def chromaticNumber
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  G.chromaticNumber.toNat

/-- **Independence-number bound `α(G) ≤ ϑ(G)`** (Lovász 1979, Theorem 3). -/
theorem alpha_le_lovaszTheta
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (independenceNumber G : ℝ) ≤ lovaszTheta G := by
  classical
  obtain ⟨s, hsclique, hscard⟩ := Gᶜ.exists_isNClique_cliqueNum
  have hα : independenceNumber G = s.card := by rw [independenceNumber, ← hscard]
  rcases Nat.eq_zero_or_pos s.card with hc0 | hcpos
  · rw [hα, hc0]
    simp only [Nat.cast_zero]
    rcases isEmpty_or_nonempty V with hV | hV
    · have hempty : { v : ℝ | ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X ∧
          v = ∑ i, ∑ j, X i j } = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨X, ⟨_, _, htr, _⟩, _⟩
        simp only [Finset.univ_eq_empty, Finset.sum_empty] at htr
        exact one_ne_zero htr.symm
      unfold lovaszTheta; rw [hempty, Real.sSup_empty]
    · exact le_trans zero_le_one (one_le_lovaszTheta G)
  set c : ℝ := (s.card : ℝ) with hcdef
  have hcpos' : (0 : ℝ) < c := by rw [hcdef]; exact_mod_cast hcpos
  set v : V → ℝ := fun i => if i ∈ s then (1 : ℝ) else 0 with hvdef
  set X : Matrix V V ℝ := c⁻¹ • Matrix.vecMulVec v v with hXdef
  have hXapply : ∀ i j, X i j = c⁻¹ * (v i * v j) := by
    intro i j; simp [hXdef, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hvstar : star v = v := by ext i; simp [hvdef]
  have hbaseHerm : (Matrix.vecMulVec v v).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, star_trivial]
    ring
  have hclique : Gᶜ.IsClique (↑s : Set V) := hsclique
  have hfeas : lovaszThetaFeasible G X := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact hbaseHerm.smul (IsSelfAdjoint.all _)
    · have hbase : (Matrix.vecMulVec v (star v)).PosSemidef :=
        Matrix.posSemidef_vecMulVec_self_star v
      rw [hvstar] at hbase
      exact hbase.smul (by positivity)
    · have hvself : ∑ i, v i * v i = (s.card : ℝ) := by
        rw [hvdef]
        simp only [← ite_and, and_self, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum : ∑ i, X i i = c⁻¹ * (s.card : ℝ) := by
        simp only [hXapply, ← Finset.mul_sum, hvself]
      rw [hsum, hcdef]
      field_simp
    · intro i j hadj
      rw [hXapply]
      have hvij : v i * v j = 0 := by
        rw [hvdef]
        by_cases hi : i ∈ s
        · by_cases hj : j ∈ s
          · exfalso
            have hij : i ≠ j := G.ne_of_adj hadj
            have hc : Gᶜ.Adj i j :=
              hclique (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj) hij
            rw [SimpleGraph.compl_adj] at hc
            exact hc.2 hadj
          · simp [hj]
        · simp [hi]
      rw [hvij, mul_zero]
  have hvsum : ∑ i, v i = (s.card : ℝ) := by
    rw [hvdef]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hobj : ∑ i, ∑ j, X i j = (s.card : ℝ) := by
    have hstep : ∑ i, ∑ j, X i j = c⁻¹ * ((∑ i, v i) * (∑ j, v j)) := by
      rw [Finset.sum_mul_sum]
      simp only [hXapply, Finset.mul_sum]
    rw [hstep, hvsum, hcdef]
    field_simp
  have hmem : (s.card : ℝ) ∈ { v : ℝ | ∃ X : Matrix V V ℝ,
      lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } :=
    ⟨X, hfeas, hobj.symm⟩
  rw [hα]
  exact le_trans (le_of_eq rfl) (le_csSup (lovaszTheta_bddAbove G) hmem)

/-! ### The covering bound `ϑ(G) ≤ χ(Ḡ)` (weak duality) -/

/-- **Bilinear Cauchy–Schwarz for a PSD matrix.**  If `X` is positive
semidefinite (real, symmetric), then for any two vectors `u w : V → ℝ`,

    `(u ⬝ᵥ (X *ᵥ w))² ≤ (u ⬝ᵥ (X *ᵥ u)) · (w ⬝ᵥ (X *ᵥ w))`. -/
theorem posSemidef_bilinForm_sq_le
    {V : Type u} [Fintype V] [DecidableEq V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (u w : V → ℝ) :
    (u ⬝ᵥ (X *ᵥ w)) ^ 2 ≤ (u ⬝ᵥ (X *ᵥ u)) * (w ⬝ᵥ (X *ᵥ w)) := by
  have hXT : X.transpose = X := by
    have hH := hX.isHermitian
    ext i j
    have := congrFun (congrFun hH.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using this.symm
  have hsymm : w ⬝ᵥ (X *ᵥ u) = u ⬝ᵥ (X *ᵥ w) := by
    have := Matrix.dotProduct_transpose_mulVec X w u
    rwa [hXT] at this
  set a : ℝ := w ⬝ᵥ (X *ᵥ w) with ha
  set b : ℝ := 2 * (u ⬝ᵥ (X *ᵥ w)) with hb
  set c : ℝ := u ⬝ᵥ (X *ᵥ u) with hc
  have hquad : ∀ t : ℝ, 0 ≤ a * (t * t) + b * t + c := by
    intro t
    have hge := hX.dotProduct_mulVec_nonneg (u + t • w)
    have hstar : star (u + t • w) = u + t • w := by
      ext i; simp [star_trivial]
    rw [hstar] at hge
    have hexp : (u + t • w) ⬝ᵥ (X *ᵥ (u + t • w))
        = c + t * (w ⬝ᵥ (X *ᵥ u)) + t * (u ⬝ᵥ (X *ᵥ w)) + (t * t) * a := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct,
        dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [ha, hc]; ring
    rw [hexp, hsymm] at hge
    nlinarith [hge, hb]
  have hdisc : discrim a b c ≤ 0 := discrim_le_zero hquad
  rw [discrim] at hdisc
  nlinarith [hdisc, hb]

end Graphplay

namespace Graphplay

/-- **Covering bound, primal form.**  For a feasible point `X` of the
Lovász θ SDP on `G` and any proper colouring `C` of the complement `Ḡ`
using colours `Fin k`, the SDP objective is at most `k`: `∑ᵢ ∑ⱼ Xᵢⱼ ≤ k`. -/
theorem lovaszThetaFeasible.objective_le_chromatic_compl
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    {X : Matrix V V ℝ} (hX : lovaszThetaFeasible G X)
    {k : ℕ} (C : Gᶜ.Coloring (Fin k)) :
    ∑ i, ∑ j, X i j ≤ (k : ℝ) := by
  classical
  obtain ⟨_hHerm, hPSD, htr, hedge⟩ := hX
  set y : Fin k → V → ℝ := fun a i => if C i = a then (1 : ℝ) else 0 with hy
  have hpartition : ∀ i, ∑ a, y a i = 1 := by
    intro i
    simp only [hy]
    rw [Finset.sum_ite_eq Finset.univ (C i) (fun _ => (1:ℝ))]
    simp
  set p : Fin k → ℝ := fun a => y a ⬝ᵥ (X *ᵥ y a) with hp
  have hp_nonneg : ∀ a, 0 ≤ p a := by
    intro a
    have := hPSD.dotProduct_mulVec_nonneg (y a)
    rwa [show star (y a) = y a from by ext i; simp [star_trivial]] at this
  set B : Fin k → Fin k → ℝ := fun a b => y a ⬝ᵥ (X *ᵥ y b) with hB
  have hones : (∑ a, y a) = (fun _ => (1 : ℝ)) := by
    funext i; simpa using hpartition i
  have hobj : ∑ i, ∑ j, X i j = ∑ a, ∑ b, B a b := by
    have hmulVec_sum : (X *ᵥ (∑ b, y b)) = ∑ b, (X *ᵥ y b) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hcollapse : ∑ a, ∑ b, B a b
        = (∑ a, y a) ⬝ᵥ (X *ᵥ (∑ b, y b)) := by
      simp only [hB]
      rw [hmulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [dotProduct_sum]
    rw [hcollapse, hones]
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one]
  have hp_sum : ∑ a, p a = 1 := by
    have hpa : ∀ a, p a = ∑ i, (if C i = a then X i i else 0) := by
      intro a
      simp only [hp, dotProduct, Matrix.mulVec, hy]
      rw [show (∑ i, (if C i = a then (1:ℝ) else 0) *
              ∑ j, X i j * (if C j = a then (1:ℝ) else 0))
            = ∑ i, ∑ j, (if C i = a then (1:ℝ) else 0) *
                (if C j = a then (1:ℝ) else 0) * X i j from by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_); ring]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_eq_single i]
      · by_cases hi : C i = a <;> simp [hi]
      · intro j _ hji
        by_cases hi : C i = a
        · by_cases hj : C j = a
          · have hne : i ≠ j := fun h => hji h.symm
            have hnotadjc : ¬ Gᶜ.Adj i j :=
              C.not_adj_of_mem_colorClass (by simpa [SimpleGraph.Coloring.colorClass] using hi)
                (by simpa [SimpleGraph.Coloring.colorClass] using hj)
            have hadj : G.Adj i j := by
              by_contra hadj
              exact hnotadjc (by rw [SimpleGraph.compl_adj]; exact ⟨hne, hadj⟩)
            simp [hedge i j hadj]
          · simp [hj]
        · simp [hi]
      · simp
    have : ∑ a, p a = ∑ a, ∑ i, (if C i = a then X i i else 0) := by
      exact Finset.sum_congr rfl (fun a _ => hpa a)
    rw [this, Finset.sum_comm]
    rw [show (∑ i, ∑ a, (if C i = a then X i i else 0)) = ∑ i, X i i from by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_ite_eq Finset.univ (C i) (fun _ => X i i)]
      simp]
    exact htr
  have hB_cs : ∀ a b, B a b ≤ Real.sqrt (p a) * Real.sqrt (p b) := by
    intro a b
    have hsq : (B a b) ^ 2 ≤ p a * p b := by
      simpa [hB, hp] using posSemidef_bilinForm_sq_le hPSD (y a) (y b)
    have habs : B a b ≤ |B a b| := le_abs_self _
    have : |B a b| = Real.sqrt ((B a b) ^ 2) := by rw [Real.sqrt_sq_eq_abs]
    calc B a b ≤ |B a b| := habs
      _ = Real.sqrt ((B a b) ^ 2) := this
      _ ≤ Real.sqrt (p a * p b) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (p a) * Real.sqrt (p b) := Real.sqrt_mul (hp_nonneg a) _
  calc ∑ i, ∑ j, X i j
      = ∑ a, ∑ b, B a b := hobj
    _ ≤ ∑ a, ∑ b, Real.sqrt (p a) * Real.sqrt (p b) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro b _
        exact hB_cs a b
    _ = (∑ a, Real.sqrt (p a)) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
    _ ≤ (k : ℝ) * ∑ a, (Real.sqrt (p a)) ^ 2 := by
        have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin k)))
          (f := fun a => Real.sqrt (p a))
        simpa using this
    _ = (k : ℝ) * ∑ a, p a := by
        congr 1
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Real.sq_sqrt (hp_nonneg a)]
    _ = (k : ℝ) := by rw [hp_sum, mul_one]

/-- **The covering bound `ϑ(G) ≤ χ(Ḡ)`.**  The Lovász theta number is at
most the chromatic number of the complement (= the clique-cover number of `G`). -/
theorem lovaszTheta_le_chromaticNumber_compl
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    lovaszTheta G ≤ (chromaticNumber Gᶜ : ℝ) := by
  classical
  set k : ℕ := chromaticNumber Gᶜ with hk
  have hcolorable : Gᶜ.Colorable k := by
    rw [hk, chromaticNumber]
    exact Gᶜ.colorable_chromaticNumber_of_fintype
  obtain ⟨C⟩ : Nonempty (Gᶜ.Coloring (Fin k)) := hcolorable
  exact lovaszTheta_le_cliqueCover G C

/-- **Lovász sandwich theorem.**  For every finite simple graph `G`,

    α(G) ≤ ϑ(G) ≤ χ(Ḡ). -/
theorem alpha_le_theta_le_chiBar
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    (independenceNumber G : ℝ) ≤ lovaszTheta G
    ∧ lovaszTheta G ≤ (chromaticNumber Gᶜ : ℝ) :=
  ⟨alpha_le_lovaszTheta G, lovaszTheta_le_chromaticNumber_compl G⟩

/-- **Hoffman's ratio bound** `α(G) ≤ |V|·(-λ_min)/(d - λ_min)` on nonempty `d`-regular
graphs with `d > 0`, through `α(G) ≤ ϑ(G)`. -/
theorem independenceNumber_le_ratioBound_of_regular
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    (independenceNumber G : ℝ) ≤ ratioBound G :=
  (alpha_le_lovaszTheta G).trans (lovaszTheta_le_ratioBound_of_regular G hreg hd)

/-! ## Strong duality with the eigenvalue SDP

Lovász's dual description `ϑ(G) = min λ_max(M)` over real symmetric `M` with
`M i j = 1` on the diagonal and off the edges of `G`.  Weak duality is the Rayleigh
bound `⟨M, S⟩ ≤ λ_max(M)` on the spectraplex; the reverse inequality is the
Sion–von Neumann minimax theorem applied to the bilinear pairing `⟨M, S⟩` on
(spectraplex) × (dual feasible set). -/

/-- Orthogonal diagonalisation of a real symmetric matrix:
`M = U * diagonal λ * Uᴴ` with `Uᴴ * U = 1 = U * Uᴴ`. -/
private theorem exists_orthogonal_diagonalisation
    {V : Type u} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∃ U : Matrix V V ℝ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      M = U * Matrix.diagonal hM.eigenvalues * Uᴴ := by
  refine ⟨hM.eigenvectorUnitary, ?_, ?_, ?_⟩
  · simpa only [Matrix.star_eq_conjTranspose] using
      Unitary.coe_star_mul_self hM.eigenvectorUnitary
  · simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hM.eigenvectorUnitary
  · have h := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hd_eq : (RCLike.ofReal ∘ hM.eigenvalues : V → ℝ) = hM.eigenvalues := by
      funext i; simp
    rw [hd_eq] at h
    simpa only [Matrix.star_eq_conjTranspose] using h

/-- **Rayleigh bound on the spectraplex.**  For a real symmetric `M` and a PSD matrix `S`
of unit trace, `∑ i, ∑ j, M i j * S i j ≤ λ_max(M)`. -/
theorem sum_mul_le_lovaszDualObjective
    {V : Type u} [Fintype V] [DecidableEq V] {M S : Matrix V V ℝ}
    (hM : M.IsHermitian) (hS : S.PosSemidef) (htr : ∑ i, S i i = 1) :
    ∑ i, ∑ j, M i j * S i j ≤ lovaszDualObjective hM := by
  obtain ⟨U, _, hUU, hspec⟩ := exists_orthogonal_diagonalisation hM
  obtain ⟨lmax, hl⟩ : ∃ l : ℝ, l = lovaszDualObjective hM := ⟨_, rfl⟩
  rw [← hl]
  have hle : ∀ i, hM.eigenvalues i ≤ lmax := fun i => by
    rw [hl]; exact le_ciSup (f := hM.eigenvalues) (Finite.bddAbove_range _) i
  have hN : (lmax • (1 : Matrix V V ℝ) - M).PosSemidef := by
    have hEq : lmax • (1 : Matrix V V ℝ) - M =
        U * Matrix.diagonal (fun i => lmax - hM.eigenvalues i) * Uᴴ := by
      have hsub : Matrix.diagonal (fun i => lmax - hM.eigenvalues i) =
          lmax • (1 : Matrix V V ℝ) - Matrix.diagonal hM.eigenvalues := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [hsub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hUU, ← hspec]
    rw [hEq]
    exact (Matrix.posSemidef_diagonal_iff.mpr fun i =>
      sub_nonneg.mpr (hle i)).mul_mul_conjTranspose_same U
  have hnn := posSemidef_sum_mul_nonneg hS hN
  have hsymm : ∀ i j, M j i = M i j := fun i j => by
    have := hM.apply j i
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hN_apply : ∀ i j, (lmax • (1 : Matrix V V ℝ) - M) j i =
      (if j = i then lmax else 0) - M j i := by
    intro i j; simp [Matrix.one_apply]
  have hterm : ∀ i j, S i j * (lmax • (1 : Matrix V V ℝ) - M) j i =
      (if i = j then lmax * S i i else 0) - M i j * S i j := by
    intro i j
    rw [hN_apply, hsymm i j]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      ring
    · have hji : ¬ j = i := fun h => hij h.symm
      simp only [hij, hji, ↓reduceIte]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib] at hnn
  have hdiag : (∑ i : V, ∑ j : V, if i = j then lmax * S i i else 0) = lmax := by
    have hinner : ∀ i : V, (∑ j : V, if i = j then lmax * S i i else 0) = lmax * S i i := by
      intro i
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => lmax * S i i)]
      simp
    simp_rw [hinner, ← Finset.mul_sum, htr, mul_one]
  rw [hdiag] at hnn
  linarith

/-- **Weak SDP duality, pointwise**: every primal-feasible `X` and dual-feasible `M`
satisfy `∑ i, ∑ j, X i j ≤ λ_max(M)`. -/
theorem lovaszThetaFeasible.objective_le_lovaszDualObjective
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {X M : Matrix V V ℝ} (hX : lovaszThetaFeasible G X) (hM : lovaszDualFeasible G M) :
    ∑ i, ∑ j, X i j ≤ lovaszDualObjective hM.1 := by
  obtain ⟨_, hPSD, htr, hedge⟩ := hX
  have hpair : ∑ i, ∑ j, X i j = ∑ i, ∑ j, M i j * X i j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hadj : G.Adj i j
    · rw [hedge i j hadj, mul_zero]
    · rw [hM.2 i j (Or.inr hadj), one_mul]
  rw [hpair]
  exact sum_mul_le_lovaszDualObjective hM.1 hPSD htr

/-- **Weak SDP duality**: `ϑ(G) ≤ λ_max(M)` for every dual-feasible `M`. -/
theorem lovaszTheta_le_lovaszDualObjective
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {M : Matrix V V ℝ} (hM : lovaszDualFeasible G M) :
    lovaszTheta G ≤ lovaszDualObjective hM.1 := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have hempty : { v : ℝ | ∃ X : Matrix V V ℝ,
        lovaszThetaFeasible G X ∧ v = ∑ i, ∑ j, X i j } = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro v ⟨X, ⟨_, _, htr, _⟩, _⟩
      simp at htr
    unfold lovaszTheta lovaszDualObjective
    exact le_of_eq (by rw [hempty, Real.sSup_empty, Real.iSup_of_isEmpty])
  · obtain ⟨X₀, hX₀⟩ := lovaszThetaFeasible_nonempty G
    refine csSup_le ⟨∑ i, ∑ j, X₀ i j, X₀, hX₀, rfl⟩ ?_
    rintro v ⟨X, hX, rfl⟩
    exact hX.objective_le_lovaszDualObjective G hM

/-- The all-ones matrix `J` is dual feasible for every graph. -/
theorem lovaszDualFeasible_allOnes
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszDualFeasible G (Matrix.of fun _ _ => (1 : ℝ)) :=
  ⟨by ext i j; simp [Matrix.conjTranspose_apply], fun _ _ _ => rfl⟩

/-- The top eigenvalue of a real symmetric matrix is attained on the spectraplex, at the
rank-one projection onto a top eigenvector. -/
theorem exists_posSemidef_sum_mul_eq_lovaszDualObjective
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    ∃ S : Matrix V V ℝ, S.PosSemidef ∧ ∑ i, S i i = 1 ∧
      ∑ i, ∑ j, M i j * S i j = lovaszDualObjective hM := by
  obtain ⟨U, hU, _, hspec⟩ := exists_orthogonal_diagonalisation hM
  obtain ⟨i₀, hi₀⟩ := exists_eq_ciSup_of_finite (f := hM.eigenvalues)
  have hvv : ∑ j, U j i₀ * U j i₀ = 1 := by
    have h := congrFun (congrFun hU i₀) i₀
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hMU : M * U = U * Matrix.diagonal hM.eigenvalues := by
    have h := congrArg (fun N : Matrix V V ℝ => N * U) hspec
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one] at h
    exact h
  have hMv : ∀ i, ∑ j, M i j * U j i₀ = U i i₀ * hM.eigenvalues i₀ := by
    intro i
    have h := congrFun (congrFun hMU i) i₀
    rw [Matrix.mul_diagonal] at h
    simpa [Matrix.mul_apply] using h
  refine ⟨Matrix.vecMulVec (fun j => U j i₀) (fun j => U j i₀), ?_, ?_, ?_⟩
  · have h := Matrix.posSemidef_vecMulVec_self_star (fun j => U j i₀)
    rwa [show star (fun j => U j i₀) = fun j => U j i₀ from by ext i; simp] at h
  · simpa [Matrix.vecMulVec_apply] using hvv
  · calc ∑ i, ∑ j, M i j * Matrix.vecMulVec (fun j => U j i₀) (fun j => U j i₀) i j
        = ∑ i, U i i₀ * ∑ j, M i j * U j i₀ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.vecMulVec_apply]; ring
      _ = ∑ i, hM.eigenvalues i₀ * (U i i₀ * U i i₀) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hMv i]; ring
      _ = lovaszDualObjective hM := by
          rw [← Finset.mul_sum, hvv, mul_one]; exact hi₀

/-- The **spectraplex**: real PSD matrices of unit trace. -/
def spectraplex (V : Type u) [Fintype V] : Set (Matrix V V ℝ) :=
  { S | S.PosSemidef ∧ ∑ i, S i i = 1 }

theorem spectraplex_nonempty (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V] :
    (spectraplex V).Nonempty := by
  obtain ⟨X, _, hPSD, htr, _⟩ := lovaszThetaFeasible_nonempty (⊥ : SimpleGraph V)
  exact ⟨X, hPSD, htr⟩

theorem convex_spectraplex (V : Type u) [Fintype V] :
    Convex ℝ (spectraplex V) := by
  rintro S ⟨hS, hStr⟩ T ⟨hT, hTtr⟩ a b ha hb hab
  refine ⟨(hS.smul ha).add (hT.smul hb), ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hStr, hTtr, mul_one]
  exact hab

/-- The spectraplex is compact: it is closed and contained in the cube `[-1, 1]^{V × V}`. -/
theorem isCompact_spectraplex (V : Type u) [Fintype V] [DecidableEq V] :
    IsCompact (spectraplex V) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : V => Set.pi Set.univ fun _ : V =>
      Set.Icc (-1 : ℝ) 1 : Set (Matrix V V ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hset : spectraplex V =
      ({S : Matrix V V ℝ | Sᴴ = S} ∩ ⋂ x : V → ℝ, {S : Matrix V V ℝ | 0 ≤ x ⬝ᵥ (S *ᵥ x)}) ∩
        {S : Matrix V V ℝ | ∑ i, S i i = 1} := by
    ext S
    constructor
    · rintro ⟨hS, htr⟩
      refine ⟨⟨hS.isHermitian, Set.mem_iInter.mpr fun x => ?_⟩, htr⟩
      have h := hS.dotProduct_mulVec_nonneg x
      rwa [show star x = x from by ext u; simp [star_trivial]] at h
    · rintro ⟨⟨hH, hx⟩, htr⟩
      refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_, htr⟩
      rw [show star x = x from by ext u; simp [star_trivial]]
      exact Set.mem_iInter.mp hx x
  have hclosed : IsClosed (spectraplex V) := by
    rw [hset]
    refine ((isClosed_eq (by fun_prop) continuous_id).inter
      (isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).inter
      (isClosed_eq (by fun_prop) continuous_const)
  refine hbox.of_isClosed_subset hclosed ?_
  rintro S ⟨hS, htr⟩ i _ j _
  have hdiag_nn : ∀ k, 0 ≤ S k k := fun k => hS.diag_nonneg
  have hdiag_le : ∀ k, S k k ≤ 1 := fun k => by
    rw [← htr]
    exact Finset.single_le_sum (f := fun k => S k k) (fun k _ => hdiag_nn k) (Finset.mem_univ k)
  have he : ∀ a b : V, (Pi.single a (1 : ℝ)) ⬝ᵥ (S *ᵥ Pi.single b 1) = S a b := by
    intro a b
    rw [single_dotProduct, one_mul]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hsq := posSemidef_bilinForm_sq_le hS (Pi.single i 1) (Pi.single j 1)
  simp only [he] at hsq
  have h1 : S i j ^ 2 ≤ 1 :=
    hsq.trans ((mul_le_mul (hdiag_le i) (hdiag_le j) (hdiag_nn j) zero_le_one).trans
      (le_of_eq (one_mul 1)))
  exact abs_le.mp ((sq_le_one_iff_abs_le_one _).mp h1)

/-- The dual feasible set of the Lovász SDP is convex. -/
theorem convex_lovaszDualFeasible
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Convex ℝ { M : Matrix V V ℝ | lovaszDualFeasible G M } := by
  rintro M ⟨hMH, hM1⟩ N ⟨hNH, hN1⟩ a b _ _ hab
  refine ⟨(hMH.smul (IsSelfAdjoint.all a)).add (hNH.smul (IsSelfAdjoint.all b)),
    fun i j hij => ?_⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hM1 i j hij, hN1 i j hij,
    mul_one]
  exact hab

/-- A real function that is affine along segments is, viewed in `EReal`, both quasiconvex
and quasiconcave on every convex set. -/
private theorem quasiconvexOn_quasiconcaveOn_coe_of_affine
    {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} (hs : Convex ℝ s)
    (g : E → ℝ)
    (hg : ∀ (x y : E) (a b : ℝ), a + b = 1 → g (a • x + b • y) = a * g x + b * g y) :
    QuasiconvexOn ℝ s (fun x => ((g x : ℝ) : EReal)) ∧
      QuasiconcaveOn ℝ s (fun x => ((g x : ℝ) : EReal)) := by
  constructor
  · intro r x hx y hy a b ha hb hab
    refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
    rcases le_total (g x) (g y) with h | h
    · have e : a * g y + b * g y = g y := by rw [← add_mul, hab, one_mul]
      have hle : g (a • x + b • y) ≤ g y := by
        rw [hg x y a b hab]; linarith [mul_le_mul_of_nonneg_left h ha, e]
      exact (EReal.coe_le_coe_iff.mpr hle).trans hy.2
    · have e : a * g x + b * g x = g x := by rw [← add_mul, hab, one_mul]
      have hle : g (a • x + b • y) ≤ g x := by
        rw [hg x y a b hab]; linarith [mul_le_mul_of_nonneg_left h hb, e]
      exact (EReal.coe_le_coe_iff.mpr hle).trans hx.2
  · intro r x hx y hy a b ha hb hab
    refine ⟨hs hx.1 hy.1 ha hb hab, ?_⟩
    rcases le_total (g x) (g y) with h | h
    · have e : a * g x + b * g x = g x := by rw [← add_mul, hab, one_mul]
      have hle : g x ≤ g (a • x + b • y) := by
        rw [hg x y a b hab]; linarith [mul_le_mul_of_nonneg_left h hb, e]
      exact hx.2.trans (EReal.coe_le_coe_iff.mpr hle)
    · have e : a * g y + b * g y = g y := by rw [← add_mul, hab, one_mul]
      have hle : g y ≤ g (a • x + b • y) := by
        rw [hg x y a b hab]; linarith [mul_le_mul_of_nonneg_left h ha, e]
      exact hy.2.trans (EReal.coe_le_coe_iff.mpr hle)

private theorem neg_sum_mul_combo_right
    {V : Type u} [Fintype V] (M S T : Matrix V V ℝ) (a b : ℝ) :
    -(∑ i, ∑ j, M i j * (a • S + b • T) i j) =
      a * -(∑ i, ∑ j, M i j * S i j) + b * -(∑ i, ∑ j, M i j * T i j) := by
  have h : ∑ i, ∑ j, M i j * (a • S + b • T) i j =
      a * ∑ i, ∑ j, M i j * S i j + b * ∑ i, ∑ j, M i j * T i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; ring

private theorem neg_sum_mul_combo_left
    {V : Type u} [Fintype V] (M N S : Matrix V V ℝ) (a b : ℝ) :
    -(∑ i, ∑ j, (a • M + b • N) i j * S i j) =
      a * -(∑ i, ∑ j, M i j * S i j) + b * -(∑ i, ∑ j, N i j * S i j) := by
  have h : ∑ i, ∑ j, (a • M + b • N) i j * S i j =
      a * ∑ i, ∑ j, M i j * S i j + b * ∑ i, ∑ j, N i j * S i j := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h]; ring

/-- Against every point `S` of the spectraplex there is a dual-feasible `M` with
`⟨M, S⟩ ≤ ϑ(G)`: `M = J` when `S` is primal feasible, and otherwise `J` shifted along an
edge `{p, q}` on which `S p q ≠ 0`. -/
private theorem exists_lovaszDualFeasible_sum_mul_le
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Matrix V V ℝ} (hS : S.PosSemidef) (htr : ∑ i, S i i = 1) :
    ∃ M : Matrix V V ℝ, lovaszDualFeasible G M ∧
      ∑ i, ∑ j, M i j * S i j ≤ lovaszTheta G := by
  by_cases hedge : ∀ i j, G.Adj i j → S i j = 0
  · refine ⟨Matrix.of fun _ _ => (1 : ℝ), lovaszDualFeasible_allOnes G, ?_⟩
    have hfeas : lovaszThetaFeasible G S := ⟨hS.isHermitian, hS, htr, hedge⟩
    have hJ : ∑ i, ∑ j, (Matrix.of fun _ _ => (1 : ℝ)) i j * S i j = ∑ i, ∑ j, S i j := by
      simp
    rw [hJ]
    exact le_csSup (lovaszTheta_bddAbove G) ⟨S, hfeas, rfl⟩
  · push Not at hedge
    obtain ⟨p, q, hadj, hne⟩ := hedge
    have hpq : p ≠ q := G.ne_of_adj hadj
    have hsymm : S q p = S p q := by
      have := hS.isHermitian.apply q p
      simpa [Matrix.conjTranspose_apply] using this.symm
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (2 * S p q) = lovaszTheta G - ∑ i, ∑ j, S i j :=
      ⟨(lovaszTheta G - ∑ i, ∑ j, S i j) / (2 * S p q),
        div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hne)⟩
    let M : Matrix V V ℝ := Matrix.of fun a b =>
      1 + t * ((if a = p ∧ b = q then 1 else 0) + (if a = q ∧ b = p then 1 else 0))
    have hM_apply : ∀ a b, M a b =
        1 + t * ((if a = p ∧ b = q then 1 else 0) + (if a = q ∧ b = p then 1 else 0)) :=
      fun _ _ => rfl
    refine ⟨M, ⟨?_, ?_⟩, ?_⟩
    · ext a b
      rw [Matrix.conjTranspose_apply, star_trivial, hM_apply, hM_apply]
      congr 2
      rw [add_comm]
      simp only [and_comm]
    · intro a b hab
      have h1 : ¬ (a = p ∧ b = q) := by
        rintro ⟨ha, hb⟩
        rcases hab with h | h
        · exact hpq (ha.symm.trans (h.trans hb))
        · exact h (by rw [ha, hb]; exact hadj)
      have h2 : ¬ (a = q ∧ b = p) := by
        rintro ⟨ha, hb⟩
        rcases hab with h | h
        · exact hpq (hb.symm.trans (h.symm.trans ha))
        · exact h (by rw [ha, hb]; exact hadj.symm)
      rw [hM_apply]
      simp only [h1, h2, ↓reduceIte, add_zero, mul_zero]
    · have hsingle : ∀ p' q' : V,
          ∑ a, ∑ b, (if a = p' ∧ b = q' then (1 : ℝ) else 0) * S a b = S p' q' := by
        intro p' q'
        rw [Finset.sum_eq_single p', Finset.sum_eq_single q']
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro a _ ha; exact Finset.sum_eq_zero fun b _ => by simp [ha]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hterm : ∀ a b, M a b * S a b = S a b +
          t * ((if a = p ∧ b = q then (1 : ℝ) else 0) * S a b +
            (if a = q ∧ b = p then (1 : ℝ) else 0) * S a b) := fun a b => by
        rw [hM_apply]; ring
      have hsum : ∑ a, ∑ b, M a b * S a b =
          (∑ a, ∑ b, S a b) + t * (S p q + S q p) := by
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          hsingle]
      rw [hsum, hsymm]
      exact le_of_eq (by linear_combination ht)

/-- **Vanishing duality gap**: for every `ε > 0` some dual-feasible `M` has
`λ_max(M) < ϑ(G) + ε`. -/
theorem exists_lovaszDualFeasible_objective_lt
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) :
    ∃ M : Matrix V V ℝ, ∃ hM : lovaszDualFeasible G M,
      lovaszDualObjective hM.1 < lovaszTheta G + ε := by
  let f : Matrix V V ℝ → Matrix V V ℝ → EReal :=
    fun S M => ((-(∑ i, ∑ j, M i j * S i j) : ℝ) : EReal)
  have helem : ∀ i j : V, Continuous fun S : Matrix V V ℝ => S i j :=
    fun i j => continuous_id.matrix_elem i j
  have hcontS : ∀ M : Matrix V V ℝ, Continuous fun S : Matrix V V ℝ => f S M := fun M =>
    continuous_coe_real_ereal.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => continuous_const.mul (helem i j)).neg
  have hcontM : ∀ S : Matrix V V ℝ, Continuous fun M : Matrix V V ℝ => f S M := fun S =>
    continuous_coe_real_ereal.comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (helem i j).mul continuous_const).neg
  have hminimax :
      (⨅ S ∈ spectraplex V, ⨆ M ∈ { M : Matrix V V ℝ | lovaszDualFeasible G M }, f S M) =
        ⨆ M ∈ { M : Matrix V V ℝ | lovaszDualFeasible G M }, ⨅ S ∈ spectraplex V, f S M :=
    Sion.minimax' (spectraplex_nonempty V) (convex_spectraplex V) (isCompact_spectraplex V)
      (fun M _ => (hcontS M).lowerSemicontinuous.lowerSemicontinuousOn _)
      (fun M _ => (quasiconvexOn_quasiconcaveOn_coe_of_affine (convex_spectraplex V)
        (fun S => -(∑ i, ∑ j, M i j * S i j))
        (fun S T a b _ => neg_sum_mul_combo_right M S T a b)).1)
      (convex_lovaszDualFeasible G)
      (fun S _ => (hcontM S).upperSemicontinuous.upperSemicontinuousOn _)
      (fun S _ => (quasiconvexOn_quasiconcaveOn_coe_of_affine (convex_lovaszDualFeasible G)
        (fun M => -(∑ i, ∑ j, M i j * S i j))
        (fun M N a b _ => neg_sum_mul_combo_left M N S a b)).2)
  have hlow : ((-(lovaszTheta G) : ℝ) : EReal) ≤
      ⨅ S ∈ spectraplex V, ⨆ M ∈ { M : Matrix V V ℝ | lovaszDualFeasible G M }, f S M := by
    refine le_iInf₂ fun S hS => ?_
    obtain ⟨M, hM, hle⟩ := exists_lovaszDualFeasible_sum_mul_le G hS.1 hS.2
    exact le_iSup₂_of_le M hM (EReal.coe_le_coe_iff.mpr (neg_le_neg hle))
  have hlt : ((-(lovaszTheta G + ε) : ℝ) : EReal) <
      ⨆ M ∈ { M : Matrix V V ℝ | lovaszDualFeasible G M }, ⨅ S ∈ spectraplex V, f S M :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) (hlow.trans hminimax.le)
  obtain ⟨M, hM, hMlt⟩ := lt_biSup_iff.mp hlt
  obtain ⟨S, hS, htr, hSeq⟩ := exists_posSemidef_sum_mul_eq_lovaszDualObjective hM.1
  have hle : (⨅ S ∈ spectraplex V, f S M) ≤ ((-(lovaszDualObjective hM.1) : ℝ) : EReal) :=
    iInf₂_le_of_le S ⟨hS, htr⟩
      (le_of_eq (congrArg (fun r : ℝ => ((-r : ℝ) : EReal)) hSeq))
  have hreal := EReal.coe_lt_coe_iff.mp (lt_of_lt_of_le hMlt hle)
  exact ⟨M, hM, by linarith⟩

/-- **Strong duality for the Lovász SDP** (Lovász 1979, Theorem 3):
`ϑ(G) = inf λ_max(M)` over real symmetric `M` with `M i j = 1` whenever `i = j` or
`i ≁ j`. -/
theorem lovaszTheta_eq_dualSDP
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G = sInf
      { v : ℝ | ∃ M : Matrix V V ℝ, ∃ hM : lovaszDualFeasible G M,
          v = lovaszDualObjective hM.1 } := by
  set T : Set ℝ := { v : ℝ | ∃ M : Matrix V V ℝ, ∃ hM : lovaszDualFeasible G M,
    v = lovaszDualObjective hM.1 }
  have hne : T.Nonempty := ⟨_, _, lovaszDualFeasible_allOnes G, rfl⟩
  have hlower : ∀ v ∈ T, lovaszTheta G ≤ v := by
    rintro v ⟨M, hM, rfl⟩
    exact lovaszTheta_le_lovaszDualObjective G hM
  refine le_antisymm (le_csInf hne hlower) ?_
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM, hM_lt⟩ := exists_lovaszDualFeasible_objective_lt G (sub_pos.mpr hlt)
  have hle : sInf T ≤ lovaszDualObjective hM.1 := csInf_le ⟨_, hlower⟩ ⟨M, hM, rfl⟩
  linarith

/-! ## The fractional chromatic number and the refined sandwich

`α(G) ≤ ϑ(G) ≤ χ_f(Ḡ) ≤ χ(Ḡ)`: the Lovász number sits below the *fractional*
clique-cover number, which in turn sits below the integral one. -/

/-- The **fractional chromatic number** `χ_f(G)`: the least total weight of a nonnegative
weighting `w` of the independent sets of `G` (cliques of `Gᶜ`) in which the sets through
each vertex carry total weight at least `1`. -/
noncomputable def fractionalChromaticNumber
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℝ :=
  sInf { t : ℝ | ∃ w : Finset V → ℝ,
    (∀ S : Finset V, 0 ≤ w S) ∧
    (∀ S : Finset V, w S ≠ 0 → Gᶜ.IsClique (↑S : Set V)) ∧
    (∀ v : V, 1 ≤ ∑ S with v ∈ S, w S) ∧
    t = ∑ S, w S }

/-- **Fractional clique-cover bound, primal form.**  Let `X` be feasible for the Lovász
SDP on `G`, and let `w ≥ 0` weight the cliques of `G` so that the cliques through each
vertex carry total weight at least `1`.  Then `∑ i, ∑ j, X i j ≤ ∑ S, w S`.

With `c i = ∑_{S ∋ i} w S ≥ 1` and `y_S = 1_S / c`, the vectors `w S • y_S` sum to the
all-ones vector, `y_Sᵀ X y_T ≤ (y_Sᵀ X y_S + y_Tᵀ X y_T) / 2`, and
`y_Sᵀ X y_S = ∑_{i ∈ S} X i i / c i ^ 2` because `X` vanishes on the edges inside `S`. -/
theorem lovaszThetaFeasible.objective_le_fractionalCliqueCover
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {X : Matrix V V ℝ} (hX : lovaszThetaFeasible G X)
    (w : Finset V → ℝ) (hw : ∀ S, 0 ≤ w S)
    (hclique : ∀ S : Finset V, w S ≠ 0 → G.IsClique (↑S : Set V))
    (hcover : ∀ v : V, 1 ≤ ∑ S with v ∈ S, w S) :
    ∑ i, ∑ j, X i j ≤ ∑ S, w S := by
  classical
  obtain ⟨_hHerm, hPSD, htr, hedge⟩ := hX
  obtain ⟨c, hc_def⟩ : ∃ c : V → ℝ, ∀ i, c i = ∑ S with i ∈ S, w S := ⟨_, fun _ => rfl⟩
  have hc : ∀ i, 1 ≤ c i := fun i => by rw [hc_def]; exact hcover i
  have hc_ne : ∀ i, c i ≠ 0 := fun i => (lt_of_lt_of_le one_pos (hc i)).ne'
  obtain ⟨y, hy⟩ : ∃ y : Finset V → V → ℝ,
      ∀ S i, y S i = if i ∈ S then (c i)⁻¹ else 0 := ⟨_, fun _ _ => rfl⟩
  have h_one : ∀ i, ∑ S, w S * y S i = 1 := by
    intro i
    simp only [hy, mul_ite, mul_zero]
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← hc_def]
    exact mul_inv_cancel₀ (hc_ne i)
  have hones : (∑ S, w S • y S) = fun _ => (1 : ℝ) := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h_one i
  have hobj : ∑ i, ∑ j, X i j = ∑ S, ∑ T, (w S • y S) ⬝ᵥ (X *ᵥ (w T • y T)) := by
    have hmulVec_sum : (X *ᵥ (∑ T, w T • y T)) = ∑ T, (X *ᵥ (w T • y T)) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum]
    have hcollapse : ∑ S, ∑ T, (w S • y S) ⬝ᵥ (X *ᵥ (w T • y T))
        = (∑ S, w S • y S) ⬝ᵥ (X *ᵥ (∑ T, w T • y T)) := by
      rw [hmulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      rw [dotProduct_sum]
    rw [hcollapse, hones]
    simp only [dotProduct, Matrix.mulVec, one_mul, mul_one]
  obtain ⟨p, hp⟩ : ∃ p : Finset V → ℝ, ∀ S, p S = y S ⬝ᵥ (X *ᵥ y S) := ⟨_, fun _ => rfl⟩
  have hp_nonneg : ∀ S, 0 ≤ p S := by
    intro S
    have h := hPSD.dotProduct_mulVec_nonneg (y S)
    rw [hp]
    rwa [show star (y S) = y S from by ext i; simp [star_trivial]] at h
  have hB : ∀ S T, (w S • y S) ⬝ᵥ (X *ᵥ (w T • y T)) =
      w S * w T * (y S ⬝ᵥ (X *ᵥ y T)) := by
    intro S T
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hcs : ∀ S T, y S ⬝ᵥ (X *ᵥ y T) ≤ (p S + p T) / 2 := by
    intro S T
    have hsq := posSemidef_bilinForm_sq_le hPSD (y S) (y T)
    rw [← hp, ← hp] at hsq
    by_contra hgt
    push Not at hgt
    have hpos : 0 < y S ⬝ᵥ (X *ᵥ y T) + (p S + p T) / 2 := by
      linarith [hp_nonneg S, hp_nonneg T]
    nlinarith [sq_nonneg (p S - p T), mul_pos (sub_pos.mpr hgt) hpos]
  have hdiagS : ∀ S, w S * p S =
      w S * ∑ i, if i ∈ S then X i i * ((c i)⁻¹) ^ 2 else 0 := by
    intro S
    by_cases hw0 : w S = 0
    · rw [hw0, zero_mul, zero_mul]
    · congr 1
      rw [hp]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ S
      · have hrow : ∑ j, X i j * y S j = X i i * (c i)⁻¹ := by
          rw [Finset.sum_eq_single i]
          · rw [hy]; simp only [hi, ↓reduceIte]
          · intro j _ hji
            by_cases hj : j ∈ S
            · rw [hedge i j (hclique S hw0 (Finset.mem_coe.mpr hi) (Finset.mem_coe.mpr hj)
                (Ne.symm hji)), zero_mul]
            · rw [hy]; simp only [hj, ↓reduceIte, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hrow, hy]
        simp only [hi, ↓reduceIte]
        ring
      · rw [hy]; simp only [hi, ↓reduceIte, zero_mul]
  have hQ : ∑ S, w S * p S ≤ 1 := by
    have hswap : ∑ S, w S * p S = ∑ i, c i * (X i i * ((c i)⁻¹) ^ 2) := by
      rw [Finset.sum_congr rfl fun S _ => hdiagS S]
      simp only [Finset.mul_sum, mul_ite, mul_zero]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_filter, ← Finset.sum_mul, ← hc_def]
    rw [hswap]
    refine le_of_le_of_eq (Finset.sum_le_sum fun i _ => ?_) htr
    have hXii : 0 ≤ X i i := hPSD.diag_nonneg
    have hinv_le : (c i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hc i)
    have hci : c i * (X i i * ((c i)⁻¹) ^ 2) = X i i * (c i)⁻¹ := by
      have h : c i * (X i i * ((c i)⁻¹) ^ 2) = X i i * (c i * (c i)⁻¹ * (c i)⁻¹) := by ring
      rw [h, mul_inv_cancel₀ (hc_ne i), one_mul]
    rw [hci]
    exact mul_le_of_le_one_right hXii hinv_le
  have hW_nonneg : 0 ≤ ∑ S, w S := Finset.sum_nonneg fun S _ => hw S
  calc ∑ i, ∑ j, X i j
      = ∑ S, ∑ T, w S * w T * (y S ⬝ᵥ (X *ᵥ y T)) := by
        rw [hobj]
        exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => hB S T
    _ ≤ ∑ S, ∑ T, w S * w T * ((p S + p T) / 2) := by
        refine Finset.sum_le_sum fun S _ => Finset.sum_le_sum fun T _ => ?_
        exact mul_le_mul_of_nonneg_left (hcs S T) (mul_nonneg (hw S) (hw T))
    _ = (∑ S, w S) * ∑ S, w S * p S := by
        have hsplit : ∀ S T, w S * w T * ((p S + p T) / 2) =
            w S * p S * w T / 2 + w S * (w T * p T) / 2 := fun S T => by ring
        simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring
    _ ≤ (∑ S, w S) * 1 := mul_le_mul_of_nonneg_left hQ hW_nonneg
    _ = ∑ S, w S := mul_one _

/-- A proper `k`-colouring is a fractional colouring of total weight `k`: weight each
subset by the number of colours whose colour class it is. -/
private theorem natCast_mem_fractionalColoringValues
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {k : ℕ} (C : G.Coloring (Fin k)) :
    (k : ℝ) ∈ { t : ℝ | ∃ w : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ w S) ∧
      (∀ S : Finset V, w S ≠ 0 → Gᶜ.IsClique (↑S : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ S with v ∈ S, w S) ∧
      t = ∑ S, w S } := by
  classical
  have hite : ∀ (q : Prop) [Decidable q], (0 : ℝ) ≤ if q then 1 else 0 := fun q _ => by
    split_ifs <;> norm_num
  obtain ⟨cls, hcls⟩ : ∃ cls : Fin k → Finset V, ∀ a v, v ∈ cls a ↔ C v = a :=
    ⟨fun a => Finset.univ.filter fun v => C v = a, fun a v => by simp⟩
  refine ⟨fun S => ∑ a : Fin k, if cls a = S then (1 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
  · intro S
    exact Finset.sum_nonneg fun a _ => hite _
  · intro S hS
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    have haS : cls a = S := by
      by_contra hne
      exact ha (by simp [hne])
    intro x hx y hy hxy
    rw [← haS, Finset.mem_coe, hcls] at hx hy
    rw [SimpleGraph.compl_adj]
    exact ⟨hxy, fun hadj => C.valid hadj (hx.trans hy.symm)⟩
  · intro v
    have hmem : cls (C v) ∈ Finset.univ.filter (fun S : Finset V => v ∈ S) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcls (C v) v).mpr rfl⟩
    have hone : (1 : ℝ) ≤ ∑ a : Fin k, if cls a = cls (C v) then (1 : ℝ) else 0 := by
      have h := Finset.single_le_sum
        (f := fun a : Fin k => if cls a = cls (C v) then (1 : ℝ) else 0)
        (fun a _ => hite _) (Finset.mem_univ (C v))
      simpa using h
    exact hone.trans (Finset.single_le_sum
      (f := fun S : Finset V => ∑ a : Fin k, if cls a = S then (1 : ℝ) else 0)
      (fun S _ => Finset.sum_nonneg fun a _ => hite _) hmem)
  · show (k : ℝ) = ∑ S : Finset V, ∑ a : Fin k, if cls a = S then (1 : ℝ) else 0
    rw [Finset.sum_comm]
    simp

/-- The total weights of fractional colourings are bounded below by `0`. -/
private theorem bddBelow_fractionalColoringValues
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    BddBelow { t : ℝ | ∃ w : Finset V → ℝ,
      (∀ S : Finset V, 0 ≤ w S) ∧
      (∀ S : Finset V, w S ≠ 0 → Gᶜ.IsClique (↑S : Set V)) ∧
      (∀ v : V, 1 ≤ ∑ S with v ∈ S, w S) ∧
      t = ∑ S, w S } := by
  refine ⟨0, ?_⟩
  rintro t ⟨w, hw, -, -, rfl⟩
  exact Finset.sum_nonneg fun S _ => hw S

/-- `χ_f(G) ≤ χ(G)`. -/
theorem fractionalChromaticNumber_le_chromaticNumber
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    fractionalChromaticNumber G ≤ (chromaticNumber G : ℝ) := by
  obtain ⟨C⟩ : Nonempty (G.Coloring (Fin (chromaticNumber G))) :=
    G.colorable_chromaticNumber_of_fintype
  exact csInf_le (bddBelow_fractionalColoringValues G)
    (natCast_mem_fractionalColoringValues G C)

/-- `1 ≤ χ_f(G)` on a nonempty vertex type: the sets through any one vertex already
carry weight `1`. -/
theorem one_le_fractionalChromaticNumber
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ fractionalChromaticNumber G := by
  obtain ⟨C⟩ : Nonempty (G.Coloring (Fin (chromaticNumber G))) :=
    G.colorable_chromaticNumber_of_fintype
  refine le_csInf ⟨_, natCast_mem_fractionalColoringValues G C⟩ ?_
  rintro t ⟨w, hw, -, hcover, rfl⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  exact (hcover v).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun S _ _ => hw S)

/-- **`ϑ(G) ≤ χ_f(Ḡ)`**: the Lovász number is at most the fractional clique-cover number. -/
theorem lovaszTheta_le_fractionalChromaticNumber_compl
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G ≤ fractionalChromaticNumber Gᶜ := by
  obtain ⟨C⟩ : Nonempty (Gᶜ.Coloring (Fin (chromaticNumber Gᶜ))) :=
    Gᶜ.colorable_chromaticNumber_of_fintype
  refine le_csInf ⟨_, natCast_mem_fractionalColoringValues Gᶜ C⟩ ?_
  rintro t ⟨w, hw, hclique, hcover, rfl⟩
  refine Real.sSup_le ?_ (Finset.sum_nonneg fun S _ => hw S)
  rintro v ⟨X, hX, rfl⟩
  refine hX.objective_le_fractionalCliqueCover G w hw (fun S hS => ?_) hcover
  have h := hclique S hS
  rwa [compl_compl] at h

/-- **Refined Lovász sandwich**: `α(G) ≤ ϑ(G) ≤ χ_f(Ḡ) ≤ χ(Ḡ)`. -/
theorem alpha_le_theta_le_fractionalChiBar_le_chiBar
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (independenceNumber G : ℝ) ≤ lovaszTheta G
    ∧ lovaszTheta G ≤ fractionalChromaticNumber Gᶜ
    ∧ fractionalChromaticNumber Gᶜ ≤ (chromaticNumber Gᶜ : ℝ) :=
  ⟨alpha_le_lovaszTheta G, lovaszTheta_le_fractionalChromaticNumber_compl G,
    fractionalChromaticNumber_le_chromaticNumber Gᶜ⟩

/-! ## Equitable-partition monotonicity (Tower 1 ↔ Tower 2 bridge) -/

/-- The **quotient graph** of an equitable partition: vertices are
cells, with distinct cells `i ~ j` adjacent iff some (equivalently,
every) representative of cell `i` has nonzero branching number into cell
`j`, *or* vice versa. -/
noncomputable def EquitablePartition.quotientLTGraph
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    {G : WeightedGraph V} (P : EquitablePartition G I) :
    SimpleGraph I where
  Adj i j := i ≠ j ∧ (P.quotient i j ≠ 0 ∨ P.quotient j i ≠ 0)
  symm := ⟨by
    rintro i j ⟨hne, hQ⟩
    exact ⟨hne.symm, hQ.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- The quotient matrix of the **discrete** (singleton) partition of
`SimpleGraph.toWeighted G` is exactly the `0/1` adjacency matrix of `G`. -/
theorem EquitablePartition.discrete_toWeighted_quotient_apply
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (EquitablePartition.discrete (SimpleGraph.toWeighted G)).quotient i j
      = (G.adjMatrix ℂ) i j := by
  classical
  rw [EquitablePartition.quotient_apply _ i j i rfl]
  simp only [EquitablePartition.branching, EquitablePartition.discrete, id_eq]
  rw [Finset.sum_eq_single j]
  · simp [SimpleGraph.toWeighted]
  · intro z _ hzj; simp [hzj]
  · simp

/-- The `quotientLTGraph` of the **discrete** (singleton) equitable partition
of `G` is `G` itself. -/
theorem EquitablePartition.discrete_toWeighted_quotientLTGraph_eq
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (EquitablePartition.discrete (SimpleGraph.toWeighted G)).quotientLTGraph = G := by
  classical
  have hQne : ∀ i j : V,
      (EquitablePartition.discrete (SimpleGraph.toWeighted G)).quotient i j ≠ 0
        ↔ G.Adj i j := by
    intro i j
    rw [EquitablePartition.discrete_toWeighted_quotient_apply G i j]
    by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]
  ext i j
  simp only [EquitablePartition.quotientLTGraph]
  constructor
  · rintro ⟨_hne, h⟩
    rcases h with h | h
    · exact (hQne i j).mp h
    · exact ((hQne j i).mp h).symm
  · intro hadj
    exact ⟨G.ne_of_adj hadj, Or.inl ((hQne i j).mpr hadj)⟩

/-- **Equitable-quotient monotonicity of `ϑ` (unconditional)** (Bachman–Tamon
arXiv:1108.0339, §4).  Whenever every cell of an equitable partition `P` is
nonempty (`∀ i, 0 < P.cellCard i`), `ϑ(G/P) ≤ ϑ(G)`.

Proof: pick a representative `r i ∈ C_i` for each cell (`P.cells (r i) = i`, so
`r : I → V` is injective) and define `E u i = 1` if `u = r i` else `0`.  For any
feasible `X̃` on `P.quotientLTGraph`, the congruent lift `X = E * X̃ * Eᴴ` is
Hermitian PSD (`mul_mul_conjTranspose_same`), has unit trace and unchanged total
sum by injectivity of `r`, and vanishes on every host edge `G.Adj u v` because
`G.Adj (r i) (r j)` forces a positive branching weight `P.quotient i j ≠ 0` and
`i ≠ j`, hence `P.quotientLTGraph.Adj i j`. -/
theorem lovaszTheta_via_equitable_partition
    {V : Type u} [Fintype V] [DecidableEq V]
    {I : Type v} [Fintype I] [DecidableEq I]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (P : EquitablePartition (SimpleGraph.toWeighted G) I)
    [DecidableRel P.quotientLTGraph.Adj]
    (hne : ∀ i, 0 < P.cellCard i) :
    lovaszTheta P.quotientLTGraph ≤ lovaszTheta G := by
  classical
  have hex : ∀ i : I, ∃ w : V, P.cells w = i := by
    intro i
    have hpos : 0 < (Finset.univ.filter (fun w : V => P.cells w = i)).card := by
      have h := hne i
      unfold EquitablePartition.cellCard at h
      exact_mod_cast h
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let r : I → V := fun i => (hex i).choose
  have hr : ∀ i : I, P.cells (r i) = i := fun i => (hex i).choose_spec
  have hr_inj : Function.Injective r := by
    intro i j hij
    calc i = P.cells (r i) := (hr i).symm
      _ = P.cells (r j) := by rw [hij]
      _ = j := hr j
  set SI : Set ℝ :=
    { v : ℝ | ∃ X : Matrix I I ℝ, lovaszThetaFeasible P.quotientLTGraph X ∧
        v = ∑ i, ∑ j, X i j }
  set SV : Set ℝ :=
    { v : ℝ | ∃ X : Matrix V V ℝ, lovaszThetaFeasible G X ∧
        v = ∑ u, ∑ w, X u w }
  by_cases hI : Nonempty I
  · have hV : Nonempty V := ⟨r hI.some⟩
    have hSI_ne : SI.Nonempty := by
      obtain ⟨X0, hX0⟩ := lovaszThetaFeasible_nonempty P.quotientLTGraph
      exact ⟨∑ i, ∑ j, X0 i j, X0, hX0, rfl⟩
    have hSV_bdd : BddAbove SV := lovaszTheta_bddAbove G
    have hsub : SI ⊆ SV := by
      rintro val ⟨Xt, ⟨_hHt, hPSDt, htrt, hedget⟩, rfl⟩
      let E : Matrix V I ℝ := Matrix.of fun u i => if u = r i then 1 else 0
      let X : Matrix V V ℝ := E * Xt * Eᴴ
      have hX_apply : ∀ u w : V,
          X u w = ∑ i : I, ∑ j : I, if u = r i ∧ w = r j then Xt i j else 0 := by
        intro u w
        dsimp only [X]
        rw [Matrix.mul_apply]
        have h1 : ∀ j : I, (E * Xt) u j * Eᴴ j w =
            ∑ i : I, (if u = r i ∧ w = r j then Xt i j else 0) := by
          intro j
          rw [Matrix.mul_apply, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hu : u = r i <;> by_cases hw : w = r j <;>
            simp [E, Matrix.conjTranspose_apply, hu, hw]
        rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
      have hX_psd : X.PosSemidef := hPSDt.mul_mul_conjTranspose_same E
      have hX_herm : X.IsHermitian := hX_psd.isHermitian
      have hX_tr : ∑ u : V, X u u = 1 := by
        simp_rw [hX_apply]
        rw [Finset.sum_comm]
        have hdiag_i : ∀ i : I,
            (∑ x : V, ∑ j : I, if x = r i ∧ x = r j then Xt i j else 0) = Xt i i := by
          intro i
          rw [Finset.sum_comm, Finset.sum_eq_single i]
          · simp
          · intro j _ hji
            apply Finset.sum_eq_zero
            intro x _
            have hne_r : r i ≠ r j := fun h => hji (hr_inj h.symm)
            by_cases hxi : x = r i
            · subst hxi; simp [hne_r]
            · simp [hxi]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [Finset.sum_congr rfl fun i _ => hdiag_i i, htrt]
      have hX_edge : ∀ u w : V, G.Adj u w → X u w = 0 := by
        intro u w hadj
        rw [hX_apply]
        apply Finset.sum_eq_zero; intro i _
        apply Finset.sum_eq_zero; intro j _
        by_cases huv : u = r i ∧ w = r j
        · rcases huv with ⟨hu, hw⟩
          subst hu; subst hw
          simp only [and_self, ↓reduceIte]
          have hij : i ≠ j := fun h => G.ne_of_adj hadj (by rw [h])
          have hQij : P.quotient i j ≠ 0 := by
            rw [P.quotient_apply i j (r i) (hr i)]
            unfold EquitablePartition.branching
            intro hzero
            have hre0 : (∑ z : V, if P.cells z = j then
                (SimpleGraph.toWeighted G).adj (r i) z else 0).re = 0 := by
              rw [hzero]; rfl
            rw [Complex.re_sum] at hre0
            have hnonneg : ∀ z ∈ (Finset.univ : Finset V),
                0 ≤ (if P.cells z = j then (SimpleGraph.toWeighted G).adj (r i) z else 0).re := by
              intro z _
              by_cases hzj : P.cells z = j <;>
                by_cases hadjz : G.Adj (r i) z <;>
                simp [SimpleGraph.toWeighted, SimpleGraph.adjMatrix_apply, hzj, hadjz]
            have hle1 : (1 : ℝ) ≤ ∑ z : V,
                (if P.cells z = j then (SimpleGraph.toWeighted G).adj (r i) z else 0).re := by
              calc (1 : ℝ)
                  = (if P.cells (r j) = j then
                      (SimpleGraph.toWeighted G).adj (r i) (r j) else 0).re := by
                    simp [hr j, SimpleGraph.toWeighted, SimpleGraph.adjMatrix_apply, hadj]
                _ ≤ _ := Finset.single_le_sum hnonneg (Finset.mem_univ (r j))
            linarith
          exact hedget i j ⟨hij, Or.inl hQij⟩
        · exact ite_eq_right_iff.mpr fun h => absurd h huv
      have hX_obj : ∑ i : I, ∑ j : I, Xt i j = ∑ u : V, ∑ w : V, X u w := by
        simp_rw [hX_apply]
        have h1 : ∀ u : V, (∑ w : V, ∑ i : I, ∑ j : I,
            if u = r i ∧ w = r j then Xt i j else 0) =
            ∑ i : I, ∑ j : I, ∑ w : V,
            if u = r i ∧ w = r j then Xt i j else 0 := by
          intro u
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
        rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        symm
        rw [Finset.sum_eq_single (r i)]
        · rw [Finset.sum_eq_single (r j)]
          · simp
          · intro w _ hw; simp [hw]
          · intro hw; exact absurd (Finset.mem_univ (r j)) hw
        · intro u _ hu
          apply Finset.sum_eq_zero; intro w _; simp [hu]
        · intro hu; exact absurd (Finset.mem_univ (r i)) hu
      exact ⟨X, ⟨hX_herm, hX_psd, hX_tr, hX_edge⟩, hX_obj⟩
    exact csSup_le_csSup hSV_bdd hSI_ne hsub
  · have : IsEmpty I := not_nonempty_iff.mp hI
    have : IsEmpty V := ⟨fun v => isEmptyElim (P.cells v)⟩
    have hSI_emp : SI = ∅ := by
      ext val; simp only [SI, Set.mem_empty_iff_false, iff_false]
      rintro ⟨X, ⟨_, _, htr, _⟩, _⟩
      simp at htr
    have hSV_emp : SV = ∅ := by
      ext val; simp only [SV, Set.mem_empty_iff_false, iff_false]
      rintro ⟨X, ⟨_, _, htr, _⟩, _⟩
      simp at htr
    unfold lovaszTheta
    change sSup SI ≤ sSup SV
    rw [hSI_emp, hSV_emp]

/-! ## Sandwich collapse and concrete exact families

Whenever `α(G) = χ(Ḡ)`, the Lovász sandwich `α(G) ≤ ϑ(G) ≤ χ(Ḡ)` collapses
unconditionally to `α(G) = ϑ(G) = χ(Ḡ)`.  We prove this general collapse
criterion (`sandwich_collapse_of_alpha_eq_chiBar`) and instantiate it
unconditionally on:

* every graph whose complement is bipartite (`sandwich_collapse_of_compl_colorable_two`),
* every **cluster graph** `clusterGraph part` (disjoint union of `k` nonempty
  cliques, i.e. the complement of a complete `k`-partite graph),
* the **complete graph** `⊤ : SimpleGraph V` (`ϑ(K_n) = 1`),
* the **edgeless graph** `⊥ : SimpleGraph V` (`ϑ(⊥_n) = |V|`).
-/

/-- **Unconditional Lovász sandwich collapse**: on any graph `G` with
`independenceNumber G = chromaticNumber Gᶜ`, we have
`α(G) = ϑ(G) = χ(Ḡ)`. -/
theorem sandwich_collapse_of_alpha_eq_chiBar
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (h : independenceNumber G = chromaticNumber Gᶜ) :
    (independenceNumber G : ℝ) = lovaszTheta G
    ∧ lovaszTheta G = (chromaticNumber Gᶜ : ℝ) := by
  obtain ⟨hαθ, hθχ⟩ := alpha_le_theta_le_chiBar G
  have hcast : (independenceNumber G : ℝ) = (chromaticNumber Gᶜ : ℝ) :=
    congrArg Nat.cast h
  refine ⟨le_antisymm hαθ ?_, le_antisymm hθχ ?_⟩
  · rw [hcast]; exact hθχ
  · rw [← hcast]; exact hαθ

/-- The **cluster graph** (disjoint union of `k` cliques, equivalently the
complement of a complete `k`-partite graph) induced by `part : V → Fin k`:
distinct vertices are adjacent iff they lie in the same part. -/
def clusterGraph {V : Type u} {k : ℕ} (part : V → Fin k) : SimpleGraph V where
  Adj u v := u ≠ v ∧ part u = part v
  symm := ⟨fun _ _ ⟨hne, hp⟩ => ⟨hne.symm, hp.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelClusterGraphAdj
    {V : Type u} [DecidableEq V] {k : ℕ} (part : V → Fin k) :
    DecidableRel (clusterGraph part).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ part u = part v))

/-- **Unconditional exact evaluation on cluster graphs / complements of complete
multipartite graphs**: if `part : V → Fin k` is surjective (all `k` clique parts
are nonempty), then `α = ϑ = χ̄ = k`. -/
theorem sandwich_collapse_clusterGraph
    {V : Type u} [Fintype V] [DecidableEq V] {k : ℕ}
    (part : V → Fin k) [DecidableRel (clusterGraph part)ᶜ.Adj]
    (hsurj : Function.Surjective part) :
    independenceNumber (clusterGraph part) = k ∧
    lovaszTheta (clusterGraph part) = (k : ℝ) ∧
    chromaticNumber (clusterGraph part)ᶜ = k := by
  classical
  -- (1) `part` itself is a proper `k`-colouring of `(clusterGraph part)ᶜ`, so `χ̄ ≤ k`.
  let col : (clusterGraph part)ᶜ.Coloring (Fin k) :=
    SimpleGraph.Coloring.mk part (by
      intro u v hadj
      rw [SimpleGraph.compl_adj] at hadj
      intro heq
      exact hadj.2 ⟨hadj.1, heq⟩)
  have hcol : (clusterGraph part)ᶜ.Colorable k := ⟨col⟩
  have hchi_le : chromaticNumber (clusterGraph part)ᶜ ≤ k :=
    ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le
  -- (2) Choosing one representative per part yields an independent set of size `k`, so `k ≤ α`.
  let r : Fin k → V := fun a => (hsurj a).choose
  have hr : ∀ a : Fin k, part (r a) = a := fun a => (hsurj a).choose_spec
  have hr_inj : Function.Injective r := by
    intro a b hab
    calc a = part (r a) := (hr a).symm
      _ = part (r b) := by rw [hab]
      _ = b := hr b
  let s : Finset V := Finset.univ.image r
  have hs_card : s.card = k := by
    rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
  have hs_clique : (clusterGraph part)ᶜ.IsClique (↑s : Set V) := by
    intro u hu v hv huv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
    have hab : a ≠ b := fun h => huv (by rw [h])
    rw [SimpleGraph.compl_adj]
    refine ⟨huv, ?_⟩
    rintro ⟨_, hp⟩
    rw [hr a, hr b] at hp
    exact hab hp
  have hk_le_alpha : k ≤ independenceNumber (clusterGraph part) := by
    unfold independenceNumber
    exact hs_card.symm.le.trans hs_clique.card_le_cliqueNum
  -- (3) Squeeze `k ≤ α ≤ ϑ ≤ χ̄ ≤ k`.
  obtain ⟨hαθ, hθχ⟩ := alpha_le_theta_le_chiBar (clusterGraph part)
  have hk_le_r : (k : ℝ) ≤ (independenceNumber (clusterGraph part) : ℝ) :=
    Nat.cast_le.mpr hk_le_alpha
  have hchi_le_r : (chromaticNumber (clusterGraph part)ᶜ : ℝ) ≤ (k : ℝ) :=
    Nat.cast_le.mpr hchi_le
  have hα_eq_chi : independenceNumber (clusterGraph part) = chromaticNumber (clusterGraph part)ᶜ := by
    have hle : independenceNumber (clusterGraph part) ≤ chromaticNumber (clusterGraph part)ᶜ :=
      Nat.cast_le.mp (hαθ.trans hθχ)
    omega
  have hα_eq_k : independenceNumber (clusterGraph part) = k := by omega
  have hchi_eq_k : chromaticNumber (clusterGraph part)ᶜ = k := by omega
  obtain ⟨h1, _⟩ := sandwich_collapse_of_alpha_eq_chiBar (clusterGraph part) hα_eq_chi
  refine ⟨hα_eq_k, ?_, hchi_eq_k⟩
  rw [← h1, hα_eq_k]

/-- On a nonempty complete graph `⊤`, `ϑ(⊤) = 1` and `α(⊤) = ϑ(⊤) = χ(⊤ᶜ) = 1`. -/
theorem sandwich_collapse_top
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] [DecidableRel (⊤ : SimpleGraph V)ᶜ.Adj] :
    independenceNumber (⊤ : SimpleGraph V) = 1 ∧
    lovaszTheta (⊤ : SimpleGraph V) = 1 ∧
    chromaticNumber (⊤ : SimpleGraph V)ᶜ = 1 := by
  have htop : (⊤ : SimpleGraph V) = clusterGraph (fun _ : V => (0 : Fin 1)) := by
    ext u v; simp [clusterGraph]
  have hsurj : Function.Surjective (fun _ : V => (0 : Fin 1)) :=
    fun a => ⟨Classical.arbitrary V, Subsingleton.elim _ a⟩
  have h := @sandwich_collapse_clusterGraph V _ _ 1 (fun _ => 0)
    (by classical exact inferInstance) hsurj
  -- Transport across `htop` (subsingleton `DecidableRel` instances align automatically).
  have hα : independenceNumber (⊤ : SimpleGraph V) = 1 := by
    rw [htop]; exact h.1
  have hχ : chromaticNumber (⊤ : SimpleGraph V)ᶜ = 1 := by
    rw [htop]; exact h.2.2
  obtain ⟨h1, _⟩ := sandwich_collapse_of_alpha_eq_chiBar (⊤ : SimpleGraph V) (hα.trans hχ.symm)
  exact ⟨hα, by rw [← h1, hα]; simp, hχ⟩

/-- On the edgeless graph `⊥`, `α(⊥) = ϑ(⊥) = χ(⊥ᶜ) = |V|`. -/
theorem sandwich_collapse_bot
    {V : Type u} [Fintype V] [DecidableEq V]
    [DecidableRel (⊥ : SimpleGraph V).Adj] [DecidableRel (⊥ : SimpleGraph V)ᶜ.Adj] :
    independenceNumber (⊥ : SimpleGraph V) = Fintype.card V ∧
    lovaszTheta (⊥ : SimpleGraph V) = (Fintype.card V : ℝ) ∧
    chromaticNumber (⊥ : SimpleGraph V)ᶜ = Fintype.card V := by
  have huniv_clique : (⊥ : SimpleGraph V)ᶜ.IsClique (↑(Finset.univ : Finset V) : Set V) := by
    intro u _ v _ huv
    simp [huv]
  have hcard_le_α : Fintype.card V ≤ independenceNumber (⊥ : SimpleGraph V) := by
    unfold independenceNumber
    exact Finset.card_univ.symm.le.trans huniv_clique.card_le_cliqueNum
  have hχ_le_card : chromaticNumber (⊥ : SimpleGraph V)ᶜ ≤ Fintype.card V :=
    ENat.toNat_le_of_le_natCast (⊥ : SimpleGraph V)ᶜ.chromaticNumber_le_card
  obtain ⟨hαθ, hθχ⟩ := alpha_le_theta_le_chiBar (⊥ : SimpleGraph V)
  have hα_le_χ : independenceNumber (⊥ : SimpleGraph V) ≤ chromaticNumber (⊥ : SimpleGraph V)ᶜ :=
    Nat.cast_le.mp (hαθ.trans hθχ)
  have hα_eq : independenceNumber (⊥ : SimpleGraph V) = Fintype.card V := by omega
  have hχ_eq : chromaticNumber (⊥ : SimpleGraph V)ᶜ = Fintype.card V := by omega
  obtain ⟨h1, _⟩ := sandwich_collapse_of_alpha_eq_chiBar (⊥ : SimpleGraph V) (hα_eq.trans hχ_eq.symm)
  exact ⟨hα_eq, by rw [← h1, hα_eq], hχ_eq⟩

/-- A `2`-colourable graph on a finite vertex type satisfies `χ(H) ≤ ω(H)`: without
vertices `χ(H) = 0`, without edges `χ(H) ≤ 1 ≤ ω(H)`, and any edge is a `2`-clique. -/
theorem chromaticNumber_le_cliqueNum_of_colorable_two
    {V : Type u} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (hH : H.Colorable 2) :
    chromaticNumber H ≤ H.cliqueNum := by
  classical
  by_cases hedge : ∃ u v : V, H.Adj u v
  · obtain ⟨u, v, huv⟩ := hedge
    have hclique : H.IsClique (↑({u, v} : Finset V) : Set V) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        first | exact absurd rfl hxy | exact huv | exact huv.symm
    have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair (H.ne_of_adj huv)
    have h2 : 2 ≤ H.cliqueNum := hcard.symm.le.trans hclique.card_le_cliqueNum
    exact (ENat.toNat_le_of_le_natCast hH.chromaticNumber_le).trans h2
  · push Not at hedge
    rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
    · have hcol : H.Colorable 0 :=
        ⟨SimpleGraph.Coloring.mk (fun x => isEmptyElim x) (by intro a; exact isEmptyElim a)⟩
      exact (ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le).trans (Nat.zero_le _)
    · have hcol : H.Colorable 1 :=
        ⟨SimpleGraph.Coloring.mk (fun _ => 0) (by intro a b hab; exact absurd hab (hedge a b))⟩
      have hclique : H.IsClique (↑({v} : Finset V) : Set V) := by
        rw [Finset.coe_singleton]; exact Set.pairwise_singleton v _
      have h1 : 1 ≤ H.cliqueNum :=
        (Finset.card_singleton v).symm.le.trans hclique.card_le_cliqueNum
      exact (ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le).trans h1

/-- **Sandwich collapse on complements of bipartite graphs**: if `Gᶜ` is
`2`-colourable, then `α(G) = ϑ(G) = χ(Ḡ)`. -/
theorem sandwich_collapse_of_compl_colorable_two
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj]
    (h : Gᶜ.Colorable 2) :
    (independenceNumber G : ℝ) = lovaszTheta G
    ∧ lovaszTheta G = (chromaticNumber Gᶜ : ℝ) := by
  obtain ⟨hαθ, hθχ⟩ := alpha_le_theta_le_chiBar G
  have hle : independenceNumber G ≤ chromaticNumber Gᶜ := Nat.cast_le.mp (hαθ.trans hθχ)
  have hge : chromaticNumber Gᶜ ≤ independenceNumber G :=
    chromaticNumber_le_cliqueNum_of_colorable_two Gᶜ h
  exact sandwich_collapse_of_alpha_eq_chiBar G (le_antisymm hle hge)

/-! ## Spectral lower bound on `χ` -/

/-- **Spectral lower bound on `χ`**: `χ(G) ≥ ϑ(Ḡ)`. -/
theorem lovaszTheta_complement_le_chromaticNumber
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] :
    lovaszTheta Gᶜ ≤ (chromaticNumber G : ℝ) := by
  classical
  have h := lovaszTheta_le_chromaticNumber_compl (G := Gᶜ)
  rw [show Gᶜᶜ = G from compl_compl G] at h
  exact h

/-! ## Tower-3 connection: `Aut(G)` Reynolds averaging and the orbital coherent algebra

Averaging any Lovász-`ϑ` feasible matrix `X` over the finite automorphism group
`G ≃g G` preserves Hermiticity, positive semidefiniteness, unit trace,
vanishing on edges, and the all-ones objective `∑_{i,j} X_{i,j}`, while landing
inside the subspace of `Aut(G)`-invariant matrices (`orbitalSubmodule G`, which
is itself a coherent algebra containing `G`'s adjacency matrix).  Hence `ϑ(G)`
equals the SDP supremum restricted to `Aut(G)`-invariant matrices. -/

/-- A matrix `X : Matrix V V ℝ` is **`Aut(G)`-invariant** if it is fixed under
simultaneous row-and-column permutation by every graph automorphism `σ : G ≃g G`. -/
def IsAutInvariant {V : Type u} (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  ∀ σ : G ≃g G, X.submatrix σ σ = X

/-- **Orbit-algebra Reynolds-averaging invariance of `ϑ`** (Lovász 1979; Schrijver 1979):
`lovaszTheta G` is unchanged when `lovaszThetaFeasible G` is restricted to
`Aut(G)`-invariant matrices. -/
theorem lovaszTheta_eq_autInvariant
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    lovaszTheta G =
      sSup { v : ℝ | ∃ X : Matrix V V ℝ,
              lovaszThetaFeasible G X ∧ IsAutInvariant G X ∧ v = ∑ i, ∑ j, X i j } := by
  classical
  have : Finite (G ≃g G) := Finite.of_injective RelIso.toEquiv RelIso.toEquiv_injective
  let _ : Fintype (G ≃g G) := Fintype.ofFinite (G ≃g G)
  have hcard_pos : (0 : ℝ) < (Fintype.card (G ≃g G) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card (G ≃g G) : ℝ) ≠ 0 := ne_of_gt hcard_pos
  unfold lovaszTheta
  congr 1
  ext v
  constructor
  · rintro ⟨X, ⟨hHerm, hPSD, htr, hedge⟩, rfl⟩
    let c : ℝ := (Fintype.card (G ≃g G) : ℝ)
    let Xavg : Matrix V V ℝ := c⁻¹ • ∑ σ : G ≃g G, X.submatrix σ σ
    have hXavg_apply : ∀ i j : V, Xavg i j = c⁻¹ * ∑ σ : G ≃g G, X (σ i) (σ j) := by
      intro i j
      simp [Xavg, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply, smul_eq_mul]
    have hX_symm : ∀ i j : V, X j i = X i j := fun i j => by
      have := hHerm.apply j i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hHerm_avg : Xavg.IsHermitian := by
      ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, hXavg_apply]
      congr 1
      exact Finset.sum_congr rfl fun σ _ => hX_symm (σ i) (σ j)
    have hsum_psd : (∑ σ : G ≃g G, X.submatrix σ σ).PosSemidef :=
      Matrix.posSemidef_sum Finset.univ fun σ _ => hPSD.submatrix (σ : V → V)
    have hPSD_avg : Xavg.PosSemidef := hsum_psd.smul (inv_nonneg.mpr hcard_pos.le)
    have htr_avg : ∑ i : V, Xavg i i = 1 := by
      simp_rw [hXavg_apply, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_σ : ∀ σ : G ≃g G, (∑ i : V, X (σ i) (σ i)) = 1 := by
        intro σ
        have hcomp : (∑ i : V, X (σ i) (σ i)) = ∑ i : V, X i i :=
          Equiv.sum_comp σ.toEquiv (fun i => X i i)
        rw [hcomp, htr]
      simp_rw [hper_σ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hcard_ne
    have hedge_avg : ∀ i j : V, G.Adj i j → Xavg i j = 0 := by
      intro i j hadj
      rw [hXavg_apply]
      have hzero : ∑ σ : G ≃g G, X (σ i) (σ j) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        exact hedge (σ i) (σ j) (σ.map_adj_iff.mpr hadj)
      rw [hzero, mul_zero]
    have hinv_avg : IsAutInvariant G Xavg := by
      intro τ
      ext i j
      simp only [Matrix.submatrix_apply, hXavg_apply]
      congr 1
      let eτ : (G ≃g G) ≃ (G ≃g G) :=
        { toFun := fun σ => τ.trans σ
          invFun := fun σ => τ.symm.trans σ
          left_inv := fun σ => by ext x; simp
          right_inv := fun σ => by ext x; simp }
      have hcomp := Equiv.sum_comp eτ (fun σ : G ≃g G => X (σ i) (σ j))
      simpa only [eτ, Equiv.coe_fn_mk, RelIso.trans_apply] using hcomp
    have hobj_avg : ∑ i : V, ∑ j : V, X i j = ∑ i : V, ∑ j : V, Xavg i j := by
      simp_rw [hXavg_apply, ← Finset.mul_sum]
      have h1 : ∀ i : V, (∑ j : V, ∑ σ : G ≃g G, X (σ i) (σ j)) =
          ∑ σ : G ≃g G, ∑ j : V, X (σ i) (σ j) := fun _ => Finset.sum_comm
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
      have hper_σ : ∀ σ : G ≃g G,
          (∑ i : V, ∑ j : V, X (σ i) (σ j)) = ∑ i : V, ∑ j : V, X i j := by
        intro σ
        have hinner : ∀ i : V, (∑ j : V, X (σ i) (σ j)) = ∑ j : V, X (σ i) j :=
          fun i => Equiv.sum_comp σ.toEquiv (fun j => X (σ i) j)
        simp_rw [hinner]
        exact Equiv.sum_comp σ.toEquiv (fun i => ∑ j : V, X i j)
      simp_rw [hper_σ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      dsimp only [c]
      rw [inv_mul_cancel_left₀ hcard_ne]
    exact ⟨Xavg, ⟨hHerm_avg, hPSD_avg, htr_avg, hedge_avg⟩, hinv_avg, hobj_avg⟩
  · rintro ⟨X, hfeas, _hinv, rfl⟩
    exact ⟨X, hfeas, rfl⟩

/-- The **orbital coherent algebra** of `G`: the `ℂ`-subspace of `V × V`
matrices invariant under every graph automorphism `σ : G ≃g G`. -/
def orbitalSubmodule {V : Type u} (G : SimpleGraph V) :
    Submodule ℂ (Matrix V V ℂ) where
  carrier := { A | ∀ σ : G ≃g G, A.submatrix σ σ = A }
  add_mem' {A B} hA hB σ := by
    ext i j
    have hAij := congrFun (congrFun (hA σ) i) j
    have hBij := congrFun (congrFun (hB σ) i) j
    simp only [Matrix.submatrix_apply, Matrix.add_apply] at hAij hBij ⊢
    rw [hAij, hBij]
  zero_mem' σ := by ext i j; simp
  smul_mem' c {A} hA σ := by
    ext i j
    have hAij := congrFun (congrFun (hA σ) i) j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply] at hAij ⊢
    rw [hAij]

/-- The orbital subspace of `G` is a coherent algebra (`1`, `J`, `*`-transpose,
matrix product, and Schur product are all `Aut(G)`-equivariant). -/
theorem orbitalSubmodule_isCoherentAlgebra
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsCoherentAlgebra (orbitalSubmodule G) where
  one_mem σ := by
    ext i j
    simp [Matrix.one_apply, σ.injective.eq_iff]
  J_mem σ := by
    ext i j; rfl
  star_mem A hA σ := by
    ext i j
    have hij := congrFun (congrFun (hA σ) j) i
    simpa [Matrix.conjTranspose_apply, Matrix.submatrix_apply] using congrArg star hij
  mul_mem A hA B hB σ := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply]
    rw [← Equiv.sum_comp σ.toEquiv (fun k => A (σ i) k * B k (σ j))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hAi := congrFun (congrFun (hA σ) i) k
    have hBj := congrFun (congrFun (hB σ) k) j
    simpa [Matrix.submatrix_apply] using congrArg₂ (· * ·) hAi hBj
  schur_mem A hA B hB σ := by
    ext i j
    have hAi := congrFun (congrFun (hA σ) i) j
    have hBj := congrFun (congrFun (hB σ) i) j
    simpa [schurProduct, Matrix.submatrix_apply] using congrArg₂ (· * ·) hAi hBj

/-- The coherent algebra of `G` is contained in its orbital coherent algebra. -/
theorem coherentAlgebra_le_orbitalSubmodule
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    coherentAlgebra (SimpleGraph.toWeighted G) ≤ orbitalSubmodule G := by
  refine sInf_le ⟨orbitalSubmodule_isCoherentAlgebra G, ?_⟩
  intro σ
  ext i j
  simp [SimpleGraph.toWeighted, SimpleGraph.adjMatrix_apply, σ.map_adj_iff]

/-! ## The pentagon: `ϑ(C₅) = √5`

Both bounds are exact sum-of-squares certificates over `ℚ(√5)`, written with the
golden-ratio conjugate `φ = (√5 - 1)/2` (so `φ² = 1 - φ`).  The primal optimum is
the circulant `S = circ(1, 0, φ, φ, 0)/5`, and the dual witness is the circulant
`W = circ(2φ, 1 - φ, -1, -1, 1 - φ)`; each is a nonnegative combination of rank-one
Gram matrices, so no eigenvalue or trigonometric computation is needed. -/

/-- A real rank-one Gram matrix `v vᵀ` is positive semidefinite. -/
theorem posSemidef_vecMulVec_self {n : Type*} [Fintype n] (v : n → ℝ) :
    (vecMulVec v v).PosSemidef := by
  simpa using Matrix.posSemidef_vecMulVec_self_star v

/-- The pentagon `C₅` on `Fin 5`: `i ~ j` iff `j - i = ±1`. -/
def cycleGraph5 : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ (j - i = 1 ∨ i - j = 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel cycleGraph5.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (j - i = 1 ∨ i - j = 1)))

/-- The golden-ratio conjugate `φ = (√5 - 1)/2`. -/
noncomputable def c5phi : ℝ := (Real.sqrt 5 - 1) / 2

theorem c5phi_sq : c5phi ^ 2 = 1 - c5phi := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  unfold c5phi; nlinarith [h]

theorem c5phi_pos : 0 < c5phi := by
  have : 1 < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold c5phi; linarith

theorem c5phi_lt_two : c5phi < 2 := by
  have : Real.sqrt 5 < 5 := by
    rw [show (5 : ℝ) = Real.sqrt 25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  unfold c5phi; linarith

theorem two_mul_c5phi_add_one : 2 * c5phi + 1 = Real.sqrt 5 := by
  unfold c5phi; ring

/-- The `5 × 5` circulant matrix with first row `r`. -/
def circ5 (r : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => r (j - i)

/-- The primal optimum of the `ϑ(C₅)` SDP. -/
noncomputable def c5Primal : Matrix (Fin 5) (Fin 5) ℝ :=
  circ5 ![1 / 5, 0, c5phi / 5, c5phi / 5, 0]

/-- The dual witness for `ϑ(C₅) ≤ √5`. -/
noncomputable def c5Dual : Matrix (Fin 5) (Fin 5) ℝ :=
  circ5 ![2 * c5phi, 1 - c5phi, -1, -1, 1 - c5phi]

/-- **Primal sum-of-squares certificate**: `5φ · S = φ v₀v₀ᵀ + φ v₁v₁ᵀ + v₂v₂ᵀ`. -/
theorem c5Primal_sos : (5 * c5phi) • c5Primal =
    c5phi • vecMulVec ![1, 0, c5phi, c5phi, 0] ![1, 0, c5phi, c5phi, 0]
    + c5phi • vecMulVec ![0, 1, 0, c5phi, c5phi] ![0, 1, 0, c5phi, c5phi]
    + vecMulVec ![0, 0, c5phi, c5phi - 1, c5phi] ![0, 0, c5phi, c5phi - 1, c5phi] := by
  have h2 := c5phi_sq
  have h3 : c5phi ^ 3 = 2 * c5phi - 1 := by linear_combination (c5phi - 1) * h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c5Primal, circ5] <;> ring_nf <;> simp only [h2, h3] <;> ring_nf

/-- **Dual sum-of-squares certificate**: `2φ(2 - φ) · W = (2 - φ) u₀u₀ᵀ + u₁u₁ᵀ`. -/
theorem c5Dual_sos : (2 * c5phi * (2 - c5phi)) • c5Dual =
    (2 - c5phi) • vecMulVec ![2 * c5phi, 1 - c5phi, -1, -1, 1 - c5phi]
      ![2 * c5phi, 1 - c5phi, -1, -1, 1 - c5phi]
    + vecMulVec
        ![0, 2 - c5phi, (1 - c5phi) * (2 * c5phi + 1), -(1 - c5phi) * (2 * c5phi + 1),
          -(2 - c5phi)]
        ![0, 2 - c5phi, (1 - c5phi) * (2 * c5phi + 1), -(1 - c5phi) * (2 * c5phi + 1),
          -(2 - c5phi)] := by
  have h2 := c5phi_sq
  have h3 : c5phi ^ 3 = 2 * c5phi - 1 := by linear_combination (c5phi - 1) * h2
  have h4 : c5phi ^ 4 = 2 - 3 * c5phi := by linear_combination (c5phi ^ 2 - c5phi + 2) * h2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c5Dual, circ5] <;> ring_nf <;> simp only [h2, h3, h4] <;> ring_nf

/-- A matrix `M` with `t • M` PSD for some `t > 0` is PSD. -/
theorem posSemidef_of_pos_smul {n : Type*} [Fintype n] {M : Matrix n n ℝ} {t : ℝ}
    (ht : 0 < t) (h : (t • M).PosSemidef) : M.PosSemidef := by
  have := h.smul (inv_nonneg.mpr ht.le)
  rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this

theorem c5Primal_posSemidef : c5Primal.PosSemidef := by
  refine posSemidef_of_pos_smul (by linarith [c5phi_pos] : (0 : ℝ) < 5 * c5phi) ?_
  rw [c5Primal_sos]
  exact (((posSemidef_vecMulVec_self _).smul c5phi_pos.le).add
    ((posSemidef_vecMulVec_self _).smul c5phi_pos.le)).add (posSemidef_vecMulVec_self _)

theorem c5Dual_posSemidef : c5Dual.PosSemidef := by
  have h2φ : 0 < 2 - c5phi := by linarith [c5phi_lt_two]
  refine posSemidef_of_pos_smul (by have := c5phi_pos; positivity :
    (0 : ℝ) < 2 * c5phi * (2 - c5phi)) ?_
  rw [c5Dual_sos]
  exact ((posSemidef_vecMulVec_self _).smul h2φ.le).add (posSemidef_vecMulVec_self _)

theorem c5Primal_feasible : lovaszThetaFeasible cycleGraph5 c5Primal := by
  refine ⟨c5Primal_posSemidef.isHermitian, c5Primal_posSemidef, ?_, ?_⟩
  · simp [c5Primal, circ5]
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | (simp [c5Primal, circ5]; done) | exact absurd h (by decide)

theorem c5Primal_objective : ∑ i, ∑ j, c5Primal i j = Real.sqrt 5 := by
  rw [← two_mul_c5phi_add_one]
  simp [Fin.sum_univ_five, c5Primal, circ5]
  ring

/-- Off the edges of `C₅`, the dual witness is `2φ` on the diagonal and `-1` elsewhere. -/
theorem c5Dual_apply_of_not_adj {i j : Fin 5} (h : ¬ cycleGraph5.Adj i j) :
    c5Dual j i = if i = j then 2 * c5phi else -1 := by
  fin_cases i <;> fin_cases j <;>
    first | (simp [c5Dual, circ5]; done) | exact absurd (by decide) h

/-- **Dual bound**: every feasible point of the `ϑ(C₅)` SDP has objective `≤ √5`. -/
theorem lovaszThetaFeasible.objective_le_sqrt_five {X : Matrix (Fin 5) (Fin 5) ℝ}
    (hX : lovaszThetaFeasible cycleGraph5 X) : ∑ i, ∑ j, X i j ≤ Real.sqrt 5 := by
  obtain ⟨_, hPSD, htr, hedge⟩ := hX
  have hnn := posSemidef_sum_mul_nonneg hPSD c5Dual_posSemidef
  have hterm : ∀ i j, X i j * c5Dual j i
      = (if i = j then (2 * c5phi + 1) * X i i else 0) - X i j := by
    intro i j
    by_cases hadj : cycleGraph5.Adj i j
    · rw [hedge i j hadj, ite_eq_right (cycleGraph5.ne_of_adj hadj)]; ring
    · rw [c5Dual_apply_of_not_adj hadj]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; ring
      · simp only [hij, ↓reduceIte]; ring
  simp_rw [hterm, Finset.sum_sub_distrib] at hnn
  have hdiag : (∑ i : Fin 5, ∑ j : Fin 5,
      if i = j then (2 * c5phi + 1) * X i i else 0) = Real.sqrt 5 := by
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum, htr, mul_one,
      two_mul_c5phi_add_one]
  linarith

/-- **`ϑ(C₅) = √5`** (Lovász 1979), by exact `ℚ(√5)` sum-of-squares certificates. -/
theorem lovaszTheta_cycleGraph5 : lovaszTheta cycleGraph5 = Real.sqrt 5 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, c5Primal, c5Primal_feasible, rfl⟩ ?_
    rintro v ⟨X, hX, rfl⟩
    exact hX.objective_le_sqrt_five
  · rw [← c5Primal_objective]
    exact le_csSup (lovaszTheta_bddAbove _) ⟨_, c5Primal_feasible, rfl⟩

end Graphplay
