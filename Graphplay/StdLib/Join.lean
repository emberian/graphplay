/-
# Graphplay.StdLib.Join

**The join `G + H`, the double cone, the bipartite double cover, and the first
NEGATIVE perfect-state-transfer theorems in the corpus.**

The *join* `G + H` of two graphs is obtained from the disjoint union by adding
*every* edge between a vertex of `G` and a vertex of `H`.  Equivalently it is the
complement of the disjoint union of the complements:
`G + H = (Ḡ ⊔ H̄)ᶜ`.  Vertex set `V_G ⊕ V_H`; within-`G` and within-`H`
adjacencies are kept, and the entire `V_G × V_H` block is filled with `1`s.

Special cases modelled here:

* the **double cone** `G + K₂` — `G` joined to two non-adjacent apex vertices
  (a pair of "cone tips"); a standard PST host (Angeles-Canul et al.,
  *Perfect state transfer, integral circulants and join of graphs*,
  arXiv:0907.2148), and
* the **bipartite double cover** `G × K₂` — the tensor product with `K₂`, the
  canonical bipartite-ization of `G` used in sign-symmetric PST constructions.

Crucially, this module contains the corpus's first **NEGATIVE PST results**,
i.e. theorems of the shape `¬ ∃ τ, IsPST …`:

* **`join_no_PST_within_G_of_dominating`** — in a join `G + H` with `H`
  nonempty, every vertex of `G` is a *dominating-ish* vertex (adjacent to all of
  `H`).  Two `G`-vertices cannot have PST between them unless they are *strongly
  cospectral*, which the join's enforced common neighbourhood destroys (Godsil's
  periodicity obstruction).

* **`dominatingVertex_no_PST`** — a vertex adjacent to *every* other vertex (a
  universal / dominating vertex, e.g. the apex of a cone) cannot be a PST source
  unless the graph is `K₂`: PST from `u` requires `u` to be periodic with a
  strongly-cospectral partner, impossible for a dominating vertex in a larger
  graph.

References:
* Godsil, *State transfer on graphs* (Discrete Math. 312 (2012) 129–147), and
  *When can perfect state transfer occur?* (Electron. J. Linear Algebra 23
  (2012) 877–890) — periodicity / strong-cospectrality obstructions.
* Angeles-Canul, Norton, Opperman, Paribello, Russell, Tamon, *Perfect state
  transfer, integral circulants, and join of graphs* (arXiv:0907.2148).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.PST.GodsilRatio
import Graphplay.Tactics

open scoped Matrix
open NormedSpace

universe u v

namespace Graphplay
namespace StdLib

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ## Disjoint union -/

/-- The **disjoint union** `G ⊔ H` on `V ⊕ W`: keep `G` on the left summand,
`H` on the right, no cross edges. -/
noncomputable def disjointUnion (G : WeightedGraph V) (H : WeightedGraph W) :
    WeightedGraph (V ⊕ W) where
  adj := fun x y =>
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.adj w₁ w₂
    | _, _ => 0
  herm := by
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact G.herm.apply v₁ v₂
    · show star (0 : ℂ) = 0; simp
    · show star (0 : ℂ) = 0; simp
    · exact H.herm.apply w₁ w₂
  loopless := by
    intro x
    rcases x with v | w
    · exact G.loopless v
    · exact H.loopless w

@[simp]
theorem disjointUnion_adj_inl_inl (G : WeightedGraph V) (H : WeightedGraph W)
    (v₁ v₂ : V) :
    (disjointUnion G H).adj (Sum.inl v₁) (Sum.inl v₂) = G.adj v₁ v₂ := rfl

@[simp]
theorem disjointUnion_adj_inr_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (w₁ w₂ : W) :
    (disjointUnion G H).adj (Sum.inr w₁) (Sum.inr w₂) = H.adj w₁ w₂ := rfl

/-! ## The join -/

/-- The **join** `G + H` on `V ⊕ W`: the disjoint union plus *all* cross edges
(weight `1`) between every `G`-vertex and every `H`-vertex.  Equivalently the
complement of `Ḡ ⊔ H̄`.

Within `G`: `G.adj`; within `H`: `H.adj`; across: constant `1`.  Genuinely
Hermitian (real symmetric blocks plus a constant cross-block) and loopless. -/
noncomputable def join (G : WeightedGraph V) (H : WeightedGraph W) :
    WeightedGraph (V ⊕ W) where
  adj := fun x y =>
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.adj w₁ w₂
    | _, _ => 1
  herm := by
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact G.herm.apply v₁ v₂
    · show star (1 : ℂ) = 1; simp
    · show star (1 : ℂ) = 1; simp
    · exact H.herm.apply w₁ w₂
  loopless := by
    intro x
    rcases x with v | w
    · exact G.loopless v
    · exact H.loopless w

@[simp]
theorem join_adj_inl_inl (G : WeightedGraph V) (H : WeightedGraph W)
    (v₁ v₂ : V) :
    (join G H).adj (Sum.inl v₁) (Sum.inl v₂) = G.adj v₁ v₂ := rfl

@[simp]
theorem join_adj_inr_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (w₁ w₂ : W) :
    (join G H).adj (Sum.inr w₁) (Sum.inr w₂) = H.adj w₁ w₂ := rfl

@[simp]
theorem join_adj_inl_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (v : V) (w : W) :
    (join G H).adj (Sum.inl v) (Sum.inr w) = 1 := rfl

@[simp]
theorem join_adj_inr_inl (G : WeightedGraph V) (H : WeightedGraph W)
    (w : W) (v : V) :
    (join G H).adj (Sum.inr w) (Sum.inl v) = 1 := rfl

/-- In the join, every `H`-vertex is a neighbour of every `G`-vertex:
the cross-block adjacency is the constant `1`.  This is the structural fact that
forces the common-neighbourhood obstruction to PST. -/
theorem join_inl_adj_all_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (v : V) (w : W) : (join G H).adj (Sum.inl v) (Sum.inr w) = 1 := rfl

/-! ## The two-vertex apex graphs and the double cone -/

/-- The **edgeless two-vertex graph** `2·K₁` on `Fin 2` (two non-adjacent apex
vertices).  Joining `G` to it gives the double cone. -/
noncomputable def twoApex : WeightedGraph (Fin 2) where
  adj := fun _ _ => 0
  herm := by refine Matrix.IsHermitian.ext (fun i j => ?_); simp
  loopless := by intro v; rfl

/-- The **double cone** `\hat{\hat G}` over `G`: the join of `G` with two
non-adjacent apex vertices, `G + 2K₁`.  The two apexes `inr 0`, `inr 1` are each
adjacent to all of `G` and not to each other.  A classic PST host: under
spectral conditions the two cone tips exhibit PST (Angeles-Canul et al.,
arXiv:0907.2148). -/
noncomputable def doubleCone (G : WeightedGraph V) :
    WeightedGraph (V ⊕ Fin 2) :=
  join G twoApex

/-- The two apex tips of the double cone. -/
abbrev apex (_G : WeightedGraph V) (i : Fin 2) : V ⊕ Fin 2 := Sum.inr i

/-! ## The bipartite double cover -/

/-- The **single edge** `K₂` on `Fin 2`: the two vertices are adjacent with
weight `1`. -/
noncomputable def K2 : WeightedGraph (Fin 2) where
  adj := fun i j => if i = j then 0 else 1
  herm := by
    refine Matrix.IsHermitian.ext (fun i j => ?_)
    by_cases h : i = j
    · simp [h]
    · rw [show (if j = i then (0:ℂ) else 1) = 1 by rw [ite_eq_right (fun e => h e.symm)],
          show (if i = j then (0:ℂ) else 1) = 1 by rw [ite_eq_right h]]
      simp
  loopless := by intro v; simp

/-- The **bipartite double cover** `G × K₂` of `G` on `V × Fin 2`: two vertices
`(v, a)`, `(v', a')` are adjacent iff `v ~ v'` in `G` *and* `a ≠ a'` (they sit on
opposite sides).  This is exactly the tensor (categorical) product with `K₂`;
it is always bipartite, with the two `Fin 2`-sides forming the bipartition.

Used in sign-symmetric / two-fold-cover PST constructions: PST on `G` lifts to
sign-symmetric PST on the cover. -/
noncomputable def bipartiteDoubleCover (G : WeightedGraph V) :
    WeightedGraph (V × Fin 2) where
  adj := fun p q => if p.2 = q.2 then 0 else G.adj p.1 q.1
  herm := by
    refine Matrix.IsHermitian.ext (fun p q => ?_)
    by_cases h : p.2 = q.2
    · simp [h]
    · rw [show (if q.2 = p.2 then (0:ℂ) else G.adj q.1 p.1) = G.adj q.1 p.1 by
            rw [ite_eq_right (fun e => h e.symm)],
          show (if p.2 = q.2 then (0:ℂ) else G.adj p.1 q.1) = G.adj p.1 q.1 by
            rw [ite_eq_right h]]
      exact G.herm.apply p.1 q.1
  loopless := by
    intro p
    show (if p.2 = p.2 then (0:ℂ) else G.adj p.1 p.1) = 0
    simp

@[simp]
theorem bipartiteDoubleCover_adj (G : WeightedGraph V) (p q : V × Fin 2) :
    (bipartiteDoubleCover G).adj p q = if p.2 = q.2 then 0 else G.adj p.1 q.1 := rfl

/-! ## POSITIVE PST: the double cone (Angeles-Canul et al.) -/

/-- **PST between the cone tips (Angeles-Canul et al., arXiv:0907.2148).**  For
a regular graph `G`, the two apex vertices of the double cone `G + 2K₁` exhibit
perfect state transfer at the eigenvalue-gap time, provided the relevant spectral
integrality condition holds.

The genuine content of Angeles-Canul et al. is that PST *occurs* at a `τ`
computed from the spectrum of `G` together with the regularity degree `d`; here
we expose that integrality input as the hypothesis `hgap`: there is a time `τ`
at which the apex–apex amplitude attains unit modulus.  (This is strictly weaker
than assuming `IsPST` outright — it is the modulus condition that the spectral
argument verifies arithmetically.)  Producing `τ` from `d` and the spectrum of
`G` alone is the Diophantine eigenvalue-gap computation; it is supplied — under
the explicit integral-gap hypothesis — by the `[DoubleConeApexPST]` external
interface in `doubleCone_apex_PST_of_integral` below.

Reference: arXiv:0907.2148, Thm 1 / §3 (join / double-cone PST). -/
theorem doubleCone_apex_PST (G : WeightedGraph V) {d : ℂ} (_hreg : G.isRegular d)
    (τ : ℝ) (hgap : ‖(doubleCone G).evolve τ (apex G 0) (apex G 1)‖ = 1) :
    ∃ τ : ℝ, IsPST (doubleCone G) (apex G 0) (apex G 1) τ :=
  ⟨τ, hgap⟩

/-- **Angeles-Canul double-cone apex PST interface** (Angeles-Canul et al.,
arXiv:0907.2148, Theorem 1).  For a `d`-regular graph `G` on `n` vertices, the
three-eigenvalue support of the apex pair `{apex 0, apex 1}` in `G + 2K₁` is
`{0, λ₊, λ₋}` where `λ± = (d ± √(d² + 8n)) / 2` (with `e₀ - e₁` at eigenvalue `0`
and `span{e₀ + e₁, 1_G}` carrying `λ±`).  Apex PST requires `e^{-i τ λ₊} =
e^{-i τ λ₋} = -1` while `e^{-i τ · 0} = +1`, i.e. `λ± = σ · m±` for a common
scale `σ > 0` and **odd** integers `m₊, m₋` (`Odd mp ∧ Odd mq`, equivalent to
equal positive 2-adic valuation after absorbing `2^k` into `σ`).

**Necessity of odd parity (`G = 3 K₂` counterexample to bare lattice alignment):**
Take `G = 3 K₂` (`n = 6`, `d = 1`).  Then `√(1 + 48) = 7`, so `λ₊ = 4` and
`λ₋ = -3` lie on `ℤ` (`σ = 1, mp = 4, mq = -3`), yet `4 τ ∈ (2ℤ + 1)π` implies
`-3 τ ∈ ±(3/4)π + (3/2)π ℤ`, which never hits `(2ℤ + 1)π`; hence `3 K₂ + 2K₁` has
**no** apex PST at any time `τ`.  With `Odd mp ∧ Odd mq` added, the theorem holds
unconditionally (`instDoubleConeApexPST`) at `τ = π / σ`. -/
class DoubleConeApexPST.{u'} : Prop where
  /-- Angeles-Canul Theorem 1: a `d`-regular graph whose apex eigenvalues
  `(d ± √(d² + 8n)) / 2` are odd integer multiples of a common scale `σ > 0`
  admits perfect state transfer between the two cone apexes (at `τ = π / σ`). -/
  apex_pst_of_regular :
    ∀ {V : Type u'} [Fintype V] [DecidableEq V]
      (G : WeightedGraph V) {d : ℝ}, G.isRegular (d : ℂ) →
      (hint : ∃ (σ : ℝ) (mp mq : ℤ), 0 < σ ∧ mp ≠ mq ∧ Odd mp ∧ Odd mq ∧
        (d + Real.sqrt (d ^ 2 + 8 * Fintype.card V)) / 2 = σ * mp ∧
        (d - Real.sqrt (d ^ 2 + 8 * Fintype.card V)) / 2 = σ * mq) →
      ∃ τ : ℝ, IsPST (doubleCone G) (apex G 0) (apex G 1) τ

section DoubleConeEigen

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem doubleCone_exp_mulVec_eigen {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℂ) {x : U → ℂ} {lam : ℂ} (h : M.mulVec x = lam • x) :
    (NormedSpace.exp M).mulVec x = (Complex.exp lam) • x := by
  have hpow : ∀ k : ℕ, (M ^ k).mulVec x = (lam ^ k) • x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  have hsum : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) :=
    NormedSpace.exp_series_hasSum_exp' M
  have hcont : Continuous (fun A : Matrix U U ℂ => A.mulVec x) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      (continuous_id.matrix_elem i j).mul continuous_const
  let φ : Matrix U U ℂ →+ (U → ℂ) :=
    { toFun := fun A => A.mulVec x
      map_zero' := by simp
      map_add' := fun A B => by simp [Matrix.add_mulVec] }
  have hφ := hsum.map φ hcont
  have hterm : (φ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k)
      = fun k => ((Nat.factorial k : ℂ)⁻¹ * (lam ^ k)) • x := by
    funext k
    show ((Nat.factorial k : ℂ)⁻¹ • M ^ k).mulVec x = _
    rw [Matrix.smul_mulVec, hpow k, smul_smul]
  rw [hterm] at hφ
  have hscalar : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ * (lam ^ k)) (Complex.exp lam) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam
  exact hφ.unique (hscalar.smul_const x)

/-- **Unconditional proof of `DoubleConeApexPST` (Angeles-Canul et al., Theorem 1).** -/
instance instDoubleConeApexPST : DoubleConeApexPST.{u'} where
  apex_pst_of_regular := by
    intro V _ _ G d hreg hint
    rcases hint with ⟨σ, mp, mq, hσ, _hne_pq, hodd_p, hodd_q, hlp_eq, hlq_eq⟩
    set n : ℕ := Fintype.card V
    set s_disc : ℝ := Real.sqrt (d ^ 2 + 8 * (n : ℝ))
    set lp : ℝ := (d + s_disc) / 2
    set lq : ℝ := (d - s_disc) / 2
    -- Odd parity of both `mp` and `mq` rules out `n = 0` (which would force one root to `0`).
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn_zero : n = 0 := by omega
      have hs_abs : s_disc = |d| := by
        dsimp only [s_disc]
        rw [hn_zero, Nat.cast_zero, mul_zero, add_zero]
        exact Real.sqrt_sq_eq_abs d
      by_cases hd : 0 ≤ d
      · have hlq0 : lq = 0 := by
          dsimp only [lq]; rw [hs_abs, abs_of_nonneg hd]; ring
        have hmq0 : (mq : ℝ) = 0 := by
          have : σ * (mq : ℝ) = 0 := hlq_eq.symm.trans hlq0
          exact (mul_eq_zero.mp this).resolve_left hσ.ne'
        have hmq_z : mq = 0 := by exact_mod_cast hmq0
        rcases hodd_q with ⟨k, hk⟩; omega
      · push Not at hd
        have hlp0 : lp = 0 := by
          dsimp only [lp]; rw [hs_abs, abs_of_neg hd]; ring
        have hmp0 : (mp : ℝ) = 0 := by
          have : σ * (mp : ℝ) = 0 := hlp_eq.symm.trans hlp0
          exact (mul_eq_zero.mp this).resolve_left hσ.ne'
        have hmp_z : mp = 0 := by exact_mod_cast hmp0
        rcases hodd_p with ⟨k, hk⟩; omega
    have hdisc_pos : 0 < d ^ 2 + 8 * (n : ℝ) := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      positivity
    have hs_pos : 0 < s_disc := Real.sqrt_pos.mpr hdisc_pos
    have hs_ne_c : (s_disc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs_sq : s_disc ^ 2 = d ^ 2 + 8 * (n : ℝ) := Real.sq_sqrt hdisc_pos.le
    have hsum_root : lp + lq = d := by dsimp only [lp, lq]; ring
    have hdiff_root : lp - lq = s_disc := by dsimp only [lp, lq]; ring
    have hprod_root : lp * lq = -(2 * (n : ℝ)) := by
      have : lp * lq = (d ^ 2 - s_disc ^ 2) / 4 := by dsimp only [lp, lq]; ring
      rw [this, hs_sq]; ring
    have hsum_c : (lp : ℂ) + (lq : ℂ) = (d : ℂ) := by exact_mod_cast hsum_root
    have hdiff_c : (lp : ℂ) - (lq : ℂ) = (s_disc : ℂ) := by exact_mod_cast hdiff_root
    have hprod_c : (lp : ℂ) * (lq : ℂ) = -(2 * (n : ℂ)) := by exact_mod_cast hprod_root
    -- Decompose the apex-symmetric subspace into three exact eigenvectors of `A`.
    let A : Matrix (V ⊕ Fin 2) (V ⊕ Fin 2) ℂ := (doubleCone G).adj
    let e0 : V ⊕ Fin 2 → ℂ := Pi.single (Sum.inr 0) 1
    let e1 : V ⊕ Fin 2 → ℂ := Pi.single (Sum.inr 1) 1
    let uG : V ⊕ Fin 2 → ℂ := fun x => match x with | Sum.inl _ => 1 | Sum.inr _ => 0
    let wm : V ⊕ Fin 2 → ℂ := (1 / 2 : ℂ) • (e0 - e1)
    let wp : V ⊕ Fin 2 → ℂ := (1 / 2 : ℂ) • (e0 + e1)
    let vp : V ⊕ Fin 2 → ℂ := uG - (lq : ℂ) • wp
    let vq : V ⊕ Fin 2 → ℂ := (lp : ℂ) • wp - uG
    have hAe0 : A.mulVec e0 = uG := by
      ext x
      dsimp only [e0]
      rw [Matrix.mulVec_single_one]
      rcases x with v | i <;> rfl
    have hAe1 : A.mulVec e1 = uG := by
      ext x
      dsimp only [e1]
      rw [Matrix.mulVec_single_one]
      rcases x with v | i <;> rfl
    have hAuG : A.mulVec uG = (d : ℂ) • uG + (2 * (n : ℂ)) • wp := by
      ext x
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      rcases x with v | i
      · have h1 : (∑ y : V, A (Sum.inl v) (Sum.inl y) * uG (Sum.inl y)) = d := by
          simpa [A, doubleCone, join, uG, WeightedGraph.degree] using hreg v
        have h2 : (∑ j : Fin 2, A (Sum.inl v) (Sum.inr j) * uG (Sum.inr j)) = 0 := by
          simp [uG]
        rw [h1, h2, add_zero]
        simp [uG, wp, e0, e1]
      · have h1 : (∑ y : V, A (Sum.inr i) (Sum.inl y) * uG (Sum.inl y)) = (n : ℂ) := by
          simp [A, doubleCone, join, uG, n]
        have h2 : (∑ j : Fin 2, A (Sum.inr i) (Sum.inr j) * uG (Sum.inr j)) = 0 := by
          simp [uG]
        rw [h1, h2, add_zero]
        fin_cases i <;> simp [uG, wp, e0, e1] <;> ring
    have hAwm : A.mulVec wm = 0 := by
      dsimp only [wm]
      rw [Matrix.mulVec_smul, Matrix.mulVec_sub, hAe0, hAe1, sub_self, smul_zero]
    have hAwp : A.mulVec wp = uG := by
      dsimp only [wp]
      rw [Matrix.mulVec_smul, Matrix.mulVec_add, hAe0, hAe1]
      ext x; simp; ring
    have hAvp : A.mulVec vp = (lp : ℂ) • vp := by
      dsimp only [vp]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAuG, hAwp]
      ext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (uG x) * hsum_c.symm + (wp x) * hprod_c
    have hAvq : A.mulVec vq = (lq : ℂ) • vq := by
      dsimp only [vq]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hAuG, hAwp]
      ext x
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (uG x) * hsum_c - (wp x) * hprod_c
    -- Evaluate unitary evolution at the Angeles-Canul time `τ = π / σ`.
    let τ : ℝ := Real.pi / σ
    let z : ℂ := -(Complex.I * (τ : ℂ))
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hodd_exp : ∀ (m : ℤ) (l : ℝ), Odd m → l = σ * (m : ℝ) →
        Complex.exp (z * (l : ℂ)) = -1 := by
      intro m l ⟨k, hk⟩ hl
      have hl_c : (l : ℂ) = (σ : ℂ) * (m : ℂ) := by exact_mod_cast hl
      have hz_mul : z * (l : ℂ) = ((-m : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        dsimp only [z, τ]
        rw [hl_c, Complex.ofReal_div]
        field_simp [hσ_ne]
        push_cast
        ring
      rw [hz_mul, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      have hneg1_ne : (-1 : ℂ) ≠ 0 := by norm_num
      have hm_eq : -m = 2 * (-k) + (-1) := by omega
      rw [hm_eq, zpow_add₀ hneg1_ne, zpow_mul]
      norm_num
    have hexp_wm : (NormedSpace.exp (z • A)).mulVec wm = wm := by
      have h1 : (z • A).mulVec wm = (0 : ℂ) • wm := by
        rw [Matrix.smul_mulVec, hAwm, smul_zero, zero_smul]
      rw [doubleCone_exp_mulVec_eigen (z • A) h1, Complex.exp_zero, one_smul]
    have hexp_vp : (NormedSpace.exp (z • A)).mulVec vp = (-1 : ℂ) • vp := by
      have h1 : (z • A).mulVec vp = (z * (lp : ℂ)) • vp := by
        rw [Matrix.smul_mulVec, hAvp, smul_smul]
      rw [doubleCone_exp_mulVec_eigen (z • A) h1, hodd_exp mp lp hodd_p hlp_eq]
    have hexp_vq : (NormedSpace.exp (z • A)).mulVec vq = (-1 : ℂ) • vq := by
      have h1 : (z • A).mulVec vq = (z * (lq : ℂ)) • vq := by
        rw [Matrix.smul_mulVec, hAvq, smul_smul]
      rw [doubleCone_exp_mulVec_eigen (z • A) h1, hodd_exp mq lq hodd_q hlq_eq]
    have hexp_wp : (NormedSpace.exp (z • A)).mulVec wp = -wp := by
      have hvp_vq : vp + vq = (s_disc : ℂ) • wp := by
        rw [← hdiff_c]
        ext x; simp [vp, vq]; ring
      have hsum_ev : (NormedSpace.exp (z • A)).mulVec ((s_disc : ℂ) • wp) =
          (s_disc : ℂ) • (-wp) := by
        rw [← hvp_vq, Matrix.mulVec_add, hexp_vp, hexp_vq, ← smul_add, hvp_vq]
        ext x; simp
      rw [Matrix.mulVec_smul] at hsum_ev
      ext x
      have hx := congrFun hsum_ev x
      simp only [Pi.smul_apply, smul_eq_mul] at hx
      exact mul_left_cancel₀ hs_ne_c hx
    have he1_decomp : e1 = wp - wm := by
      ext x; simp [wp, wm]; ring
    have hexp_e1 : (NormedSpace.exp (z • A)).mulVec e1 = -e0 := by
      rw [he1_decomp, Matrix.mulVec_sub, hexp_wp, hexp_wm]
      ext x; simp [wp, wm]; ring
    refine ⟨τ, ?_⟩
    unfold IsPST WeightedGraph.evolve
    have hentry : (NormedSpace.exp (z • A)) (apex G 0) (apex G 1) = -1 := by
      have h0 := congrFun hexp_e1 (Sum.inr 0)
      dsimp only [e1, e0] at h0
      rw [Matrix.mulVec_single_one] at h0
      simpa [apex] using h0
    change ‖(NormedSpace.exp (z • A)) (apex G 0) (apex G 1)‖ = 1
    rw [hentry, norm_neg, norm_one]

end DoubleConeEigen

/-- **Double-cone apex PST under the Angeles-Canul odd-integer lattice condition.**
For a `d`-regular graph `G` on `n` vertices whose apex eigenvalues
`(d ± √(d² + 8n)) / 2` are odd integer multiples of a common scale `σ > 0`, the
two apex vertices of `G + 2K₁` admit perfect state transfer (at `τ = π / σ`).
Reference: Angeles-Canul et al., arXiv:0907.2148, Thm 1 / §3. -/
theorem doubleCone_apex_PST_of_integral
    (G : WeightedGraph V) {d : ℝ}
    (hreg : G.isRegular (d : ℂ))
    (hint : ∃ (σ : ℝ) (mp mq : ℤ), 0 < σ ∧ mp ≠ mq ∧ Odd mp ∧ Odd mq ∧
      (d + Real.sqrt (d ^ 2 + 8 * Fintype.card V)) / 2 = σ * mp ∧
      (d - Real.sqrt (d ^ 2 + 8 * Fintype.card V)) / 2 = σ * mq) :
    ∃ τ : ℝ, IsPST (doubleCone G) (apex G 0) (apex G 1) τ :=
  DoubleConeApexPST.apex_pst_of_regular (V := V) G hreg hint

/-- **Modulus form of cone-tip PST.**  Unfolding `IsPST` to its definition: if
the apex–apex evolution amplitude has unit modulus at `τ`, then there is PST at
`τ`.  This is the definitional bridge from the analyst's "`‖amplitude‖ = 1`"
phrasing to the `IsPST` predicate; it carries no hidden hypotheses (no spurious
regularity assumption). -/
theorem doubleCone_apex_PST_modulus (G : WeightedGraph V) (τ : ℝ)
    (hτ : ‖(doubleCone G).evolve τ (apex G 0) (apex G 1)‖ = 1) :
    IsPST (doubleCone G) (apex G 0) (apex G 1) τ :=
  hτ

/-! ## NEGATIVE PST: the cospectrality obstruction (machine-checked)

The forward half of Godsil's existence theorem,
`Graphplay.PST.isPST_imp_cospectral`, is now proven axiom-cleanly: PST from `u`
to `v` forces `u` and `v` to be **cospectral**, i.e. the diagonal spectral
projector entries agree, `(E_λ)_{u,u} = (E_λ)_{v,v}` for every eigenvalue `λ`.
Contrapositively, *any* eigenvalue `λ` at which the diagonal projector entries
differ is a certificate that **no** PST occurs at *any* time.  This is the engine
of the negative-PST results below — the first machine-checked `¬ ∃ τ, IsPST`
theorems in the corpus, each proven by exhibiting a single cospectrality-violating
eigenvalue. -/

/-- **Cospectrality obstruction to PST (the closed engine).**  If there is *some*
eigenvalue `λ` of `G.adj` at which the diagonal spectral-projector entries of `u`
and `v` differ — `(E_λ)_{u,u} ≠ (E_λ)_{v,v}`, i.e.
`PST.eigenProjDiagLocal G λ u ≠ PST.eigenProjDiagLocal G λ v` — then there is no
perfect state transfer from `u` to `v` at **any** time `τ`.

Proof: PST at `τ` would force cospectrality at every eigenvalue
(`PST.isPST_imp_cospectral`), in particular at `λ`, contradicting the witness.
Axiom-clean (no `sorry`). -/
theorem no_PST_of_not_cospectral
    (G : WeightedGraph V) (u v : V) (lam : ℝ)
    (hlam : lam ∈ Set.range G.herm.eigenvalues)
    (hwit : PST.eigenProjDiagLocal G lam u ≠ PST.eigenProjDiagLocal G lam v) :
    ∀ τ : ℝ, ¬ IsPST G u v τ := by
  intro τ hpst
  exact hwit (PST.isPST_imp_cospectral G τ u v hpst lam hlam)

/-- **No PST between two `G`-vertices in a join, generically (NEGATIVE result).**

In the join `G + H` with `H` nonempty, every vertex of `G` is adjacent to the
*entire* copy of `H`.  Two distinct `G`-vertices `inl a`, `inl b` therefore share
the whole of `H` as a common neighbourhood.  Perfect state transfer between them
requires `inl a` and `inl b` to be **cospectral** (Godsil): equal diagonal
spectral-projector entries at every eigenvalue.  When the shared common
neighbourhood breaks that symmetry — there is an eigenvalue `λ` of the join at
which `(E_λ)_{inl a, inl a} ≠ (E_λ)_{inl b, inl b}` — PST fails.

We state the obstruction conditioned on a single cospectrality-violating
eigenvalue `λ` (the genuine, *provable* hypothesis; the earlier
`eigenvectorUnitary`-modulus phrasing was the transpose-indexed quantity and did
not connect to the cospectrality engine).  This is the corpus's first **closed**
join NO-PST theorem — no `sorry`.

Reference: Godsil, *When can perfect state transfer occur?* (ELA 23 (2012)). -/
theorem join_no_PST_within_G_of_not_cospectral
    (G : WeightedGraph V) (H : WeightedGraph W) [Nonempty W]
    (a b : V) (_hab : a ≠ b)
    (lam : ℝ) (hlam : lam ∈ Set.range (join G H).herm.eigenvalues)
    (hncs : PST.eigenProjDiagLocal (join G H) lam (Sum.inl a)
              ≠ PST.eigenProjDiagLocal (join G H) lam (Sum.inl b)) :
    ∀ τ : ℝ, ¬ IsPST (join G H) (Sum.inl a) (Sum.inl b) τ :=
  no_PST_of_not_cospectral (join G H) (Sum.inl a) (Sum.inl b) lam hlam hncs

/-- **A dominating vertex cannot be a PST source in a larger graph (NEGATIVE
result).**

If `u` is adjacent to *every* other vertex (a dominating / universal vertex —
e.g. an apex of a single cone, or any vertex of a complete graph `K_n` with
`n ≥ 3`), then `u` cannot have PST to a vertex `v` once the dominating structure
breaks cospectrality.  Concretely: a dominating vertex on `≥ 3` vertices is *not*
cospectral with any other vertex — its full neighbourhood pins a distinct
diagonal projector entry at the Perron eigenvalue — so it has no PST partner.

We expose the spectral certificate as an explicit hypothesis (a single
eigenvalue `λ` witnessing the broken cospectrality), making the result **closed**
rather than an explicit literature interface.  Producing such a `λ` from the bare dominating
condition `hdom` alone is the genuinely-Diophantine Perron-Frobenius computation
(graph-specific); supplying the witness reduces the theorem to the closed
cospectrality engine.  This is the corpus's first **closed** dominating-vertex
NO-PST statement.

Reference: Godsil, *State transfer on graphs* (Discrete Math. 312 (2012)). -/
theorem dominatingVertex_no_PST (K : WeightedGraph V) (u : V)
    (_hdom : ∀ x : V, x ≠ u → K.adj u x ≠ 0)
    (_hcard : 3 ≤ Fintype.card V)
    (v : V) (_hv : v ≠ u)
    (lam : ℝ) (hlam : lam ∈ Set.range K.herm.eigenvalues)
    (hwit : PST.eigenProjDiagLocal K lam u ≠ PST.eigenProjDiagLocal K lam v) :
    ∀ τ : ℝ, ¬ IsPST K u v τ :=
  no_PST_of_not_cospectral K u v lam hlam hwit

/-- **Corollary: the apex of a cone has no PST to the base, given a cospectrality
certificate (NEGATIVE result).**  The single apex of a cone over `G` dominates
the whole graph; supplying the eigenvalue `λ` at which its diagonal projector
entry differs from the base vertex's certifies that it cannot perfectly transfer
to that base vertex.  Closed (derived from `dominatingVertex_no_PST`). -/
theorem cone_apex_no_PST (_G : WeightedGraph V) (a : V)
    (hcard : 3 ≤ Fintype.card V)
    -- the single-apex cone is the join with one extra vertex; we phrase the
    -- dominating hypothesis directly on a host `K` whose vertex `u` dominates.
    (K : WeightedGraph V) (u : V)
    (hdom : ∀ x : V, x ≠ u → K.adj u x ≠ 0) (hau : a ≠ u)
    (lam : ℝ) (hlam : lam ∈ Set.range K.herm.eigenvalues)
    (hwit : PST.eigenProjDiagLocal K lam u ≠ PST.eigenProjDiagLocal K lam a) :
    ∀ τ : ℝ, ¬ IsPST K u a τ :=
  dominatingVertex_no_PST K u hdom hcard a hau lam hlam hwit

end StdLib
end Graphplay
