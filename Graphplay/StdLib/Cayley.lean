/-
# Graphplay.StdLib.Cayley

Standard-library entry for **Cayley graphs of finite groups** as weighted
graphs, and the canonical PST characterisation in the abelian case.

Given a finite group `G` and a symmetric "connection set" `S ⊆ G` with
`S = S⁻¹` and `1 ∉ S`, the Cayley graph `Cay(G, S)` has vertex set `G`
and edges `{g, g·s}` for every `g ∈ G`, `s ∈ S`.  When `G` is abelian
the spectrum is given by character evaluations
  `λ_χ = Σ_{s ∈ S} χ(s)`
(see Babai 1979; Lovász 1975).

The central PST theorem here is the **Tan–Feng–Cao** characterisation of PST on
abelian Cayley graphs:

* **Tan, Feng, Cao 2019**, *Perfect State Transfer on Abelian Cayley Graphs*,
  Linear Algebra Appl. 563 (2019) 331–352 (arXiv:1712.09260), **Theorem 2.4**:
  `Cay(G, S)` has PST from `g` to `h` (`a = g − h ≠ 0`) iff
  **(I)** the graph is integral (`α_χ = ∑_{s∈S} χ(s) ∈ ℤ`), **(II)** `a` has
  order `2`, and **(III)** the `2`-adic gap condition holds (`v₂(d − α_χ)`
  constant on the `χ(a) = −1` class, and `≥ ρ + 1` on the `χ(a) = 1` class).
  This specialises (cyclic case) to Bašić, *Characterization of quantum
  circulant networks having perfect state transfer*, Quantum Inf. Process. 12
  (2013) 345–364 (arXiv:1104.1825), Theorem 22.

We expose `CayleyGraph`, the genuine condition `TanFengCaoPSTCondition`, and
prove its **sufficient direction** unconditionally for every finite abelian group:
`tanFengCao_pst_of_condition` shows that the condition yields PST from `1` to `a`
at `τ = π / 2^ρ`, by expanding the basis vector `e_a` in the (unit-valued)
character basis and evaluating the walk on each character eigenvector.  The
necessity direction (PST ⇒ condition) is not formalised here.

Concrete examples: the cycle `C_n` (antipodal PST iff `n ∈ {2, 4}`, proved
unconditionally via Niven's theorem) and the structural sufficient criterion
`abelian_hasPST_of_admitsPST` for a finite abelian group to carry a PST-bearing
Cayley graph.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Graphplay.Weighted
import Graphplay.PST

open scoped Matrix Real

universe u

namespace Graphplay
namespace StdLib

/-! ## Cayley graphs as weighted graphs -/

/-- The **Cayley graph** of a finite group `G` with connection set
`S : Finset G`, as a `WeightedGraph`.

To make this a genuine `WeightedGraph` for *any* `S` (without carrying
symmetry/looplessness hypotheses into the data), we symmetrize and
remove loops on the fly: `g, h` are adjacent (unit weight) iff `g ≠ h`
and `g⁻¹·h ∈ S ∨ h⁻¹·g ∈ S`.  When `S` is itself symmetric and loopless
this agrees with the textbook Cayley graph `adj g h = 1 ↔ g⁻¹·h ∈ S`. -/
noncomputable def CayleyGraph {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) : WeightedGraph G where
  adj := fun g h => if g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) then (1 : ℂ) else 0
  herm := by
    -- The defining condition is symmetric under swapping `g, h`
    -- (`g ≠ h` is symmetric and the two disjuncts swap), so the real
    -- `0/1` matrix is symmetric, hence Hermitian.
    unfold Matrix.IsHermitian
    ext i j
    dsimp [Matrix.conjTranspose, Matrix.transpose, Matrix.map]
    have hsymm : (j ≠ i ∧ (j⁻¹ * i ∈ S ∨ i⁻¹ * j ∈ S))
          ↔ (i ≠ j ∧ (i⁻¹ * j ∈ S ∨ j⁻¹ * i ∈ S)) := by
      constructor
      · rintro ⟨hne, hd⟩; exact ⟨fun e => hne e.symm, hd.symm⟩
      · rintro ⟨hne, hd⟩; exact ⟨fun e => hne e.symm, hd.symm⟩
    by_cases hc : i ≠ j ∧ (i⁻¹ * j ∈ S ∨ j⁻¹ * i ∈ S)
    · rw [ite_eq_left (hsymm.mpr hc), ite_eq_left hc]; simp
    · rw [ite_eq_right (fun hh => hc (hsymm.mp hh)), ite_eq_right hc]; simp
  loopless := by
    intro g
    -- `g ≠ g` is false, so the guard fails and the entry is `0`.
    simp

/-- Predicate: a connection set `S` is **symmetric**, i.e. `s ∈ S ↔
s⁻¹ ∈ S`. -/
def IsSymmetricConn {G : Type u} [Group G] (S : Finset G) : Prop :=
  ∀ s, s ∈ S ↔ s⁻¹ ∈ S

/-- Predicate: a connection set `S` is **loopless**, i.e. does not
contain the group identity. -/
def IsLooplessConn {G : Type u} [Group G] (S : Finset G) : Prop :=
  (1 : G) ∉ S

/-! ## A vector-spectral helper -/

/-- **Real eigenvalue ⇒ real spectrum.**  If a nonzero vector `v` satisfies
`A *ᵥ v = (r : ℂ) • v` for a real scalar `r`, then `r` lies in the real
spectrum `spectrum ℝ A`.  (No Hermiticity needed: a nonzero kernel of
`r•1 − A` makes that matrix singular, hence not a unit of the ℝ-algebra of
matrices.) -/
theorem real_mem_spectrum_of_mulVec_smul
    {V : Type u} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℂ} {r : ℝ} {v : V → ℂ} (hv : v ≠ 0)
    (hAv : A.mulVec v = (r : ℂ) • v) : r ∈ spectrum ℝ A := by
  rw [spectrum.mem_iff]
  intro hunit
  -- `algebraMap ℝ (Matrix V V ℂ) r = (r : ℂ) • 1`.
  set M : Matrix V V ℂ := algebraMap ℝ (Matrix V V ℂ) r - A with hM
  -- `M *ᵥ v = 0`.
  have hMv : M.mulVec v = 0 := by
    rw [hM, Matrix.sub_mulVec, hAv]
    have halg : (algebraMap ℝ (Matrix V V ℂ) r).mulVec v = (r : ℂ) • v := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      ext i; simp [Algebra.smul_def]
    rw [halg, sub_self]
  -- A unit matrix has nonzero determinant; but a nonzero kernel forces `det = 0`.
  have hdet : M.det ≠ 0 := by
    have : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
    exact this.ne_zero
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hMv⟩)

/-! ## Spectrum of abelian Cayley graphs -/

/-- **Babai 1979 / Lovász 1975.**  For a finite abelian group `G` and a
symmetric connection set `S`, the eigenvalues of the Cayley graph are
`λ_χ = Σ_{s ∈ S} χ(s)` indexed by characters `χ : G → ℂ`.  In
particular, all eigenvalues are sums of roots of unity. -/
theorem cayley_abelian_eigenvalues_are_charSum
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : IsSymmetricConn S) (hL : IsLooplessConn S)
    (χ : G →* ℂ) :
    ∃ μ : ℝ, μ ∈ spectrum ℝ (CayleyGraph S).adj ∧
      (μ : ℂ) = ∑ s ∈ S, χ s := by
  classical
  -- Every character of a finite group has unit modulus (its values are roots
  -- of unity), since `χ g ^ |G| = χ (g ^ |G|) = χ 1 = 1`.
  have hcard : 0 < Fintype.card G := Fintype.card_pos
  have hunit : ∀ g : G, ‖χ g‖ = 1 := by
    intro g
    have hpow : (χ g) ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    exact Complex.norm_eq_one_of_pow_eq_one hpow hcard.ne'
  -- Conjugation: `conj (χ g) = χ g⁻¹`, because `χ g · χ g⁻¹ = χ 1 = 1` and
  -- `|χ g| = 1`.
  have hconj : ∀ g : G, (starRingEnd ℂ) (χ g) = χ g⁻¹ := by
    intro g
    have hprod : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hne : χ g ≠ 0 := by
      intro h; have := hunit g; rw [h, norm_zero] at this; exact one_ne_zero this.symm
    have hstar : (starRingEnd ℂ) (χ g) * χ g = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hunit g]; norm_num
    -- `χ g · conj(χ g) = 1 = χ g · χ g⁻¹`, then cancel `χ g`.
    have hstar' : χ g * (starRingEnd ℂ) (χ g) = χ g * χ g⁻¹ := by
      rw [mul_comm (χ g), hstar, hprod]
    exact mul_left_cancel₀ hne hstar'
  -- The character sum `c := ∑_{s∈S} χ s` is real: conjugation reindexes by
  -- `s ↦ s⁻¹`, which permutes the symmetric set `S`.
  set c : ℂ := ∑ s ∈ S, χ s with hc
  have him : c.im = 0 := by
    have hconjsum : (starRingEnd ℂ) c = c := by
      rw [hc, map_sum]
      rw [Finset.sum_congr rfl (fun s _ => hconj s)]
      -- `∑_{s∈S} χ s⁻¹ = ∑_{s∈S} χ s` by reindexing `s ↦ s⁻¹` (bijection of `S`).
      apply Finset.sum_nbij' (fun s => s⁻¹) (fun s => s⁻¹)
      · intro a ha; exact (hS a).mp ha
      · intro a ha; exact (hS a⁻¹).mpr (by rwa [inv_inv])
      · intro a _; exact inv_inv a
      · intro a _; exact inv_inv a
      · intro a _; rfl
    exact (Complex.conj_eq_iff_im.mp hconjsum)
  -- `(c.re : ℂ) = c` since `c.im = 0`.
  have hce : (c.re : ℂ) = c := by
    conv_rhs => rw [← Complex.re_add_im c]
    rw [him]; simp
  -- Set `r := Re c`; then `(r : ℂ) = c`.
  refine ⟨c.re, ?_, by rw [hce]⟩
  -- The character vector is a nonzero eigenvector with eigenvalue `c = r`.
  set vχ : G → ℂ := fun g => χ g with hvχ
  have hvne : vχ ≠ 0 := by
    intro h
    have h1 : vχ 1 = 0 := by rw [h]; rfl
    have : (1 : ℂ) = 0 := by rw [← map_one χ]; exact h1
    exact one_ne_zero this
  -- The eigenvector equation `A *ᵥ vχ = c • vχ`.
  have hAv : (CayleyGraph S).adj.mulVec vχ = (c.re : ℂ) • vχ := by
    rw [hce]
    funext g
    simp only [Matrix.mulVec, dotProduct, CayleyGraph, Pi.smul_apply, smul_eq_mul]
    -- Reduce the symmetric/loopless guard to the textbook one: `g⁻¹*h ∈ S`.
    have hadj : ∀ h : G,
        (if g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) then (1 : ℂ) else 0)
          = (if g⁻¹ * h ∈ S then (1 : ℂ) else 0) := by
      intro h
      by_cases hmem : g⁻¹ * h ∈ S
      · -- `g⁻¹*h ∈ S` ⇒ guard holds (`g ≠ h` since `1 ∉ S`).
        rw [ite_eq_left hmem, ite_eq_left]
        refine ⟨?_, Or.inl hmem⟩
        intro he; apply hL; rw [← he] at hmem; simpa using hmem
      · -- `g⁻¹*h ∉ S` ⇒ also `h⁻¹*g ∉ S` (symmetry), so the guard fails.
        rw [ite_eq_right hmem, ite_eq_right]
        rintro ⟨_, hd⟩
        rcases hd with hd | hd
        · exact hmem hd
        · apply hmem; rw [show g⁻¹ * h = (h⁻¹ * g)⁻¹ by group]; exact (hS _).mp hd
    have hsummand : ∀ h : G,
        (if g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) then (1 : ℂ) else 0) * vχ h
          = (if g⁻¹ * h ∈ S then vχ h else 0) := by
      intro h; rw [hadj h, boole_mul]
    rw [Finset.sum_congr rfl (fun h _ => hsummand h)]
    -- Now `∑_h (if g⁻¹*h ∈ S then χ h else 0) = ∑_{s∈S} χ (g*s)`.
    rw [← Finset.sum_filter]
    -- `Finset.filter (g⁻¹*· ∈ S) univ` is the image of `S` under `s ↦ g*s`.
    have hbij : (Finset.univ.filter (fun h : G => g⁻¹ * h ∈ S))
        = S.image (fun s => g * s) := by
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hmem; exact ⟨g⁻¹ * h, hmem, by group⟩
      · rintro ⟨s, hs, rfl⟩; simpa using hs
    rw [hbij, Finset.sum_image (by intro a _ b _ hab; exact mul_left_cancel hab)]
    -- `∑_{s∈S} χ (g*s) = χ g * ∑_{s∈S} χ s = c * χ g`.
    rw [Finset.sum_congr rfl (fun s _ => map_mul χ g s), ← Finset.mul_sum]
    show χ g * ∑ s ∈ S, χ s = S.sum vχ * χ g
    rw [mul_comm]
  exact real_mem_spectrum_of_mulVec_smul hvne hAv

/-! ## Tan–Feng–Cao:
PST on abelian Cayley graphs iff integral + order-2 partner + 2-adic gap condition. -/

/-- A real eigenvalue `μ` is **rational** in the abelian-Cayley setting
iff it is a rational number.  Equivalently, by `cayley_abelian_eigen-
values_are_charSum`, iff the character sums are rational. -/
def HasRationalEigenvalues {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) : Prop :=
  ∀ μ : ℝ, μ ∈ spectrum ℝ G.adj → ∃ q : ℚ, μ = (q : ℝ)

/-- A vertex `v` of a Cayley graph is a **PST partner** of the identity
if there exists `τ ∈ ℝ` with `IsPST G 1 v τ`. -/
def HasPSTPartner {G : Type u} [Group G] [Fintype G] [DecidableEq G]
    (S : Finset G) : Prop :=
  ∃ v : G, v ≠ 1 ∧ ∃ τ : ℝ, IsPST (CayleyGraph S) 1 v τ

/-- The **character sum** `α_χ = ∑_{s ∈ S} χ(s)` — the eigenvalue of the abelian
Cayley graph `Cay(G, S)` indexed by the character `χ` (Babai/Lovász; see
`cayley_abelian_eigenvalues_are_charSum`).  Tan–Feng–Cao write this `α_x`. -/
noncomputable def charSum {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (χ : G →* ℂ) : ℂ :=
  ∑ s ∈ S, χ s

/-- **Integral abelian Cayley graph.**  `Cay(G, S)` is *integral* iff every
character-sum eigenvalue `α_χ = ∑_{s∈S} χ(s)` is a (rational) integer.  This is
condition (I) of Tan–Feng–Cao Theorem 2.4 (and the classical fact that a
vertex-transitive graph with PST is integral, Godsil). -/
def IsIntegralCayley {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) : Prop :=
  ∀ χ : G →* ℂ, ∃ m : ℤ, charSum S χ = (m : ℂ)

/-- **Tan–Feng–Cao PST condition** (arXiv:1712.09260, *Perfect State Transfer
on Abelian Cayley Graphs*, Linear Algebra Appl. 563 (2019) 331–352, **Theorem
2.4**).  For a candidate partner `a ≠ 1` of the identity in `Cay(G, S)`
(`d := |S|`, `α_χ := ∑_{s∈S} χ(s)`), this is the *genuine* characterisation
that `Cay(G, S)` has PST from `1` to `a`:

* **(I)** `Cay(G, S)` is integral (`α_χ ∈ ℤ` for all `χ`);
* **(II)** `a` has order exactly `2` (`a² = 1`, `a ≠ 1`) — equivalently
  `χ(a) = ±1` for all `χ`;
* **(III)** the `2`-adic *gap* condition: writing the gap integers `g_χ`
  via `(g_χ : ℂ) = (d : ℂ) − α_χ`, with sign-classes `Gε = {χ : χ(a) = (−1)^ε}`,
  the `2`-adic valuations `v₂(g_χ)` are *constant* (`= ρ`) over the odd class
  `χ ∈ G₁` (`χ(a) = −1`), and `v₂(g_χ) ≥ ρ + 1` for every `χ` in the even class
  `G₀` (`χ(a) = 1`).  This is the Diophantine alignment that makes the transfer
  time `t = π/M` (`M = gcd{d − α_χ}`) realise a *simultaneous* phase `(−1)` on
  `G₁` and `(+1)` on `G₀`.

**This replaces the old `BasicParity`**, which stated *only* condition (II)
(`∃a≠1, ∀χ, χ(a)=±1`, i.e. `a² = 1`).  That was a **false biconditional**:
order-2 of `a` is necessary (Tan–Feng–Cao Lemma 2.2(B)) but very far from
sufficient — it omits integrality (I) and, crucially, the `2`-adic gap
alignment (III).  E.g. the `3`-cube–type graph `Cay((ℤ/2)³, S)` with a
non-aligned `S` has every non-identity element of order `2` yet no PST: it
fails (III).  The condition (III) is the genuine arithmetic content. -/
def TanFengCaoPSTCondition {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (a : G) : Prop :=
  a ≠ 1 ∧
  IsIntegralCayley S ∧
  (∀ χ : G →* ℂ, χ a = 1 ∨ χ a = -1) ∧
  ∃ ρ : ℕ,
    (∀ χ : G →* ℂ, χ a = -1 → ∀ g : ℤ,
        (g : ℂ) = (S.card : ℂ) - charSum S χ → g ≠ 0 ∧ padicValInt 2 g = ρ) ∧
    (∀ χ : G →* ℂ, χ a = 1 → ∀ g : ℤ,
        (g : ℂ) = (S.card : ℂ) - charSum S χ → g = 0 ∨ ρ + 1 ≤ padicValInt 2 g)

/-- Every character `χ : G →* ℂ` of a finite abelian group is an eigenvector of
`(CayleyGraph S).adj` with eigenvalue `charSum S χ` when `S` is symmetric and
loopless. -/
theorem cayleyGraph_mulVec_char
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : IsSymmetricConn S) (hL : IsLooplessConn S)
    (χ : G →* ℂ) :
    (CayleyGraph S).adj.mulVec (fun g => χ g) = charSum S χ • (fun g => χ g) := by
  funext g
  simp only [Matrix.mulVec, dotProduct, CayleyGraph, Pi.smul_apply, smul_eq_mul, charSum]
  have hadj : ∀ h : G,
      (if g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) then (1 : ℂ) else 0)
        = (if g⁻¹ * h ∈ S then (1 : ℂ) else 0) := by
    intro h
    by_cases hmem : g⁻¹ * h ∈ S
    · rw [ite_eq_left hmem, ite_eq_left]
      refine ⟨?_, Or.inl hmem⟩
      intro he; apply hL; rw [← he] at hmem; simpa using hmem
    · rw [ite_eq_right hmem, ite_eq_right]
      rintro ⟨_, hd⟩
      rcases hd with hd | hd
      · exact hmem hd
      · apply hmem; rw [show g⁻¹ * h = (h⁻¹ * g)⁻¹ by group]; exact (hS _).mp hd
  have hsummand : ∀ h : G,
      (if g ≠ h ∧ (g⁻¹ * h ∈ S ∨ h⁻¹ * g ∈ S) then (1 : ℂ) else 0) * χ h
        = (if g⁻¹ * h ∈ S then χ h else 0) := by
    intro h; rw [hadj h, boole_mul]
  rw [Finset.sum_congr rfl (fun h _ => hsummand h), ← Finset.sum_filter]
  have hbij : (Finset.univ.filter (fun h : G => g⁻¹ * h ∈ S))
      = S.image (fun s => g * s) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hmem; exact ⟨g⁻¹ * h, hmem, by group⟩
    · rintro ⟨s, hs, rfl⟩; simpa using hs
  rw [hbij, Finset.sum_image (by intro x _ y _ hxy; exact mul_left_cancel hxy)]
  rw [Finset.sum_congr rfl (fun s _ => map_mul χ g s), ← Finset.mul_sum, mul_comm]

section TanFengCaoSufficiency

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem cayley_exp_mulVec_eigen {U : Type*} [Fintype U] [DecidableEq U]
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

private lemma hasEnoughRootsOfUnity_complex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨_, Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

private lemma unitChar_sum_eq_ite
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* ℂˣ)]
    (hcard : Fintype.card (G →* ℂˣ) = Fintype.card G)
    (x : G) :
    (∑ φ : G →* ℂˣ, (φ x : ℂ)) = if x = 1 then (Fintype.card G : ℂ) else 0 := by
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent G)
  by_cases hx : x = 1
  · subst hx
    simp [Finset.sum_const, Finset.card_univ, hcard]
  · obtain ⟨φ₀, hφ₀⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hx
    have hφ₀_c : (φ₀ x : ℂ) ≠ 1 := fun hc => hφ₀ (Units.ext hc)
    have hshift : (∑ φ : G →* ℂˣ, (φ x : ℂ))
        = (φ₀ x : ℂ) * (∑ φ : G →* ℂˣ, (φ x : ℂ)) := by
      rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft φ₀) (fun φ : G →* ℂˣ => (φ x : ℂ))]
      exact Finset.sum_congr rfl (fun _ _ => rfl)
    rw [ite_eq_right hx]
    have hzero : ((φ₀ x : ℂ) - 1) * (∑ φ : G →* ℂˣ, (φ x : ℂ)) = 0 := by
      linear_combination -hshift
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hφ₀_c)

private lemma two_pow_odd_of_padicValInt_eq {g : ℤ} {ρ : ℕ}
    (hg0 : g ≠ 0) (hv : padicValInt 2 g = ρ) :
    ∃ m : ℤ, Odd m ∧ g = (2 : ℤ) ^ ρ * m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hf : FiniteMultiplicity ((2 : ℕ) : ℤ) g :=
    padicValRat.finite_int_prime_iff.mpr hg0
  have hf' : FiniteMultiplicity (2 : ℤ) g := by simpa using hf
  have hmult : multiplicity (2 : ℤ) g = ρ := by
    have h1 : padicValInt 2 g = multiplicity ((2 : ℕ) : ℤ) g :=
      padicValInt.of_ne_one_ne_zero
    simpa using h1.symm.trans hv
  obtain ⟨m, hm⟩ : (2 : ℤ) ^ ρ ∣ g := hmult ▸ pow_multiplicity_dvd (2 : ℤ) g
  have hndvd : ¬ (2 : ℤ) ^ (ρ + 1) ∣ g :=
    hf'.not_pow_dvd_of_multiplicity_lt (by omega)
  have hm_not_even : ¬ (2 : ℤ) ∣ m := by
    rintro ⟨k, rfl⟩
    exact hndvd ⟨k, by rw [hm, pow_succ]; ring⟩
  have hm_ne : m ≠ 2 * (m / 2) := fun he => hm_not_even ⟨m / 2, he⟩
  exact ⟨m, ⟨m / 2, by omega⟩, hm⟩

private lemma two_pow_succ_dvd_of_padicValInt_ge {g : ℤ} {ρ : ℕ}
    (hv : g = 0 ∨ ρ + 1 ≤ padicValInt 2 g) :
    ∃ k : ℤ, g = (2 : ℤ) ^ ρ * (2 * k) := by
  by_cases hg0 : g = 0
  · exact ⟨0, by simp [hg0]⟩
  · have hle : ρ + 1 ≤ padicValInt 2 g := hv.resolve_left hg0
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hf : FiniteMultiplicity ((2 : ℕ) : ℤ) g :=
      padicValRat.finite_int_prime_iff.mpr hg0
    have hf' : FiniteMultiplicity (2 : ℤ) g := by simpa using hf
    have hmult : ρ + 1 ≤ multiplicity (2 : ℤ) g := by
      have h1 : padicValInt 2 g = multiplicity ((2 : ℕ) : ℤ) g :=
        padicValInt.of_ne_one_ne_zero
      have h2 : multiplicity ((2 : ℕ) : ℤ) g = multiplicity (2 : ℤ) g := by norm_num
      omega
    obtain ⟨k, hk⟩ : (2 : ℤ) ^ (ρ + 1) ∣ g :=
      hf'.pow_dvd_iff_le_multiplicity.mpr hmult
    exact ⟨k, by rw [hk, pow_succ]; ring⟩

/-- **Tan–Feng–Cao sufficiency (arXiv:1712.09260, Theorem 2.4, backward
direction, unconditional).**

If a symmetric loopless connection set `S` on a finite abelian group `G` and an
element `a : G` satisfy `TanFengCaoPSTCondition S a`, then `Cay(G, S)` exhibits
perfect state transfer from `1` to `a` (at `τ = π / 2^ρ`), so `HasPSTPartner S`
holds. -/
theorem tanFengCao_pst_of_condition
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (hS : IsSymmetricConn S) (hL : IsLooplessConn S)
    {a : G} (hTFC : TanFengCaoPSTCondition S a) :
    HasPSTPartner S := by
  rcases hTFC with ⟨ha_ne, hInt, hpm, ρ, hodd_cls, heven_cls⟩
  let τ : ℝ := Real.pi / (2 : ℝ) ^ ρ
  let z : ℂ := -(Complex.I * (τ : ℂ))
  let c : ℂ := Complex.exp (z * (S.card : ℂ))
  have hc_norm : ‖c‖ = 1 := by
    have hc_eq : z * (S.card : ℂ) = ((-(τ * (S.card : ℝ)) : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    dsimp only [c]
    rw [hc_eq, Complex.norm_exp_ofReal_mul_I]
  have hpow2_ne : ((2 : ℂ) ^ ρ) ≠ 0 := pow_ne_zero ρ (by norm_num)
  have hneg1_ne : (-1 : ℂ) ≠ 0 := by norm_num
  have hexp_char : ∀ χ : G →* ℂ, Complex.exp (z * charSum S χ) = c * χ a := by
    intro χ
    obtain ⟨mχ, hmχ⟩ := hInt χ
    let g : ℤ := (S.card : ℤ) - mχ
    have hg_eq : (g : ℂ) = (S.card : ℂ) - charSum S χ := by
      dsimp only [g]; rw [hmχ]; push_cast; ring
    have hchar_eq : charSum S χ = (S.card : ℂ) - (g : ℂ) := by
      linear_combination hg_eq
    have hz_split : z * charSum S χ
        = z * (S.card : ℂ) + Complex.I * (τ : ℂ) * (g : ℂ) := by
      dsimp only [z]; rw [hchar_eq]; ring
    rw [hz_split, Complex.exp_add]
    change c * Complex.exp (Complex.I * (τ : ℂ) * (g : ℂ)) = c * χ a
    have hsq1 : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    rcases hpm χ with hχ1 | hχm1
    · obtain ⟨k, hk⟩ := two_pow_succ_dvd_of_padicValInt_ge (heven_cls χ hχ1 g hg_eq)
      have harg : Complex.I * (τ : ℂ) * (g : ℂ)
          = ((2 * k : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        dsimp only [τ]; rw [hk]; push_cast; field_simp [hpow2_ne]
      have hexp1 : Complex.exp (Complex.I * (τ : ℂ) * (g : ℂ)) = 1 := by
        rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_mul, hsq1, one_zpow]
      rw [hexp1, hχ1]
    · obtain ⟨hg0, hv⟩ := hodd_cls χ hχm1 g hg_eq
      obtain ⟨m, ⟨k, hk⟩, hm⟩ := two_pow_odd_of_padicValInt_eq hg0 hv
      have harg : Complex.I * (τ : ℂ) * (g : ℂ)
          = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
        dsimp only [τ]; rw [hm]; push_cast; field_simp [hpow2_ne]
      have hexpm1 : Complex.exp (Complex.I * (τ : ℂ) * (g : ℂ)) = -1 := by
        rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I, hk,
            zpow_add₀ hneg1_ne, zpow_mul, hsq1, one_zpow, one_mul, zpow_one]
      rw [hexpm1, hχm1]
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) :=
    hasEnoughRootsOfUnity_complex (Monoid.exponent G)
  obtain ⟨eDual⟩ := CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ
  let : Fintype (G →* ℂˣ) := Fintype.ofEquiv G eDual.symm.toEquiv
  have hcard_dual : Fintype.card (G →* ℂˣ) = Fintype.card G :=
    Fintype.ofEquiv_card eDual.symm.toEquiv
  have hcardG_ne : (Fintype.card G : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  let χOf : (G →* ℂˣ) → (G →* ℂ) := fun φ => (Units.coeHom ℂ).comp φ
  have hinv_cancel : ∀ φ : G →* ℂˣ, (φ a⁻¹ : ℂ) * (χOf φ a) = 1 := by
    intro φ
    show (χOf φ) a⁻¹ * (χOf φ) a = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have hev_φ : ∀ φ : G →* ℂˣ,
      ((CayleyGraph S).evolve τ).mulVec (fun g : G => (φ g : ℂ))
        = (c * χOf φ a) • (fun g : G => (φ g : ℂ)) := by
    intro φ
    have h1 : (z • (CayleyGraph S).adj).mulVec (fun g : G => χOf φ g)
        = (z * charSum S (χOf φ)) • (fun g : G => χOf φ g) := by
      rw [Matrix.smul_mulVec, cayleyGraph_mulVec_char S hS hL (χOf φ), smul_smul]
    change (NormedSpace.exp (z • (CayleyGraph S).adj)).mulVec (fun g : G => χOf φ g) = _
    rw [cayley_exp_mulVec_eigen _ h1, hexp_char (χOf φ)]
    rfl
  have he_a : Pi.single a (1 : ℂ)
      = (Fintype.card G : ℂ)⁻¹ • ∑ φ : G →* ℂˣ, ((φ a⁻¹ : ℂ)) • (fun g : G => (φ g : ℂ)) := by
    ext g
    rw [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hsum_eq : (∑ φ : G →* ℂˣ, (((φ a⁻¹ : ℂ)) • (fun x : G => (φ x : ℂ))) g)
        = ∑ φ : G →* ℂˣ, (φ (a⁻¹ * g) : ℂ) := by
      refine Finset.sum_congr rfl (fun φ _ => ?_)
      rw [Pi.smul_apply, smul_eq_mul, map_mul φ a⁻¹ g, Units.val_mul]
    rw [hsum_eq, unitChar_sum_eq_ite hcard_dual (a⁻¹ * g)]
    by_cases hga : g = a
    · subst hga
      rw [Pi.single_eq_same, inv_mul_cancel, ite_eq_left (rfl : (1 : G) = 1),
          inv_mul_cancel₀ hcardG_ne]
    · have hne1 : a⁻¹ * g ≠ 1 := fun h => hga (inv_mul_eq_one.mp h).symm
      rw [Pi.single_apply, ite_eq_right hga, ite_eq_right hne1, mul_zero]
  have hmul := congrFun (congrArg ((CayleyGraph S).evolve τ).mulVec he_a) (1 : G)
  rw [Matrix.mulVec_single_one, Matrix.mulVec_smul, Matrix.mulVec_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hmul
  have hterm_φ : ∀ φ : G →* ℂˣ,
      (((CayleyGraph S).evolve τ).mulVec (((φ a⁻¹ : ℂ)) • (fun g : G => (φ g : ℂ)))) 1
        = c := by
    intro φ
    rw [Matrix.mulVec_smul, hev_φ φ, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, map_one φ, Units.val_one, mul_one]
    calc (φ a⁻¹ : ℂ) * (c * χOf φ a)
        = c * ((φ a⁻¹ : ℂ) * χOf φ a) := by ring
      _ = c * 1 := by rw [hinv_cancel φ]
      _ = c := mul_one c
  rw [Finset.sum_congr rfl (fun φ _ => hterm_φ φ), Finset.sum_const,
      Finset.card_univ, hcard_dual, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hcardG_ne, one_mul] at hmul
  refine ⟨a, ha_ne, τ, ?_⟩
  have hentry : (CayleyGraph S).evolve τ 1 a = c := hmul
  unfold IsPST
  rw [hentry, hc_norm]

end TanFengCaoSufficiency

/-! ## Examples -/

/-- The **cycle** `C_n` as the Cayley graph of `ℤ/n` with connection set
`{1, -1}`.  We use the additive `CayleyGraph` symmetrization directly:
`u, v` adjacent iff `u ≠ v` and `v - u ∈ {1, -1}` (equivalently
`u - v ∈ {1, -1}`).  Built as an explicit `WeightedGraph`. -/
noncomputable def cycle (n : ℕ) [NeZero n] : WeightedGraph (ZMod n) := by
  classical
  exact
  { adj := fun u v => if u ≠ v ∧ (v - u = 1 ∨ v - u = -1) then (1 : ℂ) else 0
    herm := by
      unfold Matrix.IsHermitian
      ext i j
      dsimp [Matrix.conjTranspose, Matrix.transpose, Matrix.map]
      have hsymm : (j ≠ i ∧ (i - j = 1 ∨ i - j = -1))
            ↔ (i ≠ j ∧ (j - i = 1 ∨ j - i = -1)) := by
        constructor
        · rintro ⟨hne, hd⟩
          refine ⟨fun e => hne e.symm, ?_⟩
          rcases hd with h | h
          · right; linear_combination -h
          · left; linear_combination -h
        · rintro ⟨hne, hd⟩
          refine ⟨fun e => hne e.symm, ?_⟩
          rcases hd with h | h
          · right; linear_combination -h
          · left; linear_combination -h
      by_cases hc : i ≠ j ∧ (j - i = 1 ∨ j - i = -1)
      · rw [ite_eq_left (hsymm.mpr hc), ite_eq_left hc]; simp
      · rw [ite_eq_right (fun hh => hc (hsymm.mp hh)), ite_eq_right hc]; simp
    loopless := by
      intro v
      simp }

/-! ### Antipodal-cycle specialisation (unconditional) -/

section CyclePSTProof

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

private theorem cycle_adj_eq_one {n : ℕ} [NeZero n] {u v : ZMod n}
    (h : u ≠ v ∧ (v - u = 1 ∨ v - u = -1)) : (cycle n).adj u v = 1 := by
  unfold cycle
  exact ite_eq_left_iff.mpr fun hc => absurd h hc

private theorem cycle_adj_eq_zero {n : ℕ} [NeZero n] {u v : ZMod n}
    (h : ¬ (u ≠ v ∧ (v - u = 1 ∨ v - u = -1))) : (cycle n).adj u v = 0 := by
  unfold cycle
  exact ite_eq_right_iff.mpr fun hc => absurd hc h

private theorem cycle_exp_mulVec_eigen {U : Type*} [Fintype U] [DecidableEq U]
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

private theorem evolve_row_norm_sq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u : V) (τ : ℝ) :
    (∑ x : V, ‖G.evolve τ u x‖ ^ 2) = 1 := by
  have hu := congrFun (congrFun (G.evolve_unitary' τ) u) u
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hu
  have hre := congrArg Complex.re hu
  rw [Complex.re_sum, Complex.one_re] at hre
  have hterm : ∀ x : V, (G.evolve τ u x * (G.evolve τ)ᴴ x u).re = ‖G.evolve τ u x‖ ^ 2 := by
    intro x
    rw [Matrix.conjTranspose_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.mul_re]
  rwa [Finset.sum_congr rfl fun x _ => hterm x] at hre

private theorem sum_zmod2 (g : ZMod 2 → ℂ) : (∑ y : ZMod 2, g y) = g 0 + g 1 :=
  Fin.sum_univ_two g

private theorem sum_zmod4 (g : ZMod 4 → ℂ) : (∑ y : ZMod 4, g y) = g 0 + g 1 + g 2 + g 3 :=
  Fin.sum_univ_four g

private theorem cycle_two_pst :
    ∃ τ : ℝ, IsPST (cycle 2) (0 : ZMod 2) ((2 / 2 : ℕ) : ZMod 2) τ := by
  refine ⟨Real.pi / 2, ?_⟩
  have h01 : (cycle 2).adj 0 1 = 1 := cycle_adj_eq_one (by decide)
  have h10 : (cycle 2).adj 1 0 = 1 := cycle_adj_eq_one (by decide)
  have h00 : (cycle 2).adj 0 0 = 0 := (cycle 2).loopless 0
  have h11 : (cycle 2).adj 1 1 = 0 := (cycle 2).loopless 1
  let vp : ZMod 2 → ℂ := fun _ => 1
  let vm : ZMod 2 → ℂ := fun x => if x = 0 then 1 else -1
  have hAvp : (cycle 2).adj.mulVec vp = (1 : ℂ) • vp := by
    ext x
    simp only [Matrix.mulVec, dotProduct, sum_zmod2, Pi.smul_apply, one_smul]
    fin_cases x
    · change (cycle 2).adj 0 0 * vp 0 + (cycle 2).adj 0 1 * vp 1 = vp 0
      simp [vp, h00, h01]
    · change (cycle 2).adj 1 0 * vp 0 + (cycle 2).adj 1 1 * vp 1 = vp 1
      simp [vp, h10, h11]
  have hAvm : (cycle 2).adj.mulVec vm = (-1 : ℂ) • vm := by
    ext x
    simp only [Matrix.mulVec, dotProduct, sum_zmod2, Pi.smul_apply]
    fin_cases x
    · change (cycle 2).adj 0 0 * vm 0 + (cycle 2).adj 0 1 * vm 1 = (-1 : ℂ) • vm 0
      simp [vm, h00, h01]
    · change (cycle 2).adj 1 0 * vm 0 + (cycle 2).adj 1 1 * vm 1 = (-1 : ℂ) • vm 1
      simp [vm, h10, h11]
  have he1 : (Pi.single (1 : ZMod 2) (1 : ℂ)) = (1 / 2 : ℂ) • vp - (1 / 2 : ℂ) • vm := by
    ext x
    fin_cases x
    · have h0 : Pi.single (M := fun _ : ZMod 2 => ℂ) 1 1 0 = 0 := by rw [Pi.single_apply, ite_eq_right_iff.mpr (by decide)]
      have hm0 : vm 0 = 1 := rfl
      change Pi.single (M := fun _ : ZMod 2 => ℂ) 1 1 0 = (1 / 2 : ℂ) * vp 0 - (1 / 2 : ℂ) * vm 0
      rw [h0, hm0]; simp [vp]
    · have h1 : Pi.single (M := fun _ : ZMod 2 => ℂ) 1 1 1 = 1 := Pi.single_eq_same 1 1
      have hm1 : vm 1 = -1 := ite_eq_right_iff.mpr fun h => absurd h (by decide)
      change Pi.single (M := fun _ : ZMod 2 => ℂ) 1 1 1 = (1 / 2 : ℂ) * vp 1 - (1 / 2 : ℂ) * vm 1
      rw [h1, hm1]; simp [vp]; norm_num
  let z : ℂ := -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
  have hexp_p : Complex.exp (z * 1) = -Complex.I := by
    have hz : z * 1 = ((-Real.pi / 2 : ℝ) : ℂ) * Complex.I := by simp [z]; ring
    rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp_m : Complex.exp (z * (-1)) = Complex.I := by
    have hz : z * (-1) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by simp [z]; ring
    rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hev_p : (NormedSpace.exp (z • (cycle 2).adj)).mulVec vp = (-Complex.I) • vp := by
    have h1 : (z • (cycle 2).adj).mulVec vp = (z * 1) • vp := by
      rw [Matrix.smul_mulVec, hAvp, smul_smul]
    rw [cycle_exp_mulVec_eigen _ h1, hexp_p]
  have hev_m : (NormedSpace.exp (z • (cycle 2).adj)).mulVec vm = Complex.I • vm := by
    have h1 : (z • (cycle 2).adj).mulVec vm = (z * (-1)) • vm := by
      rw [Matrix.smul_mulVec, hAvm, smul_smul]
    rw [cycle_exp_mulVec_eigen _ h1, hexp_m]
  unfold IsPST WeightedGraph.evolve
  have hentry : (NormedSpace.exp (z • (cycle 2).adj)) 0 1 = -Complex.I := by
    have h := congrFun (congrArg (NormedSpace.exp (z • (cycle 2).adj)).mulVec he1) 0
    rw [Matrix.mulVec_single_one, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hev_p, hev_m] at h
    exact h.trans (by simp [vp, vm]; ring)
  change ‖(NormedSpace.exp (z • (cycle 2).adj)) 0 ((2 / 2 : ℕ) : ZMod 2)‖ = 1
  rw [show ((2 / 2 : ℕ) : ZMod 2) = 1 by decide, hentry, norm_neg, Complex.norm_I]

private theorem cycle_four_pst :
    ∃ τ : ℝ, IsPST (cycle 4) (0 : ZMod 4) ((4 / 2 : ℕ) : ZMod 4) τ := by
  refine ⟨Real.pi / 2, ?_⟩
  have ha00 : (cycle 4).adj 0 0 = 0 := (cycle 4).loopless 0
  have ha01 : (cycle 4).adj 0 1 = 1 := cycle_adj_eq_one (by decide)
  have ha02 : (cycle 4).adj 0 2 = 0 := cycle_adj_eq_zero (by decide)
  have ha03 : (cycle 4).adj 0 3 = 1 := cycle_adj_eq_one (by decide)
  have ha10 : (cycle 4).adj 1 0 = 1 := cycle_adj_eq_one (by decide)
  have ha11 : (cycle 4).adj 1 1 = 0 := (cycle 4).loopless 1
  have ha12 : (cycle 4).adj 1 2 = 1 := cycle_adj_eq_one (by decide)
  have ha13 : (cycle 4).adj 1 3 = 0 := cycle_adj_eq_zero (by decide)
  have ha20 : (cycle 4).adj 2 0 = 0 := cycle_adj_eq_zero (by decide)
  have ha21 : (cycle 4).adj 2 1 = 1 := cycle_adj_eq_one (by decide)
  have ha22 : (cycle 4).adj 2 2 = 0 := (cycle 4).loopless 2
  have ha23 : (cycle 4).adj 2 3 = 1 := cycle_adj_eq_one (by decide)
  have ha30 : (cycle 4).adj 3 0 = 1 := cycle_adj_eq_one (by decide)
  have ha31 : (cycle 4).adj 3 1 = 0 := cycle_adj_eq_zero (by decide)
  have ha32 : (cycle 4).adj 3 2 = 1 := cycle_adj_eq_one (by decide)
  have ha33 : (cycle 4).adj 3 3 = 0 := (cycle 4).loopless 3
  let vp : ZMod 4 → ℂ := fun _ => 1
  let vm : ZMod 4 → ℂ := fun x => if x = 0 ∨ x = 2 then 1 else -1
  let v0 : ZMod 4 → ℂ := fun x => if x = 0 then 1 else if x = 2 then -1 else 0
  have hrow : ∀ (w : ZMod 4 → ℂ) (c : ℂ),
      (cycle 4).adj 0 0 * w 0 + (cycle 4).adj 0 1 * w 1 + (cycle 4).adj 0 2 * w 2 + (cycle 4).adj 0 3 * w 3 = c * w 0 →
      (cycle 4).adj 1 0 * w 0 + (cycle 4).adj 1 1 * w 1 + (cycle 4).adj 1 2 * w 2 + (cycle 4).adj 1 3 * w 3 = c * w 1 →
      (cycle 4).adj 2 0 * w 0 + (cycle 4).adj 2 1 * w 1 + (cycle 4).adj 2 2 * w 2 + (cycle 4).adj 2 3 * w 3 = c * w 2 →
      (cycle 4).adj 3 0 * w 0 + (cycle 4).adj 3 1 * w 1 + (cycle 4).adj 3 2 * w 2 + (cycle 4).adj 3 3 * w 3 = c * w 3 →
      (cycle 4).adj.mulVec w = c • w := by
    intro w c h0 h1 h2 h3
    ext x
    simp only [Matrix.mulVec, dotProduct, sum_zmod4, Pi.smul_apply, smul_eq_mul]
    fin_cases x
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hAvp : (cycle 4).adj.mulVec vp = (2 : ℂ) • vp := by
    apply hrow
    · rw [ha00, ha01, ha02, ha03]; simp [vp]; norm_num
    · rw [ha10, ha11, ha12, ha13]; simp [vp]; norm_num
    · rw [ha20, ha21, ha22, ha23]; simp [vp]; norm_num
    · rw [ha30, ha31, ha32, ha33]; simp [vp]; norm_num
  have hvm0 : vm 0 = 1 := ite_eq_left_iff.mpr fun h => absurd (Or.inl rfl) h
  have hvm1 : vm 1 = -1 := ite_eq_right_iff.mpr fun h => absurd h (by decide)
  have hvm2 : vm 2 = 1 := ite_eq_left_iff.mpr fun h => absurd (Or.inr rfl) h
  have hvm3 : vm 3 = -1 := ite_eq_right_iff.mpr fun h => absurd h (by decide)
  have hv00 : v0 0 = 1 := rfl
  have hv01 : v0 1 = 0 := by
    dsimp only [v0]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
  have hv02 : v0 2 = -1 := by
    dsimp only [v0]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr fun h => absurd rfl h]
  have hv03 : v0 3 = 0 := by
    dsimp only [v0]
    rw [ite_eq_right_iff.mpr (by decide), ite_eq_right_iff.mpr (by decide)]
  have hAvm : (cycle 4).adj.mulVec vm = (-2 : ℂ) • vm := by
    apply hrow
    · rw [ha00, ha01, ha02, ha03, hvm0, hvm1, hvm2, hvm3]; norm_num
    · rw [ha10, ha11, ha12, ha13, hvm0, hvm1, hvm2, hvm3]; norm_num
    · rw [ha20, ha21, ha22, ha23, hvm0, hvm1, hvm2, hvm3]; norm_num
    · rw [ha30, ha31, ha32, ha33, hvm0, hvm1, hvm2, hvm3]; norm_num
  have hAv0 : (cycle 4).adj.mulVec v0 = (0 : ℂ) • v0 := by
    apply hrow
    · rw [ha00, ha01, ha02, ha03, hv00, hv01, hv02, hv03]; norm_num
    · rw [ha10, ha11, ha12, ha13, hv00, hv01, hv02, hv03]; norm_num
    · rw [ha20, ha21, ha22, ha23, hv00, hv01, hv02, hv03]; norm_num
    · rw [ha30, ha31, ha32, ha33, hv00, hv01, hv02, hv03]; norm_num
  have he2 : (Pi.single (2 : ZMod 4) (1 : ℂ)) =
      (1 / 4 : ℂ) • vp + (1 / 4 : ℂ) • vm - (1 / 2 : ℂ) • v0 := by
    ext x
    fin_cases x
    · have hs : Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 0 = 0 := by rw [Pi.single_apply, ite_eq_right_iff.mpr (by decide)]
      change Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 0 = (1 / 4 : ℂ) * vp 0 + (1 / 4 : ℂ) * vm 0 - (1 / 2 : ℂ) * v0 0
      rw [hs, hvm0, hv00]; simp [vp]; norm_num
    · have hs : Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 1 = 0 := by rw [Pi.single_apply, ite_eq_right_iff.mpr (by decide)]
      change Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 1 = (1 / 4 : ℂ) * vp 1 + (1 / 4 : ℂ) * vm 1 - (1 / 2 : ℂ) * v0 1
      rw [hs, hvm1, hv01]; simp [vp]
    · have hs : Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 2 = 1 := Pi.single_eq_same 2 1
      change Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 2 = (1 / 4 : ℂ) * vp 2 + (1 / 4 : ℂ) * vm 2 - (1 / 2 : ℂ) * v0 2
      rw [hs, hvm2, hv02]; simp [vp]; norm_num
    · have hs : Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 3 = 0 := by rw [Pi.single_apply, ite_eq_right_iff.mpr (by decide)]
      change Pi.single (M := fun _ : ZMod 4 => ℂ) 2 1 3 = (1 / 4 : ℂ) * vp 3 + (1 / 4 : ℂ) * vm 3 - (1 / 2 : ℂ) * v0 3
      rw [hs, hvm3, hv03]; simp [vp]
  let z : ℂ := -(Complex.I * ((Real.pi / 2 : ℝ) : ℂ))
  have hexp_2 : Complex.exp (z * 2) = -1 := by
    have hz : z * 2 = -((Real.pi : ℂ) * Complex.I) := by simp [z]; ring
    rw [hz, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hexp_m2 : Complex.exp (z * (-2)) = -1 := by
    have hz : z * (-2) = (Real.pi : ℂ) * Complex.I := by simp [z]; ring
    rw [hz, Complex.exp_pi_mul_I]
  have hev_p : (NormedSpace.exp (z • (cycle 4).adj)).mulVec vp = (-1 : ℂ) • vp := by
    have h1 : (z • (cycle 4).adj).mulVec vp = (z * 2) • vp := by
      rw [Matrix.smul_mulVec, hAvp, smul_smul]
    rw [cycle_exp_mulVec_eigen _ h1, hexp_2]
  have hev_m : (NormedSpace.exp (z • (cycle 4).adj)).mulVec vm = (-1 : ℂ) • vm := by
    have h1 : (z • (cycle 4).adj).mulVec vm = (z * (-2)) • vm := by
      rw [Matrix.smul_mulVec, hAvm, smul_smul]
    rw [cycle_exp_mulVec_eigen _ h1, hexp_m2]
  have hev_0 : (NormedSpace.exp (z • (cycle 4).adj)).mulVec v0 = v0 := by
    have h1 : (z • (cycle 4).adj).mulVec v0 = (0 : ℂ) • v0 := by
      rw [Matrix.smul_mulVec, hAv0, smul_smul, mul_zero]
    rw [cycle_exp_mulVec_eigen _ h1, Complex.exp_zero, one_smul]
  unfold IsPST WeightedGraph.evolve
  have hentry : (NormedSpace.exp (z • (cycle 4).adj)) 0 2 = -1 := by
    have h := congrFun (congrArg (NormedSpace.exp (z • (cycle 4).adj)).mulVec he2) 0
    rw [Matrix.mulVec_single_one, Matrix.mulVec_sub, Matrix.mulVec_add,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      hev_p, hev_m, hev_0] at h
    exact h.trans (by simp [vp, vm, v0]; ring)
  change ‖(NormedSpace.exp (z • (cycle 4).adj)) 0 ((4 / 2 : ℕ) : ZMod 4)‖ = 1
  rw [show ((4 / 2 : ℕ) : ZMod 4) = 2 by decide, hentry, norm_neg, norm_one]

private theorem cycle_odd_no_pst (n : ℕ) [NeZero n] (hn : 3 ≤ n) (hodd : n % 2 = 1) :
    ¬ ∃ τ : ℝ, IsPST (cycle n) (0 : ZMod n) ((n / 2 : ℕ) : ZMod n) τ := by
  rintro ⟨τ, hpst⟩
  let v : ZMod n := ((n / 2 : ℕ) : ZMod n)
  have hv_ne : v ≠ -v := by
    intro heq
    have hsum0 : ((2 * (n / 2) : ℕ) : ZMod n) = 0 := by
      have : v + v = 0 := by
        calc v + v = v + (-v) := by rw [← heq]
          _ = 0 := add_neg_cancel v
      simpa [v, two_mul] using this
    have hdvd : n ∣ 2 * (n / 2) := (ZMod.natCast_eq_zero_iff (2 * (n / 2)) n).mp hsum0
    have h2 : 2 * (n / 2) = n - 1 := by omega
    rw [h2] at hdvd
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have hadj_neg : ∀ x y : ZMod n, (cycle n).adj (-x) (-y) = (cycle n).adj x y := by
    intro x y
    have hiff : ((-x ≠ -y) ∧ ((-y) - (-x) = 1 ∨ (-y) - (-x) = -1)) ↔
        (x ≠ y ∧ (y - x = 1 ∨ y - x = -1)) := by
      constructor
      · rintro ⟨hne, hd⟩
        refine ⟨fun h => hne (by rw [h]), ?_⟩
        rcases hd with h | h
        · right; linear_combination -h
        · left; linear_combination -h
      · rintro ⟨hne, hd⟩
        refine ⟨fun h => hne (neg_inj.mp h), ?_⟩
        rcases hd with h | h
        · right; linear_combination -h
        · left; linear_combination -h
    by_cases hc : x ≠ y ∧ (y - x = 1 ∨ y - x = -1)
    · rw [cycle_adj_eq_one (hiff.mpr hc), cycle_adj_eq_one hc]
    · rw [cycle_adj_eq_zero fun hh => hc (hiff.mp hh), cycle_adj_eq_zero hc]
  let z : ℂ := -(Complex.I * (τ : ℂ))
  let M : Matrix (ZMod n) (ZMod n) ℂ := z • (cycle n).adj
  have hpow_neg : ∀ (k : ℕ) (x y : ZMod n), (M ^ k) (-x) (-y) = (M ^ k) x y := by
    intro k
    induction k with
    | zero =>
      intro x y
      by_cases hxy : x = y
      · subst hxy; simp
      · have hneg : -x ≠ -y := fun h => hxy (neg_inj.mp h)
        simp [Matrix.one_apply_ne hxy, Matrix.one_apply_ne hneg]
    | succ k ih =>
      intro x y
      rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      rw [← Equiv.sum_comp (Equiv.neg (ZMod n)) fun u => (M ^ k) (-x) u * M u (-y)]
      apply Finset.sum_congr rfl; intro u _
      simp only [Equiv.neg_apply, ih x u, M, Matrix.smul_apply, smul_eq_mul, hadj_neg u y]
  have hev_symm : (cycle n).evolve τ 0 (-v) = (cycle n).evolve τ 0 v := by
    unfold WeightedGraph.evolve
    change (NormedSpace.exp M) 0 (-v) = (NormedSpace.exp M) 0 v
    have hsum : HasSum (fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) (NormedSpace.exp M) :=
      NormedSpace.exp_series_hasSum_exp' M
    have hcont : Continuous (fun A : Matrix (ZMod n) (ZMod n) ℂ => A 0 (-v) - A 0 v) :=
      (continuous_id.matrix_elem 0 (-v)).sub (continuous_id.matrix_elem 0 v)
    let ψ : Matrix (ZMod n) (ZMod n) ℂ →+ ℂ :=
      { toFun := fun A => A 0 (-v) - A 0 v
        map_zero' := by simp
        map_add' := fun A B => by simp; ring }
    have hψ := hsum.map ψ hcont
    have hzero : (ψ ∘ fun k => (Nat.factorial k : ℂ)⁻¹ • M ^ k) = fun _ => 0 := by
      funext k
      show ((Nat.factorial k : ℂ)⁻¹ • M ^ k) 0 (-v) - ((Nat.factorial k : ℂ)⁻¹ • M ^ k) 0 v = 0
      have h0 := hpow_neg k 0 v
      simp only [neg_zero] at h0
      simp [h0]
    rw [hzero] at hψ
    exact sub_eq_zero.mp (hψ.unique hasSum_zero)
  have hrow := evolve_row_norm_sq_sum (cycle n) 0 τ
  have htwo_le : ‖(cycle n).evolve τ 0 v‖ ^ 2 + ‖(cycle n).evolve τ 0 (-v)‖ ^ 2 ≤ 1 := by
    rw [← hrow]
    exact Finset.add_le_sum (f := fun x : ZMod n => ‖(cycle n).evolve τ 0 x‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ v) (Finset.mem_univ (-v)) hv_ne
  unfold IsPST at hpst
  rw [hev_symm, hpst] at htwo_le
  norm_num at htwo_le

private theorem cycle_even_ge_six_no_pst (n m : ℕ) [NeZero n] (hn_eq : n = 2 * m) (hm : 3 ≤ m) :
    ¬ ∃ τ : ℝ, IsPST (cycle n) (0 : ZMod n) ((n / 2 : ℕ) : ZMod n) τ := by
  rintro ⟨τ, hpst⟩
  let v : ZMod n := ((n / 2 : ℕ) : ZMod n)
  have hv_eq_m : v = ((m : ℕ) : ZMod n) := by
    dsimp only [v]; congr 1; omega
  let U : Matrix (ZMod n) (ZMod n) ℂ := (cycle n).evolve τ
  let c : ℂ := U 0 v
  have hc_norm : ‖c‖ = 1 := hpst
  have hU_other : ∀ x : ZMod n, x ≠ v → U 0 x = 0 := by
    intro x hxv
    have hrow := evolve_row_norm_sq_sum (cycle n) 0 τ
    change (∑ y : ZMod n, ‖U 0 y‖ ^ 2) = 1 at hrow
    have hle : ‖U 0 v‖ ^ 2 + ‖U 0 x‖ ^ 2 ≤ 1 := by
      rw [← hrow]
      exact Finset.add_le_sum (f := fun y : ZMod n => ‖U 0 y‖ ^ 2)
        (fun y _ => sq_nonneg _) (Finset.mem_univ v) (Finset.mem_univ x) hxv.symm
    rw [hc_norm] at hle
    have hsq0 : ‖U 0 x‖ ^ 2 ≤ 0 := by linarith
    have hnorm0 : ‖U 0 x‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    exact norm_eq_zero.mp hnorm0
  -- Character eigenvectors of `cycle n` for `n = 2 * m ≥ 6`.
  let f : ℤ → ℤ → ℂ := fun k a =>
    Complex.exp (((2 * Real.pi * (k : ℝ) * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  let χ : ℤ → ZMod n → ℂ := fun k x => f k (x.val : ℤ)
  have hn_c_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf_per : ∀ (k a q : ℤ), f k (a + (n : ℤ) * q) = f k a := by
    intro k a q
    dsimp only [f]
    have hexp_eq :
        (((2 * Real.pi * (k : ℝ) * ((a + (n : ℤ) * q : ℤ) : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (((2 * Real.pi * (k : ℝ) * (a : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I) +
          ((k * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      field_simp [hn_c_ne]
    rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hχ_shift : ∀ (k s : ℤ) (x : ZMod n), χ k (x + (s : ZMod n)) = χ k x * f k s := by
    intro k s x
    dsimp only [χ]
    set y : ZMod n := x + (s : ZMod n)
    have hmod : (((x.val : ℤ) + s - (y.val : ℤ) : ℤ) : ZMod n) = 0 := by
      push_cast
      simp [y]
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hmod
    have hval_eq : (x.val : ℤ) + s = (y.val : ℤ) + (n : ℤ) * q := by linarith
    have hf_add : f k ((x.val : ℤ) + s) = f k (x.val : ℤ) * f k s := by
      dsimp only [f]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      field_simp [hn_c_ne]
    calc f k (y.val : ℤ)
        = f k ((y.val : ℤ) + (n : ℤ) * q) := (hf_per k (y.val : ℤ) q).symm
      _ = f k ((x.val : ℤ) + s) := by rw [hval_eq]
      _ = f k (x.val : ℤ) * f k s := hf_add
  have h1_ne_0 : (1 : ZMod n) ≠ 0 := by
    intro h1
    have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have h2_ne_0 : (2 : ZMod n) ≠ 0 := by
    intro h2
    have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp (by simpa using h2)
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  let θ : ℤ → ℝ := fun k => 2 * Real.pi * (k : ℝ) / (n : ℝ)
  have hAχ : ∀ k : ℤ, (cycle n).adj.mulVec (χ k) = ((2 * Real.cos (θ k) : ℝ) : ℂ) • χ k := by
    intro k
    ext x
    rw [Matrix.mulVec, dotProduct]
    have hpair_ne : x + 1 ≠ x - 1 := by
      intro heq
      have : (2 : ZMod n) = 0 := by linear_combination heq
      exact h2_ne_0 this
    have hadj_p1 : (cycle n).adj x (x + 1) = 1 :=
      cycle_adj_eq_one ⟨fun h => h1_ne_0 (by linear_combination h.symm), Or.inl (by ring)⟩
    have hadj_m1 : (cycle n).adj x (x - 1) = 1 :=
      cycle_adj_eq_one ⟨fun h => h1_ne_0 (by linear_combination h), Or.inr (by ring)⟩
    have hother0 : ∀ y : ZMod n, y ≠ x + 1 → y ≠ x - 1 → (cycle n).adj x y = 0 := by
      intro y hyp hym
      apply cycle_adj_eq_zero
      rintro ⟨_, h | h⟩
      · exact hyp (by linear_combination h)
      · exact hym (by linear_combination h)
    have hsum2 : (∑ y : ZMod n, (cycle n).adj x y * χ k y) = χ k (x + 1) + χ k (x - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (x + 1)),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpair_ne.symm, Finset.mem_univ (x - 1)⟩)]
      have hrest : ∑ y ∈ (Finset.univ.erase (x + 1)).erase (x - 1), (cycle n).adj x y * χ k y = 0 := by
        apply Finset.sum_eq_zero; intro y hy
        have hym : y ≠ x - 1 := (Finset.mem_erase.mp hy).1
        have hyp : y ≠ x + 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        rw [hother0 y hyp hym, zero_mul]
      rw [hrest, add_zero, hadj_p1, hadj_m1, one_mul, one_mul]
    rw [hsum2, show x + 1 = x + ((1 : ℤ) : ZMod n) by simp,
      show x - 1 = x + ((-1 : ℤ) : ZMod n) by simp; ring,
      hχ_shift k 1 x, hχ_shift k (-1) x]
    have hf_cos : f k 1 + f k (-1) = ((2 * Real.cos (θ k) : ℝ) : ℂ) := by
      have hf1 : f k 1 = Complex.exp ((θ k : ℂ) * Complex.I) := by
        dsimp only [f, θ]; congr 1; push_cast; ring
      have hfm1 : f k (-1) = Complex.exp ((-(θ k) : ℝ) * Complex.I) := by
        dsimp only [f, θ]; congr 1; push_cast; ring
      rw [hf1, hfm1, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (χ k x) * hf_cos
  -- Relate eigenvalue phase `exp(-i τ · 2 cos(θ k))` to `c · (-1)^k` via row `0` of `U`.
  let z : ℂ := -(Complex.I * (τ : ℂ))
  have hphase : ∀ k : ℤ,
      Complex.exp (z * ((2 * Real.cos (θ k) : ℝ) : ℂ)) = c * (-1 : ℂ) ^ k := by
    intro k
    have heig : (z • (cycle n).adj).mulVec (χ k) = (z * ((2 * Real.cos (θ k) : ℝ) : ℂ)) • χ k := by
      rw [Matrix.smul_mulVec, hAχ k, smul_smul]
    have hlhs : (U.mulVec (χ k)) 0 = Complex.exp (z * ((2 * Real.cos (θ k) : ℝ) : ℂ)) := by
      have h1 := congrFun (cycle_exp_mulVec_eigen (z • (cycle n).adj) heig) 0
      have hχ0 : χ k 0 = 1 := by
        dsimp only [χ, f]; simp [ZMod.val_zero]
      simpa [U, WeightedGraph.evolve, z, hχ0] using h1
    have hrhs : (U.mulVec (χ k)) 0 = c * (-1 : ℂ) ^ k := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single v]
      · have hχv : χ k v = (-1 : ℂ) ^ k := by
          dsimp only [χ, f]
          have hv_val : v.val = m := by
            rw [hv_eq_m]
            exact ZMod.val_natCast_of_lt (by omega)
          rw [hv_val]
          have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hexp_v :
              (((2 * Real.pi * (k : ℝ) * (((m : ℤ) : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
              (k : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
            rw [hn_eq]
            push_cast
            field_simp [hm_ne]
          rw [hexp_v, Complex.exp_int_mul, Complex.exp_pi_mul_I]
        rw [hχv]
      · intro x _ hxv; rw [hU_other x hxv, zero_mul]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    exact hlhs.symm.trans hrhs
  -- Evaluate at `k = 0, 1, 2`.
  have hθ0 : θ 0 = 0 := by simp [θ]
  have h0 : Complex.exp (z * 2) = c := by
    have := hphase 0
    rw [hθ0, Real.cos_zero] at this
    simpa using this
  let φ : ℝ := 2 * Real.pi / (n : ℝ)
  have hθ1 : θ 1 = φ := by dsimp only [θ, φ]; ring
  have hθ2 : θ 2 = 2 * φ := by dsimp only [θ, φ]; push_cast; ring
  have h1_ratio : Complex.exp (((2 * τ * (1 - Real.cos φ) + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have hp1 := hphase 1
    rw [hθ1, zpow_one, ← h0] at hp1
    have hadd :
        (((2 * τ * (1 - Real.cos φ) + Real.pi : ℝ) : ℂ) * Complex.I) =
        (-(z * 2) + z * ((2 * Real.cos φ : ℝ) : ℂ)) + (Real.pi : ℂ) * Complex.I := by
      dsimp only [z]; push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_mul_I, hp1]
    field_simp [show Complex.exp (z * 2) ≠ 0 from Complex.exp_ne_zero _]
  have h2_ratio : Complex.exp (((2 * τ * (1 - Real.cos (2 * φ)) : ℝ) : ℂ) * Complex.I) = 1 := by
    have hp2 := hphase 2
    have hm1_sq : (-1 : ℂ) ^ (2 : ℤ) = 1 := by norm_num
    rw [hθ2, hm1_sq, mul_one, ← h0] at hp2
    have hadd :
        (((2 * τ * (1 - Real.cos (2 * φ)) : ℝ) : ℂ) * Complex.I) =
        -(z * 2) + z * ((2 * Real.cos (2 * φ) : ℝ) : ℂ) := by
      dsimp only [z]; push_cast; ring
    rw [hadd, Complex.exp_add, Complex.exp_neg, hp2]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  obtain ⟨a, ha⟩ := Complex.exp_eq_one_iff.mp h1_ratio
  obtain ⟨b, hb⟩ := Complex.exp_eq_one_iff.mp h2_ratio
  have ha_im : 2 * τ * (1 - Real.cos φ) + Real.pi = (a : ℝ) * (2 * Real.pi) := by
    have ha' : (((2 * τ * (1 - Real.cos φ) + Real.pi : ℝ) : ℂ) * Complex.I) =
        (((a : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [ha]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero ha')
  have hb_im : 2 * τ * (1 - Real.cos (2 * φ)) = (b : ℝ) * (2 * Real.pi) := by
    have hb' : (((2 * τ * (1 - Real.cos (2 * φ)) : ℝ) : ℂ) * Complex.I) =
        (((b : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hb]; push_cast; ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hb')
  have hrel_pi : ((2 * a - 1 : ℤ) : ℝ) * Real.pi * (2 * (1 + Real.cos φ)) =
      (b : ℝ) * (2 * Real.pi) := by
    have hcos2 : 1 - Real.cos (2 * φ) = 2 * (1 - Real.cos φ) * (1 + Real.cos φ) := by
      rw [Real.cos_two_mul]; ring
    have h1_eq : 2 * τ * (1 - Real.cos φ) = ((2 * a - 1 : ℤ) : ℝ) * Real.pi := by
      push_cast; linarith
    calc ((2 * a - 1 : ℤ) : ℝ) * Real.pi * (2 * (1 + Real.cos φ))
        = (2 * τ * (1 - Real.cos φ)) * (2 * (1 + Real.cos φ)) := by rw [← h1_eq]
      _ = 2 * τ * (1 - Real.cos (2 * φ)) := by rw [hcos2]; ring
      _ = (b : ℝ) * (2 * Real.pi) := hb_im
  have hrel : ((2 * a - 1 : ℤ) : ℝ) * (1 + Real.cos φ) = (b : ℝ) := by
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    apply mul_right_cancel₀ hpi_ne
    linarith
  have hφ_eq : φ = Real.pi / (m : ℝ) := by
    dsimp only [φ]
    rw [hn_eq]
    push_cast
    have hm_r_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_r_ne]
  by_cases hm3 : m = 3
  · subst hm3
    rw [hφ_eq, Nat.cast_ofNat, Real.cos_pi_div_three] at hrel
    have hint_r : ((3 * (2 * a - 1) : ℤ) : ℝ) = ((2 * b : ℤ) : ℝ) := by
      push_cast at hrel ⊢; linarith
    have hint : 3 * (2 * a - 1) = 2 * b := by exact_mod_cast hint_r
    omega
  · have hm4 : 4 ≤ m := by omega
    let q : ℚ := (m : ℚ)⁻¹
    have hden : 3 < q.den := by
      rw [Rat.inv_natCast_den_of_pos (by omega)]; omega
    have hangle : (q : ℝ) * Real.pi = φ := by
      rw [hφ_eq]
      have hqr : (q : ℝ) = (m : ℝ)⁻¹ := by simp [q]
      rw [hqr, inv_mul_eq_div]
    have hirr : Irrational (Real.cos φ) := by
      rw [← hangle]
      exact irrational_cos_rat_mul_pi hden
    have hodd_ne_r : (2 * (a : ℝ) - 1) ≠ 0 := by
      have hodd_ne_z : (2 * a - 1 : ℤ) ≠ 0 := by omega
      have h1 : ((2 * a - 1 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hodd_ne_z
      push_cast at h1
      exact h1
    let rcos : ℚ := ((b - (2 * a - 1) : ℤ) : ℚ) / ((2 * a - 1 : ℤ) : ℚ)
    have hrcos : (rcos : ℝ) = Real.cos φ := by
      dsimp only [rcos]
      push_cast at hrel ⊢
      rw [div_eq_iff hodd_ne_r]
      linarith
    exact hirr ⟨rcos, hrcos⟩

end CyclePSTProof

/-- **Cycle specialisation of the integral-circulant PST classification
(unconditional).**
`C_n` admits perfect state transfer between the antipodal vertices `0` and `n/2`
iff `n ∈ {2, 4}`:
* `n = 2` and `n = 4` exhibit antipodal PST at `τ = π / 2` (`cycle_two_pst`, `cycle_four_pst`);
* odd `n ≥ 3` fail by reflection symmetry `x ↦ -x` fixing `0` and moving `n/2` (`cycle_odd_no_pst`);
* even `n = 2m ≥ 6` fail by character-eigenvector phase matching on `k ∈ {0, 1, 2}`
  via Niven's theorem (`cycle_even_ge_six_no_pst`). -/
theorem cycle_PST_iff (n : ℕ) [NeZero n] (h : 2 ≤ n) :
    (∃ τ : ℝ, IsPST (cycle n) (0 : ZMod n) ((n / 2 : ℕ) : ZMod n) τ)
      ↔ n = 2 ∨ n = 4 := by
  constructor
  · intro hpst
    by_cases h2 : n = 2
    · exact Or.inl h2
    · by_cases h4 : n = 4
      · exact Or.inr h4
      · exfalso
        by_cases hpar : n % 2 = 1
        · exact cycle_odd_no_pst n (by omega) hpar hpst
        · exact cycle_even_ge_six_no_pst n (n / 2) (by omega) (by omega) hpst
  · rintro (rfl | rfl)
    · exact cycle_two_pst
    · exact cycle_four_pst

/-- **Structural PST-admissibility of a finite abelian group.**  `G` admits PST
on *some* Cayley graph iff there exist a non-identity element `a` (necessarily of
order `2`, Tan–Feng–Cao Lemma 2.2(B)) and a symmetric loopless connection set `S`
realising the Tan–Feng–Cao condition `TanFengCaoPSTCondition S a`.

This **replaces** the old `card G ∈ {2,3,4,6,8,12,16,24}` predicate, which was
malformed: it claimed PST-admissibility depends only on the group *order*.  That
is false — PST depends on group **structure**:

* `(ℤ/2)³` (order `8`) admits PST (it is the `3`-cube `Q₃`, a textbook
  PST graph), whereas `ℤ/8` (order `8`) does **not** admit antipodal PST on any
  integral circulant with the same order;
* and odd orders such as `3` were wrongly included — an odd-order abelian group
  has **no** element of order `2`, so by Lemma 2.2(B) it can have **no** PST
  partner at all.

The structural predicate below is order-agnostic and quantifies over the genuine
group-theoretic data (`a`, `S`), so it distinguishes `(ℤ/2)³` from `ℤ/8`. -/
def AbelianAdmitsPST (G : Type u) [CommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∃ (a : G) (S : Finset G),
    IsSymmetricConn S ∧ IsLooplessConn S ∧ TanFengCaoPSTCondition S a

/-- **Sufficiency for structural PST-admissibility (unconditional).**
Every finite abelian group satisfying `AbelianAdmitsPST G` admits a symmetric
loopless Cayley graph with a PST partner of the identity, by
`tanFengCao_pst_of_condition`. -/
theorem abelian_hasPST_of_admitsPST
    {G : Type u} [CommGroup G] [Fintype G] [DecidableEq G]
    (h : AbelianAdmitsPST G) :
    ∃ S : Finset G, IsSymmetricConn S ∧ IsLooplessConn S ∧ HasPSTPartner S := by
  rcases h with ⟨a, S, hS, hL, hTFC⟩
  exact ⟨S, hS, hL, tanFengCao_pst_of_condition S hS hL hTFC⟩

end StdLib
end Graphplay
