/-
# Graphplay.StdLib.Hamming

Standard-library entry for the **Hamming graph** `H(n, q)` — the Cartesian
product `K_q □ K_q □ ⋯ □ K_q` (`n` factors), or equivalently the Cayley
graph of `(ℤ/q)^n` with the generating set `{e_i (k) : 1 ≤ i ≤ n, 1 ≤ k <
q}` of all "single-coordinate" elements.

Two vertices `x, y : Fin q → Fin n` (length-`n` strings over `q`-ary
alphabet) are adjacent iff they differ in exactly one coordinate.  This is
the canonical distance-regular graph whose spectrum is computed by
**Krawtchouk polynomials**:

  eigenvalue indexed by `k ∈ {0, …, n}` is
    `λ_k = (q-1)·n − q·k`
  (Brouwer–Haemers, *Spectra of Graphs*, §12.3.2; equivalent to the
  Krawtchouk polynomial `K_k(0; n, q)` evaluation).

The mixing question on Hamming graphs is fully classified:

* Ahmadi, Belk, Tamon, Wendler 2003 (*The continuous-time quantum walk on
  Hamming graphs*, arXiv:quant-ph/0209106) prove uniform mixing on
  `H(n, q) = K_q^□n` for `q ∈ {2, 3, 4}` (at `τ = π / 4` for `q ∈ {2, 4}` and
  `τ = 2π / 9` for `q = 3`, solving `sin²(q τ / 2) = q / 4`), and prove that
  *no* uniform mixing occurs at any time `τ` when `q ≥ 5` (`sin²(q τ / 2) ≤ 1 < q / 4`).

Both halves of `hamming_uniformMixing_iff_q_le_4` are proved unconditionally here.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.AddChar
import Mathlib.RingTheory.RootsOfUnity.Complex
import Graphplay.Weighted
import Graphplay.Mixing
import Graphplay.Chiral
import Graphplay.ManyBody
import Graphplay.StdLib.Cayley
import Graphplay.Integrations.LatticeGauge

open scoped Matrix Real
open Real

universe u

namespace Graphplay
namespace StdLib

/-! ## The Hamming graph `H(n, q)` -/

/-- The **Hamming distance** between two length-`n` strings over an
alphabet of size `q`. -/
def hammingDistFn {n q : ℕ} (x y : Fin n → Fin q) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- The Hamming distance is symmetric. -/
theorem hammingDistFn_comm {n q : ℕ} (x y : Fin n → Fin q) :
    hammingDistFn x y = hammingDistFn y x := by
  unfold hammingDistFn
  congr 1
  apply Finset.filter_congr
  intro i _
  simp [ne_comm]

/-- The Hamming distance from a string to itself is `0`. -/
@[simp] theorem hammingDistFn_self {n q : ℕ} (x : Fin n → Fin q) :
    hammingDistFn x x = 0 := by
  unfold hammingDistFn
  simp

/-- The **Hamming graph** `H(n, q)` on the vertex set `Fin n → Fin q` of
length-`n` strings over a `q`-ary alphabet: edges connect strings at
Hamming distance exactly `1`.

For `q = 2` this is the Boolean hypercube `Q_n` (cf.
`Graphplay.StdLib.Hypercube`); for `n = 1` it is the complete graph
`K_q`. -/
noncomputable def Hamming (n q : ℕ) [Fintype (Fin n → Fin q)]
    [DecidableEq (Fin n → Fin q)] :
    WeightedGraph (Fin n → Fin q) where
  adj := fun x y => if hammingDistFn x y = 1 then (1 : ℂ) else 0
  herm := by
    -- Real-symmetric (Hamming distance is symmetric) ⇒ Hermitian.
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    show star (if hammingDistFn y x = 1 then (1 : ℂ) else 0)
        = if hammingDistFn x y = 1 then (1 : ℂ) else 0
    rw [hammingDistFn_comm y x]
    by_cases h : hammingDistFn x y = 1
    · rw [ite_eq_left h]; simp
    · rw [ite_eq_right h]; simp
  loopless := by
    intro v
    -- `hammingDistFn v v = 0 ≠ 1`.
    rw [hammingDistFn_self]
    simp

/-! ## Krawtchouk eigenvalues -/

/-- The **Krawtchouk polynomial** `K_k(x; n, q)` of degree `k`,
defined by the standard generating-function recurrence
`K_k(x; n, q) = Σ_{j=0}^{k} (-1)^j (q-1)^{k-j} C(x, j) C(n - x, k - j)`.
This is the family that diagonalizes the Hamming-scheme intersection
matrix; see Brouwer–Haemers §12.3, or van Lint, *Introduction to coding
theory*, §3.2. -/
noncomputable def krawtchouk (n q : ℕ) (k : ℕ) (x : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℝ)^j) * ((q - 1 : ℝ)^(k - j)) *
      (Nat.choose x j : ℝ) * (Nat.choose (n - x) (k - j) : ℝ)

/-! ### Character diagonalisation (Krawtchouk eigenvalues)

The Hamming graph `H(n, q)` is the Cayley graph of `(ℤ/q)ⁿ` on the
single-coordinate generators.  For a `q`-ary frequency `w : Fin n → Fin q`
the **product character** `χ_w(x) = ∏ᵢ ζ_q^{wᵢ·xᵢ}` is an eigenvector of
the adjacency, with eigenvalue the level-`k` Krawtchouk number
`Σᵢ (q·[wᵢ = 0] − 1) = n(q−1) − qk` where `k = #{i : wᵢ ≠ 0}` is the
Hamming weight of `w`.  We build this character diagonalisation directly on
the vertex type `Fin n → Fin q` (using `ζ_q = ` `LatticeGauge.zmodChar`),
mirroring the circulant character keystone
`Circulant.circulantGraph_mulVec_chi`. -/

noncomputable def myChar (q : ℕ) [NeZero q] : AddChar (ZMod q) ℂ where
  toFun := LatticeGauge.zmodChar q
  map_zero_eq_one' := by
    show LatticeGauge.zmodChar q 0 = 1
    unfold LatticeGauge.zmodChar; rw [ZMod.val_zero]; simp
  map_add_eq_mul' := by
    intro a b
    show LatticeGauge.zmodChar q (a+b) = _ * _
    rw [LatticeGauge.zmodChar_add]

theorem zmodRoot_primitive (q : ℕ) [NeZero q] :
    IsPrimitiveRoot (LatticeGauge.zmodRoot q) q := by
  unfold LatticeGauge.zmodRoot
  have h := Complex.isPrimitiveRoot_exp q (NeZero.ne q)
  convert h using 2

theorem myChar_mulShift_eq_zero_iff (q : ℕ) [NeZero q] (t : ZMod q) :
    (myChar q).mulShift t = 0 ↔ t = 0 := by
  constructor
  · intro h
    have h1 : (myChar q).mulShift t 1 = 1 := by rw [h]; rfl
    rw [AddChar.mulShift_apply, mul_one] at h1
    have h2 : LatticeGauge.zmodChar q t = 1 := h1
    rw [LatticeGauge.zmodChar_eq_pow] at h2
    have hp := zmodRoot_primitive q
    have hdvd : q ∣ t.val := by rw [← hp.pow_eq_one_iff_dvd]; exact h2
    have hlt : t.val < q := ZMod.val_lt t
    have : t.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    rw [← ZMod.val_eq_zero]; exact this
  · intro h; subst h; rw [AddChar.mulShift_zero]; rfl

theorem zmodChar_sum_orthogonal (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ a : ZMod q, LatticeGauge.zmodChar q (t * a) = if t = 0 then (q:ℂ) else 0 := by
  have h1 : ∀ a : ZMod q, LatticeGauge.zmodChar q (t*a) = (myChar q).mulShift t a := by
    intro a; rw [AddChar.mulShift_apply]; rfl
  simp_rw [h1]
  rw [AddChar.sum_eq_ite, ZMod.card]
  simp only [myChar_mulShift_eq_zero_iff]

theorem zmodChar_sum_nonzero (q : ℕ) [NeZero q] (t : ZMod q) :
    ∑ b ∈ Finset.univ.filter (fun b : ZMod q => b ≠ 0), LatticeGauge.zmodChar q (t * b)
      = (if t = 0 then (q:ℂ) else 0) - 1 := by
  have hsplit : ∑ b : ZMod q, LatticeGauge.zmodChar q (t * b)
      = (∑ b ∈ Finset.univ.filter (fun b : ZMod q => b ≠ 0), LatticeGauge.zmodChar q (t * b))
        + LatticeGauge.zmodChar q (t * 0) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun b : ZMod q => b ≠ 0)]
    congr 1
    rw [show (Finset.univ.filter (fun b : ZMod q => ¬ b ≠ 0)) = {0} by ext b; simp]
    rw [Finset.sum_singleton]
  rw [zmodChar_sum_orthogonal, mul_zero] at hsplit
  have hz : LatticeGauge.zmodChar q 0 = 1 := by
    unfold LatticeGauge.zmodChar; rw [ZMod.val_zero]; simp
  rw [hz] at hsplit
  exact eq_sub_of_add_eq hsplit.symm

theorem hamming_inner_sum_zmod (q : ℕ) [NeZero q] (t c : ZMod q) :
    ∑ a ∈ Finset.univ.filter (fun a : ZMod q => a ≠ c), LatticeGauge.zmodChar q (t * a)
      = LatticeGauge.zmodChar q (t * c) * ((if t = 0 then (q:ℂ) else 0) - 1) := by
  rw [← zmodChar_sum_nonzero, Finset.mul_sum]
  apply Finset.sum_nbij' (fun a => a - c) (fun b => b + c)
  · intro a ha; rw [Finset.mem_filter] at ha ⊢
    exact ⟨Finset.mem_univ _, by rw [sub_ne_zero]; exact ha.2⟩
  · intro b hb; rw [Finset.mem_filter] at hb ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h; apply hb.2
    have := add_right_cancel (a := b) (b := c) (c := (0:ZMod q)); rw [zero_add] at this; exact this h
  · intro a _; ring
  · intro b _; ring
  · intro a _; rw [show t * a = t * c + t * (a - c) by ring, ← LatticeGauge.zmodChar_add]

theorem hamming_inner_sum_fin (q : ℕ) [NeZero q] (s c : Fin q) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin q => a ≠ c),
        LatticeGauge.zmodChar q (((s:ℕ):ZMod q) * ((a:ℕ):ZMod q))
      = LatticeGauge.zmodChar q (((s:ℕ):ZMod q) * ((c:ℕ):ZMod q))
        * ((if ((s:ℕ):ZMod q) = 0 then (q:ℂ) else 0) - 1) := by
  rw [← hamming_inner_sum_zmod q ((s:ℕ):ZMod q) ((c:ℕ):ZMod q)]
  apply Finset.sum_nbij' (fun a : Fin q => ((a:ℕ):ZMod q))
                          (fun z : ZMod q => (⟨z.val, ZMod.val_lt z⟩ : Fin q))
  · intro a ha; rw [Finset.mem_filter] at ha ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h; apply ha.2
    have hv : ((a:ℕ):ZMod q).val = ((c:ℕ):ZMod q).val := by rw [h]
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt c.isLt] at hv
    exact Fin.ext hv
  · intro z hz; rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    intro h; apply hz.2; rw [← h]; simp [ZMod.natCast_val, ZMod.cast_id]
  · intro a _; apply Fin.ext; show ((a:ℕ):ZMod q).val = a.val
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt]
  · intro z _; simp [ZMod.natCast_val, ZMod.cast_id]
  · intro a _; rfl

/-- Character on the Hamming vertex set. -/
noncomputable def hamChi (n q : ℕ) (w x : Fin n → Fin q) : ℂ :=
  ∏ i, LatticeGauge.zmodChar q (((w i :ℕ) : ZMod q) * ((x i :ℕ) : ZMod q))

theorem hammingDistFn_one_iff (n q : ℕ) (x y : Fin n → Fin q) :
    hammingDistFn x y = 1 ↔ ∃ i : Fin n, y i ≠ x i ∧ ∀ j, j ≠ i → y j = x j := by
  unfold hammingDistFn
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    have hmem : ∀ j, (j ∈ Finset.univ.filter (fun j => x j ≠ y j)) ↔ j = i := by
      intro j; rw [hi]; simp
    refine ⟨i, ?_, ?_⟩
    · have := (hmem i).mpr rfl; simp at this; exact fun h => this h.symm
    · intro j hj
      have := (hmem j); simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      by_contra hc; exact hj (this.mp (fun h => hc h.symm))
  · rintro ⟨i, hne, hrest⟩
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hxy; by_contra hc; exact hxy ((hrest j hc).symm)
    · intro hj; subst hj; exact fun h => hne h.symm

theorem hamming_neighbor_sum (n q : ℕ) [Fintype (Fin n → Fin q)] [DecidableEq (Fin n → Fin q)]
    (x : Fin n → Fin q) (f : (Fin n → Fin q) → ℂ) :
    (∑ y, (if hammingDistFn x y = 1 then (1:ℂ) else 0) * f y)
    = ∑ i : Fin n, ∑ a ∈ Finset.univ.filter (fun a : Fin q => a ≠ x i), f (Function.update x i a) := by
  have hb : ∀ y, (if hammingDistFn x y = 1 then (1:ℂ) else 0) * f y
      = if hammingDistFn x y = 1 then f y else 0 := fun y => boole_mul _ _
  simp_rw [hb]
  rw [← Finset.sum_filter]
  have hset : (Finset.univ.filter (fun y : Fin n → Fin q => hammingDistFn x y = 1))
      = Finset.univ.biUnion (fun i : Fin n =>
          (Finset.univ.filter (fun a : Fin q => a ≠ x i)).image (fun a => Function.update x i a)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    rw [hammingDistFn_one_iff]
    constructor
    · rintro ⟨i, hne, hrest⟩
      refine ⟨i, ⟨y i, hne, ?_⟩⟩
      ext j; by_cases hj : j = i
      · subst hj; simp
      · rw [Function.update_of_ne hj]; exact congrArg (Fin.val) (hrest j hj).symm
    · rintro ⟨i, ⟨a, ha, rfl⟩⟩
      refine ⟨i, ?_, ?_⟩
      · rw [Function.update_self]; exact ha
      · intro j hj; rw [Function.update_of_ne hj]
  rw [hset, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_image]
    intro a ha b hb hab
    have h := congrFun hab i
    simpa only [Function.update_self] using h
  · intro i _ j _ hij
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_filter]
    rintro z ⟨a, ⟨_, ha⟩, rfl⟩ ⟨b, ⟨_, _⟩, hb2⟩
    have h := congrFun hb2 i
    rw [Function.update_self, Function.update_of_ne hij] at h
    exact ha h.symm

theorem hamChi_update (n q : ℕ) (w x : Fin n → Fin q) (i : Fin n) (a : Fin q) :
    hamChi n q w (Function.update x i a)
      = (∏ j ∈ Finset.univ.erase i, LatticeGauge.zmodChar q (((w j:ℕ):ZMod q) * ((x j:ℕ):ZMod q)))
        * LatticeGauge.zmodChar q (((w i:ℕ):ZMod q) * ((a:ℕ):ZMod q)) := by
  unfold hamChi
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  refine congrArg₂ (· * ·) ?_ ?_
  · apply Finset.prod_congr rfl; intro j hj
    rw [Finset.mem_erase] at hj; rw [Function.update_of_ne hj.1]
  · rw [Function.update_self]

/-- Krawtchouk eigenvalue indexed by a frequency `w`. -/
noncomputable def hamLambda (n q : ℕ) (w : Fin n → Fin q) : ℝ :=
  ∑ i : Fin n, ((if ((w i:ℕ):ZMod q) = 0 then (q:ℝ) else 0) - 1)

/-- The character `hamChi n q w` is an eigenvector of the Hamming adjacency with
eigenvalue `hamLambda n q w`. -/
theorem hamChi_eigen (n q : ℕ) [Fintype (Fin n → Fin q)] [DecidableEq (Fin n → Fin q)]
    [NeZero q] (w : Fin n → Fin q) :
    (Hamming n q).adj.mulVec (hamChi n q w) = (hamLambda n q w : ℂ) • (hamChi n q w) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Hamming, Pi.smul_apply, smul_eq_mul]
  rw [hamming_neighbor_sum n q x (hamChi n q w)]
  have hstep : ∀ i : Fin n,
      (∑ a ∈ Finset.univ.filter (fun a : Fin q => a ≠ x i), hamChi n q w (Function.update x i a))
      = hamChi n q w x * ((if ((w i:ℕ):ZMod q) = 0 then (q:ℂ) else 0) - 1) := by
    intro i
    simp_rw [hamChi_update n q w x i]
    rw [← Finset.mul_sum]
    rw [hamming_inner_sum_fin q (w i) (x i)]
    rw [← mul_assoc]
    congr 1
    unfold hamChi
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl (fun i _ => hstep i), ← Finset.mul_sum, mul_comm]
  congr 1
  unfold hamLambda
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : ((w i:ℕ):ZMod q) = 0 <;> simp [h]


theorem hamChi_ne_zero (n q : ℕ) [NeZero q] (w : Fin n → Fin q) :
    hamChi n q w ≠ 0 := by
  intro hcon
  have h0 : hamChi n q w (fun _ => 0) = 0 := congrFun hcon (fun _ => 0)
  apply one_ne_zero (α := ℂ)
  rw [← h0]; unfold hamChi
  symm; apply Finset.prod_eq_one
  intro i _
  show LatticeGauge.zmodChar q (((w i:ℕ):ZMod q) * (((0:Fin q):ℕ):ZMod q)) = 1
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero]
  unfold LatticeGauge.zmodChar; rw [ZMod.val_zero]; simp

noncomputable def weightFreq (n q k : ℕ) [NeZero q] : Fin n → Fin q :=
  fun i => if i.val < k then (1 : Fin q) else (0 : Fin q)

theorem one_fin_ne_zero_zmod (q : ℕ) [NeZero q] (hq : 2 ≤ q) :
    (((1 : Fin q):ℕ) : ZMod q) ≠ 0 := by
  have hval : ((1 : Fin q):ℕ) = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [hval, Nat.cast_one]
  have : Fact (1 < q) := ⟨by omega⟩
  exact one_ne_zero

theorem hamLambda_weightFreq (n q k : ℕ) [NeZero q] (hq : 2 ≤ q) (hk : k ≤ n) :
    hamLambda n q (weightFreq n q k) = (n : ℝ) * ((q:ℝ) - 1) - (q:ℝ) * (k:ℝ) := by
  unfold hamLambda weightFreq
  refine (Finset.sum_congr rfl (g := fun i : Fin n =>
      (if i.val < k then (-1 : ℝ) else (q:ℝ) - 1)) ?_).trans ?_
  · intro i _
    by_cases hi : i.val < k
    · simp only [ite_eq_left hi]; rw [ite_eq_right (one_fin_ne_zero_zmod q hq)]; ring
    · simp only [ite_eq_right hi]
      have h0 : (((0:Fin q):ℕ):ZMod q) = 0 := by simp
      rw [ite_eq_left h0]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hcount : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
    rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) n]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_one]
    have : {x ∈ Finset.range n | x < k} = Finset.range k := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [this, Finset.card_range]
  have hcount' : (Finset.univ.filter (fun i : Fin n => ¬ i.val < k)).card = n - k := by
    have htot : (Finset.univ.filter (fun i : Fin n => i.val < k)).card
        + (Finset.univ.filter (fun i : Fin n => ¬ i.val < k)).card = n := by
      rw [Finset.card_filter_add_card_filter_not]; simp
    omega
  rw [hcount, hcount']
  push_cast [hk]
  ring

/-- **Brouwer–Haemers, *Spectra of Graphs* §12.3.2.**  The Hamming graph
`H(n, q)` has spectrum `{ λ_k : 0 ≤ k ≤ n }` (with multiplicity given by
the Krawtchouk weight), where
  `λ_k = n(q - 1) − q k = krawtchouk n q 1 k`.

(The polynomial `K_1` is the linear Krawtchouk polynomial; evaluating at
`x = k` gives `n(q - 1) − qk`.)

**PROVEN** via the product-character diagonalisation above
(`hamChi_eigen` + `hamLambda_weightFreq`): the frequency `weightFreq n q k`
of Hamming weight `k` is a nonzero eigenvector with eigenvalue
the level-`k` Krawtchouk number, deposited into the real spectrum by
`real_mem_spectrum_of_mulVec_smul`.  The hypothesis `2 ≤ q` is
necessary: for `q ≤ 1` the alphabet is trivial, `H(n,q)` has at most one
vertex, and the formula `n(q−1)−qk = −k` is false (the spectrum is `{0}`). -/
theorem hamming_eigenvalue (n q : ℕ) (hq : 2 ≤ q) [Fintype (Fin n → Fin q)]
    [DecidableEq (Fin n → Fin q)] (k : ℕ) (hk : k ≤ n) :
    ∃ μ : ℝ, μ ∈ spectrum ℝ (Hamming n q).adj ∧
      μ = (n : ℝ) * ((q : ℝ) - 1) - (q : ℝ) * (k : ℝ) := by
  have hqz : NeZero q := ⟨by omega⟩
  refine ⟨hamLambda n q (weightFreq n q k), ?_, hamLambda_weightFreq n q k hq hk⟩
  exact real_mem_spectrum_of_mulVec_smul (hamChi_ne_zero n q (weightFreq n q k))
    (hamChi_eigen n q (weightFreq n q k))

/-! ## Uniform mixing iff `q ≤ 4` (Ahmadi–Belk–Tamon–Wendler 2003, unconditional)

On the single-coordinate factor `K_q` (`completeWG q`, `adj = J - I`), writing
`P = (1/q) • J` (`P² = P`), the propagator is
`exp(-i τ (J - I)) = e^{iτ} (I + (e^{-i q τ} - 1) • P)`.
Its off-diagonal squared modulus is `4 sin²(q τ / 2) / q²`, which equals `1 / q`
iff `sin²(q τ / 2) = q / 4`:
* `q = 2`: `τ = π / 4` (`q τ / 2 = π / 4`, `sin²(π/4) = 1/2 = 2/4`);
* `q = 3`: `τ = 2π / 9` (`q τ / 2 = π / 3`, `sin²(π/3) = 3/4`);
* `q = 4`: `τ = π / 4` (`q τ / 2 = π / 2`, `sin²(π/2) = 1 = 4/4`);
* `q ≥ 5`: `|(e^{-i q τ} - 1) / q|² ≤ 4 / q² < 1 / q`, so `K_q` (and hence
  `H(n, q)` for `n ≥ 1`) never uniformly mixes at any time `τ`. -/

/-- The complete graph `K_q` on `Fin q`, the single-slot factor of `H(n, q)`. -/
noncomputable def completeWG (q : ℕ) : WeightedGraph (Fin q) where
  adj := fun a b => if a ≠ b then (1 : ℂ) else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun a b => ?_)
    show star (if b ≠ a then (1 : ℂ) else 0) = if a ≠ b then (1 : ℂ) else 0
    by_cases h : a = b
    · subst h; simp
    · rw [ite_eq_left (Ne.symm h), ite_eq_left h, star_one]
  loopless := fun a => by simp

/-- Exact entrywise modulus of the `K_q` propagator `exp(-i τ (J - I))`. -/
theorem completeWG_evolve_norm (q : ℕ) (hq : 1 ≤ q) (τ : ℝ) (a b : Fin q) :
    ‖(completeWG q).evolve τ a b‖
      = ‖(if a = b then (1 : ℂ) else 0)
          + (Complex.exp (((-((q : ℝ) * τ) : ℝ) : ℂ) * Complex.I) - 1) * (q : ℂ)⁻¹‖ := by
  let P : Matrix (Fin q) (Fin q) ℂ := fun _ _ => (q : ℂ)⁻¹
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hPidem : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp only [P]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (q : ℂ) * ((q : ℂ)⁻¹ * (q : ℂ)⁻¹)
        = ((q : ℂ) * (q : ℂ)⁻¹) * (q : ℂ)⁻¹ := (mul_assoc _ _ _).symm
      _ = 1 * (q : ℂ)⁻¹ := by rw [mul_inv_cancel₀ hqc]
      _ = (q : ℂ)⁻¹ := one_mul _
  have hadj : (completeWG q).adj = (q : ℂ) • P - (1 : Matrix (Fin q) (Fin q) ℂ) := by
    ext i j
    have hP : ((q : ℂ) • P) i j = 1 := by
      rw [Matrix.smul_apply, smul_eq_mul]
      exact mul_inv_cancel₀ hqc
    rw [Matrix.sub_apply, hP, Matrix.one_apply]
    show (if i ≠ j then (1 : ℂ) else 0) = 1 - if i = j then 1 else 0
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_left hij, ite_eq_right hij, sub_zero]
  let w₁ : ℂ := Complex.I * (τ : ℂ)
  let w₂ : ℂ := -(Complex.I * (τ : ℂ) * (q : ℂ))
  have hsplit : -(Complex.I * (τ : ℂ)) • (completeWG q).adj
      = w₁ • (1 : Matrix (Fin q) (Fin q) ℂ) + w₂ • P := by
    rw [hadj]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul, w₁, w₂]
    ring
  have hcomm : Commute (w₁ • (1 : Matrix (Fin q) (Fin q) ℂ)) (w₂ • P) :=
    ((Commute.one_left P).smul_left w₁).smul_right w₂
  have hentry : (completeWG q).evolve τ a b
      = Complex.exp w₁ *
          ((if a = b then (1 : ℂ) else 0) + (Complex.exp w₂ - 1) * (q : ℂ)⁻¹) := by
    change NormedSpace.exp (-(Complex.I * (τ : ℂ)) • (completeWG q).adj) a b = _
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm,
        chiralExpSmulOne w₁, chiralExpSmulIdem w₂ P hPidem,
        smul_mul_assoc, Matrix.one_mul, Matrix.smul_apply, Matrix.add_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hw₁_norm : ‖Complex.exp w₁‖ = 1 := by
    have hw₁_eq : w₁ = ((τ : ℝ) : ℂ) * Complex.I := by dsimp only [w₁]; ring
    rw [hw₁_eq, Complex.norm_exp_ofReal_mul_I]
  have hw₂_eq : w₂ = ((-((q : ℝ) * τ) : ℝ) : ℂ) * Complex.I := by
    dsimp only [w₂]; push_cast; ring
  rw [hentry, norm_mul, hw₁_norm, one_mul, hw₂_eq]

/-- Canonical uniform-mixing time for `K_q` and `H(n, q)` when `q ∈ {2, 3, 4}`:
`π / 4` for `q = 2, 4` and `2π / 9` for `q = 3` (Ahmadi–Belk–Tamon–Wendler 2003). -/
noncomputable def hammingMixingTime (q : ℕ) : ℝ :=
  if q = 3 then 2 * Real.pi / 9 else Real.pi / 4

/-- **Uniform mixing on `K_q` for `2 ≤ q ≤ 4`** at `τ = hammingMixingTime q`. -/
theorem complete_uniformMixing_of_le_four (q : ℕ) (hq2 : 2 ≤ q) (hq4 : q ≤ 4) :
    IsUniformMixing (completeWG q) (hammingMixingTime q) := by
  intro a b
  unfold WeightedGraph.mixing
  rw [WeightedGraph.evolve'_eq, Fintype.card_fin,
      completeWG_evolve_norm q (by omega) (hammingMixingTime q) a b,
      ← Complex.normSq_eq_norm_sq]
  have hq_cases : q = 2 ∨ q = 3 ∨ q = 4 := by omega
  rcases hq_cases with rfl | rfl | rfl
  · simp only [Nat.cast_ofNat]
    have hτ : hammingMixingTime 2 = Real.pi / 4 := by
      unfold hammingMixingTime; norm_num
    have hexp : Complex.exp (((-(2 * hammingMixingTime 2) : ℝ) : ℂ) * Complex.I)
        = -Complex.I := by
      rw [hτ, show (-(2 * (Real.pi / 4)) : ℝ) = -(Real.pi / 2) by ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    rw [hexp]
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      have hz : (1 : ℂ) + (-Complex.I - 1) * (2 : ℂ)⁻¹
          = ((1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        rw [add_mul, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]; norm_num
    · rw [ite_eq_right hab]
      have hz : (0 : ℂ) + (-Complex.I - 1) * (2 : ℂ)⁻¹
          = ((-1 / 2 : ℝ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
        rw [zero_add, mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]; norm_num
  · simp only [Nat.cast_ofNat]
    have hτ : hammingMixingTime 3 = 2 * Real.pi / 9 := by
      unfold hammingMixingTime; simp
    have hexp : Complex.exp (((-(3 * hammingMixingTime 3) : ℝ) : ℂ) * Complex.I)
        = ((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
      rw [hτ, show (-(3 * (2 * Real.pi / 9)) : ℝ) = -(Real.pi - Real.pi / 3) by ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast; ring
    rw [hexp]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      have hz : (1 : ℂ) + ((((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I) - 1)
            * (3 : ℂ)⁻¹
          = ((1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 6) : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        rw [add_mul, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]
      nlinarith [hsq3]
    · rw [ite_eq_right hab]
      have hz : (0 : ℂ) + ((((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I) - 1)
            * (3 : ℂ)⁻¹
          = ((-1 / 2 : ℝ) : ℂ) + ((-(Real.sqrt 3 / 6) : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)
        rw [zero_add, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]
      nlinarith [hsq3]
  · simp only [Nat.cast_ofNat]
    have hτ : hammingMixingTime 4 = Real.pi / 4 := by
      unfold hammingMixingTime; norm_num
    have hexp : Complex.exp (((-(4 * hammingMixingTime 4) : ℝ) : ℂ) * Complex.I)
        = -1 := by
      rw [hτ, show (-(4 * (Real.pi / 4)) : ℝ) = -Real.pi by ring,
          Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
          Real.cos_pi, Real.sin_pi]
      simp
    rw [hexp]
    by_cases hab : a = b
    · rw [ite_eq_left hab]
      have hz : (1 : ℂ) + (-1 - 1) * (4 : ℂ)⁻¹
          = ((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
        rw [add_mul, mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]; norm_num
    · rw [ite_eq_right hab]
      have hz : (0 : ℂ) + (-1 - 1) * (4 : ℂ)⁻¹
          = ((-1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by
        apply mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)
        rw [zero_add, mul_assoc, inv_mul_cancel₀ (by norm_num : (4 : ℂ) ≠ 0)]
        push_cast; ring
      rw [hz, Complex.normSq_add_mul_I]; norm_num

/-- **No uniform mixing on `K_q` for `q ≥ 5`.**
Off-diagonal amplitudes have squared modulus `≤ 4 / q² < 1 / q` for `q > 4`. -/
theorem not_complete_uniformMixing_of_gt_four (q : ℕ) (hq : 4 < q) (τ : ℝ) :
    ¬ IsUniformMixing (completeWG q) τ := by
  intro hmix
  let a₀ : Fin q := ⟨0, by omega⟩
  let a₁ : Fin q := ⟨1, by omega⟩
  have hne : a₀ ≠ a₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h01 : ‖(completeWG q).evolve τ a₀ a₁‖ ^ 2 = 1 / (q : ℝ) := by
    simpa [WeightedGraph.mixing, WeightedGraph.evolve'_eq, Fintype.card_fin] using hmix a₀ a₁
  have hqr : (5 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 5 ≤ q by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hnorm_le : ‖(completeWG q).evolve τ a₀ a₁‖ ≤ 2 / (q : ℝ) := by
    rw [completeWG_evolve_norm q (by omega) τ a₀ a₁, ite_eq_right hne, zero_add,
        norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_right ?_ hqpos.le
    calc ‖Complex.exp (((-((q : ℝ) * τ) : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp (((-((q : ℝ) * τ) : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  have hsq_le : ‖(completeWG q).evolve τ a₀ a₁‖ ^ 2 ≤ (2 / (q : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  rw [h01, div_pow] at hsq_le
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  have hq2ne : (q : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hqne
  have hmul := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg (q : ℝ))
  have hL : 1 / (q : ℝ) * (q : ℝ) ^ 2 = (q : ℝ) := by field_simp [hqne]
  have hR : 2 ^ 2 / (q : ℝ) ^ 2 * (q : ℝ) ^ 2 = 4 := by field_simp [hq2ne]; norm_num
  linarith

/-- The Hamming adjacency `H(n, q)` is the Kronecker slot-sum of `completeWG q`
across the `n` coordinates. -/
theorem hamming_adj_eq_slotSum (n q : ℕ) :
    (@Hamming n q Pi.instFintype Fintype.decidablePiFintype).adj
      = ∑ i : Fin n, slotEmbed i (completeWG q).adj := by
  ext x y
  rw [Matrix.sum_apply]
  show (if hammingDistFn x y = 1 then (1 : ℂ) else 0)
    = ∑ i : Fin n, slotEmbed i (completeWG q).adj x y
  by_cases hd : hammingDistFn x y = 1
  · rw [ite_eq_left hd]
    obtain ⟨i₀, hne, hrest⟩ := (hammingDistFn_one_iff n q x y).mp hd
    symm
    rw [Finset.sum_eq_single i₀]
    · rw [slotEmbed_apply, ite_eq_left (fun j hj => (hrest j hj).symm)]
      exact ite_eq_left (Ne.symm hne)
    · intro i _ hi
      rw [slotEmbed_apply, ite_eq_right]
      intro ha
      exact hne (ha i₀ (Ne.symm hi)).symm
    · intro hc; exact absurd (Finset.mem_univ i₀) hc
  · rw [ite_eq_right hd]
    symm
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [slotEmbed_apply]
    by_cases ha : ∀ j ≠ i, x j = y j
    · rw [ite_eq_left ha]
      have heq : ¬ x i ≠ y i := by
        intro hne
        exact hd ((hammingDistFn_one_iff n q x y).mpr
          ⟨i, Ne.symm hne, fun j hj => (ha j hj).symm⟩)
      exact ite_eq_right heq
    · exact ite_eq_right ha

private theorem hamming_evolve_apply_aux (n q : ℕ) (τ : ℝ) (x y : Fin n → Fin q) :
    (@Hamming n q Pi.instFintype Fintype.decidablePiFintype).evolve τ x y
      = ∏ i : Fin n, (completeWG q).evolve τ (x i) (y i) := by
  let M : Matrix (Fin q) (Fin q) ℂ := -(Complex.I * (τ : ℂ)) • (completeWG q).adj
  have hsum : -(Complex.I * (τ : ℂ)) •
        (@Hamming n q Pi.instFintype Fintype.decidablePiFintype).adj
      = ∑ i ∈ (Finset.univ : Finset (Fin n)), slotEmbed i M := by
    ext x' y'
    rw [Matrix.smul_apply, hamming_adj_eq_slotSum n q, Matrix.sum_apply,
        Matrix.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    dsimp only [M]
    rw [map_smul, Matrix.smul_apply]
  change NormedSpace.exp
    (-(Complex.I * (τ : ℂ)) •
      (@Hamming n q Pi.instFintype Fintype.decidablePiFintype).adj) x y = _
  have hexp := Matrix.exp_sum_of_commute (Finset.univ : Finset (Fin n))
    (fun i => slotEmbed i M) (slotComm M Finset.univ)
  have hcongr : ∀ comm,
      Finset.univ.noncommProd (fun i : Fin n => NormedSpace.exp (slotEmbed i M)) comm
      = Finset.univ.noncommProd (fun i : Fin n => slotEmbed i (NormedSpace.exp M))
          (slotComm (NormedSpace.exp M) Finset.univ) :=
    fun comm => Finset.noncommProd_congr rfl (fun i _ => exp_slotEmbed i M) comm
  rw [hsum, hexp.trans (hcongr _), noncommProd_slotEmbed_apply (NormedSpace.exp M) Finset.univ x y,
      ite_eq_left (fun i hi => absurd (Finset.mem_univ i) hi)]
  rfl

/-- **Entrywise Cartesian-power factorization of the Hamming propagator.** -/
theorem hamming_evolve_apply (n q : ℕ)
    [instF : Fintype (Fin n → Fin q)] [instD : DecidableEq (Fin n → Fin q)]
    (τ : ℝ) (x y : Fin n → Fin q) :
    (Hamming n q).evolve τ x y = ∏ i : Fin n, (completeWG q).evolve τ (x i) (y i) := by
  have hF : instF = Pi.instFintype := Subsingleton.elim _ _
  have hD : instD = Fintype.decidablePiFintype :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hF; subst hD
  exact hamming_evolve_apply_aux n q τ x y

/-- **Ahmadi–Belk–Tamon–Wendler (2003), positive half (unconditional).**
For `q ∈ {2, 3, 4}`, the Hamming graph `H(n, q) = K_q^□n` is uniformly mixing at
`τ = hammingMixingTime q` (`π / 4` for `q ∈ {2, 4}`, `2π / 9` for `q = 3`). -/
theorem hamming_uniformMixing_of_le_four
    (n q : ℕ) (hq2 : 2 ≤ q) (hq4 : q ≤ 4)
    [instF : Fintype (Fin n → Fin q)] [instD : DecidableEq (Fin n → Fin q)] :
    IsUniformMixing (Hamming n q) (hammingMixingTime q) := by
  have hF : instF = Pi.instFintype := Subsingleton.elim _ _
  have hD : instD = Fintype.decidablePiFintype :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hF; subst hD
  have hK := complete_uniformMixing_of_le_four q hq2 hq4
  intro u v
  unfold WeightedGraph.mixing
  rw [WeightedGraph.evolve'_eq, hamming_evolve_apply_aux, norm_prod, ← Finset.prod_pow]
  have hterm : ∀ i : Fin n,
      ‖(completeWG q).evolve (hammingMixingTime q) (u i) (v i)‖ ^ 2 = 1 / (q : ℝ) := by
    intro i
    simpa [WeightedGraph.mixing, WeightedGraph.evolve'_eq, Fintype.card_fin] using hK (u i) (v i)
  rw [Finset.prod_congr rfl (fun i _ => hterm i),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      div_pow, one_pow, Nat.cast_pow]

/-- Alias of `hamming_uniformMixing_of_le_four`. -/
theorem hamming_uniformMixing_of_q_le_4
    (n q : ℕ) (hq2 : 2 ≤ q) (hq4 : q ≤ 4)
    [Fintype (Fin n → Fin q)] [DecidableEq (Fin n → Fin q)] :
    IsUniformMixing (Hamming n q) (hammingMixingTime q) :=
  hamming_uniformMixing_of_le_four n q hq2 hq4

/-- **Ahmadi–Belk–Tamon–Wendler (2003), negative half (unconditional).**
For `q ≥ 5` and `n ≥ 1`, `H(n, q)` does not exhibit uniform mixing at any time
`τ ∈ ℝ`. -/
theorem hamming_no_uniformMixing_of_q_ge_5
    (n q : ℕ) (hq : 5 ≤ q) (hn : 1 ≤ n)
    [instF : Fintype (Fin n → Fin q)] [instD : DecidableEq (Fin n → Fin q)] :
    ∀ τ : ℝ, ¬ IsUniformMixing (Hamming n q) τ := by
  have hF : instF = Pi.instFintype := Subsingleton.elim _ _
  have hD : instD = Fintype.decidablePiFintype :=
    funext fun _ => funext fun _ => Subsingleton.elim _ _
  subst hF; subst hD
  intro τ hmix
  let i₀ : Fin n := ⟨0, by omega⟩
  let a₀ : Fin q := ⟨0, by omega⟩
  let a₁ : Fin q := ⟨1, by omega⟩
  have hne01 : a₀ ≠ a₁ := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let x₀ : Fin n → Fin q := fun _ => a₀
  let y₁ : Fin n → Fin q := Function.update x₀ i₀ a₁
  have hcard : (@Fintype.card (Fin n → Fin q) Pi.instFintype : ℝ) = (q : ℝ) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
  have h00 : ‖(@Hamming n q Pi.instFintype Fintype.decidablePiFintype).evolve τ x₀ x₀‖ ^ 2
      = 1 / (q : ℝ) ^ n := by
    have h := hmix x₀ x₀
    simpa [WeightedGraph.mixing, WeightedGraph.evolve'_eq, hcard] using h
  have h01 : ‖(@Hamming n q Pi.instFintype Fintype.decidablePiFintype).evolve τ x₀ y₁‖ ^ 2
      = 1 / (q : ℝ) ^ n := by
    have h := hmix x₀ y₁
    simpa [WeightedGraph.mixing, WeightedGraph.evolve'_eq, hcard] using h
  let P : ℝ := ∏ i ∈ Finset.univ.erase i₀, ‖(completeWG q).evolve τ a₀ a₀‖ ^ 2
  have hsplit00 :
      ‖(@Hamming n q Pi.instFintype Fintype.decidablePiFintype).evolve τ x₀ x₀‖ ^ 2
        = ‖(completeWG q).evolve τ a₀ a₀‖ ^ 2 * P := by
    rw [hamming_evolve_apply_aux, norm_prod, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have hsplit01 :
      ‖(@Hamming n q Pi.instFintype Fintype.decidablePiFintype).evolve τ x₀ y₁‖ ^ 2
        = ‖(completeWG q).evolve τ a₀ a₁‖ ^ 2 * P := by
    rw [hamming_evolve_apply_aux, norm_prod, ← Finset.prod_pow,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    dsimp only [x₀, y₁]
    rw [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    rw [Finset.mem_erase] at hi
    rw [Function.update_of_ne hi.1]
  have hqpos : (0 : ℝ) < 1 / (q : ℝ) ^ n := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hPne : P ≠ 0 := by
    intro hP0
    rw [hsplit00, hP0, mul_zero] at h00
    linarith
  have hdiag_eq_off :
      ‖(completeWG q).evolve τ a₀ a₀‖ ^ 2 = ‖(completeWG q).evolve τ a₀ a₁‖ ^ 2 := by
    apply mul_right_cancel₀ hPne
    rw [← hsplit00, ← hsplit01, h00, h01]
  have huv_eq : ∀ u' v' : Fin q,
      (completeWG q).mixing τ u' v' = ‖(completeWG q).evolve τ a₀ a₁‖ ^ 2 := by
    intro u' v'
    unfold WeightedGraph.mixing
    rw [WeightedGraph.evolve'_eq]
    by_cases huv : u' = v'
    · subst huv
      rw [← hdiag_eq_off,
          completeWG_evolve_norm q (by omega) τ u' u',
          completeWG_evolve_norm q (by omega) τ a₀ a₀,
          ite_eq_left (rfl : u' = u'), ite_eq_left (rfl : a₀ = a₀)]
    · rw [completeWG_evolve_norm q (by omega) τ u' v',
          completeWG_evolve_norm q (by omega) τ a₀ a₁,
          ite_eq_right huv, ite_eq_right hne01]
  have hrow := mixing_row_sum (completeWG q) τ a₀
  rw [Finset.sum_congr rfl (fun b _ => huv_eq a₀ b),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hrow
  have hqr_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine not_complete_uniformMixing_of_gt_four q (by omega) τ ?_
  intro u v
  rw [huv_eq u v, Fintype.card_fin]
  apply mul_left_cancel₀ hqr_ne
  rw [hrow, mul_one_div_cancel hqr_ne]

/-- **Ahmadi–Belk–Tamon–Wendler (2003), full classification (unconditional).**
For `n ≥ 1` and `q ≥ 2`, the Hamming graph `H(n, q)` admits uniform mixing at
some time `τ` if and only if `q ≤ 4`. -/
theorem hamming_uniformMixing_iff_q_le_4
    (n q : ℕ) (hn : 1 ≤ n) (hq : 2 ≤ q)
    [Fintype (Fin n → Fin q)] [DecidableEq (Fin n → Fin q)] :
    (∃ τ : ℝ, IsUniformMixing (Hamming n q) τ) ↔ q ≤ 4 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨τ, hmix⟩
    by_contra hq4
    exact hamming_no_uniformMixing_of_q_ge_5 n q (by omega) hn τ hmix
  · intro hle
    exact ⟨hammingMixingTime q, hamming_uniformMixing_of_le_four n q hq hle⟩

end StdLib
end Graphplay
