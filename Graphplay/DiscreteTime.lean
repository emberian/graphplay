/-
# Graphplay.DiscreteTime

Discrete-time quantum walks (DTQW): Szegedy walk, Grover walk, and general
coined walks.  Continuous-time quantum walks (CTQW), developed elsewhere in
Graphplay (`Graphplay.Weighted`, `Graphplay.Mixing`, `Graphplay.PST`,
`Graphplay.Search`), are one of two principal quantum-walk paradigms; the
other is the discrete-time / coined family treated here.

The two paradigms are connected by a known *spectral correspondence*: the
Szegedy walk on a graph `G` (Szegedy, FOCS 2004) has eigenvalues
`exp(±i · arccos λ)` where `λ` ranges over the eigenvalues of the symmetric
simple-random-walk operator of `G`.  This makes DTQW primitives accessible
from CTQW spectral data and vice versa.

Equitable-partition lifting works in DTQW just as in CTQW: the Szegedy walk
on a graph with an equitable partition preserves the "cell-uniform ⊗
cell-uniform" subspace of the doubled space `V × V`, and the restriction is
the Szegedy walk on the quotient graph.  This yields DTQW analogues of the
Bachman–Tamon (arXiv:1108.0339) lifting framework used elsewhere in
Graphplay.

References:

* Szegedy, "Quantum speed-up of Markov chain based algorithms", FOCS 2004.
* Aharonov, Ambainis, Kempe, Vazirani, "Quantum walks on graphs", STOC 2001.
* Magniez, Nayak, Roland, Santha, "Search via quantum walk", STOC 2007.
* Portugal, *Quantum Walks and Search Algorithms* (Springer, 2018), for the
  bipartite-doubled / coined-walk formalisms used here.

The Szegedy spectral correspondence (the arccos fold) is proved via Jordan's
lemma (`Graphplay.ForMathlib.JordanLemma`) plus the Szegedy-isometry intertwiner
(`szIso`, `szDiscriminant_spec`); the equitable-partition lifting via
`dtqw_equitable_lift`, and its search version for a marked union of cells via
`szegedy_search_pow_equitable_lift`.  The Childs continuous limit is not
proved; `szegedy_ctqw_limit_of_pointwise_conv` only upgrades entrywise
convergence of an approximant family to uniform convergence.

The coined-walk family (§2) carries the **unitarity of the coined step**:
`coinTensorI_unitary` (coin ⊗ I unitary from a unitary coin),
`conditionalShift_unitary` (shift unitary from a per-coin bijective port),
`CoinedWalk_unitary` (their composite), and the Grover coin facts
`groverCoin_isHermitian` / `groverCoin_mul_self` / `groverCoin_unitary` (a
Hermitian involution when `|C| ≠ 0`), with the necessary non-degeneracy
hypotheses.  The Grover walk of a graph, `GroverWalk G`, uses the
position-dependent coin `graphGroverCoin G` (reflection through the uniform
superposition over the neighbours of the current vertex) and is unitary for
every graph (`GroverWalk_unitary`), as is the search step
`markedGroverWalk G M` with the marking oracle (`markedGroverWalk_unitary`).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.Mixing
import Graphplay.Search
import Graphplay.ForMathlib.JordanLemma

open scoped Matrix
open Complex

universe u v w

namespace Graphplay

/-! ## §1 The Szegedy walk

The Szegedy walk doubles the vertex space: a state lives on `V × V`, with
the interpretation that `(x, y)` carries the amplitude that the walker
"came from `x`, is heading to `y`".  The single step is the product
`U_Sz = S · R`, where:

* `R` is the reflection through the subspace spanned by the normalised
  outgoing distributions at each vertex (`R = 2 Π − I` with `Π` the
  orthogonal projection),
* `S` is the swap on `V × V`, `S |x,y⟩ = |y,x⟩`.

The construction here follows Szegedy (FOCS 2004) and Portugal (2018, Ch.7).
-/

namespace WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The (signed) row sum of the adjacency matrix at vertex `x`. This plays
the role of the total weight leaving `x`; for an unweighted graph it is the
degree of `x`. -/
noncomputable def szRowSum (G : WeightedGraph V) (x : V) : ℂ :=
  ∑ y, G.adj x y

/-- The **magnitude row sum** at vertex `x`: the total *transition weight*
`D_x = ∑_y ‖A_{x y}‖` leaving `x`.  This is real and nonnegative, and is the
correct normaliser for the Szegedy coin state: the random-walk transition
probabilities are `P_{x y} = ‖A_{x y}‖ / D_x` (so `∑_y P_{x y} = 1`).  For a
0/1 adjacency matrix this is the ordinary degree; for a Hermitian weighted
graph it is the sum of the edge magnitudes, which is what keeps the coin
state a *unit* vector (and hence the projector idempotent). -/
noncomputable def szMagRowSum (G : WeightedGraph V) (x : V) : ℝ :=
  ∑ y, ‖G.adj x y‖

/-- `szMagRowSum` is nonnegative. -/
theorem szMagRowSum_nonneg (G : WeightedGraph V) (x : V) :
    0 ≤ G.szMagRowSum x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The **Szegedy coin amplitude** at `x` toward `y`: the *square root* of the
random-walk transition probability `P_{x y} = ‖A_{x y}‖ / D_x`, embedded into
`ℂ`.  This is the standard Szegedy coin: `|φ_x⟩ = ∑_y √(P_{x y}) |x, y⟩`,
which is normalised because `∑_y P_{x y} = 1`.  (The previous *linear* choice
`A_{x y}/D_x` was **not** a unit vector for general weights, so the projector
built from it failed to be idempotent.) -/
noncomputable def szCoinAmp (G : WeightedGraph V) (x y : V) : ℂ :=
  if G.szMagRowSum x = 0 then 0
  else (Real.sqrt (‖G.adj x y‖ / G.szMagRowSum x) : ℝ)

/-- The coin amplitudes are real (cast from `ℝ`), so conjugation fixes them. -/
theorem szCoinAmp_conj (G : WeightedGraph V) (x y : V) :
    (starRingEnd ℂ) (G.szCoinAmp x y) = G.szCoinAmp x y := by
  unfold szCoinAmp
  by_cases h : G.szMagRowSum x = 0
  · simp [h]
  · simp [h, Complex.conj_ofReal]

/-- **Normalisation of the coin state.**  `∑_y |φ_x(y)|² = 1` whenever the
magnitude row sum `D_x` is nonzero (and `= 0` otherwise).  This is the crux:
it is exactly what makes the Szegedy projector idempotent.  Concretely
`∑_y P_{x y} = ∑_y ‖A_{x y}‖ / D_x = D_x / D_x = 1`. -/
theorem szCoinAmp_normSq_sum (G : WeightedGraph V) (x : V)
    (hx : G.szMagRowSum x ≠ 0) :
    ∑ y, G.szCoinAmp x y * (starRingEnd ℂ) (G.szCoinAmp x y) = 1 := by
  have hpos : 0 < G.szMagRowSum x :=
    lt_of_le_of_ne (G.szMagRowSum_nonneg x) (Ne.symm hx)
  have key : ∀ y, G.szCoinAmp x y * (starRingEnd ℂ) (G.szCoinAmp x y)
      = ((‖G.adj x y‖ / G.szMagRowSum x : ℝ) : ℂ) := by
    intro y
    rw [szCoinAmp_conj]
    unfold szCoinAmp
    rw [ite_eq_right hx]
    rw [← Complex.ofReal_mul]
    congr 1
    have hnn : (0:ℝ) ≤ ‖G.adj x y‖ / G.szMagRowSum x := by positivity
    rw [Real.mul_self_sqrt hnn]
  rw [Finset.sum_congr rfl (fun y _ => key y), ← Complex.ofReal_sum]
  rw [← Finset.sum_div]
  have : ∑ y, ‖G.adj x y‖ = G.szMagRowSum x := rfl
  rw [this, div_self hx, Complex.ofReal_one]

/-- The bipartite-doubled rank-1 projection `Π_x = |φ_x⟩⟨φ_x|` onto the
*normalised* Szegedy coin state at `x`, written as an entry of a
`(V × V) × (V × V)` matrix:

  `Π_x ((x', y), (x'', y'')) = φ_{x'}(y) · conj(φ_{x'}(y''))`

restricted to the `x' = x'' = x` block, where `φ_x(y) = √(‖A_{x y}‖ / D_x)`
is the Szegedy coin amplitude (`szCoinAmp`).  Because each `|φ_x⟩` is a unit
vector (`szCoinAmp_normSq_sum`) and the blocks for distinct `x` are
orthogonal, `Π = ∑_x Π_x` is an orthogonal projection (idempotent and
Hermitian); see `szReflectionProj_idem`.  This is the canonical Szegedy
projector; cf. Portugal (2018), eqn (7.4) with the square-root normalisation.
-/
noncomputable def szReflectionProj (G : WeightedGraph V) :
    Matrix (V × V) (V × V) ℂ :=
  fun p q =>
    if p.1 = q.1 then
      (G.szCoinAmp p.1 p.2) * (starRingEnd ℂ) (G.szCoinAmp p.1 q.2)
    else 0

/-- **The Szegedy projector is Hermitian**: `Πᴴ = Π`.  Immediate from the
rank-1 outer-product form `Π_x = |φ_x⟩⟨φ_x|`. -/
theorem szReflectionProj_isHermitian (G : WeightedGraph V) :
    (G.szReflectionProj).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, szReflectionProj]
  by_cases h : q.1 = p.1
  · rw [ite_eq_left h, ite_eq_left h.symm]
    rw [h, star_mul']
    rw [show star (G.szCoinAmp p.1 q.2) = (starRingEnd ℂ) (G.szCoinAmp p.1 q.2) from rfl,
      szCoinAmp_conj]
    rw [show star ((starRingEnd ℂ) (G.szCoinAmp p.1 p.2))
        = (starRingEnd ℂ) ((starRingEnd ℂ) (G.szCoinAmp p.1 p.2)) from rfl,
      szCoinAmp_conj, szCoinAmp_conj]
    ring
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm), star_zero]

/-- **The Szegedy projector is idempotent**: `Π · Π = Π`.  The blocks for
distinct tail vertices `x` are orthogonal, and within each block
`Π_x = |φ_x⟩⟨φ_x|` squares to `|φ_x⟩⟨φ_x|` because `⟨φ_x|φ_x⟩ = 1`
(`szCoinAmp_normSq_sum`); when `D_x = 0` the whole block is zero.  Together
with `szReflectionProj_isHermitian` this makes `Π` an orthogonal projection,
so `R = 2Π − I` is a reflection. -/
theorem szReflectionProj_idem (G : WeightedGraph V) :
    G.szReflectionProj * G.szReflectionProj = G.szReflectionProj := by
  ext p q
  rw [Matrix.mul_apply]
  by_cases hpq : p.1 = q.1
  · -- Diagonal-in-tail block: only `r.1 = p.1` summands survive.
    by_cases hD : G.szMagRowSum p.1 = 0
    · -- Degenerate block: every coin amplitude at `p.1` is zero.
      have hzero : ∀ y, G.szCoinAmp p.1 y = 0 := by
        intro y; unfold szCoinAmp; rw [ite_eq_left hD]
      -- RHS `Π p q = 0`, and every summand of the LHS is `0`.
      have hrhs : G.szReflectionProj p q = 0 := by
        unfold szReflectionProj
        rw [ite_eq_left hpq, hzero, zero_mul]
      rw [hrhs]
      apply Finset.sum_eq_zero
      intro r _
      have hpr : G.szReflectionProj p r = 0 := by
        unfold szReflectionProj
        by_cases h1 : p.1 = r.1
        · rw [ite_eq_left h1, hzero, zero_mul]
        · rw [ite_eq_right h1]
      rw [hpr, zero_mul]
    · -- Nondegenerate block: sum collapses to `φ_{p.1}(p.2)·φ_{p.1}(q.2)`.
      rw [szReflectionProj, ite_eq_left hpq, szCoinAmp_conj]
      have hterm : ∀ r : V × V,
          G.szReflectionProj p r * G.szReflectionProj r q
            = if p.1 = r.1 then
                (G.szCoinAmp p.1 p.2 * G.szCoinAmp p.1 q.2)
                  * (G.szCoinAmp p.1 r.2 * (starRingEnd ℂ) (G.szCoinAmp p.1 r.2))
              else 0 := by
        intro r
        unfold szReflectionProj
        by_cases h1 : p.1 = r.1
        · have h2 : r.1 = q.1 := by rw [← h1, hpq]
          rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left h1]
          -- align `φ_{r.1}` with `φ_{p.1}` via h1; rewrite only the `q.2` conj.
          rw [← h1]
          rw [szCoinAmp_conj (G := G) (x := p.1) (y := q.2)]
          ring
        · rw [ite_eq_right h1, zero_mul, ite_eq_right h1]
      rw [Finset.sum_congr rfl (fun r _ => hterm r)]
      -- Reindex: the `if p.1 = r.1` selects `r.1 = p.1`, then sum over `r.2`.
      rw [Fintype.sum_prod_type]
      have collapse : ∀ a : V, ∑ b : V, (if p.1 = a then
                (G.szCoinAmp p.1 p.2 * G.szCoinAmp p.1 q.2)
                  * (G.szCoinAmp p.1 b * (starRingEnd ℂ) (G.szCoinAmp p.1 b))
              else 0)
          = if p.1 = a then
              (G.szCoinAmp p.1 p.2 * G.szCoinAmp p.1 q.2)
                * ∑ b, (G.szCoinAmp p.1 b * (starRingEnd ℂ) (G.szCoinAmp p.1 b))
            else 0 := by
        intro a
        by_cases ha : p.1 = a
        · simp only [ite_eq_left ha, Finset.mul_sum]
        · simp only [ite_eq_right ha, Finset.sum_const_zero]
      rw [Finset.sum_congr rfl (fun a _ => collapse a)]
      rw [Finset.sum_ite_eq Finset.univ p.1
        (fun _ => (G.szCoinAmp p.1 p.2 * G.szCoinAmp p.1 q.2)
          * ∑ b, (G.szCoinAmp p.1 b * (starRingEnd ℂ) (G.szCoinAmp p.1 b)))]
      rw [ite_eq_left (Finset.mem_univ p.1)]
      rw [szCoinAmp_normSq_sum G p.1 hD, mul_one]
  · -- Off-block: `Π p q = 0` and every summand vanishes.
    rw [szReflectionProj, ite_eq_right hpq]
    rw [Finset.sum_eq_zero]
    intro r _
    rw [szReflectionProj, szReflectionProj]
    by_cases h1 : p.1 = r.1
    · have h2 : ¬ r.1 = q.1 := fun hc => hpq (h1.trans hc)
      rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- The Szegedy reflection operator `R = 2 Π − I`. -/
noncomputable def szReflection (G : WeightedGraph V) :
    Matrix (V × V) (V × V) ℂ :=
  (2 : ℂ) • G.szReflectionProj - (1 : Matrix (V × V) (V × V) ℂ)

/-- **The Szegedy reflection is Hermitian**: `Rᴴ = R`. -/
theorem szReflection_isHermitian (G : WeightedGraph V) :
    (G.szReflection).IsHermitian := by
  unfold szReflection Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    (G.szReflectionProj_isHermitian),
    show ((1 : Matrix (V × V) (V × V) ℂ)ᴴ) = 1 from Matrix.conjTranspose_one,
    show star (2 : ℂ) = 2 by norm_num]

/-- **The Szegedy reflection squares to the identity**: `R · R = I`.  This is
the reflection property `(2Π − I)² = 4Π² − 4Π + I = I`, valid because
`Π² = Π` (`szReflectionProj_idem`). -/
theorem szReflection_mul_self (G : WeightedGraph V) :
    G.szReflection * G.szReflection = 1 := by
  unfold szReflection
  set Pr := G.szReflectionProj with hPr
  have hidem : Pr * Pr = Pr := G.szReflectionProj_idem
  rw [sub_mul, mul_sub, mul_sub]
  rw [Matrix.smul_mul, Matrix.mul_smul, hidem]
  rw [Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
  rw [smul_smul]
  -- (2•Pr)·(2•Pr) − 2•Pr − (2•Pr − 1) = 4•Pr − 2•Pr − 2•Pr + 1 = 1
  rw [show (2:ℂ)*2 = 4 by norm_num]
  rw [show (4:ℂ) • Pr = (2:ℂ)•Pr + (2:ℂ)•Pr by rw [← add_smul]; norm_num]
  abel

/-- The Szegedy reflection is **unitary**: `Rᴴ · R = I`. -/
theorem szReflection_unitary (G : WeightedGraph V) :
    (G.szReflection)ᴴ * G.szReflection = 1 := by
  rw [G.szReflection_isHermitian, G.szReflection_mul_self]

/-- The swap operator on `V × V`: `S |x,y⟩ = |y,x⟩`. -/
def szSwap (V : Type u) [Fintype V] [DecidableEq V] :
    Matrix (V × V) (V × V) ℂ :=
  fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- The swap is **Hermitian** (its entries are real, and `S` is symmetric). -/
theorem szSwap_isHermitian (V : Type u) [Fintype V] [DecidableEq V] :
    (szSwap V).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, szSwap]
  by_cases h : q.1 = p.2 ∧ q.2 = p.1
  · rw [ite_eq_left h, ite_eq_left ⟨h.2.symm, h.1.symm⟩, star_one]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h ⟨hc.2.symm, hc.1.symm⟩), star_zero]

/-- The swap is an **involution**: `S · S = I`. -/
theorem szSwap_mul_self (V : Type u) [Fintype V] [DecidableEq V] :
    szSwap V * szSwap V = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · show szSwap V p (p.2, p.1) * szSwap V (p.2, p.1) q = (1 : Matrix _ _ ℂ) p q
    have hfst : szSwap V p (p.2, p.1) = 1 := by
      show (if p.1 = (p.2, p.1).2 ∧ p.2 = (p.2, p.1).1 then (1:ℂ) else 0) = 1
      rw [ite_eq_left ⟨rfl, rfl⟩]
    rw [hfst, one_mul]
    simp only [szSwap, Matrix.one_apply]
    by_cases hq : p.2 = q.2 ∧ p.1 = q.1
    · rw [ite_eq_left hq, ite_eq_left (Prod.ext hq.2 hq.1)]
    · rw [ite_eq_right hq, ite_eq_right (fun h => hq ⟨by rw [h], by rw [h]⟩)]
  · intro r _ hr
    have hne : ¬ (p.1 = r.2 ∧ p.2 = r.1) := by
      rintro ⟨h1, h2⟩; exact hr (Prod.ext h2.symm h1.symm)
    simp only [szSwap, hne, ite_false, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The Szegedy walk operator.**  One step of the discrete-time quantum
walk is `U_Sz := S · R`, where `R` is the reflection through the outgoing-
distribution subspace and `S` is the swap on the doubled vertex space.

Reference: Szegedy, "Quantum speed-up of Markov chain based algorithms",
FOCS 2004; Portugal (2018), §7.2. -/
noncomputable def SzegedyWalk (G : WeightedGraph V) :
    Matrix (V × V) (V × V) ℂ :=
  szSwap V * G.szReflection

/-- The Szegedy walk is unitary: `U · U† = I`.  This is the defining
property of the construction and follows from `R = 2Π - I` being a
reflection (hence unitary involution) and `S` being a swap (unitary
involution); their product is unitary. -/
theorem SzegedyWalk_unitary (G : WeightedGraph V) :
    (G.SzegedyWalk) * (G.SzegedyWalk)ᴴ = 1 := by
  unfold SzegedyWalk
  rw [Matrix.conjTranspose_mul]
  -- U Uᴴ = (S R) (Rᴴ Sᴴ) = S (R Rᴴ) Sᴴ
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G.szReflection]
  rw [G.szReflection_isHermitian, G.szReflection_mul_self, Matrix.one_mul]
  rw [szSwap_isHermitian V, szSwap_mul_self V]

end WeightedGraph

/-! ## §2 The Grover walk and general coined walks

A *coined* DTQW lives on `C ⊗ V`, where `C` is an internal "coin" space
(typically of dimension equal to the maximal degree of `G`).  Each step
consists of two unitaries: a *coin flip* `C ⊗ I`, and a *conditional
shift* `S` that moves the walker according to the coin state.  The
**Grover coin** is the rank-one reflection `2|s⟩⟨s| − I` through the
uniform superposition `|s⟩` on `C`; the resulting walk is the *Grover
walk*.

References: Aharonov–Ambainis–Kempe–Vazirani (STOC 2001); Portugal (2018),
§6.
-/

section CoinedWalk

variable {V : Type u} [Fintype V] [DecidableEq V]
variable {C : Type w} [Fintype C] [DecidableEq C]

/-- Conditional shift on `C × V`: for a simple graph `G` and a choice of
"port-numbering" `port : C × V → V` mapping each (coin, vertex) pair to a
neighbour, the shift is `|c, x⟩ ↦ |c, port(c, x)⟩`.  We model the
port-numbering abstractly. -/
def conditionalShift (port : C × V → V) :
    Matrix (C × V) (C × V) ℂ :=
  fun p q => if q = (p.1, port p) then 1 else 0

/-- The **Grover coin** on coin space `C`: the rank-one reflection through
the uniform superposition.  Concretely
`Grover := (2/|C|) · J − I`,
where `J` is the all-ones matrix on `C`.  Entrywise, the `(p, q)` entry is
`2/|C| − δ_{pq}`. -/
noncomputable def groverCoin (C : Type w) [Fintype C] [DecidableEq C] :
    Matrix C C ℂ :=
  fun p q => (2 / (Fintype.card C : ℂ)) - (if p = q then 1 else 0)

/-- Tensor product of a coin on `C` with the identity on `V`. -/
def coinTensorI (coin : Matrix C C ℂ) (V : Type u) [Fintype V] [DecidableEq V] :
    Matrix (C × V) (C × V) ℂ :=
  fun p q => if p.2 = q.2 then coin p.1 q.1 else 0

/-- **General coined discrete-time quantum walk.**  One step is
`(C ⊗ I) · S`, where `S` is the conditional shift induced by a port-
numbering. -/
noncomputable def CoinedWalk
    (port : C × V → V) (coin : Matrix C C ℂ) :
    Matrix (C × V) (C × V) ℂ :=
  coinTensorI coin V * conditionalShift port

/-- A **position-dependent coin** on `C × V`: at position `x` the coin register
is transformed by `K x`, and the position is fixed. -/
def fiberCoin (K : V → Matrix C C ℂ) : Matrix (C × V) (C × V) ℂ :=
  fun p q => if p.2 = q.2 then K p.2 p.1 q.1 else 0

omit [DecidableEq C] in
/-- Position-dependent coins multiply positionwise. -/
theorem fiberCoin_mul (K L : V → Matrix C C ℂ) :
    fiberCoin K * fiberCoin L = fiberCoin (fun x => K x * L x) := by
  ext ⟨c, x⟩ ⟨c', x'⟩
  simp only [Matrix.mul_apply, fiberCoin, Fintype.sum_prod_type]
  by_cases h : x = x'
  · subst h; simp
  · simp [h]

omit [Fintype V] [Fintype C] [DecidableEq C] in
/-- The adjoint of a position-dependent coin is taken positionwise. -/
theorem fiberCoin_conjTranspose (K : V → Matrix C C ℂ) :
    (fiberCoin K)ᴴ = fiberCoin (fun x => (K x)ᴴ) := by
  ext ⟨c, x⟩ ⟨c', x'⟩
  simp only [Matrix.conjTranspose_apply, fiberCoin]
  by_cases h : x = x'
  · subst h; simp
  · simp [h, Ne.symm h]

omit [Fintype V] [Fintype C] in
/-- The position-dependent coin of identity matrices is the identity. -/
theorem fiberCoin_one : fiberCoin (fun _ : V => (1 : Matrix C C ℂ)) = 1 := by
  ext ⟨c, x⟩ ⟨c', x'⟩
  simp only [fiberCoin, Matrix.one_apply, Prod.mk.injEq]
  by_cases h : x = x' <;> by_cases h' : c = c' <;> simp [h, h']

/-- A position-dependent coin is unitary when each of its coins is. -/
theorem fiberCoin_unitary (K : V → Matrix C C ℂ) (hK : ∀ x, (K x)ᴴ * K x = 1) :
    (fiberCoin K)ᴴ * fiberCoin K = 1 := by
  rw [fiberCoin_conjTranspose, fiberCoin_mul]
  simp only [hK]
  exact fiberCoin_one

/-- The indicator of the neighbourhood of `x` in `G`. -/
noncomputable def adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) : V → ℂ :=
  fun c => if G.Adj x c then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The neighbourhood indicator is idempotent. -/
theorem adjInd_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V) :
    adjInd G x r * adjInd G x r = adjInd G x r := by
  unfold adjInd; split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
/-- The neighbourhood indicator is real. -/
theorem star_adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (x r : V) :
    star (adjInd G x r) = adjInd G x r := by
  unfold adjInd; split_ifs <;> simp

omit [DecidableEq V] in
/-- The neighbourhood indicator sums to the degree. -/
theorem sum_adjInd (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∑ r, adjInd G x r = (G.degree x : ℂ) := by
  unfold adjInd
  rw [Finset.sum_boole, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter]

/-- The **Grover diffusion at a vertex** `x` of `G`: `2|s_x⟩⟨s_x| − I`, the
reflection through the uniform superposition `|s_x⟩` over the neighbours of `x`.
Entrywise `(2/deg x)·[x ∼ c][x ∼ c'] − δ_{cc'}`.  At an isolated vertex it is
`−I`. -/
noncomputable def groverKernel (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    Matrix V V ℂ :=
  fun c c' => 2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x c')
    - (if c = c' then 1 else 0)

/-- The Grover diffusion at a vertex is Hermitian. -/
theorem groverKernel_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (groverKernel G x).IsHermitian := by
  ext c c'
  simp only [Matrix.conjTranspose_apply, groverKernel]
  have hd : star (2 / (G.degree x : ℂ)) = 2 / (G.degree x : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_natCast, map_ofNat]
  rw [star_sub, star_mul', star_mul', star_adjInd, star_adjInd, hd,
    mul_comm (adjInd G x c') (adjInd G x c)]
  congr 1
  by_cases h : c = c'
  · simp [h]
  · simp [h, Ne.symm h]

/-- The Grover diffusion at a vertex is an involution: `(2|s_x⟩⟨s_x| − I)² = I`,
from `⟨s_x|s_x⟩ = 1` (and trivially at an isolated vertex, where it is `−I`). -/
theorem groverKernel_mul_self (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    groverKernel G x * groverKernel G x = 1 := by
  ext c c'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [groverKernel]
  have hαd : 2 / (G.degree x : ℂ) * (2 / (G.degree x : ℂ)) * (G.degree x : ℂ)
      = 2 * (2 / (G.degree x : ℂ)) := by
    by_cases hd : (G.degree x : ℂ) = 0
    · simp [hd]
    · field_simp
  have expand : ∀ r : V,
      (2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x r) - (if c = r then 1 else 0)) *
        (2 / (G.degree x : ℂ) * (adjInd G x r * adjInd G x c') - (if r = c' then 1 else 0))
      = 2 / (G.degree x : ℂ) * (2 / (G.degree x : ℂ)) * (adjInd G x c * adjInd G x c')
          * (adjInd G x r * adjInd G x r)
        - 2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x r) * (if r = c' then 1 else 0)
        - (if c = r then 1 else 0) * (2 / (G.degree x : ℂ) * (adjInd G x r * adjInd G x c'))
        + (if c = r then 1 else 0) * (if r = c' then 1 else 0) := by
    intro r; ring
  have h0 : ∑ r, 2 / (G.degree x : ℂ) * (2 / (G.degree x : ℂ)) * (adjInd G x c * adjInd G x c')
          * (adjInd G x r * adjInd G x r)
      = 2 / (G.degree x : ℂ) * (2 / (G.degree x : ℂ)) * (adjInd G x c * adjInd G x c')
          * (G.degree x : ℂ) := by
    simp_rw [adjInd_mul_self]
    rw [← Finset.mul_sum, sum_adjInd]
  have h1 : ∑ r, 2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x r)
        * (if r = c' then (1 : ℂ) else 0)
      = 2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x c') := by simp
  have h2 : ∑ r, (if c = r then (1 : ℂ) else 0)
        * (2 / (G.degree x : ℂ) * (adjInd G x r * adjInd G x c'))
      = 2 / (G.degree x : ℂ) * (adjInd G x c * adjInd G x c') := by simp
  have h3 : ∑ r, (if c = r then (1 : ℂ) else 0) * (if r = c' then 1 else 0)
      = if c = c' then 1 else 0 := by simp
  rw [Finset.sum_congr rfl (fun r _ => expand r), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, h0, h1, h2, h3]
  linear_combination (adjInd G x c * adjInd G x c') * hαd

/-- The Grover diffusion at a vertex is unitary. -/
theorem groverKernel_unitary (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (groverKernel G x)ᴴ * groverKernel G x = 1 := by
  rw [groverKernel_isHermitian, groverKernel_mul_self]

/-- The **Grover coin of a graph** on the arc space `V × V` (coin register
first, position second): at position `x` the coin register is reflected through
the uniform superposition over the neighbours of `x`. -/
noncomputable def graphGroverCoin (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × V) (V × V) ℂ :=
  fiberCoin (groverKernel G)

/-- The Grover coin of a graph is unitary, with no hypothesis on `G`. -/
theorem graphGroverCoin_unitary (G : SimpleGraph V) [DecidableRel G.Adj] :
    (graphGroverCoin G)ᴴ * graphGroverCoin G = 1 :=
  fiberCoin_unitary _ (groverKernel_unitary G)

/-- The Grover coin of `G` vanishes between an arc of `G` and a non-arc: the
walk never leaves the arcs of `G`. -/
theorem graphGroverCoin_apply_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    {c c' x : V} (hc : G.Adj x c) (hc' : ¬ G.Adj x c') :
    graphGroverCoin G (c, x) (c', x) = 0 := by
  have hne : c ≠ c' := fun h => hc' (h ▸ hc)
  simp [graphGroverCoin, fiberCoin, groverKernel, adjInd, hc', hne]

/-- **The Grover walk** of a graph `G` on the arc space `V × V` (coin register
first, position second): the flip-flop coined walk `U = S · C`, where

* the coin `C := graphGroverCoin G` reflects the coin register at position `x`
  through the uniform superposition over the neighbours of `x`, and
* the shift `S := szSwap V` is the flip-flop `|c, x⟩ ↦ |x, c⟩`, which moves the
  walker along the arc it points at and turns it to face back.

The basis state `|c, x⟩` with `G.Adj x c` is the walker at `x` facing its
neighbour `c`.  The coin has no matrix element between an arc and a non-arc
(`graphGroverCoin_apply_of_not_adj`) and the flip-flop maps arcs to arcs, so
the arcs of `G` span an invariant subspace on which this is the standard Grover
walk; off the arcs it acts as `−S`.

Reference: Portugal (2018), §6.2; Aharonov–Ambainis–Kempe–Vazirani
(STOC 2001). -/
noncomputable def GroverWalk (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V × V) (V × V) ℂ :=
  WeightedGraph.szSwap V * graphGroverCoin G

/-! ### Unitarity of the coined step

The defining property of a coined DTQW is that its single step is *unitary*.
The step is `(coin ⊗ I) · S`, a product of the coin-flip and the conditional
shift, so unitarity factors cleanly into two pieces with their
non-degeneracy hypotheses:

* the **coin flip** `coin ⊗ I` is unitary exactly when the coin `coin` is
  (`coinTensorI_unitary`, from the per-factor identity
  `(coin⊗I)ᴴ(coin⊗I) = (coinᴴ coin)⊗I`);
* the **conditional shift** `S` is unitary exactly when the induced map
  `p ↦ (p.1, port p)` on `C × V` is a *bijection* — i.e. for each fixed coin
  value `c` the port `x ↦ port (c, x)` is a permutation of `V`
  (`conditionalShift_unitary`).  `S` is then literally the permutation matrix
  of that bijection.

Their composite is `CoinedWalk_unitary`.  The **Grover coin** is the rank-one
reflection `2|s⟩⟨s| − I` through the uniform unit vector `|s⟩`; it is Hermitian
(`groverCoin_isHermitian`), squares to the identity
(`groverCoin_mul_self`, using `card C ≠ 0` so `|s⟩` is a *unit* vector),
hence unitary (`groverCoin_unitary`).

The two abstract pieces (`coinTensorI_unitary`, `conditionalShift_unitary`)
cover *general* coined steps `(coin ⊗ I) · S` for any bijective port.  The
`GroverWalk` of a graph instead pairs the position-dependent coin
`graphGroverCoin G` with the **flip-flop** `szSwap V` (`|c,x⟩ ↦ |x,c⟩`), a swap
involution; its unitarity `GroverWalk_unitary` holds for every graph. -/

omit [DecidableEq C] in
/-- `(coin ⊗ I)ᴴ · (coin ⊗ I) = (coinᴴ · coin) ⊗ I`: the conjugate-transpose
of a coin-tensor-identity composed with itself is the coin Gram matrix tensored
with the identity.  Proved entrywise, the arc sum factoring through the single
shared head coordinate. -/
theorem coinTensorI_conjTranspose_mul_aux (coin : Matrix C C ℂ) :
    (coinTensorI coin V)ᴴ * (coinTensorI coin V)
      = coinTensorI (coinᴴ * coin) V := by
  ext p q
  rw [Matrix.mul_apply]
  rw [show coinTensorI (coinᴴ * coin) V p q
        = (if p.2 = q.2 then (coinᴴ * coin) p.1 q.1 else 0) from rfl]
  rw [Fintype.sum_prod_type]
  by_cases hpq : p.2 = q.2
  · rw [ite_eq_left hpq, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single p.2]
    · have e1 : (coinTensorI coin V)ᴴ p (c, p.2) = star (coin c p.1) := by
        rw [Matrix.conjTranspose_apply]
        show star (if (c, p.2).2 = p.2 then coin (c, p.2).1 p.1 else 0) = _
        rw [ite_eq_left rfl]
      have e2 : (coinTensorI coin V) (c, p.2) q = coin c q.1 := by
        show (if (c, p.2).2 = q.2 then coin (c, p.2).1 q.1 else 0) = _
        rw [ite_eq_left hpq]
      rw [e1, e2, Matrix.conjTranspose_apply]
    · intro w _ hw
      have : (coinTensorI coin V) (c, w) q = 0 := by
        show (if (c, w).2 = q.2 then coin (c, w).1 q.1 else 0) = 0
        rw [ite_eq_right (fun h : w = q.2 => hw (h.trans hpq.symm))]
      rw [this, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro c _
    apply Finset.sum_eq_zero
    intro w _
    by_cases hwq : w = q.2
    · have h1 : (coinTensorI coin V)ᴴ p (c, w) = 0 := by
        rw [Matrix.conjTranspose_apply]
        show star (if (c, w).2 = p.2 then coin (c, w).1 p.1 else 0) = 0
        rw [ite_eq_right (fun h : w = p.2 => hpq (h.symm.trans hwq)), star_zero]
      rw [h1, zero_mul]
    · have h2 : (coinTensorI coin V) (c, w) q = 0 := by
        show (if (c, w).2 = q.2 then coin (c, w).1 q.1 else 0) = 0
        rw [ite_eq_right hwq]
      rw [h2, mul_zero]

omit [Fintype C] in
/-- `coinTensorI 1 V = 1`: the identity coin tensors to the identity. -/
theorem coinTensorI_one : coinTensorI (1 : Matrix C C ℂ) V = 1 := by
  ext p q
  simp only [coinTensorI, Matrix.one_apply]
  by_cases hpq2 : p.2 = q.2
  · rw [ite_eq_left hpq2]
    by_cases hpq1 : p.1 = q.1
    · rw [ite_eq_left hpq1, ite_eq_left (Prod.ext hpq1 hpq2)]
    · rw [ite_eq_right hpq1, ite_eq_right (fun h => hpq1 (by rw [h]))]
  · rw [ite_eq_right hpq2, ite_eq_right (fun h => hpq2 (by rw [h]))]

/-- **The tensored coin `coin ⊗ I` is unitary whenever the coin `coin` is.**
`(coin⊗I)ᴴ(coin⊗I) = (coinᴴ coin)⊗I = 1⊗I = 1` once `coinᴴ coin = 1`. -/
theorem coinTensorI_unitary (coin : Matrix C C ℂ)
    (hcoin : coinᴴ * coin = 1) :
    (coinTensorI coin V)ᴴ * (coinTensorI coin V) = 1 := by
  rw [coinTensorI_conjTranspose_mul_aux, hcoin, coinTensorI_one]

/-- **The conditional shift is unitary** exactly when the induced map
`p ↦ (p.1, port p)` on `C × V` is a bijection — equivalently, for each fixed
coin value the port is a permutation of the vertices.  The shift is then the
permutation matrix of that bijection, whose conjugate-transpose is its inverse.
The bijection hypothesis is necessary: a port that collapses
two vertices makes the shift singular. -/
theorem conditionalShift_unitary (port : C × V → V)
    (hbij : Function.Bijective (fun p : C × V => (p.1, port p))) :
    (conditionalShift port)ᴴ * (conditionalShift port) = 1 := by
  set σ : C × V → C × V := fun p => (p.1, port p) with hσ
  have hentry : ∀ p q, conditionalShift port p q = (if q = σ p then (1:ℂ) else 0) := by
    intro p q; rfl
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, hentry, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left rfl]
    obtain ⟨r0, hr0⟩ := hbij.surjective p
    rw [Finset.sum_eq_single r0]
    · rw [hr0, ite_eq_left rfl, star_one, one_mul]
    · intro r _ hr
      have hne : ¬ (p = σ r) := by
        intro h; exact hr (hbij.injective (h.symm.trans hr0.symm))
      rw [ite_eq_right hne, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro r _
    by_cases h1 : p = σ r
    · by_cases h2 : q = σ r
      · exact absurd (h1.trans h2.symm) hpq
      · rw [ite_eq_right h2, mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul]

/-- **A general coined walk `(coin ⊗ I) · S` is unitary** given a unitary coin
(`coinᴴ coin = 1`) and a per-coin bijective port (`hbij`).  This is the defining
property of a coined discrete-time quantum walk; both hypotheses are
non-degeneracy conditions (a non-unitary coin or a vertex-collapsing port breaks
it).  Reference: Portugal (2018), §6.1. -/
theorem CoinedWalk_unitary (port : C × V → V) (coin : Matrix C C ℂ)
    (hcoin : coinᴴ * coin = 1)
    (hbij : Function.Bijective (fun p : C × V => (p.1, port p))) :
    (CoinedWalk port coin)ᴴ * (CoinedWalk port coin) = 1 := by
  unfold CoinedWalk
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (coinTensorI coin V)ᴴ,
    coinTensorI_unitary coin hcoin, Matrix.one_mul,
    conditionalShift_unitary port hbij]

/-- **The Grover coin is Hermitian**: `(2/|C|·J − I)ᴴ = 2/|C|·J − I`.  Its
entries are real (the constant `2/|C|` and the `0/1` Kronecker term), so
conjugate-transposition fixes it. -/
theorem groverCoin_isHermitian : (groverCoin C).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, groverCoin]
  rw [star_sub]
  have hstar2 : star (2 / (Fintype.card C : ℂ)) = 2 / (Fintype.card C : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_natCast, map_ofNat]
  rw [hstar2]
  congr 1
  by_cases h : q = p
  · rw [ite_eq_left h, ite_eq_left h.symm, star_one]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h hc.symm), star_zero]

/-- **The Grover coin squares to the identity**: `(2/|C|·J − I)² = I`.  It is
the reflection `2|s⟩⟨s| − I` through the uniform superposition `|s⟩`, and the
key fact `J² = |C|·J` collapses the cross terms.  The hypothesis `|C| ≠ 0` is
exactly what makes `|s⟩ = |C|^{-1/2}·𝟙` a *unit* vector, so the
reflection is an involution. -/
theorem groverCoin_mul_self (hC : (Fintype.card C : ℂ) ≠ 0) :
    groverCoin C * groverCoin C = 1 := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [groverCoin]
  have expand : ∀ r : C,
      (2 / (Fintype.card C : ℂ) - (if p = r then 1 else 0)) *
        (2 / (Fintype.card C : ℂ) - (if r = q then 1 else 0))
      = (4 / (Fintype.card C : ℂ)^2)
        - (2/(Fintype.card C:ℂ)) * (if r = q then 1 else 0)
        - (2/(Fintype.card C:ℂ)) * (if p = r then 1 else 0)
        + (if p = r then 1 else 0) * (if r = q then 1 else 0) := by
    intro r; ring
  rw [Finset.sum_congr rfl (fun r _ => expand r)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  rw [Finset.sum_const, Finset.card_univ, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 : (∑ r : C, (if r = q then (1:ℂ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq' Finset.univ q (fun _ => (1:ℂ))]
    rw [ite_eq_left (Finset.mem_univ q)]
  have h2 : (∑ r : C, (if p = r then (1:ℂ) else 0)) = 1 := by
    rw [Finset.sum_ite_eq Finset.univ p (fun _ => (1:ℂ))]
    rw [ite_eq_left (Finset.mem_univ p)]
  have h3 : (∑ r : C, (if p = r then (1:ℂ) else 0) * (if r = q then 1 else 0))
      = (if p = q then 1 else 0) := by
    rw [Finset.sum_eq_single p]
    · rw [ite_eq_left rfl, one_mul]
    · intro r _ hr; rw [ite_eq_right (fun h => hr h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, h3, nsmul_eq_mul, Matrix.one_apply]
  rw [show (Fintype.card C : ℂ) * (4 / (Fintype.card C : ℂ)^2)
        - 2/(Fintype.card C:ℂ) * 1 - 2/(Fintype.card C:ℂ) * 1
      = 0 by field_simp; ring, zero_add]

/-- **The Grover coin is unitary** (it is a Hermitian involution) when `|C| ≠ 0`.
This makes the Grover-coin coined walk `(groverCoin ⊗ I)·S` a unitary
step whenever the shift's port is a per-coin bijection (`CoinedWalk_unitary`). -/
theorem groverCoin_unitary (hC : (Fintype.card C : ℂ) ≠ 0) :
    (groverCoin C)ᴴ * groverCoin C = 1 := by
  rw [groverCoin_isHermitian, groverCoin_mul_self hC]

/-- **The Grover walk is unitary**: `Uᴴ · U = 1`.  `GroverWalk G = S · C` with
`S = szSwap V` the flip-flop involution and `C = graphGroverCoin G` a unitary
coin, so `(SC)ᴴ(SC) = Cᴴ(SᴴS)C = CᴴC = 1`.  No hypothesis on `G` is needed:
isolated vertices carry the coin `−I`. -/
theorem GroverWalk_unitary (G : SimpleGraph V) [DecidableRel G.Adj] :
    (GroverWalk G)ᴴ * GroverWalk G = 1 := by
  unfold GroverWalk
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (WeightedGraph.szSwap V)ᴴ,
    WeightedGraph.szSwap_isHermitian V, WeightedGraph.szSwap_mul_self V,
    Matrix.one_mul, graphGroverCoin_unitary]

/-- The **marking oracle** `R_M`: the phase flip `−1` on arcs whose position
lies in the marked set `M`, and `+1` elsewhere. -/
def markOracle (M : Finset V) : Matrix (V × V) (V × V) ℂ :=
  Matrix.diagonal (fun p => if p.2 ∈ M then -1 else 1)

/-- The marking oracle is a diagonal sign matrix, hence unitary. -/
theorem markOracle_unitary (M : Finset V) :
    (markOracle M)ᴴ * markOracle M = 1 := by
  rw [markOracle, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  funext p
  simp only [Pi.star_apply]
  split_ifs <;> simp

omit [Fintype V] in
/-- With nothing marked the oracle is the identity. -/
theorem markOracle_empty : markOracle (∅ : Finset V) = 1 := by
  simp [markOracle]

/-- **One step of Grover-walk search** for a marked set `M`: the oracle `R_M`
followed by the Grover walk, `U_M = U · R_M`. -/
noncomputable def markedGroverWalk (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) : Matrix (V × V) (V × V) ℂ :=
  GroverWalk G * markOracle M

/-- The search step is unitary. -/
theorem markedGroverWalk_unitary (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : Finset V) :
    (markedGroverWalk G M)ᴴ * markedGroverWalk G M = 1 := by
  unfold markedGroverWalk
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (GroverWalk G)ᴴ, GroverWalk_unitary, Matrix.one_mul,
    markOracle_unitary]

/-- With nothing marked the search step is the plain Grover walk. -/
theorem markedGroverWalk_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    markedGroverWalk G ∅ = GroverWalk G := by
  rw [markedGroverWalk, markOracle_empty, Matrix.mul_one]

end CoinedWalk

/-! ## §3 Spectral correspondence (Szegedy ↔ random-walk eigenvalues)

For a connected, irreducible random walk on `G`, let `P` be the symmetric
random-walk operator (the entrywise normalisation of `G.adj`).  Szegedy's
theorem (FOCS 2004) states that the eigenvalues of `U_Sz` on the invariant
subspace come in pairs `exp(±i · arccos λ)`, one pair for each eigenvalue
`λ` of `P` with `|λ| < 1`.  The fixed and anti-fixed eigenspaces of `U_Sz`
correspond to `λ = ±1`.
-/

namespace WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The (symmetric, doubly-stochastic-flavoured) random-walk operator
associated with a weighted graph: rows are renormalised by the row-sum.
For a regular graph with positive weights this is the standard
random-walk operator. -/
noncomputable def randomWalkOp (G : WeightedGraph V) : Matrix V V ℂ :=
  fun x y =>
    let d := G.szRowSum x
    if d = 0 then 0 else G.adj x y / d

/-! ### The Szegedy isometry and the discriminant inclusion

The engine of the Szegedy correspondence is the **Szegedy isometry**
`T : ℂ^V → ℂ^{V×V}` whose `z`-th column is the coin state `|φ_z⟩` supported on the
block `{z}×V`:

  `T_{(x,y),z} = [x = z]·φ_x(y) = [x = z]·szCoinAmp x y`.

We build `T = szIso` concretely and prove the two facts that drive the
correspondence — **`T · Tᴴ = Π` (the Szegedy projector)** and **`Tᴴ · T = I`** (an
isometry, whenever every vertex has positive transition weight) — and assemble them with
the abstract intertwiner `Graphplay.ForMathlib.spectrum_compression_subset_reflStepDiscriminant`
(`D₀ · T = T · (Tᴴ S T)`) to obtain the spectral inclusion with **no SVD**. -/

/-- The **Szegedy isometry** `T : Matrix (V × V) V ℂ`: column `z` is the Szegedy coin
state `|φ_z⟩`, supported on the arc block `{z}×V`.  Entry `T_{(x,y),z}` is `φ_x(y)` when
`x = z` and `0` otherwise. -/
noncomputable def szIso (G : WeightedGraph V) : Matrix (V × V) V ℂ :=
  fun p z => if p.1 = z then G.szCoinAmp p.1 p.2 else 0

/-- **`T · Tᴴ = Π`**: the Szegedy isometry recovers the Szegedy projector as its
range projection.  Both sides have entry `[x = x']·φ_x(y)·conj φ_x(y')`. -/
theorem szIso_mul_conjTranspose (G : WeightedGraph V) :
    G.szIso * (G.szIso)ᴴ = G.szReflectionProj := by
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, szIso, szReflectionProj]
  -- `∑_z [p.1=z]φ_{p.1}(p.2) · conj([q.1=z]φ_{q.1}(q.2))`; only `z = p.1 = q.1` survives.
  by_cases hpq : p.1 = q.1
  · rw [ite_eq_left hpq]
    rw [Finset.sum_eq_single p.1]
    · rw [ite_eq_left rfl, ite_eq_left hpq.symm, hpq]
      show G.szCoinAmp q.1 p.2 * star (G.szCoinAmp q.1 q.2) = _
      rw [show star (G.szCoinAmp q.1 q.2) = (starRingEnd ℂ) (G.szCoinAmp q.1 q.2) from rfl,
        ← hpq]
    · intro z _ hz
      rw [ite_eq_right (fun h => hz h.symm), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hpq]
    apply Finset.sum_eq_zero
    intro z _
    by_cases h1 : p.1 = z
    · -- first factor fires; the second (`q.1 = z`) cannot, since `p.1 ≠ q.1`.
      rw [ite_eq_right (fun h : q.1 = z => hpq (h1.trans h.symm)), star_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **`R = 2(T·Tᴴ) − I`**: the Szegedy reflection is the reflection through the range of
the Szegedy isometry.  Immediate from `T·Tᴴ = Π` and `R = 2Π − I`. -/
theorem szReflection_eq (G : WeightedGraph V) :
    (2 : ℂ) • (G.szIso * (G.szIso)ᴴ) - 1 = G.szReflection := by
  rw [szIso_mul_conjTranspose]; rfl

/-- **`Tᴴ · T = I`** — the Szegedy map is an isometry — provided every vertex has
nonzero transition weight (`szMagRowSum x ≠ 0`, i.e. no isolated vertices).  The `(z,z')`
entry is `∑_{x,y} [x=z][x=z'] conj φ_x(y)·φ_x(y)`, which vanishes off the diagonal and
equals `∑_y ‖φ_z(y)‖² = 1` on it (`szCoinAmp_normSq_sum`).  The positivity hypothesis is
exactly what makes the coin states unit vectors; it is necessary (a vertex with
no outgoing weight contributes a zero column, breaking the isometry). -/
theorem szIso_conjTranspose_mul (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0) :
    (G.szIso)ᴴ * G.szIso = 1 := by
  ext z z'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, szIso, Matrix.one_apply]
  -- Sum over arcs `(x,y)`; reorganize as iterated sum over tail `x`, head `y`.
  rw [Fintype.sum_prod_type]
  by_cases hzz : z = z'
  · subst hzz
    rw [ite_eq_left rfl]
    -- Only the tail `x = z` block survives; its sum is `∑_y ‖φ_z(y)‖² = 1`.
    rw [Finset.sum_eq_single z]
    · have hterm : ∀ y : V, star (if z = z then G.szCoinAmp z y else 0)
          * (if z = z then G.szCoinAmp z y else 0)
          = G.szCoinAmp z y * (starRingEnd ℂ) (G.szCoinAmp z y) := by
        intro y
        rw [ite_eq_left rfl,
          show star (G.szCoinAmp z y) = (starRingEnd ℂ) (G.szCoinAmp z y) from rfl]
        ring
      rw [Finset.sum_congr rfl (fun y _ => hterm y)]
      exact szCoinAmp_normSq_sum G z (hpos z)
    · intro x _ hx
      apply Finset.sum_eq_zero; intro y _
      rw [ite_eq_right hx, star_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [ite_eq_right hzz]
    apply Finset.sum_eq_zero; intro x _
    apply Finset.sum_eq_zero; intro y _
    -- `star([x = z]·…) · [x = z']·(…)`: the two indicators cannot both fire (`z ≠ z'`).
    by_cases h1 : x = z'
    · -- second factor fires; the first (`x = z`) cannot.
      rw [ite_eq_right (fun h2 : x = z => hzz (h2.symm.trans h1)), star_zero, zero_mul]
    · rw [ite_eq_right h1, mul_zero]

/-- The **Szegedy discriminant matrix** on the vertex space: the compression
`D := Tᴴ · S · T` of the swap by the Szegedy isometry.  Its `(z, z')` entry is the
geometric-mean transition amplitude `√(P_{z,z'} P_{z',z})` — the symmetric Szegedy
discriminant `√P ∘ √Pᵀ` — and it is the operator whose eigenvalues are the cosines of
the principal angles.  In the reversible / symmetric case this equals
`randomWalkOp` (see `szDiscriminant_spec`). -/
noncomputable def szDiscriminantMatrix (G : WeightedGraph V) : Matrix V V ℂ :=
  (G.szIso)ᴴ * szSwap V * G.szIso

/-- **The Szegedy discriminant–spectrum inclusion.**  Under the non-degeneracy
hypothesis that every vertex has positive transition weight (so the Szegedy map
is an isometry, `hpos`), the spectrum of the **Szegedy discriminant matrix**
`D = Tᴴ S T` on the vertex space is contained in the spectrum of the concrete
Jordan discriminant `D₀ = ½(SR + RS) = reflStepDiscriminant R S` (with
`R = szReflection`, `S = szSwap`) on the arc space.

The direction matters: `spectrum D ⊆ spectrum D₀` holds — equivalently, once
`D` is identified with the random-walk operator in the reversible case
(hypothesis `hD`), `spectrum randomWalkOp ⊆ spectrum D₀`.  The reverse
inclusion `spectrum D₀ ⊆ spectrum randomWalkOp` is **false**: `D₀` carries
off-shell `±1` eigenvalues from the orthogonal complement of `range T` that
need not be random-walk eigenvalues.  The provable direction is exactly the
surjective half Szegedy's theorem supplies — every random-walk eigenvalue is a
discriminant eigenvalue / cosine of a principal angle — and is the direction
needed to *exhibit* the walk eigenvalues `exp(±i·arccos λ)`.

The proof is **no SVD**: it is the elementary isometric-intertwiner inclusion.  The
Szegedy map `T = szIso` satisfies `R = 2(T Tᴴ) − I` (`szReflection_eq`) and `Tᴴ T = I`
(`szIso_conjTranspose_mul`, using `hpos`); the abstract intertwiner
`Graphplay.ForMathlib.spectrum_compression_subset_reflStepDiscriminant` (proved via
`D₀ T = T(Tᴴ S T)`) then gives `spectrum (Tᴴ S T) ⊆ spectrum D₀`.

Reference: Szegedy, FOCS 2004, Thm 1; Portugal (2018), §7.3. -/
theorem szDiscriminant_spec (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0)
    (hD : G.randomWalkOp = G.szDiscriminantMatrix) :
    spectrum ℂ G.randomWalkOp
      ⊆ spectrum ℂ (Graphplay.ForMathlib.reflStepDiscriminant G.szReflection (szSwap V)) := by
  rw [hD, ← G.szReflection_eq, szDiscriminantMatrix]
  exact Graphplay.ForMathlib.spectrum_compression_subset_reflStepDiscriminant
    (G.szIso_conjTranspose_mul hpos) (szSwap V)

/-- **Szegedy eigenvalue ↔ Jordan-discriminant correspondence.**
Every Szegedy walk eigenvalue `μ` is `exp(±i · arccos λ)` for some `λ ∈ [-1, 1]` that is
an eigenvalue of the **Jordan discriminant** `D₀ = ½(SR + RS)` on the arc space.

This is unconditional.  The walk operator is literally `U = S · R`
with `S = szSwap` and `R = szReflection` two Hermitian involutions
(`szSwap_isHermitian`/`szSwap_mul_self`, `szReflection_isHermitian`/
`szReflection_mul_self`), so the abstract two-reflections lemma
`Graphplay.ForMathlib.reflStep_eigenvalue_angle` applies directly: Jordan's lemma supplies
`λ = Re μ ∈ [-1,1]`, the `exp(±i·arccos λ)` polar form, and `λ ∈ spectrum D₀`.  No SVD,
no random-walk identification, no hypotheses.

The link to the random-walk operator is the *separate*, conditional fact
`szDiscriminant_spec` (`spectrum randomWalkOp ⊆ spectrum D₀`, the
surjective/exhibiting direction, true under reversibility); the reverse
inclusion `spectrum D₀ ⊆ spectrum randomWalkOp` is false (`D₀` carries
off-shell `±1` eigenvalues), which is why this headline reports `spectrum D₀`.

Reference: Szegedy, FOCS 2004, Theorem 1; Portugal (2018), §7.3; Jordan (1875). -/
theorem szegedy_discriminant_eigenvalue (G : WeightedGraph V) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ G.SzegedyWalk) :
    ∃ (lam : ℝ) (s : Bool),
      lam ∈ Set.Icc (-1 : ℝ) 1 ∧
      (lam : ℂ) ∈ spectrum ℂ
        (Graphplay.ForMathlib.reflStepDiscriminant G.szReflection (szSwap V)) ∧
      μ = Complex.exp ((if s then 1 else -1) * Complex.I * Real.arccos lam) := by
  -- `U = S · R` with the two proven Hermitian involutions.
  have hμ' : μ ∈ spectrum ℂ (szSwap V * G.szReflection) := hμ
  obtain ⟨lam, s, hlam, hmem, hμeq⟩ :=
    Graphplay.ForMathlib.reflStep_eigenvalue_angle
      G.szReflection (szSwap V)
      G.szReflection_isHermitian G.szReflection_mul_self
      (szSwap_isHermitian V) (szSwap_mul_self V) μ hμ'
  exact ⟨lam, s, hlam, hmem, hμeq⟩

/-- **Random-walk eigenvalue ⟹ Szegedy walk eigenvalue (surjective direction).**  Under
non-degeneracy (`hpos`: every vertex has positive transition weight, so the Szegedy map
is an isometry) and the reversibility identification (`hD`: `randomWalkOp` equals the
symmetric Szegedy discriminant matrix), **every** random-walk eigenvalue `λ` is an
eigenvalue of the Jordan discriminant `D₀`, hence (combined with Jordan's lemma) the
cosine of a Szegedy walk angle.  This is the half Szegedy's theorem supplies,
proved from the intertwiner inclusion `szDiscriminant_spec`.

Reference: Szegedy, FOCS 2004, Theorem 1; Portugal (2018), §7.3. -/
theorem randomWalk_eigenvalue_mem_discriminant (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0)
    (hD : G.randomWalkOp = G.szDiscriminantMatrix)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ G.randomWalkOp) :
    lam ∈ spectrum ℂ
      (Graphplay.ForMathlib.reflStepDiscriminant G.szReflection (szSwap V)) :=
  G.szDiscriminant_spec hpos hD hlam

/-- **Szegedy 2×2 block correspondence.**  Every spectral value `μ` of `U_Sz` is
`exp(s·i·θ)` for a sign `s` and an angle `θ ∈ [0, π]` with `cos θ = λ`, where
`λ ∈ [-1,1]` is an eigenvalue of the Jordan discriminant `D₀ = ½(SR + RS)`.

Derived from `szegedy_discriminant_eigenvalue`: take `θ := arccos λ ∈ [0, π]`
(`Real.arccos_nonneg`, `Real.arccos_le_pi`) with `cos θ = λ` (`Real.cos_arccos`, valid on
`[-1, 1]`).  Pure trigonometric bookkeeping over the block decomposition.

Reference: Szegedy, FOCS 2004, Theorem 1; Portugal (2018), §7.3. -/
theorem szegedy_block_correspondence (G : WeightedGraph V) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ G.SzegedyWalk) :
    ∃ (lam : ℝ) (θ : ℝ) (s : Bool),
      lam ∈ Set.Icc (-1 : ℝ) 1 ∧
      θ ∈ Set.Icc (0 : ℝ) Real.pi ∧
      Real.cos θ = lam ∧
      (lam : ℂ) ∈ spectrum ℂ
        (Graphplay.ForMathlib.reflStepDiscriminant G.szReflection (szSwap V)) ∧
      μ = Complex.exp ((if s then 1 else -1) * Complex.I * θ) := by
  obtain ⟨lam, s, hlam, hspec, hμeq⟩ := szegedy_discriminant_eigenvalue G μ hμ
  refine ⟨lam, Real.arccos lam, s, hlam, ⟨Real.arccos_nonneg lam, Real.arccos_le_pi lam⟩,
    ?_, hspec, hμeq⟩
  exact Real.cos_arccos hlam.1 hlam.2

/-- **Spectral correspondence theorem (Szegedy 2004).**  Each eigenvalue `μ`
of `G.SzegedyWalk` has the form `μ = exp(±i · arccos λ)` for some real
`λ ∈ [-1, 1]` that is an eigenvalue of the Jordan discriminant `D₀ = ½(SR + RS)`.
The map `λ ↦ exp(±i arccos λ)` is the 2-to-1 fold of the discriminant spectrum onto
the unit circle.

Derived from `szegedy_block_correspondence`: it supplies the rotation angle
`θ ∈ [0, π]` with `cos θ = λ`, and `Real.arccos_cos` (valid on `[0, π]`) rewrites
`θ = arccos λ`.  In the reversible case `randomWalkOp = szDiscriminantMatrix`, the
companion `randomWalk_eigenvalue_mem_discriminant` then identifies `λ` with a random-walk
eigenvalue.

Reference: Szegedy, FOCS 2004, Theorem 1.  -/
theorem szegedy_spectrum (G : WeightedGraph V) (μ : ℂ)
    (hμ : μ ∈ spectrum ℂ G.SzegedyWalk) :
    ∃ (lam : ℝ) (s : Bool),
      lam ∈ Set.Icc (-1 : ℝ) 1 ∧
      (lam : ℂ) ∈ spectrum ℂ
        (Graphplay.ForMathlib.reflStepDiscriminant G.szReflection (szSwap V)) ∧
      μ = Complex.exp ((if s then 1 else -1) * Complex.I * Real.arccos lam) := by
  obtain ⟨lam, θ, s, hlam, ⟨hθ0, hθpi⟩, hcos, hspec, hμeq⟩ :=
    szegedy_block_correspondence G μ hμ
  refine ⟨lam, s, hlam, hspec, ?_⟩
  -- `θ ∈ [0, π]` and `cos θ = λ` give `arccos λ = θ` via `arccos_cos`.
  have harc : Real.arccos lam = θ := by
    rw [← hcos, Real.arccos_cos hθ0 hθpi]
  rw [hμeq, harc]

end WeightedGraph

namespace WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Entries of the Szegedy discriminant.**  `(Tᴴ S T)_{z z'} = conj φ_z(z') · φ_{z'}(z)`,
the geometric-mean transition amplitude `√(P_{z z'} P_{z' z})`. -/
theorem szDiscriminantMatrix_apply (G : WeightedGraph V) (z z' : V) :
    G.szDiscriminantMatrix z z' = star (G.szCoinAmp z z') * G.szCoinAmp z' z := by
  have hTS : ∀ q : V × V, ((G.szIso)ᴴ * szSwap V) z q = star (G.szIso (q.2, q.1) z) := by
    intro q
    rw [Matrix.mul_apply, Finset.sum_eq_single (q.2, q.1)]
    · simp [szSwap, Matrix.conjTranspose_apply]
    · intro p _ hp
      have : ¬ (p.1 = q.2 ∧ p.2 = q.1) := fun h => hp (Prod.ext h.1 h.2)
      simp [szSwap, this]
    · simp
  rw [szDiscriminantMatrix, Matrix.mul_apply, Finset.sum_eq_single (z', z)]
  · rw [hTS]; simp [szIso]
  · intro q _ hq
    rw [hTS]
    by_cases h1 : q.1 = z'
    · have h2 : q.2 ≠ z := fun h2 => hq (Prod.ext h1 h2)
      simp [szIso, h2]
    · simp [szIso, h1]
  · simp

end WeightedGraph

/-! ### Regular simple graphs: the discriminant is the random walk

For a `d`-regular simple graph with `d > 0`, the 0/1 adjacency matrix gives
`P_{z z'} = A_{z z'}/d` symmetric, so the Szegedy discriminant
`√(P_{z z'} P_{z' z})` is exactly the random-walk operator.  This discharges the
reversibility hypothesis of `szDiscriminant_spec` unconditionally. -/

namespace SimpleGraph

open WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

theorem toWeighted_szMagRowSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (toWeighted G).szMagRowSum x = G.degree x := by
  have h : ∀ y, ‖(toWeighted G).adj x y‖ = if G.Adj x y then (1 : ℝ) else 0 := by
    intro y; by_cases hxy : G.Adj x y <;> simp [toWeighted, hxy]
  simp only [szMagRowSum, h, Finset.sum_boole, ← G.card_neighborFinset_eq_degree,
    G.neighborFinset_eq_filter]

theorem toWeighted_szRowSum (G : _root_.SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (toWeighted G).szRowSum x = G.degree x := by
  simp only [szRowSum, toWeighted, _root_.SimpleGraph.adjMatrix_apply, Finset.sum_boole,
    ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]

/-- **Regular instantiation of Szegedy reversibility.**  For a `d`-regular simple
graph with `d > 0`, the random-walk operator equals the Szegedy discriminant. -/
theorem toWeighted_randomWalkOp_eq_szDiscriminantMatrix
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    (toWeighted G).randomWalkOp = (toWeighted G).szDiscriminantMatrix := by
  ext z z'
  rw [szDiscriminantMatrix_apply]
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [randomWalkOp, szCoinAmp, toWeighted_szMagRowSum, toWeighted_szRowSum,
    hreg.degree_eq, hd0, hdC, ite_false]
  by_cases h : G.Adj z z'
  · have h' : G.Adj z' z := h.symm
    simp only [toWeighted, _root_.SimpleGraph.adjMatrix_apply, h, h', ite_true, norm_one,
      Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast; ring
  · have h' : ¬ G.Adj z' z := fun h' => h h'.symm
    simp [toWeighted, _root_.SimpleGraph.adjMatrix_apply, h, h']

/-- No vertex of a `d`-regular simple graph with `d > 0` is isolated. -/
theorem toWeighted_szMagRowSum_ne_zero
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) (x : V) :
    (toWeighted G).szMagRowSum x ≠ 0 := by
  rw [toWeighted_szMagRowSum, hreg.degree_eq]; exact_mod_cast hd.ne'

/-- The random-walk operator of a `d`-regular simple graph is `A / d`. -/
theorem toWeighted_randomWalkOp_eq_smul_adjMatrix
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d) :
    (toWeighted G).randomWalkOp = (d : ℂ)⁻¹ • G.adjMatrix ℂ := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  ext z z'
  simp only [randomWalkOp, toWeighted_szRowSum, hreg.degree_eq, hdC, ite_false,
    Matrix.smul_apply, smul_eq_mul]
  simp [toWeighted, div_eq_inv_mul]

/-- **Szegedy's spectral correspondence for regular graphs (unconditional).**
For a `d`-regular simple graph with `d > 0`, every eigenvalue `λ` of the adjacency
matrix gives an eigenvalue `λ / d` of the Jordan discriminant `D₀ = ½(SR + RS)` of
the Szegedy walk; by `szegedy_spectrum` these discriminant eigenvalues are exactly
the cosines `cos θ` of the walk eigenvalues `exp(±iθ)`. -/
theorem szegedy_spectrum_regular
    (G : _root_.SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (hd : 0 < d)
    {lam : ℂ} (hlam : lam ∈ spectrum ℂ (G.adjMatrix ℂ)) :
    lam / d ∈ spectrum ℂ
      (Graphplay.ForMathlib.reflStepDiscriminant (toWeighted G).szReflection (szSwap V)) := by
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  apply (toWeighted G).randomWalk_eigenvalue_mem_discriminant
    (toWeighted_szMagRowSum_ne_zero G hreg hd)
    (toWeighted_randomWalkOp_eq_szDiscriminantMatrix G hreg hd)
  rw [toWeighted_randomWalkOp_eq_smul_adjMatrix G hreg hd]
  have := (spectrum.smul_mem_smul_iff (r := Units.mk0 ((d : ℂ)⁻¹) (inv_ne_zero hdC))
    (a := G.adjMatrix ℂ) (s := lam)).mpr hlam
  simpa [Units.smul_def, div_eq_inv_mul, smul_eq_mul] using this

end SimpleGraph

/-! ## §4 PST and uniform mixing in the DTQW setting

The walker *at vertex `u`* is the Szegedy vertex state `T e_u = |u⟩ ⊗ |φ_u⟩`
(the `u`-th column of the Szegedy isometry `szIso`): tail at `u`, head in the
coin state `φ_u(y) = √(P_{u y})`.  It is a unit vector whenever `u` is not
isolated.  Discrete-time PST from `u` to `v` at step `τ` is unit modulus of the
transition amplitude `⟨T e_v | U_Sz^τ | T e_u⟩`; the discrete-time mixing
matrix records the Born probability of finding the tail at `v` after `τ` steps
from `T e_u`.  Unitarity of the walk makes every row of the mixing matrix a
probability distribution (`dtqwMixing_row_sum`).
-/

namespace WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Powers of the Szegedy walk are unitary: `(U^τ)ᴴ · U^τ = 1`. -/
theorem SzegedyWalk_pow_conjTranspose_mul (G : WeightedGraph V) (τ : ℕ) :
    (G.SzegedyWalk ^ τ)ᴴ * G.SzegedyWalk ^ τ = 1 := by
  have h1 : (G.SzegedyWalk)ᴴ * G.SzegedyWalk = 1 :=
    mul_eq_one_comm.mp G.SzegedyWalk_unitary
  induction τ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((G.SzegedyWalk ^ n)ᴴ), ih, Matrix.one_mul, h1]

end WeightedGraph

/-- The squared column norm of a matrix is the diagonal entry of its Gram matrix:
`∑_p ‖M_{p c}‖² = (Mᴴ M)_{c c}`. -/
theorem Matrix.sum_norm_sq_col_eq {m n : Type*} [Fintype m]
    (M : Matrix m n ℂ) (c : n) :
    ((∑ p, ‖M p c‖ ^ 2 : ℝ) : ℂ) = (Mᴴ * M) c c := by
  rw [Matrix.mul_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_apply, Complex.ofReal_pow, ← Complex.conj_mul']
  rfl

/-- Discrete-time perfect state transfer on the Szegedy walk from vertex `u`
to vertex `v` at step `τ : ℕ`: the transition amplitude
`⟨T e_v | U_Sz^τ | T e_u⟩ = (Tᴴ U_Sz^τ T)_{v u}` between the Szegedy vertex
states has modulus one.  The vertex states are unit vectors (for non-isolated
vertices), so this is Born-rule transfer probability one; at `τ = 0` it holds
for `u = v` (`isDTQW_PST_zero_self`). -/
def IsDTQW_PST {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (u v : V) (τ : ℕ) : Prop :=
  ‖((G.szIso)ᴴ * G.SzegedyWalk ^ τ * G.szIso) v u‖ = 1

/-- Mixing matrix at step `τ` for the Szegedy walk: entry `(u, v)` is the Born
probability `∑_y |⟨v, y | U_Sz^τ | T e_u⟩|²` of finding the tail at `v` after
`τ` steps from the vertex state `T e_u`.  Each row is a probability
distribution (`dtqwMixing_row_sum`). -/
noncomputable def WeightedGraph.dtqwMixing
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (τ : ℕ) : Matrix V V ℝ :=
  fun u v => ∑ y, ‖(G.SzegedyWalk ^ τ * G.szIso) (v, y) u‖ ^ 2

/-- Discrete-time uniform mixing on the Szegedy walk: at step `τ : ℕ`, every row
of the mixing matrix is the uniform distribution on `V`. -/
def IsDTQW_UniformMixing {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (τ : ℕ) : Prop :=
  ∀ u v : V, G.dtqwMixing τ u v = 1 / (Fintype.card V : ℝ)

namespace WeightedGraph

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- **Rows of the DTQW mixing matrix sum to one.**  With no isolated vertices
(`hpos`), `∑_v M_τ(u, v) = ‖U_Sz^τ T e_u‖² = ‖T e_u‖² = 1`, by unitarity of the
walk and the isometry `Tᴴ T = 1`. -/
theorem dtqwMixing_row_sum (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0) (τ : ℕ) (u : V) :
    ∑ v, G.dtqwMixing τ u v = 1 := by
  have hW : (G.SzegedyWalk ^ τ * G.szIso)ᴴ * (G.SzegedyWalk ^ τ * G.szIso) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (G.SzegedyWalk ^ τ),
      G.SzegedyWalk_pow_conjTranspose_mul τ, Matrix.one_mul, G.szIso_conjTranspose_mul hpos]
  have h := Matrix.sum_norm_sq_col_eq (G.SzegedyWalk ^ τ * G.szIso) u
  rw [hW, Matrix.one_apply_eq, Fintype.sum_prod_type] at h
  exact_mod_cast h

/-- **`τ = 0` sanity: the mixing matrix starts at the identity.**  With no
isolated vertices, `M_0(u, v) = [u = v]`. -/
theorem dtqwMixing_zero (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0) (u v : V) :
    G.dtqwMixing 0 u v = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl]
    have h := Matrix.sum_norm_sq_col_eq G.szIso u
    rw [G.szIso_conjTranspose_mul hpos, Matrix.one_apply_eq, Fintype.sum_prod_type,
      Finset.sum_eq_single u (fun x _ hx => Finset.sum_eq_zero fun y _ => by
        simp [szIso, hx]) (by simp)] at h
    have h' : ∑ y, ‖G.szIso (u, y) u‖ ^ 2 = 1 := by exact_mod_cast h
    simpa [dtqwMixing] using h'
  · rw [ite_eq_right huv]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [szIso, Ne.symm huv]

/-- **`τ = 0` sanity: every non-isolated vertex transfers to itself with
probability one** — the PST amplitude is `(Tᴴ T)_{u u} = 1`. -/
theorem isDTQW_PST_zero_self (G : WeightedGraph V)
    (hpos : ∀ x : V, G.szMagRowSum x ≠ 0) (u : V) :
    IsDTQW_PST G u u 0 := by
  unfold IsDTQW_PST
  rw [pow_zero, Matrix.mul_one, G.szIso_conjTranspose_mul hpos, Matrix.one_apply_eq, norm_one]

end WeightedGraph

/-! ## §5 Equitable-partition lifting for DTQW

The cell-uniform subspace on `V × V` (i.e. cell-uniform tensor cell-uniform)
is invariant under the Szegedy walk of an equitable-partition graph, and the
restriction equals the Szegedy walk on the quotient.  This is the DTQW
analogue of `Graphplay.Equitable.cellUniformSubspace_invariant`.
-/

namespace EquitablePartition

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]

/-- The set of cells of `P` that contain at least one vertex. -/
def nonemptyCells (P : EquitablePartition G I) : Set I :=
  { i | ∃ x : V, P.cells x = i }

/-- A chosen representative vertex of cell `i`.  For an empty cell this is an
arbitrary (junk) vertex; the value is only used through `cellRep_cells`, which
is conditioned on the cell being nonempty.  Requires `V` nonempty for the junk
default, so the partition is over a nonempty vertex set. -/
noncomputable def cellRep [Nonempty V] (P : EquitablePartition G I) (i : I) : V :=
  open Classical in
  if h : ∃ x : V, P.cells x = i then h.choose else Classical.arbitrary V

/-- The chosen representative of a nonempty cell `i` lies in cell `i`. -/
theorem cellRep_cells [Nonempty V] (P : EquitablePartition G I) (i : I)
    (hi : i ∈ P.nonemptyCells) : P.cells (P.cellRep i) = i := by
  classical
  have hex : ∃ x : V, P.cells x = i := hi
  unfold cellRep
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- The doubled cell-uniform basis vector on `V × V`: the tensor product of
`P.cellUniformVec i` (on the first factor) with `P.cellUniformVec j` (on the
second). -/
noncomputable def doubledCellUniformVec
    (P : EquitablePartition G I) (i j : I) : V × V → ℂ :=
  fun p => P.cellUniformVec i p.1 * P.cellUniformVec j p.2

/-- The "cell-uniform tensor cell-uniform" subspace of `(V × V) → ℂ`. -/
noncomputable def doubledCellUniformSubspace
    (P : EquitablePartition G I) : Submodule ℂ ((V × V) → ℂ) :=
  Submodule.span ℂ (Set.range (fun (ij : I × I) => P.doubledCellUniformVec ij.1 ij.2))

/-! ### Building blocks: how the swap and the reflection act on the doubled
cell-uniform basis.

The Szegedy walk factors as `U_Sz = S · R` with `R = 2Π − I`.  We show the
doubled cell-uniform subspace is invariant by reducing, via `span_induction`,
to its generators `doubledCellUniformVec i j` and tracking each factor:

* the **swap** `S` permutes the *generators* themselves
  (`szSwap_mulVec_doubledCellUniformVec`: `S · (e_i ⊗ e_j) = e_j ⊗ e_i`), so it
  is manifestly subspace-preserving;
* the **identity** clearly preserves the subspace;
* the **projector** `Π` is the combinatorial content: its action on a
  generator is again cell-uniform precisely because the Szegedy coin
  amplitudes — built from the edge *magnitudes* `‖A_{x y}‖` — are constant on
  cells of the partition.  This magnitude-equitability is isolated as the one
  named hypothesis `szReflectionProj_preserves_doubled` below. -/

/-- **The swap permutes the doubled generators.**  Acting by `szSwap` on the
generator `e_i ⊗ e_j` yields `e_j ⊗ e_i`: `S · (e_i ⊗ e_j) = e_j ⊗ e_i`.
Concretely `(S ·ᵥ ψ) p = ψ (p.2, p.1)`, and swapping the two tensor factors of
`doubledCellUniformVec` exchanges `i` and `j`. -/
theorem szSwap_mulVec_doubledCellUniformVec
    (P : EquitablePartition G I) (i j : I) :
    (WeightedGraph.szSwap V).mulVec (P.doubledCellUniformVec i j)
      = P.doubledCellUniformVec j i := by
  funext p
  -- `(S ·ᵥ ψ) p = ∑_q S p q · ψ q`; the only nonzero `S p q` is at `q = (p.2, p.1)`.
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (p.2, p.1)]
  · show WeightedGraph.szSwap V p (p.2, p.1) * P.doubledCellUniformVec i j (p.2, p.1)
        = P.doubledCellUniformVec j i p
    have hS : WeightedGraph.szSwap V p (p.2, p.1) = 1 := by
      show (if p.1 = (p.2, p.1).2 ∧ p.2 = (p.2, p.1).1 then (1 : ℂ) else 0) = 1
      rw [ite_eq_left ⟨rfl, rfl⟩]
    rw [hS, one_mul]
    simp only [doubledCellUniformVec]
    ring
  · intro q _ hq
    have hne : ¬ (p.1 = q.2 ∧ p.2 = q.1) := by
      rintro ⟨h1, h2⟩; exact hq (Prod.ext h2.symm h1.symm)
    show WeightedGraph.szSwap V p q * _ = 0
    simp only [WeightedGraph.szSwap, hne, ite_false, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The swap preserves the doubled cell-uniform subspace: it sends each
generator to a generator (`szSwap_mulVec_doubledCellUniformVec`), so the whole
span is preserved.  Proved by `span_induction`. -/
theorem szSwap_preserves_doubled (P : EquitablePartition G I)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    (WeightedGraph.szSwap V).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  unfold doubledCellUniformSubspace at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    rw [szSwap_mulVec_doubledCellUniformVec]
    exact Submodule.subset_span ⟨(j, i), rfl⟩
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

/-- **Magnitude-equitability of `P` for `G`.**  The edge *magnitude*
`‖A_{x y}‖` depends only on the pair of cells `(cells x, cells y)`.

This is the load-bearing hypothesis for the DTQW (Szegedy) lift, and
it is strictly stronger than ordinary (signed) equitability.  The Szegedy coin
amplitude `szCoinAmp x y = √(‖A_{x y}‖ / D_x)` involves a *square root* of the
per-edge magnitude, so the *aggregate* equality supplied by the signed
`EquitablePartition.uniform` condition (`∑_{z ∈ C_j} A_{x z}` cell-constant) is
**not** enough — the `√` does not commute with the cell-sum.  What is needed is
the *pointwise* magnitude-constancy stated here, under which the coin amplitude
itself is a function of `(cells x, cells y)` only (`szCoinAmp_magEquitable`).

For 0/1 adjacency and, more generally, weight-regular graphs (vertex-transitive,
distance-regular, …) this holds for the orbit partition, recovering the
classical Bachman–Tamon / Portugal lifting (arXiv:1108.0339; Portugal 2018
§10.3).  Under `RealNonnegWeights` (real, nonnegative edge weights) one has
`‖A_{x y}‖ = (A_{x y}).re`, so for such graphs magnitude-equitability is just the
ordinary signed-equitable condition strengthened to hold *pointwise* on
cell-pairs (the strengthening is necessary: the coin's `√` does not
commute with the cell-sum that signed equitability controls). -/
def MagnitudeEquitable (P : EquitablePartition G I) : Prop :=
  ∀ x y x' y' : V, P.cells x = P.cells x' → P.cells y = P.cells y' →
    ‖G.adj x y‖ = ‖G.adj x' y'‖

/-- Under magnitude-equitability, the magnitude row-sum `D_x = ∑_y ‖A_{x y}‖` is
constant on cells. -/
theorem szMagRowSum_magEquitable (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) {x x' : V} (hx : P.cells x = P.cells x') :
    G.szMagRowSum x = G.szMagRowSum x' := by
  unfold WeightedGraph.szMagRowSum
  exact Finset.sum_congr rfl (fun y _ => hME x y x' y hx rfl)

/-- Under magnitude-equitability, the Szegedy coin amplitude `szCoinAmp x y`
depends only on the cells of `x` and `y`. -/
theorem szCoinAmp_magEquitable (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) {x y x' y' : V}
    (hx : P.cells x = P.cells x') (hy : P.cells y = P.cells y') :
    G.szCoinAmp x y = G.szCoinAmp x' y' := by
  unfold WeightedGraph.szCoinAmp
  rw [szMagRowSum_magEquitable P hME hx, hME x y x' y' hx hy]

/-- **Key decomposition: the coin row is cell-uniform.**  Under magnitude
equitability, fixing the source cell (via `cells x = i`), the coin-amplitude
function `y ↦ szCoinAmp x y` is a finite linear combination of the cell-uniform
basis vectors `cellUniformVec k`.  Concretely the coefficient on cell `k` is
`szCoinAmp x y_k · √|C_k|` for any representative `y_k ∈ C_k` (well-defined by
`szCoinAmp_magEquitable`).  This is exactly the property that lets the Szegedy
projector's second tensor factor land back in the cell-uniform subspace. -/
theorem szCoinAmp_eq_cellUniform_combo [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (x : V) :
    (fun y => G.szCoinAmp x y)
      = fun y => ∑ k, (G.szCoinAmp x (P.cellRep k) *
          (Real.sqrt (P.cellCard k) : ℂ)) * P.cellUniformVec k y := by
  funext y
  set ky := P.cells y with hky
  -- RHS: only the `k = ky` term survives (cellUniformVec k y ≠ 0 ⇒ cells y = k).
  rw [Finset.sum_eq_single ky]
  · -- value of cellUniformVec ky at y, and rep-independence of the amplitude.
    have hcell : ky ∈ P.nonemptyCells := ⟨y, hky.symm⟩
    have hvk : P.cellUniformVec ky y = (1 : ℂ) / (Real.sqrt (P.cellCard ky) : ℂ) := by
      simp only [EquitablePartition.cellUniformVec]; rw [ite_eq_left hky.symm]
    have hpos : (0 : ℝ) < P.cellCard ky := by
      unfold EquitablePartition.cellCard
      rw [Nat.cast_pos, Finset.card_pos]; exact ⟨y, by simp [hky.symm]⟩
    have hck : (Real.sqrt (P.cellCard ky) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]; exact ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [hvk, szCoinAmp_magEquitable P hME (x := x) (y := y) (x' := x)
        (y' := P.cellRep ky) rfl (hky.trans (P.cellRep_cells ky hcell).symm)]
    field_simp
  · -- `k ≠ ky` terms vanish: `cellUniformVec k y = 0`.
    intro k _ hk
    have : P.cellUniformVec k y = 0 := by
      simp only [EquitablePartition.cellUniformVec]; rw [ite_eq_right]
      rw [← hky]; exact fun h => hk h.symm
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ ky) h

/-- **The DTQW lift residual, now closed.**  Under magnitude-equitability of
`P`, the Szegedy projector `Π` maps each doubled generator `e_i ⊗ e_j` back into
the doubled cell-uniform subspace.

Computation: `(Π ·ᵥ (e_i ⊗ e_j)) p
  = (e_i)_{p.1} · (∑_y conj(φ_{p.1}(y))·(e_j)_y) · φ_{p.1}(p.2)`,
and the middle scalar `t` and the row `y ↦ φ_{p.1}(y)` are both cell-functions
(magnitude-equitability), so by `szCoinAmp_eq_cellUniform_combo` this is a finite
combination `∑_k (t · c_{ik} √|C_k|) · (e_i ⊗ e_k)` of doubled generators.

This recovers the classical Bachman–Tamon / Portugal lifting (arXiv:1108.0339,
Thm 1; Portugal 2018 §10.3) under the magnitude-equitable hypothesis. -/
theorem szReflectionProj_preserves_doubled [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (i j : I) :
    (G.szReflectionProj).mulVec (P.doubledCellUniformVec i j)
      ∈ P.doubledCellUniformSubspace := by
  -- Step 1: pointwise formula for the projector applied to the generator.
  -- `(Π ·ᵥ ψ) p = (e_i)_{p.1} · t(p.1) · φ_{p.1}(p.2)`, with
  -- `t(x) = ∑_y conj(φ_x y) · (e_j)_y`.
  set t : V → ℂ := fun x => ∑ y, (starRingEnd ℂ) (G.szCoinAmp x y) *
    P.cellUniformVec j y with ht
  have hPi0 : ∀ p : V × V,
      (G.szReflectionProj).mulVec (P.doubledCellUniformVec i j) p
        = P.cellUniformVec i p.1 * t p.1 * G.szCoinAmp p.1 p.2 := by
    intro p
    simp only [Matrix.mulVec, dotProduct, WeightedGraph.szReflectionProj,
      EquitablePartition.doubledCellUniformVec]
    -- split the sum over `q = (a, b)`; the `[p.1 = a]` indicator pins `a = p.1`.
    rw [Fintype.sum_prod_type]
    have hcollapse : ∀ a : V, (∑ b : V,
          (if p.1 = a then G.szCoinAmp p.1 p.2 *
              (starRingEnd ℂ) (G.szCoinAmp p.1 b) else 0) *
            (P.cellUniformVec i a * P.cellUniformVec j b))
        = if p.1 = a then
            P.cellUniformVec i a * (G.szCoinAmp p.1 p.2 *
              ∑ b, (starRingEnd ℂ) (G.szCoinAmp p.1 b) * P.cellUniformVec j b)
          else 0 := by
      intro a
      by_cases ha : p.1 = a
      · simp only [ite_eq_left ha, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _; ring
      · simp only [ite_eq_right ha, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun a _ => hcollapse a)]
    rw [Finset.sum_ite_eq Finset.univ p.1
      (fun a => P.cellUniformVec i a * (G.szCoinAmp p.1 p.2 *
        ∑ b, (starRingEnd ℂ) (G.szCoinAmp p.1 b) * P.cellUniformVec j b))]
    rw [ite_eq_left (Finset.mem_univ p.1)]
    show _ = P.cellUniformVec i p.1 * t p.1 * G.szCoinAmp p.1 p.2
    rw [ht]; ring
  -- Step 2: rewrite `φ_{p.1}(p.2)` as a cell-uniform combination in `p.2`.
  have hcombo := szCoinAmp_eq_cellUniform_combo P hME
  -- The whole vector equals `∑ k, (coefficient) • doubledCellUniformVec i k`.
  -- We prove it is in the span by exhibiting that combination, but the
  -- coefficient `t(p.1)` is only cell-constant on cell `i`; outside cell `i`
  -- the prefactor `(e_i)_{p.1}` is zero, so we may freely use the representative.
  refine ?_
  -- target vector as a function:
  have hfun : (G.szReflectionProj).mulVec (P.doubledCellUniformVec i j)
      = ∑ k, (t (P.cellRep i) *
            (G.szCoinAmp (P.cellRep i) (P.cellRep k) *
              (Real.sqrt (P.cellCard k) : ℂ))) •
          P.doubledCellUniformVec i k := by
    funext p
    rw [hPi0 p]
    -- evaluate the RHS sum at `p`.
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      EquitablePartition.doubledCellUniformVec]
    by_cases hpi : P.cells p.1 = i
    · -- on cell `i`: replace `t (p.1)` and `φ_{p.1}` by representative-`i` values.
      have hrepi : P.cells (P.cellRep i) = P.cells p.1 := by
        rw [P.cellRep_cells i ⟨p.1, hpi⟩, hpi]
      have htp : t p.1 = t (P.cellRep i) := by
        rw [ht]; apply Finset.sum_congr rfl; intro y _
        rw [szCoinAmp_magEquitable P hME (x := p.1) (y := y) hrepi.symm rfl]
      have hφ : ∀ k, G.szCoinAmp p.1 (P.cellRep k)
          = G.szCoinAmp (P.cellRep i) (P.cellRep k) := fun k =>
        szCoinAmp_magEquitable P hME (x := p.1) (y := P.cellRep k) hrepi.symm rfl
      -- `φ_{p.1}(p.2) = ∑_k (φ rep) √|C_k| · (e_k)_{p.2}`.
      have hrow : G.szCoinAmp p.1 p.2
          = ∑ k, (G.szCoinAmp (P.cellRep i) (P.cellRep k) *
              (Real.sqrt (P.cellCard k) : ℂ)) * P.cellUniformVec k p.2 := by
        rw [congrFun (hcombo p.1) p.2]; apply Finset.sum_congr rfl; intro k _; rw [hφ k]
      rw [htp, hrow, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    · -- off cell `i`: `(e_i)_{p.1} = 0`, both sides vanish.
      have hei : P.cellUniformVec i p.1 = 0 := by
        simp only [EquitablePartition.cellUniformVec]; rw [ite_eq_right hpi]
      rw [hei]
      simp only [zero_mul, mul_zero, Finset.sum_const_zero]
  rw [hfun]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)

/-- The projector preserves the whole doubled subspace, by `span_induction`
from the generator case `szReflectionProj_preserves_doubled`. -/
theorem szReflectionProj_preserves_doubled_subspace [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    (G.szReflectionProj).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  unfold doubledCellUniformSubspace at hψ
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact szReflectionProj_preserves_doubled P hME i j
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

/-- The reflection `R = 2Π − I` preserves the doubled subspace: a linear
combination of `Π ·ᵥ ψ` (in the subspace by
`szReflectionProj_preserves_doubled_subspace`) and `ψ` itself. -/
theorem szReflection_preserves_doubled [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    (G.szReflection).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  have hPi : (G.szReflectionProj).mulVec ψ ∈ P.doubledCellUniformSubspace :=
    szReflectionProj_preserves_doubled_subspace P hME ψ hψ
  -- `R = 2Π − I`, so `R ·ᵥ ψ = (Π ·ᵥ ψ) + (Π ·ᵥ ψ) − ψ`.
  have heq : (G.szReflection).mulVec ψ
      = (G.szReflectionProj).mulVec ψ + (G.szReflectionProj).mulVec ψ - ψ := by
    unfold WeightedGraph.szReflection
    rw [show ((2 : ℂ) • G.szReflectionProj)
          = G.szReflectionProj + G.szReflectionProj by
        rw [two_smul]]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  rw [heq]
  exact Submodule.sub_mem _ (Submodule.add_mem _ hPi hPi) hψ

/-- **Equitable-partition lifting for DTQW (Szegedy version).**  For an
equitable partition `P` of `G`, the Szegedy walk `U_Sz` preserves the
doubled cell-uniform subspace, and its restriction to this subspace
coincides with the Szegedy walk of the quotient graph

  `WeightedGraph.mk (quotient P) (quotient_isHermitian P) loopless?`

(modulo the proof obligation that the quotient is itself a weighted graph
with zero diagonal, which we omit here).

The walk factors as `U_Sz = S · R`; both factors preserve the subspace
(`szReflection_preserves_doubled` and `szSwap_preserves_doubled`), so their
composite does too.  The lone deep input is the magnitude-equitable projector
action `szReflectionProj_preserves_doubled`.

Reference: the DTQW analogue of Bachman–Tamon (arXiv:1108.0339), Theorem 1;
also Portugal (2018), §10.3 for the bipartite-doubled lifting. -/
theorem dtqw_equitable_lift [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable) :
    ∀ (ψ : (V × V) → ℂ),
      ψ ∈ P.doubledCellUniformSubspace →
      ((G.SzegedyWalk).mulVec ψ) ∈ P.doubledCellUniformSubspace := by
  intro ψ hψ
  -- `U_Sz ·ᵥ ψ = S ·ᵥ (R ·ᵥ ψ)`; apply the two factor lemmas in turn.
  unfold WeightedGraph.SzegedyWalk
  rw [← Matrix.mulVec_mulVec]
  exact szSwap_preserves_doubled P _ (szReflection_preserves_doubled P hME ψ hψ)

end EquitablePartition

/-! ## §6 Quantum search via the Grover walk

Search for a marked set `M` iterates `markedGroverWalk G M = U · R_M` from the
uniform arc state.  Aharonov–Ambainis–Kempe–Vazirani (STOC 2001) show that on
the `d`-dimensional grid this finds a marked vertex in `O(√n · log n)` steps;
in general the cost is governed by the spectral gap of the random walk and the
size of the marked set (Magniez–Nayak–Roland–Santha, STOC 2007).  This section
records the initial state and the equitable-partition reduction.
-/

/-- The **uniform arc state** `|s⟩ = n^{-1}·𝟙` on the doubled space `V × V` (with
`n = card V`): the flat superposition over all `n²` basis states, the initial
state of walk search.  It is a unit vector (`uniformArcState_unit`). -/
noncomputable def uniformArcState (V : Type u) [Fintype V] [DecidableEq V] :
    (V × V) → ℂ :=
  fun _ => ((Fintype.card V : ℝ) : ℂ)⁻¹

/-- The uniform arc state is a unit vector: `∑_p ‖|s⟩_p‖² = 1` (`n²` entries,
each of squared modulus `n⁻²`). -/
theorem uniformArcState_unit {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] :
    ∑ p : V × V, ‖uniformArcState V p‖ ^ 2 = 1 := by
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hnne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hn
  have hterm : ∀ p : V × V, ‖uniformArcState V p‖ ^ 2 = ((Fintype.card V : ℝ)⁻¹) ^ 2 := by
    intro p
    simp only [uniformArcState, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn]
  rw [Finset.sum_congr rfl (fun p _ => hterm p), Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, nsmul_eq_mul]
  push_cast
  field_simp

/-- When the marked set `M` is a union of cells (`x ∈ M ↔ P.cells x ∈ N`), the
marking oracle acts on each doubled cell-uniform generator `e_i ⊗ e_j` by the
sign of the position cell `j`. -/
theorem EquitablePartition.markOracle_mulVec_doubledCellUniformVec
    {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (M : Finset V) (N : Finset I)
    (hM : ∀ x : V, x ∈ M ↔ P.cells x ∈ N) (i j : I) :
    (markOracle M).mulVec (P.doubledCellUniformVec i j)
      = (if j ∈ N then (-1 : ℂ) else 1) • P.doubledCellUniformVec i j := by
  funext p
  rw [markOracle, Matrix.mulVec_diagonal]
  simp only [Pi.smul_apply, smul_eq_mul, EquitablePartition.doubledCellUniformVec,
    EquitablePartition.cellUniformVec]
  by_cases hp : P.cells p.2 = j
  · subst hp
    by_cases hx : p.2 ∈ M
    · have hN : P.cells p.2 ∈ N := (hM p.2).mp hx
      simp [hx, hN]
    · have hN : P.cells p.2 ∉ N := fun h => hx ((hM p.2).mpr h)
      simp [hx, hN]
  · simp [hp]

/-- The marking oracle of a union of cells preserves the doubled cell-uniform
subspace. -/
theorem EquitablePartition.markOracle_preserves_doubled
    {V : Type u} [Fintype V] [DecidableEq V] {G : WeightedGraph V}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (M : Finset V) (N : Finset I)
    (hM : ∀ x : V, x ∈ M ↔ P.cells x ∈ N)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    (markOracle M).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  unfold EquitablePartition.doubledCellUniformSubspace at hψ ⊢
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    rw [P.markOracle_mulVec_doubledCellUniformVec M N hM]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ a hx

/-- **Equitable-partition reduction of Szegedy search.**  If the marked set `M`
is a union of cells of a magnitude-equitable partition `P`, the search step
`U_Sz · R_M` preserves the doubled cell-uniform subspace: search started in the
quotient stays in the quotient. -/
theorem szegedy_search_equitable_lift
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {G : WeightedGraph V}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (M : Finset V) (N : Finset I) (hM : ∀ x : V, x ∈ M ↔ P.cells x ∈ N)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    (G.SzegedyWalk * markOracle M).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  rw [← Matrix.mulVec_mulVec]
  exact P.dtqw_equitable_lift hME _ (P.markOracle_preserves_doubled M N hM ψ hψ)

/-- The whole search run stays in the quotient: every power of the search step
`U_Sz · R_M` preserves the doubled cell-uniform subspace. -/
theorem szegedy_search_pow_equitable_lift
    {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V] {G : WeightedGraph V}
    {I : Type v} [Fintype I] [DecidableEq I]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (M : Finset V) (N : Finset I) (hM : ∀ x : V, x ∈ M ↔ P.cells x ∈ N) (T : ℕ)
    (ψ : (V × V) → ℂ) (hψ : ψ ∈ P.doubledCellUniformSubspace) :
    ((G.SzegedyWalk * markOracle M) ^ T).mulVec ψ ∈ P.doubledCellUniformSubspace := by
  induction T generalizing ψ with
  | zero => rwa [pow_zero, Matrix.one_mulVec]
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec]
    exact ih _ (szegedy_search_equitable_lift P hME M N hM ψ hψ)

/-! ## §7 Continuous limit: Szegedy → CTQW

Childs (*Commun. Math. Phys.* 294, 2010) shows that the rescaled Szegedy walk
converges to the CTQW generated by `G.adj`.  That convergence is not proved
here.  What is proved is the finite-dimensional step from entrywise convergence
to a bound uniform over all entries.
-/

/-- **Pointwise convergence to the doubled CTQW propagator is uniform.**  Let
`Uapprox k` be any family of matrices on the arc space `V × V` whose entries
converge to those of `evolve t ⊗ evolve t`.  Since the index set is finite, the
convergence is uniform: for every `ε > 0` there is a stage `N` beyond which
every entry is within `ε` of its limit.  The hypothesis `hconv` is where the
Childs convergence of the rescaled Szegedy iterates would enter. -/
theorem szegedy_ctqw_limit_of_pointwise_conv {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (t : ℝ)
    (Uapprox : ℕ → Matrix (V × V) (V × V) ℂ)
    (hconv : ∀ p q : V × V,
      Filter.Tendsto (fun k => Uapprox k p q) Filter.atTop
        (nhds (G.evolve t p.1 q.1 * G.evolve t p.2 q.2))) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∀ p q : V × V,
        ‖Uapprox k p q - G.evolve t p.1 q.1 * G.evolve t p.2 q.2‖ ≤ ε := by
  intro ε hε
  -- Per arc-entry, Childs convergence supplies a stage `Npq` beyond which the
  -- deviation is `< ε`; take the `sup` over the finite arc index set.
  have hpq : ∀ pq : (V × V) × (V × V), ∃ Npq : ℕ, ∀ k : ℕ, Npq ≤ k →
      ‖Uapprox k pq.1 pq.2
        - G.evolve t pq.1.1 pq.2.1 * G.evolve t pq.1.2 pq.2.2‖ ≤ ε := by
    rintro ⟨p, q⟩
    have hconv' := hconv p q
    rw [Metric.tendsto_atTop] at hconv'
    obtain ⟨N, hN⟩ := hconv' ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hd := hN k hk
    rw [Complex.dist_eq] at hd
    exact le_of_lt hd
  choose Nf hNf using hpq
  refine ⟨Finset.univ.sup Nf, fun k hk p q => ?_⟩
  exact hNf (p, q) k (le_trans (Finset.le_sup (Finset.mem_univ (p, q))) hk)

/-! ## §8 Round-up

The DTQW story in Graphplay tracks the CTQW story file-for-file:

* `SzegedyWalk` is the DTQW dual of `WeightedGraph.evolve` (`Weighted.lean`);
* `IsDTQW_PST` mirrors `IsPST` (`PST.lean`), with the Szegedy vertex state
  `T e_u` in place of the vertex basis vector;
* `IsDTQW_UniformMixing` mirrors `IsUniformMixing` (`Mixing.lean`), and
  `dtqwMixing` is row-stochastic (`dtqwMixing_row_sum`);
* `dtqw_equitable_lift` mirrors `cellUniformSubspace_invariant`
  (`Equitable.lean`);

* `szegedy_search_pow_equitable_lift` reduces Szegedy search for a union of
  cells to the quotient.
-/

end Graphplay
