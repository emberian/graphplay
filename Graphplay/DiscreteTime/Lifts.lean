/-
# Graphplay.DiscreteTime.Lifts

**DTQW Szegedy property-lift skeleton.**

This file is the discrete-time (Szegedy-walk) analogue of the continuous-time
PST lift `Graphplay.EquitablePartition.pst_lift` (`Graphplay/PST.lean`).  The
CTQW lift falls out of a *single* intertwiner — the cell-embedding `B`
satisfies `A · B = B · symmQuotient` (`adj_mul_cellEmbed`, a one-line
consequence of `restrict_eq_symmQuotient`) and `Bᴴ · B = 1`
(`cellEmbed_conjTranspose_mul_cellEmbed`).  The DTQW story is *structurally
identical*: it falls out of the already-proven equitable-partition lift
`Graphplay.EquitablePartition.dtqw_equitable_lift` (the Szegedy walk preserves
the doubled cell-uniform subspace) plus the **doubled** isometry
`(B⊗B)ᴴ(B⊗B) = 1`.

The doubled cell-embed `B⊗B : Matrix (V×V) (I×I) ℂ` is the DTQW analogue of
`cellEmbed`: its `(i,j)` column is the doubled cell-uniform basis vector
`doubledCellUniformVec i j = e_i ⊗ e_j`.  Compressing the Szegedy walk by it
gives the **Szegedy quotient** `szegedyQuotient = (B⊗B)ᴴ · U_Sz · (B⊗B)`, and
the property lifts characterize host-side cell-uniform PST / mixing against
this compression — exactly as the CTQW iff
(`cellUniformPST_iff_quotientPST`) characterizes against `symmQuotient`
rather than against the raw quotient graph.

### What is proven here (real bodies) vs. open / external statements

* **§1** `doubledCellEmbed`, `doubledCellEmbed_col`, `doubledCellEmbed_mulVec`
  — real bodies.  The doubled isometry `doubledCellEmbed_conjTranspose_mul`
  (`(B⊗B)ᴴ(B⊗B) = 1` under `hne`) — **real body**, reduced to two copies of
  `cellEmbed_conjTranspose_mul_cellEmbed` via `Fintype.sum_prod_type`.
* **§2** `szegedyQuotient` — real definition (compression).
* **§3** `szegedyWalk_mul_doubledCellEmbed_col_mem` — **real body**: literally
  `dtqw_equitable_lift` applied to each generator column.  The "range projector
  fixes the doubled subspace" fact `doubledCellEmbed_projFix` (span induction on
  the generators via the isometry) and the intertwiner
  `szegedyWalk_mul_doubledCellEmbed` (★ `U_Sz·B⊗B = B⊗B·szegedyQuotient`,
  column-wise via `Matrix.ext_of_mulVec_single` + `projFix`) are **real bodies**
  — all content sits in the proven `dtqw_equitable_lift` + the isometry.  The
  power form `szegedyWalk_pow_mul_doubledCellEmbed` and the compression identity
  `doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed` are **real bodies**,
  proved by induction from (★) + isometry.
* **§4** transfer predicates on the doubled cell-uniform sector
  (`IsCellUniformSzegedyPST`, `IsQuotientSzegedyPST`,
  `IsCellUniformSzegedyMixing`), with the head cell averaged uniformly: both
  arc coordinates are cell-resolved (tail cells `(i,j)`, head cells `(b,b')`).
  The PST amplitude is `1` at `τ = 0`, and the mixing probabilities sum to `1`
  over the target cell (`cellUniformSzegedyMixingProb_row_sum`, from unitarity
  of the Szegedy quotient `szegedyQuotient_pow_conjTranspose_mul`).
* **§5** the lift theorems, **all real bodies now**.  The general doubled
  matrix-element `doubledCellUniform_matrixElement` (the literal doubled
  `cellUniform_matrixElement`, pure index bookkeeping) powers the bridge
  `cellUniformSzegedyBlock_eq_quotient` (per head cell, doubled matrix element +
  the compression identity).  The three named PST iff lifts
  `cellUniformSzegedyPST_iff_quotient`, `quotientSzegedyPST_of_cellUniform`,
  `cellUniformSzegedyPST_of_quotient` and the `‖·‖²` analogue
  `cellUniformSzegedyMixing_iff_quotient` all close by a single rewrite through
  the bridge / matrix element.
* **§6** identification of the compression with the *intrinsic* Szegedy walk of
  the quotient graph — the **one genuinely-deep residue**, now **resolved** (all
  real bodies).  The compression factors as `szegedyQuotient =
  S_I · (2 • ψProj − 1)` (`szegedyQuotient_factor`), where `S_I = szSwap I`
  (`szSwapQuotient`, real body) and `ψProj` is the rank-one-per-block projector
  built from the **compression coin amplitudes** `ψ(i,b) =
  √|C_b|·szCoinAmp(r_i,r_b)` (`szReflectionProjQuotient`, the real combinatorial
  engine, extracted from `szReflectionProj_preserves_doubled`).  The whole
  identification thereby reduces to a **single per-edge scalar identity**
  `Q.szCoinAmp = ψ`, under which `szegedyQuotient = Q.SzegedyWalk` is proved
  (`szegedyQuotient_eq_quotientWalk_of_coinAmp`).  **Correction:** the naive
  `Q.adj = symmQuotient`-gated form is *false* — `ψ`'s probabilities are the
  *cell masses* `|C_b|·‖A_{r_i r_b}‖`, whereas `symmQuotient` carries an extra
  `1/√|C_b|` distortion; they disagree on any tail cell reaching two
  unequal-sized cells (smallest witness `K_{1,3}` with leaves split `{·}⊔{·,·}`,
  see `szegedyQuotient_ne_symmQuotientWalk_counterexample`).  The correct
  intrinsic walk is that of the *lumped Markov chain* on cells.  The property
  lifts of §5 deliberately do **not** depend on any of this.

Hypotheses threaded throughout: `[Nonempty V]`,
`hME : P.MagnitudeEquitable` (the DTQW-only extra, strictly stronger than
signed equitability), `hne : ∀ k, P.cellCard k ≠ 0`.

References: Szegedy, FOCS 2004; Bachman–Tamon, arXiv:1108.0339; Portugal,
*Quantum Walks and Search Algorithms* (2018), §10.3.
-/

import Graphplay.DiscreteTime
import Graphplay.PST

open scoped Matrix
open Complex

universe u v w

namespace Graphplay

namespace EquitablePartition

variable {V : Type u} [Fintype V] [DecidableEq V]
  {G : WeightedGraph V}
  {I : Type v} [Fintype I] [DecidableEq I]

/-! ## §1 The doubled cell-embed `B ⊗ B`

The DTQW analogue of `cellEmbed`.  Where the CTQW lift compresses the vertex-
space evolution by `B : Matrix V I ℂ`, the Szegedy walk lives on the arc space
`V × V`, so we compress by the tensor square `B ⊗ B : Matrix (V × V) (I × I) ℂ`.
Its `(i, j)` column is the doubled cell-uniform basis vector
`doubledCellUniformVec i j = e_i ⊗ e_j`.
-/

/-- The **doubled cell-embed** `B ⊗ B : Matrix (V × V) (I × I) ℂ`: the tensor
square of the CTQW cell-embedding.  Entry `(B⊗B)_{(x,y),(i,j)}` is
`cellUniformVec i x · cellUniformVec j y`, so its `(i,j)` column is the doubled
cell-uniform basis vector `doubledCellUniformVec i j`. -/
noncomputable def doubledCellEmbed (P : EquitablePartition G I) :
    Matrix (V × V) (I × I) ℂ :=
  fun p ij => P.cellUniformVec ij.1 p.1 * P.cellUniformVec ij.2 p.2

/-- The `(i, j)` column of `B ⊗ B` is the doubled cell-uniform basis vector
`doubledCellUniformVec i j = e_i ⊗ e_j`.  This is the bridge between the
matrix `doubledCellEmbed` and the span generators used by
`dtqw_equitable_lift`. -/
theorem doubledCellEmbed_col (P : EquitablePartition G I) (i j : I) :
    (fun p => P.doubledCellEmbed p (i, j)) = P.doubledCellUniformVec i j := by
  funext p
  rfl

/-- `B ⊗ B` applied to a quotient-side vector `w : I × I → ℂ` is the doubled
cell-uniform combination:
`((B⊗B) ·ᵥ w) p = ∑_{ij} w ij · (cellUniformVec ij.1 p.1 · cellUniformVec ij.2 p.2)`. -/
theorem doubledCellEmbed_mulVec (P : EquitablePartition G I) (w : I × I → ℂ) :
    P.doubledCellEmbed.mulVec w
      = fun p => ∑ ij, w ij *
          (P.cellUniformVec ij.1 p.1 * P.cellUniformVec ij.2 p.2) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, doubledCellEmbed]
  exact Finset.sum_congr rfl (fun ij _ => mul_comm _ _)

/-- **The doubled cell-embed is an isometry**: `(B⊗B)ᴴ · (B⊗B) = 1`, provided
every cell is nonempty (`hne`).  Proved by reducing the arc-space sum to a
product of two vertex-space sums via `Fintype.sum_prod_type`, each of which is
an entry of the CTQW isometry `cellEmbed_conjTranspose_mul_cellEmbed`.  This is
the doubled analogue of `cellEmbed_conjTranspose_mul_cellEmbed`, and the second
half of what makes the property lift fall out of the proven square. -/
theorem doubledCellEmbed_conjTranspose_mul (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) :
    P.doubledCellEmbedᴴ * P.doubledCellEmbed = (1 : Matrix (I × I) (I × I) ℂ) := by
  have hiso : P.cellEmbedᴴ * P.cellEmbed = (1 : Matrix I I ℂ) :=
    P.cellEmbed_conjTranspose_mul_cellEmbed hne
  ext ij ij'
  rw [Matrix.mul_apply]
  -- Sum over arcs `p = (x, y)`; factor into vertex-space sums in `x` and `y`.
  rw [Fintype.sum_prod_type]
  have hfactor : (∑ x : V, ∑ y : V,
        (P.doubledCellEmbedᴴ ij (x, y)) * P.doubledCellEmbed (x, y) ij')
      = (∑ x : V, star (P.cellUniformVec ij.1 x) * P.cellUniformVec ij'.1 x)
          * (∑ y : V, star (P.cellUniformVec ij.2 y) * P.cellUniformVec ij'.2 y) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    simp only [Matrix.conjTranspose_apply, doubledCellEmbed]
    rw [star_mul']
    ring
  rw [hfactor]
  -- Each factor is an entry of `cellEmbedᴴ * cellEmbed = 1`.
  have hx : (∑ x : V, star (P.cellUniformVec ij.1 x) * P.cellUniformVec ij'.1 x)
      = (1 : Matrix I I ℂ) ij.1 ij'.1 := by
    rw [← hiso, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro x _
    rw [Matrix.conjTranspose_apply]; rfl
  have hy : (∑ y : V, star (P.cellUniformVec ij.2 y) * P.cellUniformVec ij'.2 y)
      = (1 : Matrix I I ℂ) ij.2 ij'.2 := by
    rw [← hiso, Matrix.mul_apply]
    apply Finset.sum_congr rfl; intro y _
    rw [Matrix.conjTranspose_apply]; rfl
  rw [hx, hy]
  -- `[ij.1 = ij'.1] · [ij.2 = ij'.2] = [ij = ij']`.
  simp only [Matrix.one_apply]
  by_cases h1 : ij.1 = ij'.1
  · by_cases h2 : ij.2 = ij'.2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Prod.ext h1 h2), mul_one]
    · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h => h2 (by rw [h]))]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h => h1 (by rw [h]))]

/-! ## §2 The Szegedy quotient (compression)

The compression of the Szegedy walk by the doubled cell-embed. -/

/-- The **Szegedy quotient** `szegedyQuotient := (B⊗B)ᴴ · U_Sz · (B⊗B)`: the
compression of the Szegedy walk operator to the quotient arc space `I × I`.
This is the DTQW analogue of the CTQW compression
`(Bᴴ · evolve τ · B) = exp(s • symmQuotient)`.  The property lifts of §5
characterize host-side cell-uniform PST / mixing against this compression. -/
noncomputable def szegedyQuotient (P : EquitablePartition G I) :
    Matrix (I × I) (I × I) ℂ :=
  P.doubledCellEmbedᴴ * G.SzegedyWalk * P.doubledCellEmbed

/-! ## §3 The intertwiner chain

The clean reuse of the proven square.  `dtqw_equitable_lift` is exactly the
statement that the Szegedy walk maps each doubled generator back into the
doubled cell-uniform subspace; we package it as a range-membership of each
column, then promote it to the matrix intertwiner `U_Sz·B⊗B = B⊗B·szegedyQuotient`,
the power form, and the compression identity. -/

/-- **Range membership of each generator column** — the clean reuse of the
proven square.  This is literally `dtqw_equitable_lift` applied to the `(i,j)`
column of `B ⊗ B` (which is the generator `doubledCellUniformVec i j`): the
Szegedy walk maps it back into the doubled cell-uniform subspace. -/
theorem szegedyWalk_mul_doubledCellEmbed_col_mem [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable) (i j : I) :
    (G.SzegedyWalk).mulVec (fun p => P.doubledCellEmbed p (i, j))
      ∈ P.doubledCellUniformSubspace := by
  rw [doubledCellEmbed_col]
  exact dtqw_equitable_lift P hME _
    (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- The `(i,j)` column of `B ⊗ B`, as a `mulVec` against the standard basis
vector `Pi.single (i,j) 1`, is the doubled generator `doubledCellUniformVec i j`.
This is the `mulVec`-form of `doubledCellEmbed_col`, used to feed each column of
`U_Sz·(B⊗B)` into the membership lemma and the range-projector identity. -/
theorem doubledCellEmbed_mulVec_single (P : EquitablePartition G I) (i j : I) :
    P.doubledCellEmbed.mulVec (Pi.single (i, j) 1) = P.doubledCellUniformVec i j := by
  rw [Matrix.mulVec_single_one]
  funext p
  exact congrFun (doubledCellEmbed_col P i j) p

/-- **The range projector fixes the doubled cell-uniform subspace.**  For any
`v` in `doubledCellUniformSubspace`, the range projector `(B⊗B)(B⊗B)ᴴ` fixes it:
`(B⊗B) ·ᵥ ((B⊗B)ᴴ ·ᵥ v) = v`.  This is the *mechanical* span/projector fact
behind the intertwiner (★): a vector in the range of the isometry `B⊗B` is fixed
by its range projector.  Proved by `span_induction` over the doubled generators,
using only the isometry `(B⊗B)ᴴ(B⊗B) = 1` (`doubledCellEmbed_conjTranspose_mul`).
On a generator `doubledCellUniformVec i j = (B⊗B) ·ᵥ e_{ij}`, the round-trip
collapses via `(B⊗B)ᴴ(B⊗B) = 1`. -/
theorem doubledCellEmbed_projFix (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) (v : (V × V) → ℂ)
    (hv : v ∈ P.doubledCellUniformSubspace) :
    P.doubledCellEmbed.mulVec (P.doubledCellEmbedᴴ.mulVec v) = v := by
  have hiso : P.doubledCellEmbedᴴ * P.doubledCellEmbed
      = (1 : Matrix (I × I) (I × I) ℂ) := doubledCellEmbed_conjTranspose_mul P hne
  unfold doubledCellUniformSubspace at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    -- `x = doubledCellUniformVec i j = (B⊗B) ·ᵥ e_{ij}`; round-trip via `(B⊗B)ᴴ(B⊗B)=1`.
    show P.doubledCellEmbed.mulVec (P.doubledCellEmbedᴴ.mulVec (P.doubledCellUniformVec i j))
      = P.doubledCellUniformVec i j
    -- The inner round-trip `(B⊗B)ᴴ ·ᵥ doubledCellUniformVec i j = e_{ij}`: write
    -- `doubledCellUniformVec i j = B⊗B ·ᵥ e_{ij}`, combine, and collapse via the isometry.
    have hinner : P.doubledCellEmbedᴴ.mulVec (P.doubledCellUniformVec i j)
        = (Pi.single (i, j) 1 : I × I → ℂ) := by
      rw [← doubledCellEmbed_mulVec_single P i j, Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]
    rw [hinner, doubledCellEmbed_mulVec_single]
  | zero => rw [Matrix.mulVec_zero, Matrix.mulVec_zero]
  | add x y _ _ hx hy =>
    rw [Matrix.mulVec_add, Matrix.mulVec_add, hx, hy]
  | smul a x _ hx =>
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, hx]

/-- **The Szegedy intertwiner** (★): `U_Sz · (B⊗B) = (B⊗B) · szegedyQuotient`.

This is the DTQW analogue of `adj_mul_cellEmbed`
(`A · B = B · symmQuotient`).  Mathematically it is the statement that the
range of `B⊗B` (the doubled cell-uniform subspace) is `U_Sz`-invariant
(`szegedyWalk_mul_doubledCellEmbed_col_mem`, i.e. `dtqw_equitable_lift`), so the
range projector `(B⊗B)(B⊗B)ᴴ` fixes the columns of `U_Sz·(B⊗B)`; combined with
the isometry `(B⊗B)ᴴ(B⊗B)=1` this gives `U_Sz·(B⊗B) = (B⊗B)(B⊗B)ᴴ U_Sz (B⊗B) =
(B⊗B)·szegedyQuotient`.

Proof: column-wise via `Matrix.ext_of_mulVec_single`.
Each column `U_Sz ·ᵥ (col_{ij} (B⊗B))` lands in the subspace
(`szegedyWalk_mul_doubledCellEmbed_col_mem` = `dtqw_equitable_lift`), so the range
projector fixes it (`doubledCellEmbed_projFix`); reassociating gives the
`(B⊗B)·szegedyQuotient` column.  All mathematical content sits in the proven
`dtqw_equitable_lift` + the isometry `doubledCellEmbed_conjTranspose_mul`. -/
theorem szegedyWalk_mul_doubledCellEmbed [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (hne : ∀ k, P.cellCard k ≠ 0) :
    G.SzegedyWalk * P.doubledCellEmbed
      = P.doubledCellEmbed * P.szegedyQuotient := by
  -- Column-wise: it suffices to match `· ·ᵥ Pi.single (i,j) 1` for every `(i,j)`.
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  -- LHS column: `U_Sz ·ᵥ (col_{ij} (B⊗B)) = U_Sz ·ᵥ doubledCellUniformVec i j`.
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, doubledCellEmbed_mulVec_single]
  -- The image lies in the doubled cell-uniform subspace (the proven square).
  have hmem : (G.SzegedyWalk).mulVec (P.doubledCellUniformVec i j)
      ∈ P.doubledCellUniformSubspace := by
    have := szegedyWalk_mul_doubledCellEmbed_col_mem P hME i j
    rwa [doubledCellEmbed_col] at this
  -- RHS column: `B⊗B ·ᵥ (szegedyQuotient ·ᵥ e_{ij})` unfolds to the range projector
  -- applied to `U_Sz ·ᵥ doubledCellUniformVec i j`, which the projector fixes.
  unfold szegedyQuotient
  -- `(B⊗B · (B⊗Bᴴ · U · B⊗B)) ·ᵥ single = B⊗B ·ᵥ (B⊗Bᴴ ·ᵥ (U ·ᵥ (B⊗B ·ᵥ single)))`.
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, doubledCellEmbed_mulVec_single]
  -- Goal: `U ·ᵥ doubledCellUniformVec i j = B⊗B ·ᵥ (B⊗Bᴴ ·ᵥ (U ·ᵥ doubledCellUniformVec i j))`.
  exact (doubledCellEmbed_projFix P hne _ hmem).symm

/-- **Power form** of the intertwiner: `U_Sz^τ · (B⊗B) = (B⊗B) · szegedyQuotient^τ`.
Proved by induction from the base intertwiner (★) and the isometry, exactly as
`smul_adj_pow_mul_cellEmbed` is proved from `adj_mul_cellEmbed`. -/
theorem szegedyWalk_pow_mul_doubledCellEmbed [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) :
    G.SzegedyWalk ^ τ * P.doubledCellEmbed
      = P.doubledCellEmbed * P.szegedyQuotient ^ τ := by
  induction τ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_assoc,
      szegedyWalk_mul_doubledCellEmbed P hME hne,
      ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- **The compression identity** (DTQW analogue of the CTQW
`cellEmbedᴴ · evolve · cellEmbed = exp(s • symmQuotient)`, the step inside
`pst_lift`): `(B⊗B)ᴴ · U_Sz^τ · (B⊗B) = szegedyQuotient^τ`.  Proved from the
power form (★) plus the isometry `(B⊗B)ᴴ(B⊗B) = 1`. -/
theorem doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) :
    P.doubledCellEmbedᴴ * G.SzegedyWalk ^ τ * P.doubledCellEmbed
      = P.szegedyQuotient ^ τ := by
  rw [Matrix.mul_assoc, szegedyWalk_pow_mul_doubledCellEmbed P hME hne,
    ← Matrix.mul_assoc, doubledCellEmbed_conjTranspose_mul P hne, Matrix.one_mul]

/-! ## §4 DTQW transfer predicates on the doubled cell-uniform sector

The Szegedy walker's two arc coordinates are both cell-resolved: the doubled
cell-uniform arc state `e_i ⊗ e_b` has its tail uniform on cell `i` and its head
uniform on cell `b` (a free vertex-head sum is not walk-invariant; the
cell-uniform head is).  The block amplitude
`⟨e_j ⊗ e_b' | U_Sz^τ | e_i ⊗ e_b⟩` is the `√|C_·|`-normalized cell sum below.

The walker *at tail cell `i`* is taken with its head cell uniformly random: the
density matrix `ρ_i = (1/|I|) ∑_b |e_i ⊗ e_b⟩⟨e_i ⊗ e_b|`.  Accordingly

* the PST amplitude is the head-averaged trace
  `(1/|I|) ∑_b ⟨e_j ⊗ e_b | U_Sz^τ | e_i ⊗ e_b⟩`, which is `1` at `τ = 0`, `i = j`
  (`isCellUniformSzegedyPST_zero_self`);
* the mixing probability of tail cell `j` is
  `(1/|I|) ∑_b ∑_b' |⟨e_j ⊗ e_b' | U_Sz^τ | e_i ⊗ e_b⟩|²`, and by unitarity these
  sum to `1` over `j` (`cellUniformSzegedyMixingProb_row_sum`), so uniform mixing
  `= 1/|I|` for every `j` is a genuine probability condition. -/

/-- **Cell-uniform Szegedy PST.**  The head-averaged doubled cell-uniform
amplitude `(1/|I|) ∑_b ⟨e_j ⊗ e_b | U_Sz^τ | e_i ⊗ e_b⟩` from tail cell `i` to
tail cell `j` after `τ` steps has modulus one.  This is the DTQW analogue of
`IsCellUniformPST`, the Szegedy walk replacing `G.evolve`. -/
def IsCellUniformSzegedyPST (P : EquitablePartition G I) (i j : I) (τ : ℕ) : Prop :=
  ‖(∑ b, (∑ x, ∑ x', ∑ y, ∑ y',
      if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b
        then (G.SzegedyWalk ^ τ) (x', y') (x, y) else 0) /
      ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ) *
        ((Real.sqrt (P.cellCard b) : ℂ) * (Real.sqrt (P.cellCard b) : ℂ)))) /
      (Fintype.card I : ℂ)‖ = 1

/-- **Quotient Szegedy PST.**  The head-averaged amplitude
`(1/|I|) ∑_b (szegedyQuotient^τ)_{(j,b),(i,b)}` of the compressed walk on the
quotient arc space `I × I` has modulus one.  This is the quotient-side predicate
that the lift transfers from / to. -/
def IsQuotientSzegedyPST (P : EquitablePartition G I) (i j : I) (τ : ℕ) : Prop :=
  ‖(∑ b, (P.szegedyQuotient ^ τ) (j, b) (i, b)) / (Fintype.card I : ℂ)‖ = 1

/-- **Cell-uniform Szegedy mixing probability.**  The Born probability of finding
the tail in cell `j` after `τ` steps, starting from tail cell `i` with a uniformly
random head cell:
`(1/|I|) ∑_b ∑_b' |⟨e_j ⊗ e_b' | U_Sz^τ | e_i ⊗ e_b⟩|²`. -/
noncomputable def cellUniformSzegedyMixingProb (P : EquitablePartition G I) (τ : ℕ)
    (i j : I) : ℝ :=
  (∑ b, ∑ b', ‖(∑ x, ∑ x', ∑ y, ∑ y',
      if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b'
        then (G.SzegedyWalk ^ τ) (x', y') (x, y) else 0) /
      ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ) *
        ((Real.sqrt (P.cellCard b) : ℂ) * (Real.sqrt (P.cellCard b') : ℂ)))‖ ^ 2) /
    (Fintype.card I : ℝ)

/-- **Quotient Szegedy mixing probability**: the quotient-side
`(1/|I|) ∑_b ∑_b' |(szegedyQuotient^τ)_{(j,b'),(i,b)}|²`. -/
noncomputable def szegedyQuotientMixingProb (P : EquitablePartition G I) (τ : ℕ)
    (i j : I) : ℝ :=
  (∑ b, ∑ b', ‖(P.szegedyQuotient ^ τ) (j, b') (i, b)‖ ^ 2) / (Fintype.card I : ℝ)

/-- **Cell-uniform Szegedy mixing.**  From tail cell `i`, the tail-cell
distribution after `τ` steps is uniform at `j`: probability `1/|I|`.  This is the
DTQW analogue of `IsDTQW_UniformMixing` on the doubled cell-uniform sector. -/
def IsCellUniformSzegedyMixing (P : EquitablePartition G I) (i j : I) (τ : ℕ) : Prop :=
  P.cellUniformSzegedyMixingProb τ i j = 1 / (Fintype.card I : ℝ)

/-! ## §5 The LIFT theorems

These mirror `cellUniformPST_iff_quotientPST` / `pst_lift`.  The bridge
identifies the host-side normalized block amplitude with the quotient-side
amplitude (the doubled `cellUniform_matrixElement`); the iff then follows by a
single `congrArg norm` rewrite — exactly as the CTQW iff falls out of the
compression identity. -/

/-- **The doubled cell-uniform matrix element** (pure index bookkeeping, the
DTQW analogue of `cellUniform_matrixElement`).  For any arc-space matrix
`M : Matrix (V×V) (V×V) ℂ`, the `√`-normalized doubled arc-block sum over the
tail cells `(i, j)` and head cells `(b, b')` equals the `((j,b'),(i,b))` entry
of the compression `(B⊗B)ᴴ · M · (B⊗B)`.  No equitability is used; this is the
literal doubled `cellUniform_matrixElement` (two factors of the proof, one per
arc coordinate). -/
theorem doubledCellUniform_matrixElement (P : EquitablePartition G I)
    (M : Matrix (V × V) (V × V) ℂ) (i j b b' : I) :
    (∑ x, ∑ x', ∑ y, ∑ y',
        if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b'
          then M (x', y') (x, y) else 0) /
        ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ) *
          ((Real.sqrt (P.cellCard b) : ℂ) * (Real.sqrt (P.cellCard b') : ℂ)))
      = (P.doubledCellEmbedᴴ * M * P.doubledCellEmbed) (j, b') (i, b) := by
  classical
  rw [Matrix.mul_apply]
  -- RHS = ∑_q (B⊗Bᴴ·M)_{(j,b') q} (B⊗B)_{q (i,b)}
  --     = ∑_q ∑_p star((B⊗B)_{p (j,b')}) M_{p q} (B⊗B)_{q (i,b)}.
  have hRHS : (∑ q : V × V, (P.doubledCellEmbedᴴ * M) (j, b') q * P.doubledCellEmbed q (i, b))
      = ∑ q : V × V, ∑ p : V × V,
          star (P.doubledCellEmbed p (j, b')) * M p q * P.doubledCellEmbed q (i, b) := by
    apply Finset.sum_congr rfl
    intro q _
    rw [Matrix.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [Matrix.conjTranspose_apply]
  rw [hRHS]
  -- Reindex both `q = (x, y)` and `p = (x', y')`, push the division through.
  rw [Fintype.sum_prod_type]
  rw [show (∑ x : V, ∑ y : V, ∑ p : V × V,
        star (P.doubledCellEmbed p (j, b')) * M p (x, y) * P.doubledCellEmbed (x, y) (i, b))
        = ∑ x : V, ∑ y : V, ∑ x' : V, ∑ y' : V,
            star (P.doubledCellEmbed (x', y') (j, b')) * M (x', y') (x, y)
              * P.doubledCellEmbed (x, y) (i, b) from by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [Fintype.sum_prod_type]]
  -- Now both sides are sums over (x, y, x', y'); match termwise after the division.
  -- LHS triple-sum is in order (x, x', y, y'); reorder to (x, y, x', y').
  rw [show (∑ x : V, ∑ x' : V, ∑ y : V, ∑ y' : V,
          if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b'
            then M (x', y') (x, y) else 0)
        = ∑ x : V, ∑ y : V, ∑ x' : V, ∑ y' : V,
            if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b'
              then M (x', y') (x, y) else 0 from by
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_comm]]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro y _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro x' _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro y' _
  -- Pointwise: expand the doubled embeds, push `star` inside the real factors,
  -- then split the four cell indicators and finish with field arithmetic.
  simp only [doubledCellEmbed, cellUniformVec, star_mul', apply_ite (star : ℂ → ℂ),
    star_zero, Complex.star_def, map_div₀, map_one, Complex.conj_ofReal]
  split_ifs with h h1 h2 h3 h4 h5 h6 h7 <;>
    first
      | (exfalso; tauto)
      | ring

/-- **The bridge** (doubled `cellUniform_matrixElement`): the normalized
host-side doubled arc-block amplitude equals the quotient-side position-marginal
amplitude.  This is the DTQW analogue of `cellUniform_matrixElement` composed
with the compression identity
`doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed`.

Proof: per head cell `b`, the inner block sum is the
doubled `cellUniform_matrixElement` of `U_Sz^τ` at tail cells `(i, j)` and head
cells `(b, b)`, i.e. `((B⊗B)ᴴ U_Sz^τ (B⊗B))((j,b),(i,b))`; the compression
identity `doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed` rewrites that
matrix to `szegedyQuotient^τ`, and summing over `b` gives the position-marginal.
All content is mechanical bookkeeping on top of the proven square. -/
theorem cellUniformSzegedyBlock_eq_quotient [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) (τ : ℕ) :
    (∑ b, (∑ x, ∑ x', ∑ y, ∑ y',
        if P.cells x = i ∧ P.cells x' = j ∧ P.cells y = b ∧ P.cells y' = b
          then (G.SzegedyWalk ^ τ) (x', y') (x, y) else 0) /
        ((Real.sqrt (P.cellCard i) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ) *
          ((Real.sqrt (P.cellCard b) : ℂ) * (Real.sqrt (P.cellCard b) : ℂ))))
      = ∑ b, (P.szegedyQuotient ^ τ) (j, b) (i, b) := by
  apply Finset.sum_congr rfl
  intro b _
  -- Each summand is a doubled cell-uniform matrix element of `U_Sz^τ`, which the
  -- compression identity rewrites to a `szegedyQuotient^τ` entry.
  rw [doubledCellUniform_matrixElement P (G.SzegedyWalk ^ τ) i j b b,
    ← doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed P hME hne τ]

/-- **The DTQW PST iff lift** (DTQW analogue of `cellUniformPST_iff_quotientPST`):
host-side cell-uniform Szegedy PST holds **iff** the Szegedy quotient exhibits
quotient PST.  Proved by a single rewrite through the (now proven)
bridge `cellUniformSzegedyBlock_eq_quotient`; all the mathematical content sits
in `dtqw_equitable_lift` (the square) + the doubled `cellUniform_matrixElement`.
Neither *direction* of this iff is deep. -/
theorem cellUniformSzegedyPST_iff_quotient [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) (τ : ℕ) :
    P.IsCellUniformSzegedyPST i j τ ↔ P.IsQuotientSzegedyPST i j τ := by
  unfold IsCellUniformSzegedyPST IsQuotientSzegedyPST
  rw [cellUniformSzegedyBlock_eq_quotient P hME hne i j τ]

/-- **Forward direction** (`.mp`): cell-uniform Szegedy PST on the host implies
quotient PST on the Szegedy quotient. -/
theorem quotientSzegedyPST_of_cellUniform [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) {i j : I} {τ : ℕ}
    (h : P.IsCellUniformSzegedyPST i j τ) :
    P.IsQuotientSzegedyPST i j τ :=
  (cellUniformSzegedyPST_iff_quotient P hME hne i j τ).mp h

/-- **Backward direction** (`.mpr`) — the DTQW `pst_lift`: quotient PST on the
Szegedy quotient lifts to cell-uniform Szegedy PST on the host graph.  This is
the discrete-time analogue of `EquitablePartition.pst_lift`. -/
theorem cellUniformSzegedyPST_of_quotient [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) {i j : I} {τ : ℕ}
    (h : P.IsQuotientSzegedyPST i j τ) :
    P.IsCellUniformSzegedyPST i j τ :=
  (cellUniformSzegedyPST_iff_quotient P hME hne i j τ).mpr h

/-- **The mixing bridge**: the host-side cell-uniform mixing probability equals
the quotient-side one.  Per head-cell pair `(b, b')`, the doubled
`cellUniform_matrixElement` + compression identity turns each normalized host
block amplitude into the quotient entry `(szegedyQuotient^τ)((j,b'),(i,b))`. -/
theorem cellUniformSzegedyMixingProb_eq_quotient [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) (i j : I) :
    P.cellUniformSzegedyMixingProb τ i j = P.szegedyQuotientMixingProb τ i j := by
  unfold cellUniformSzegedyMixingProb szegedyQuotientMixingProb
  congr 1
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  rw [doubledCellUniform_matrixElement P (G.SzegedyWalk ^ τ) i j b b',
    doubledCellEmbedH_szegedyWalk_pow_doubledCellEmbed P hME hne τ]

/-- **The DTQW mixing iff lift.**  Host-side cell-uniform Szegedy mixing holds
iff the Szegedy quotient's mixing probability equals `1/|I|`. -/
theorem cellUniformSzegedyMixing_iff_quotient [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) (τ : ℕ) :
    P.IsCellUniformSzegedyMixing i j τ ↔
      P.szegedyQuotientMixingProb τ i j = 1 / (Fintype.card I : ℝ) := by
  unfold IsCellUniformSzegedyMixing
  rw [cellUniformSzegedyMixingProb_eq_quotient P hME hne]

/-- **The Szegedy quotient is unitary**: `(Q^τ)ᴴ Q^τ = 1`.  From the intertwiner
`U_Sz^τ (B⊗B) = (B⊗B) Q^τ`, the isometry `(B⊗B)ᴴ(B⊗B) = 1` and unitarity of
`U_Sz^τ`: `(Q^τ)ᴴ Q^τ = (B⊗B·Q^τ)ᴴ(B⊗B·Q^τ) = (B⊗B)ᴴ (U^τ)ᴴ U^τ (B⊗B) = 1`. -/
theorem szegedyQuotient_pow_conjTranspose_mul [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) :
    (P.szegedyQuotient ^ τ)ᴴ * P.szegedyQuotient ^ τ = 1 := by
  have hB := doubledCellEmbed_conjTranspose_mul P hne
  have hU := G.SzegedyWalk_pow_conjTranspose_mul τ
  have hint := szegedyWalk_pow_mul_doubledCellEmbed P hME hne τ
  calc (P.szegedyQuotient ^ τ)ᴴ * P.szegedyQuotient ^ τ
      = (P.doubledCellEmbed * P.szegedyQuotient ^ τ)ᴴ
          * (P.doubledCellEmbed * P.szegedyQuotient ^ τ) := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.doubledCellEmbedᴴ,
          hB, Matrix.one_mul]
    _ = (G.SzegedyWalk ^ τ * P.doubledCellEmbed)ᴴ
          * (G.SzegedyWalk ^ τ * P.doubledCellEmbed) := by rw [hint]
    _ = 1 := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc ((G.SzegedyWalk ^ τ)ᴴ), hU, Matrix.one_mul, hB]

/-- **Quotient mixing rows sum to one**: `∑_j szegedyQuotientMixingProb τ i j = 1`,
by unitarity of the Szegedy quotient (each column `(i, b)` of `Q^τ` is a unit
vector, and the head cell `b` is averaged over `|I|` values). -/
theorem szegedyQuotientMixingProb_row_sum [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) (i : I) :
    ∑ j, P.szegedyQuotientMixingProb τ i j = 1 := by
  have hcol : ∀ b : I, ∑ j, ∑ b', ‖(P.szegedyQuotient ^ τ) (j, b') (i, b)‖ ^ 2 = 1 := by
    intro b
    have h := Matrix.sum_norm_sq_col_eq (P.szegedyQuotient ^ τ) (i, b)
    rw [szegedyQuotient_pow_conjTranspose_mul P hME hne τ, Matrix.one_apply_eq,
      Fintype.sum_prod_type] at h
    exact_mod_cast h
  have hI : (Fintype.card I : ℝ) ≠ 0 := by
    have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast this.ne'
  unfold szegedyQuotientMixingProb
  rw [← Finset.sum_div, Finset.sum_comm, Finset.sum_congr rfl fun b _ => hcol b]
  simp [hI]

/-- **Cell-uniform mixing rows sum to one**: from tail cell `i`, the tail-cell
probabilities `cellUniformSzegedyMixingProb τ i j` form a probability
distribution on `I`, so `IsCellUniformSzegedyMixing i j τ` for all `j` is the
uniform-distribution condition. -/
theorem cellUniformSzegedyMixingProb_row_sum [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (τ : ℕ) (i : I) :
    ∑ j, P.cellUniformSzegedyMixingProb τ i j = 1 := by
  simp only [cellUniformSzegedyMixingProb_eq_quotient P hME hne]
  exact szegedyQuotientMixingProb_row_sum P hME hne τ i

/-- **`τ = 0` sanity (quotient)**: every cell transfers to itself with modulus
one, `(1/|I|) ∑_b 1 = 1`. -/
theorem isQuotientSzegedyPST_zero_self (P : EquitablePartition G I) (i : I) :
    P.IsQuotientSzegedyPST i i 0 := by
  have hI : (Fintype.card I : ℂ) ≠ 0 := by
    have : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
    exact_mod_cast this.ne'
  unfold IsQuotientSzegedyPST
  simp [hI]

/-- **`τ = 0` sanity (host)**: cell-uniform Szegedy PST from a cell to itself
holds at `τ = 0`. -/
theorem isCellUniformSzegedyPST_zero_self [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (i : I) :
    P.IsCellUniformSzegedyPST i i 0 :=
  cellUniformSzegedyPST_of_quotient P hME hne (isQuotientSzegedyPST_zero_self P i)

/-! ## §6 The one genuinely-deep residue: identification with the intrinsic
quotient Szegedy walk.

`szegedyQuotient` is, by construction, the *compression* `(B⊗B)ᴴ U_Sz (B⊗B)`.
The property lifts of §5 characterize against this compression — exactly as the
CTQW iff characterizes against `symmQuotient`.  The genuinely-deep theorem,
with no CTQW shortcut, is that this compression *equals* the Szegedy walk of
the quotient graph built intrinsically from its own coin amplitudes and swap.

CTQW has a one-line intertwiner here (`A·B = B·symmQuotient`); the DTQW coin's
`√` does not commute with the cell-sum, so this is a real theorem, additionally
gated on `MagnitudeEquitable`.

### What is genuinely true here, and the precise obstruction (read this).

The clean, *proved* facts below reduce the whole identification to a **single
per-edge scalar identity**, and pin down exactly what the intrinsic quotient
walk must be built from.

The compression splits as `szegedyQuotient = (B⊗B)ᴴ S R (B⊗B)`.  Two pieces:

* **Swap** (`szSwapQuotient`, real body): `(B⊗B)ᴴ · S_V · (B⊗B) = S_I`, the
  swap on the *quotient* arc space.  The swap permutes the doubled generators
  `e_i ⊗ e_j ↦ e_j ⊗ e_i`, so its compression is literally `szSwap I`.  No
  hypothesis beyond the isometry.

* **Projector** (`szReflectionProjQuotient`, real body): the compression of the
  Szegedy projector is again a rank-one-per-tail-block projector,
  `(B⊗B)ᴴ · Π_V · (B⊗B) = ψProj`, with entry
  `ψProj_{(i',j'),(i,j)} = [i' = i] · ψ(i,j') · ψ(i,j)`, where the **compression
  coin amplitude** is
  `ψ(i,b) = √|C_b| · G.szCoinAmp (cellRep i) (cellRep b)`
  (`compressionCoinAmp`).  Its square is `ψ(i,b)² = |C_b|·‖A_{r_i r_b}‖ / D_{r_i}`,
  the transition probability of the **lumped random walk on cells** (jump from
  cell `i` to cell `b` with probability proportional to the *total* magnitude
  mass `|C_b|·‖A_{r_i r_b}‖` into cell `b`).  This is the genuine content,
  extracted from the proven `szReflectionProj_preserves_doubled`.

Assembling, `szegedyQuotient = S_I · (2 • ψProj − 1)`.  The intrinsic
`Q.SzegedyWalk = S_I · (2 • Q.szReflectionProj − 1)`, with
`Q.szReflectionProj_{(i',j'),(i,j)} = [i'=i] · Q.szCoinAmp i j' · Q.szCoinAmp i j`.
So the identification holds **iff** the single per-edge identity

  `(†)   ψ(i,b) = Q.szCoinAmp i b      ∀ i b : I`

holds (`compressionCoinAmp_eq` is exactly this hypothesis), via
`szegedyQuotient_eq_quotientWalk_of_coinAmp` (real body).

**The obstruction — the originally-stated `symmQuotient` hypothesis is FALSE.**
`(†)` squares to `|C_b|·‖A_{r_i r_b}‖ / D_{r_i} = ‖Q.adj i b‖ / Q.D_i`, i.e.
`‖Q.adj i b‖` must be **proportional (per row `i`) to the cell mass
`|C_b|·‖A_{r_i r_b}‖`**.  But the symmetric quotient has magnitude
`‖symmQuotient i b‖ = √|C_i|·‖∑_{z∈C_b} A_{r_i z}‖ / √|C_b|`, which even in the
real-nonnegative case (`‖∑_{z∈C_b} A_{r_i z}‖ = |C_b|·‖A_{r_i r_b}‖`) equals
`√|C_i|·√|C_b|·‖A_{r_i r_b}‖` — carrying an **extra `1/√|C_b|` distortion**
relative to the mass `|C_b|·‖A_{r_i r_b}‖`.  So with `Q.adj = symmQuotient` the
coin amplitudes differ whenever two cells reached from one tail have *unequal
size* (and agree iff all reachable cells are equal-sized).

Smallest witness (`szegedyQuotient_ne_symmQuotientWalk_counterexample`, a
prose record): the star `K_{1,3}` with the three leaves split `{1} ⊔ {2,3}`,
magnitude-equitable.  From tail cell `0`: the compression coin amplitudes are
`ψ(0,·) = (0, 1/√3, √(2/3)) ≈ (0, 0.577, 0.816)`, whereas the `symmQuotient`-built
intrinsic amplitudes are `(0, √(2−√2)/·, …) ≈ (0, 0.644, 0.765)`.  Distinct —
the `symmQuotient`-gated statement is *false*.

The **correct** intrinsic walk to compare against is the Szegedy walk of the
*lumped chain*: the one whose adjacency magnitudes are the cell masses
`|C_b|·‖A_{r_i r_b}‖` (equivalently, in the real-nonnegative case, the **raw
branching quotient** `P.quotient`, whose magnitude `‖∑_{z∈C_b} A_{r_i z}‖ =
|C_b|·‖A_{r_i r_b}‖` is exactly the mass — verified numerically to match `ψ`
edge-for-edge).  That is the content of the gated
`szegedyQuotient_eq_quotientWalk_of_coinAmp`. -/

/-- **`(B⊗B)ᴴ` collapses a doubled generator to a quotient basis vector.**
`(B⊗B)ᴴ ·ᵥ doubledCellUniformVec a b = e_{(a,b)}` (the standard basis vector
`Pi.single (a,b) 1` on the quotient arc space), provided every cell is nonempty.
This is the isometry round-trip `(B⊗B)ᴴ (B⊗B) e_{(a,b)} = e_{(a,b)}` read on the
generator `doubledCellUniformVec a b = (B⊗B) ·ᵥ e_{(a,b)}`. -/
theorem doubledCellEmbedH_mulVec_generator (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) (a b : I) :
    P.doubledCellEmbedᴴ.mulVec (P.doubledCellUniformVec a b)
      = (Pi.single (a, b) 1 : I × I → ℂ) := by
  have hiso : P.doubledCellEmbedᴴ * P.doubledCellEmbed
      = (1 : Matrix (I × I) (I × I) ℂ) := doubledCellEmbed_conjTranspose_mul P hne
  rw [← doubledCellEmbed_mulVec_single P a b, Matrix.mulVec_mulVec, hiso, Matrix.one_mulVec]

/-- **Swap compression.**  `(B⊗B)ᴴ · S_V · (B⊗B) = S_I`: the compression of the
arc-space swap is the swap on the quotient arc space.  Column-wise: on
`e_{(i,j)}` the chain is
`e_{(i,j)} → (B⊗B) → e_i⊗e_j → S_V → e_j⊗e_i → (B⊗B)ᴴ → e_{(j,i)}`, which is
exactly `S_I ·ᵥ e_{(i,j)} = e_{(j,i)}`.  No equitability needed; pure
generator-permutation + isometry. -/
theorem szSwapQuotient (P : EquitablePartition G I) (hne : ∀ k, P.cellCard k ≠ 0) :
    P.doubledCellEmbedᴴ * WeightedGraph.szSwap V * P.doubledCellEmbed
      = WeightedGraph.szSwap I := by
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  -- LHS column.
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, doubledCellEmbed_mulVec_single,
    szSwap_mulVec_doubledCellUniformVec, doubledCellEmbedH_mulVec_generator P hne]
  -- RHS column: `S_I ·ᵥ e_{(i,j)} = e_{(j,i)}`.
  funext p
  rw [Matrix.mulVec_single_one, Matrix.col_apply]
  -- LHS: `e_{(j,i)} p = [p = (j,i)]`; RHS: `szSwap I p (i,j) = [p.1 = j ∧ p.2 = i]`.
  rw [Pi.single_apply]
  show (if p = (j, i) then (1 : ℂ) else 0)
      = (if p.1 = (i, j).2 ∧ p.2 = (i, j).1 then (1 : ℂ) else 0)
  by_cases h : p = (j, i)
  · rw [ite_eq_left h, ite_eq_left ⟨by rw [h], by rw [h]⟩]
  · rw [ite_eq_right h, ite_eq_right (fun hc => h (Prod.ext hc.1 hc.2))]

/-- The **compression coin amplitude** `ψ(i, b) := √|C_b| · φ_{r_i}(r_b)` where
`r_i = cellRep i` and `φ = szCoinAmp`.  Its square `ψ(i,b)² = |C_b|·‖A_{r_i r_b}‖
/ D_{r_i}` is the transition probability of the lumped random walk on cells.
This is the coin amplitude of the *compressed* Szegedy walk; the identification
with the intrinsic quotient walk is exactly the assertion `ψ = Q.szCoinAmp`. -/
noncomputable def compressionCoinAmp [Nonempty V] (P : EquitablePartition G I)
    (i b : I) : ℂ :=
  (Real.sqrt (P.cellCard b) : ℂ) * G.szCoinAmp (P.cellRep i) (P.cellRep b)

/-- **The middle scalar `t(r_i)` is `√|C_j| · φ_{r_i}(r_j)`.**  In
`szReflectionProj_preserves_doubled`, the projector's action on `e_i ⊗ e_j`
carried a scalar `t(r_i) = ∑_y conj(φ_{r_i}(y)) · (e_j)_y`.  Under
magnitude-equitability this collapses: `φ_{r_i}(y) = φ_{r_i}(r_j)` for `y ∈ C_j`
(real), and `(e_j)_y = 1/√|C_j|` there, so `t(r_i) = |C_j| · φ_{r_i}(r_j)/√|C_j|
= √|C_j| · φ_{r_i}(r_j) = ψ(i, j)`. -/
theorem szReflectionProj_middleScalar [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) :
    (∑ y, (starRingEnd ℂ) (G.szCoinAmp (P.cellRep i) y) * P.cellUniformVec j y)
      = P.compressionCoinAmp i j := by
  classical
  -- nonemptiness of cell `j`
  have hjpos : (0 : ℝ) < P.cellCard j :=
    lt_of_le_of_ne (P.cellCard_nonneg j) (Ne.symm (hne j))
  have hcj : (Real.sqrt (P.cellCard j) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; exact ne_of_gt (Real.sqrt_pos.mpr hjpos)
  have hjne : (Finset.univ.filter (fun w : V => P.cells w = j)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hne j; unfold EquitablePartition.cellCard; rw [h]; simp
  obtain ⟨yj, hyj⟩ := hjne
  rw [Finset.mem_filter] at hyj
  -- only `y ∈ C_j` contributes; there the coin amp is `φ_{r_i}(r_j)` (mag-eq, real).
  have hstep : ∀ y, (starRingEnd ℂ) (G.szCoinAmp (P.cellRep i) y) * P.cellUniformVec j y
      = if P.cells y = j
          then G.szCoinAmp (P.cellRep i) (P.cellRep j) * (1 / (Real.sqrt (P.cellCard j) : ℂ))
          else 0 := by
    intro y
    unfold EquitablePartition.cellUniformVec
    by_cases hy : P.cells y = j
    · rw [ite_eq_left hy, ite_eq_left hy, G.szCoinAmp_conj]
      rw [szCoinAmp_magEquitable P hME (x := P.cellRep i) (y := y) (x' := P.cellRep i)
        (y' := P.cellRep j) rfl (hy.trans (P.cellRep_cells j ⟨yj, hyj.2⟩).symm)]
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero]
  rw [Finset.sum_congr rfl (fun y _ => hstep y)]
  -- `∑_y [cells y = j] · c = |C_j| · c`, then `|C_j|/√|C_j| = √|C_j|`.
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  -- `(filter (cells · = j)).card = cellCard j` (as a cast on ℂ).
  have hcard : ((Finset.univ.filter (fun w : V => P.cells w = j)).card : ℂ)
      = (P.cellCard j : ℂ) := by
    unfold EquitablePartition.cellCard; push_cast; rfl
  rw [hcard]
  -- `(|C_j| : ℂ) · (φ · (1/√|C_j|)) = √|C_j| · φ = ψ(i,j)`.
  unfold compressionCoinAmp
  have hsq : (Real.sqrt (P.cellCard j) : ℂ) * (Real.sqrt (P.cellCard j) : ℂ)
      = (P.cellCard j : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (P.cellCard_nonneg j)]
  field_simp
  rw [← hsq]; ring

/-- **The Szegedy projector on a doubled generator, in `ψ` form.**  Under
magnitude-equitability, `Π ·ᵥ (e_i ⊗ e_j) = ∑_k (ψ(i,j)·ψ(i,k)) • (e_i ⊗ e_k)`,
where `ψ = compressionCoinAmp`.  This is `szReflectionProj_preserves_doubled`'s
internal formula with its scalar `t(r_i)` resolved to `ψ(i,j)` (via
`szReflectionProj_middleScalar`) and the coin row resolved via
`szCoinAmp_eq_cellUniform_combo`; the coefficient `c_{kij}` is exactly
`ψ(i,j)·ψ(i,k)`.  This is the genuine combinatorial engine of the
identification. -/
theorem szReflectionProj_mulVec_generator_eq [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (i j : I) :
    (G.szReflectionProj).mulVec (P.doubledCellUniformVec i j)
      = ∑ k, (P.compressionCoinAmp i j * P.compressionCoinAmp i k) •
          P.doubledCellUniformVec i k := by
  classical
  -- Step 1: pointwise formula `(Π ·ᵥ ψ) p = (e_i)_{p.1} · t(p.1) · φ_{p.1}(p.2)`.
  set t : V → ℂ := fun x => ∑ y, (starRingEnd ℂ) (G.szCoinAmp x y) *
    P.cellUniformVec j y with ht
  have hPi0 : ∀ p : V × V,
      (G.szReflectionProj).mulVec (P.doubledCellUniformVec i j) p
        = P.cellUniformVec i p.1 * t p.1 * G.szCoinAmp p.1 p.2 := by
    intro p
    simp only [Matrix.mulVec, dotProduct, WeightedGraph.szReflectionProj,
      EquitablePartition.doubledCellUniformVec]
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
  -- Step 2: package as a sum of doubled generators with coefficient `ψ(i,j)·ψ(i,k)`.
  have hcombo := szCoinAmp_eq_cellUniform_combo P hME
  funext p
  rw [hPi0 p]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    EquitablePartition.doubledCellUniformVec]
  by_cases hpi : P.cells p.1 = i
  · -- on cell `i`: replace `t(p.1)` and `φ_{p.1}` by representative-`i` values.
    have hrepi : P.cells (P.cellRep i) = P.cells p.1 := by
      rw [P.cellRep_cells i ⟨p.1, hpi⟩, hpi]
    -- `t(p.1) = t(r_i) = ψ(i,j)`.
    have htp : t p.1 = P.compressionCoinAmp i j := by
      show (∑ y, (starRingEnd ℂ) (G.szCoinAmp p.1 y) * P.cellUniformVec j y)
        = P.compressionCoinAmp i j
      rw [show (∑ y, (starRingEnd ℂ) (G.szCoinAmp p.1 y) * P.cellUniformVec j y)
          = ∑ y, (starRingEnd ℂ) (G.szCoinAmp (P.cellRep i) y) * P.cellUniformVec j y from by
        apply Finset.sum_congr rfl; intro y _
        rw [szCoinAmp_magEquitable P hME (x := p.1) (y := y) hrepi.symm rfl]]
      exact szReflectionProj_middleScalar P hME hne i j
    -- `φ_{p.1}(p.2) = ∑_k ψ(i,k)·(e_k)_{p.2}` (coin row resolved at rep `i`).
    have hrow : G.szCoinAmp p.1 p.2
        = ∑ k, P.compressionCoinAmp i k * P.cellUniformVec k p.2 := by
      rw [congrFun (hcombo p.1) p.2]; apply Finset.sum_congr rfl; intro k _
      rw [show G.szCoinAmp p.1 (P.cellRep k)
          = G.szCoinAmp (P.cellRep i) (P.cellRep k) from
        szCoinAmp_magEquitable P hME (x := p.1) (y := P.cellRep k) hrepi.symm rfl]
      unfold compressionCoinAmp; ring
    rw [htp, hrow, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _; ring
  · -- off cell `i`: `(e_i)_{p.1} = 0`, both sides vanish.
    have hei : P.cellUniformVec i p.1 = 0 := by
      simp only [EquitablePartition.cellUniformVec]; rw [ite_eq_right hpi]
    rw [hei]
    simp only [zero_mul, mul_zero, Finset.sum_const_zero]

/-- **Projector compression** — the genuine content.  `(B⊗B)ᴴ · Π_V · (B⊗B)` is
the rank-one-per-tail-block matrix built from the *compression coin amplitudes*
`ψ`: its `((i',j'),(i,j))` entry is `[i' = i] · ψ(i,j') · ψ(i,j)`.  This is the
DTQW analogue, after compression, of the host Szegedy projector, with the
intrinsic coin amplitudes replaced by `ψ` (the lumped-chain amplitudes).  Proved
column-wise from `szReflectionProj_mulVec_generator_eq` + the isometry
collapse `(B⊗B)ᴴ (e_i ⊗ e_k) = e_{(i,k)}`. -/
theorem szReflectionProjQuotient [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (hne : ∀ k, P.cellCard k ≠ 0) :
    P.doubledCellEmbedᴴ * G.szReflectionProj * P.doubledCellEmbed
      = fun p q => if p.1 = q.1
          then P.compressionCoinAmp q.1 p.2 * P.compressionCoinAmp q.1 q.2 else 0 := by
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, doubledCellEmbed_mulVec_single,
    szReflectionProj_mulVec_generator_eq P hME hne i j]
  -- `(B⊗B)ᴴ ·ᵥ ∑_k coeff_k • (e_i ⊗ e_k) = ∑_k coeff_k • e_{(i,k)}`.
  rw [Matrix.mulVec_sum, show ((fun p q : I × I => if p.1 = q.1
      then P.compressionCoinAmp q.1 p.2 * P.compressionCoinAmp q.1 q.2 else 0) : Matrix (I × I) (I × I) ℂ)
    = Matrix.of (fun p q => if p.1 = q.1
      then P.compressionCoinAmp q.1 p.2 * P.compressionCoinAmp q.1 q.2 else 0) from rfl,
    Matrix.mulVec_single_one]
  simp only [Matrix.mulVec_smul, doubledCellEmbedH_mulVec_generator P hne]
  -- Read off entry `p`: column index is `(i,j)`, so RHS is `[p.1 = i]·ψ(i,p.2)·ψ(i,j)`.
  funext p
  rw [Matrix.col_apply, Finset.sum_apply]
  dsimp only [Matrix.of_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  -- Goal: `∑_x ψ(i,j)·ψ(i,x)·[p = (i,x)] = [p.1 = i]·ψ(i,p.2)·ψ(i,j)`.
  by_cases hpi : p.1 = i
  · -- the surviving term is `x = p.2`.
    rw [Finset.sum_eq_single p.2]
    · rw [ite_eq_left (show p = (i, p.2) from Prod.ext hpi rfl), mul_one, ite_eq_left hpi]
      ring
    · intro k _ hk
      rw [ite_eq_right (fun h : p = (i, k) => hk (by rw [h])), mul_zero]
    · intro h; exact absurd (Finset.mem_univ p.2) h
  · -- `p.1 ≠ i`: every `(i,x) ≠ p`, so the whole sum is `0`; RHS `if` is `0` too.
    rw [ite_eq_right hpi]
    apply Finset.sum_eq_zero
    intro k _
    rw [ite_eq_right (fun h : p = (i, k) => hpi (by rw [h])), mul_zero]

/-- **Reflection compression** `(B⊗B)ᴴ · R_V · (B⊗B) = 2 • ψProj − 1`, where
`ψProj` is the compression of the projector (`szReflectionProjQuotient`).  Since
`R_V = 2 • Π_V − 1`, the compression distributes: `(B⊗B)ᴴ (2•Π − 1)(B⊗B) =
2•((B⊗B)ᴴ Π (B⊗B)) − (B⊗B)ᴴ(B⊗B) = 2•ψProj − 1` using the isometry. -/
theorem szReflectionQuotient (P : EquitablePartition G I)
    (hne : ∀ k, P.cellCard k ≠ 0) :
    P.doubledCellEmbedᴴ * G.szReflection * P.doubledCellEmbed
      = (2 : ℂ) • (P.doubledCellEmbedᴴ * G.szReflectionProj * P.doubledCellEmbed)
          - (1 : Matrix (I × I) (I × I) ℂ) := by
  unfold WeightedGraph.szReflection
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, doubledCellEmbed_conjTranspose_mul P hne]

/-- **The doubled range projector fixes `R_V · (B⊗B)`.**  Each column of
`R_V · (B⊗B)` is `R_V ·ᵥ (e_i ⊗ e_j)`, which lies in the doubled cell-uniform
subspace (`szReflection_preserves_doubled`), so the range projector
`(B⊗B)(B⊗B)ᴴ` fixes it (`doubledCellEmbed_projFix`).  This is what lets the
swap–reflection compression *factor* as a product of compressions. -/
theorem doubledCellEmbed_projFix_szReflection [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (hne : ∀ k, P.cellCard k ≠ 0) :
    P.doubledCellEmbed * P.doubledCellEmbedᴴ * (G.szReflection * P.doubledCellEmbed)
      = G.szReflection * P.doubledCellEmbed := by
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    doubledCellEmbed_mulVec_single]
  -- column `R_V ·ᵥ (e_i ⊗ e_j)` is in the subspace.
  have hmem : (G.szReflection).mulVec (P.doubledCellUniformVec i j)
      ∈ P.doubledCellUniformSubspace :=
    szReflection_preserves_doubled P hME _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  exact doubledCellEmbed_projFix P hne _ hmem

/-- **Factorization of the Szegedy compression** as swap-quotient times the
reflection compression: `szegedyQuotient = S_I · ((B⊗B)ᴴ R_V (B⊗B))`.  The
walk is `U_Sz = S_V R_V`; insert the range projector
`(B⊗B)(B⊗B)ᴴ = 1`-on-the-subspace between `S_V` and `R_V` (it fixes the columns
of `R_V·(B⊗B)`, `doubledCellEmbed_projFix_szReflection`), then compress the swap
factor (`szSwapQuotient`).  This is the content-free assembly: the deep
content is already in `szReflectionProjQuotient`. -/
theorem szegedyQuotient_factor [Nonempty V] (P : EquitablePartition G I)
    (hME : P.MagnitudeEquitable) (hne : ∀ k, P.cellCard k ≠ 0) :
    P.szegedyQuotient
      = WeightedGraph.szSwap I *
          (P.doubledCellEmbedᴴ * G.szReflection * P.doubledCellEmbed) := by
  unfold szegedyQuotient WeightedGraph.SzegedyWalk
  -- `(B⊗B)ᴴ (S_V R_V)(B⊗B) = (B⊗B)ᴴ S_V [(B⊗B)(B⊗B)ᴴ] R_V (B⊗B)`.
  calc P.doubledCellEmbedᴴ * (WeightedGraph.szSwap V * G.szReflection) * P.doubledCellEmbed
      = P.doubledCellEmbedᴴ * WeightedGraph.szSwap V *
          (P.doubledCellEmbed * P.doubledCellEmbedᴴ * (G.szReflection * P.doubledCellEmbed)) := by
        rw [doubledCellEmbed_projFix_szReflection P hME hne]
        simp only [Matrix.mul_assoc]
    _ = (P.doubledCellEmbedᴴ * WeightedGraph.szSwap V * P.doubledCellEmbed) *
          (P.doubledCellEmbedᴴ * (G.szReflection * P.doubledCellEmbed)) := by
        simp only [Matrix.mul_assoc]
    _ = WeightedGraph.szSwap I *
          (P.doubledCellEmbedᴴ * G.szReflection * P.doubledCellEmbed) := by
        rw [szSwapQuotient P hne]; simp only [Matrix.mul_assoc]

/-! ### The gated identification.

The factorization `szegedyQuotient = S_I · (2 • ψProj − 1)` is now *proved*.  The
intrinsic quotient walk is `Q.SzegedyWalk = S_I · (2 • Q.szReflectionProj − 1)`.
So the identification holds **exactly when** the per-edge coin-amplitude identity
holds; we state that as the hypothesis and discharge the rest. -/

/-- **Identification with the intrinsic quotient Szegedy walk — gated
form.**  IF the intrinsic quotient coin amplitudes `Q.szCoinAmp` agree with the
*compression coin amplitudes* `ψ = compressionCoinAmp` (the per-edge identity
`hcoin`), THEN the Szegedy compression equals the intrinsic quotient Szegedy walk.

This is the genuine theorem, reduced to a single scalar identity.  The
hypothesis `hcoin` is exactly the condition that the quotient walk is built from
the *lumped Markov chain* on cells (transition probability into cell `b`
proportional to the mass `|C_b|·‖A_{r_i r_b}‖`), which is what the compression
produces.  **It is NOT implied by `Q.adj = symmQuotient`** — see
`szReflectionProjQuotient` (the compression coin amplitude is
`√|C_b|·szCoinAmp(r_i,r_b)`, whose probability is the cell *mass*, whereas
`symmQuotient` carries an extra `1/√|C_b|` distortion). -/
theorem szegedyQuotient_eq_quotientWalk_of_coinAmp [Nonempty V]
    (P : EquitablePartition G I) (hME : P.MagnitudeEquitable)
    (hne : ∀ k, P.cellCard k ≠ 0) (Q : WeightedGraph I)
    (hcoin : ∀ i b : I, Q.szCoinAmp i b = P.compressionCoinAmp i b) :
    P.szegedyQuotient = Q.SzegedyWalk := by
  -- compression side: `szegedyQuotient = S_I · (2 • ψProj − 1)`.
  rw [szegedyQuotient_factor P hME hne, szReflectionQuotient P hne,
    szReflectionProjQuotient P hME hne]
  -- intrinsic side: `Q.SzegedyWalk = S_I · (2 • Q.Π − 1)`.
  unfold WeightedGraph.SzegedyWalk WeightedGraph.szReflection
  congr 1
  -- `2 • ψProj − 1 = 2 • Q.szReflectionProj − 1`, i.e. `ψProj = Q.szReflectionProj`.
  congr 1
  congr 1
  -- `ψProj = Q.szReflectionProj` entrywise, via `hcoin`.
  funext p q
  unfold WeightedGraph.szReflectionProj
  by_cases h : p.1 = q.1
  · rw [ite_eq_left h, ite_eq_left h, Q.szCoinAmp_conj, h, hcoin q.1 p.2, hcoin q.1 q.2]
  · rw [ite_eq_right h, ite_eq_right h]

/-- **The `symmQuotient`-gated identity is false.**

For the would-be statement `(∀ i j, i ≠ j → Q.adj i j = symmQuotient i j) →
szegedyQuotient = Q.SzegedyWalk` to hold one needs (by `szegedyQuotient_factor`
+ `szReflectionProjQuotient`) the per-edge identity `Q.szCoinAmp i b =
compressionCoinAmp i b`, i.e. `‖Q.adj i b‖` proportional (per row) to the cell
mass `|C_b|·‖A_{r_i r_b}‖`.  But `‖symmQuotient i b‖ = √|C_i|·√|C_b|·‖A_{r_i r_b}‖`
in the real-nonnegative case, carrying an extra `1/√|C_b|` distortion relative to
the mass `|C_b|·‖A_{r_i r_b}‖`.  These differ whenever a single tail cell reaches
two cells of unequal size.

**Smallest concrete witness.**  `V = {0,1,2,3}`, `A = ` adjacency of the star
`K_{1,3}` (center `0`, leaves `1,2,3`, unit weights, real-nonnegative).
Partition `cells = (0,1,2,2)`: cells `{0}`, `{1}`, `{2,3}` of sizes `1, 1, 2`.
This is magnitude-equitable.  From tail cell `0` the compression coin amplitudes
are `ψ(0,1) = 1/√3 ≈ 0.5774`, `ψ(0,2) = √(2/3) ≈ 0.8165`; the `symmQuotient`-built
intrinsic coin amplitudes are `Q.szCoinAmp 0 1 ≈ 0.6436`, `Q.szCoinAmp 0 2 ≈
0.7654`.  Since `ψ(0,1) ≠ Q.szCoinAmp 0 1`, the `((0,1),(0,1))` diagonal entry of
`ψProj` differs from that of `Q.szReflectionProj` (`ψ(0,1)² ≈ 0.333` vs `≈
0.414`), so `szegedyQuotient ≠ Q.SzegedyWalk` for this `Q`.  (Conversely the same
amplitudes `ψ` match the walk of the *raw branching quotient* `P.quotient` edge
for edge.)

This is recorded as a comment-bearing `True` (no false `Prop` is asserted); the
real, provable identification is `szegedyQuotient_eq_quotientWalk_of_coinAmp`. -/
noncomputable def star13Graph : WeightedGraph (Fin 4) where
  adj := Matrix.of fun x y => if (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0) then 1 else 0
  herm := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    fin_cases x <;> fin_cases y <;> simp
  loopless := by
    intro v
    fin_cases v <;> simp

def star13Cells : Fin 4 → Fin 3 := ![0, 1, 2, 2]

noncomputable def star13Partition : EquitablePartition star13Graph (Fin 3) where
  cells := star13Cells
  uniform := by
    intro i j x y hx hy
    fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp_all [star13Cells, star13Graph, Fin.sum_univ_four]

private theorem star13Partition_magEquitable : star13Partition.MagnitudeEquitable := by
  intro x y x' y' hx hy
  fin_cases x <;> fin_cases y <;> fin_cases x' <;> fin_cases y' <;>
    simp_all [star13Partition, star13Cells, star13Graph]

private theorem star13Partition_cellCard_zero : star13Partition.cellCard 0 = 1 := by
  unfold EquitablePartition.cellCard
  have h : (Finset.univ.filter (fun z : Fin 4 => star13Partition.cells z = 0)).card = 1 := by
    decide
  exact_mod_cast h

private theorem star13Partition_cellCard_one : star13Partition.cellCard 1 = 1 := by
  unfold EquitablePartition.cellCard
  have h : (Finset.univ.filter (fun z : Fin 4 => star13Partition.cells z = 1)).card = 1 := by
    decide
  exact_mod_cast h

private theorem star13Partition_cellCard_two : star13Partition.cellCard 2 = 2 := by
  unfold EquitablePartition.cellCard
  have h : (Finset.univ.filter (fun z : Fin 4 => star13Partition.cells z = 2)).card = 2 := by
    decide
  exact_mod_cast h

private theorem star13Partition_cellCard_ne_zero : ∀ k : Fin 3, star13Partition.cellCard k ≠ 0 := by
  intro k
  fin_cases k
  · dsimp; rw [star13Partition_cellCard_zero]; norm_num
  · dsimp; rw [star13Partition_cellCard_one]; norm_num
  · dsimp; rw [star13Partition_cellCard_two]; norm_num

noncomputable def star13SymmQuotientGraph : WeightedGraph (Fin 3) where
  adj := star13Partition.symmQuotient
  herm := star13Partition.symmQuotient_isHermitian
  loopless := by
    intro i
    fin_cases i
    · dsimp
      unfold EquitablePartition.symmQuotient
      rw [star13Partition.quotient_apply 0 0 0 rfl]
      simp [EquitablePartition.branching, star13Partition, star13Cells, star13Graph, Fin.sum_univ_four]
    · dsimp
      unfold EquitablePartition.symmQuotient
      rw [star13Partition.quotient_apply 1 1 1 rfl]
      simp [EquitablePartition.branching, star13Partition, star13Cells, star13Graph, Fin.sum_univ_four]
    · dsimp
      unfold EquitablePartition.symmQuotient
      rw [star13Partition.quotient_apply 2 2 2 rfl]
      simp [EquitablePartition.branching, star13Partition, star13Cells, star13Graph, Fin.sum_univ_four]

theorem szegedyQuotient_ne_symmQuotientWalk_counterexample :
    ∃ (G : WeightedGraph (Fin 4)) (P : EquitablePartition G (Fin 3))
      (Q : WeightedGraph (Fin 3)),
      P.MagnitudeEquitable ∧ (∀ k, P.cellCard k ≠ 0) ∧
      Q.adj = P.symmQuotient ∧ P.szegedyQuotient ≠ Q.SzegedyWalk := by
  refine ⟨star13Graph, star13Partition, star13SymmQuotientGraph,
    star13Partition_magEquitable, star13Partition_cellCard_ne_zero, rfl, ?_⟩
  intro hEq
  have hRefl :
      (WeightedGraph.szSwap (Fin 3) * star13Partition.szegedyQuotient) (0, 1) (0, 1) =
        (WeightedGraph.szSwap (Fin 3) * star13SymmQuotientGraph.SzegedyWalk) (0, 1) (0, 1) := by
    rw [hEq]
  have hLHS :
      (WeightedGraph.szSwap (Fin 3) * star13Partition.szegedyQuotient) (0, 1) (0, 1) =
        2 * (star13Partition.compressionCoinAmp 0 1 * star13Partition.compressionCoinAmp 0 1) - 1 := by
    rw [szegedyQuotient_factor star13Partition star13Partition_magEquitable
          star13Partition_cellCard_ne_zero,
        ← Matrix.mul_assoc, WeightedGraph.szSwap_mul_self, Matrix.one_mul,
        szReflectionQuotient star13Partition star13Partition_cellCard_ne_zero,
        szReflectionProjQuotient star13Partition star13Partition_magEquitable
          star13Partition_cellCard_ne_zero]
    rfl
  have hRHS :
      (WeightedGraph.szSwap (Fin 3) * star13SymmQuotientGraph.SzegedyWalk) (0, 1) (0, 1) =
        2 * (star13SymmQuotientGraph.szCoinAmp 0 1 * star13SymmQuotientGraph.szCoinAmp 0 1) - 1 := by
    unfold WeightedGraph.SzegedyWalk WeightedGraph.szReflection
    rw [← Matrix.mul_assoc, WeightedGraph.szSwap_mul_self, Matrix.one_mul]
    simp [WeightedGraph.szReflectionProj, WeightedGraph.szCoinAmp_conj]
  rw [hLHS, hRHS] at hRefl
  have hrep0 : star13Partition.cellRep 0 = 0 := by
    have hc : star13Partition.cells (star13Partition.cellRep 0) = 0 :=
      star13Partition.cellRep_cells 0 ⟨0, rfl⟩
    revert hc
    generalize star13Partition.cellRep 0 = r
    intro hc; fin_cases r <;> simp_all [star13Partition, star13Cells]
  have hrep1 : star13Partition.cellRep 1 = 1 := by
    have hc : star13Partition.cells (star13Partition.cellRep 1) = 1 :=
      star13Partition.cellRep_cells 1 ⟨1, rfl⟩
    revert hc
    generalize star13Partition.cellRep 1 = r
    intro hc; fin_cases r <;> simp_all [star13Partition, star13Cells]
  have hrowG : star13Graph.szMagRowSum 0 = 3 := by
    unfold WeightedGraph.szMagRowSum
    simp [star13Graph, Fin.sum_univ_four]
    norm_num
  have hcomp_sq :
      star13Partition.compressionCoinAmp 0 1 * star13Partition.compressionCoinAmp 0 1 =
        ((1 / 3 : ℝ) : ℂ) := by
    unfold compressionCoinAmp WeightedGraph.szCoinAmp
    rw [star13Partition_cellCard_one, hrep0, hrep1, hrowG]
    have h3ne : (3 : ℝ) ≠ 0 := by norm_num
    simp only [h3ne, ↓reduceIte]
    have hadj01 : ‖star13Graph.adj 0 1‖ = 1 := by simp [star13Graph]
    rw [hadj01, Real.sqrt_one, Complex.ofReal_one, one_mul, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_self_sqrt (by positivity)
  have hQ00 : star13SymmQuotientGraph.adj 0 0 = 0 := star13SymmQuotientGraph.loopless 0
  have hQ01 : star13SymmQuotientGraph.adj 0 1 = 1 := by
    show star13Partition.symmQuotient 0 1 = 1
    unfold EquitablePartition.symmQuotient
    rw [star13Partition_cellCard_zero, star13Partition_cellCard_one,
      star13Partition.quotient_apply 0 1 0 rfl]
    simp [EquitablePartition.branching, star13Partition, star13Cells, star13Graph, Fin.sum_univ_four]
  have hQ02 : star13SymmQuotientGraph.adj 0 2 = (2 : ℂ) / (Real.sqrt 2 : ℂ) := by
    show star13Partition.symmQuotient 0 2 = _
    unfold EquitablePartition.symmQuotient
    rw [star13Partition_cellCard_zero, star13Partition_cellCard_two,
      star13Partition.quotient_apply 0 2 0 rfl, Real.sqrt_one, Complex.ofReal_one, one_mul]
    have hb : star13Partition.branching 2 0 = 2 := by
      simp [EquitablePartition.branching, star13Partition, star13Cells, star13Graph, Fin.sum_univ_four]
      norm_num
    rw [hb]
  have hnormQ02 : ‖star13SymmQuotientGraph.adj 0 2‖ = Real.sqrt 2 := by
    rw [hQ02, norm_div, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    rw [div_eq_iff (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))]
    exact (Real.mul_self_sqrt (by norm_num)).symm
  have hrowQ : star13SymmQuotientGraph.szMagRowSum 0 = 1 + Real.sqrt 2 := by
    unfold WeightedGraph.szMagRowSum
    rw [Fin.sum_univ_three, hQ00, hQ01, hnormQ02, norm_zero, norm_one, zero_add]
  have hrowQ_pos : 0 < 1 + Real.sqrt 2 := by positivity
  have hQcoin_sq :
      star13SymmQuotientGraph.szCoinAmp 0 1 * star13SymmQuotientGraph.szCoinAmp 0 1 =
        ((1 / (1 + Real.sqrt 2) : ℝ) : ℂ) := by
    unfold WeightedGraph.szCoinAmp
    have hrowQ_ne : 1 + Real.sqrt 2 ≠ 0 := ne_of_gt hrowQ_pos
    rw [hrowQ]
    simp only [hrowQ_ne, ↓reduceIte]
    rw [hQ01, norm_one, ← Complex.ofReal_mul]
    congr 1
    exact Real.mul_self_sqrt (by positivity)
  rw [hcomp_sq, hQcoin_sq] at hRefl
  have hRe := congrArg Complex.re hRefl
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Complex.one_re] at hRe
  have hlin : (1 : ℝ) / 3 = 1 / (1 + Real.sqrt 2) := by linarith
  have hsum_eq : 1 + Real.sqrt 2 = 3 := by
    have hne : (1 : ℝ) + Real.sqrt 2 ≠ 0 := ne_of_gt hrowQ_pos
    field_simp [hne] at hlin
    linarith
  have hsqrt2 : Real.sqrt 2 = 2 := by linarith
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hsqrt2] at hsq
  norm_num at hsq

end EquitablePartition

end Graphplay
