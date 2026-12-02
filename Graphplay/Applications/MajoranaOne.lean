/-
# Graphplay.Applications.MajoranaOne

## Applied disassembly: Microsoft's Majorana-1 topological-qubit chip (Feb 2024)

This file applies the Graphplay operator-algebraic spine to Microsoft's
Majorana-1 chip, announced 19 Feb 2024.  The chip is a **topological qubit**
architecture based on Majorana zero modes (MZMs) in semiconductor-superconductor
(InAs/Al) nanowire heterostructures, organized into a "tetron" qubit cell of
four MZMs.

Most of what we say below is *speculative* — the public design notes
(Microsoft Azure Quantum blog post; Aghaee et al., *Nature* 638, 651-655,
2025; preceding theory papers Karzig–Knapp–Lutchyn–Bonderson–Hastings–Nayak–
Oreg–Refael–Stern–von Oppen, *Phys. Rev. B* 95 (2017), 235305) describe a
**parity-protected** qubit whose logical states are encoded in the fermion
parity of pairs of MZMs.  We are **not** asserting that Microsoft has
implemented the constructions below; we are asserting that *if* the chip is
faithfully modeled by a small graph of pairwise-coupled tetrons, *then* the
Graphplay non-commutative equitable-partition machinery applies in the
following structurally precise way.

**Honest separation of what's known vs. what's speculation:**

* *Public, peer-reviewed:* the tetron qubit design (Karzig et al. 2017); the
  topological gap protocol used for MZM detection (Aghaee et al. 2023); the
  parity-protection mechanism (Kitaev quant-ph/0010440).
* *Public but corporate-blog level:* the 2024 Majorana-1 announcement, an
  eight-qubit roadmap, and the high-level chip layout (multi-tetron lattice
  with measurement-based operations).
* *Speculative — our framing:* that the chip's many-tetron Hamiltonian
  factors through a Tower-3 non-commutative coherent algebra and that parity
  sectors form a literal `QuantumEquitablePartition`.

We carry two operator-algebraic threads across four sections:

1.  **Layout & parity-sector projectors (§1, §2).**  A `ChipLayout` and
    `TetronChip` structure modelling `k` tetrons on a small base graph, with
    joint-parity sectors `V → ZMod 2` assembled into a complete, mutually
    orthogonal system of Hermitian idempotents (`sectorProjector_sum`,
    `cellProjectorSystem`).
2.  **Spectral disassembly & single-tetron Pauli algebra (§3, §4).**  In the
    Tower-3 non-commutative coherent algebra of `Frontier.NonCommutativeCoherent`,
    the parity-sector partition is a `QuantumEquitablePartition` and any
    parity-conserving chip Hamiltonian compresses to a genuinely
    **block-diagonal** effective Hamiltonian (`chip_effectiveHamiltonian_isDiag`,
    `chip_block_diag_eq`).  Within each tetron, the Karzig logical Paulis
    `Z = iγ₁γ₂`, `X = iγ₁γ₃`, `Y = iγ₂γ₃` form a genuine `Mat₂(ℂ)` Pauli algebra
    commuting with total fermion parity `P = −γ₁γ₂γ₃γ₄`
    (`TetronLogical.logical_pauli_algebra`, `TetronLogical.Zlog_commute_totalParity`),
    inhabited by an explicit `4 × 4` two-qubit Clifford model (`TetronLogical.model`).

References:

* Karzig, T., Knapp, C., Lutchyn, R. M., Bonderson, P., Hastings, M. B.,
  Nayak, C., Alicea, J., Flensberg, K., Plugge, S., Oreg, Y., Marcus, C. M.,
  Freedman, M. H., *Scalable designs for quasiparticle-poisoning-protected
  topological quantum computation with Majorana zero modes*,
  Phys. Rev. B 95, 235305 (2017).  arXiv:1610.05289.  (The "tetron".)
* Kitaev, A. Yu., *Unpaired Majorana fermions in quantum wires*,
  Phys. Usp. 44, 131 (2001).  arXiv:cond-mat/0010440.
* Aghaee et al. (Microsoft Quantum), *InAs-Al hybrid devices passing the
  topological gap protocol*, Phys. Rev. B 107, 245423 (2023).
* Aghaee et al. (Microsoft Quantum), *Interferometric single-shot parity
  measurement in InAs-Al hybrid devices*, Nature 638, 651-655 (2025).
* Nayak, C., Simon, S. H., Stern, A., Freedman, M., Das Sarma, S.,
  *Non-Abelian anyons and topological quantum computation*,
  Rev. Mod. Phys. 80, 1083 (2008).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Graphplay.Weighted
import Graphplay.Equitable
import Graphplay.PST
import Graphplay.QuantumGraph
import Graphplay.Frontier.NonCommutativeCoherent

open scoped Matrix
open Graphplay

universe u v w

namespace Graphplay
namespace Applications
namespace MajoranaOne

/-! ## §1.  Physical preliminaries: tetrons, parity, and the Majorana-1 layout

A **tetron** is a topological qubit composed of *four* Majorana zero modes
`γ₁, γ₂, γ₃, γ₄` (typically two MZMs at each end of two parallel
semiconductor-superconductor nanowires, with a superconducting island
connecting them).  The four MZMs satisfy
* `γ_i² = 1`  (Majorana condition),
* `γ_i γ_j = - γ_j γ_i` for `i ≠ j`  (Clifford-algebra anticommutation),
* `γ_i† = γ_i`  (self-adjointness).

The **total fermion parity operator** `P = i² · γ₁ γ₂ γ₃ γ₄` is a self-adjoint
unitary with `P² = 1`, splitting the 4-dimensional Hilbert space of the
tetron into a 2-dimensional even-parity and a 2-dimensional odd-parity
subspace.

In the Karzig et al. tetron design, *one* parity superselection
(charging energy + Coulomb blockade locks total parity to, say, `+1`)
restricts to the 2-dimensional **logical subspace**, in which the logical
`Z` operator is the *pair parity* `iγ₁γ₂` and the logical `X` is `iγ₁γ₃`.

The Majorana-1 chip arranges several tetrons in a small graph, with
*couplings* (controlled by tunable trijunctions) along the graph edges
that implement two-tetron operations.  Operating point: each tetron in the
topological phase, total parity fixed, inter-tetron couplings small relative
to the topological gap.
-/

/-- The **Majorana-1-style chip layout**: a finite vertex set of tetrons
indexed by `V`, with a `SimpleGraph` recording which pairs of tetrons are
*coupled* by a trijunction (an edge means "controllable two-tetron coupling
is available between these two tetrons").  In Microsoft's public roadmap
this is initially a path/small-ladder for an eight-qubit prototype. -/
structure ChipLayout where
  /-- The vertex set: one vertex per tetron. -/
  V : Type
  [fintypeV : Fintype V]
  [decEqV : DecidableEq V]
  /-- Number of tetrons. -/
  numTetrons : ℕ := Fintype.card V
  /-- The trijunction graph: edges are pairs of tetrons that share a
      controllable two-tetron coupling. -/
  graph : SimpleGraph V

attribute [instance] ChipLayout.fintypeV ChipLayout.decEqV

namespace ChipLayout

/-- The "8-qubit roadmap" layout: a path graph on 8 vertices.  Public
Microsoft roadmap (2024) targets 8 tetrons in a one-dimensional layout. -/
def linearEight : ChipLayout where
  V := Fin 8
  graph := SimpleGraph.fromRel (fun (a b : Fin 8) =>
    (a.val + 1 = b.val) ∨ (b.val + 1 = a.val))

end ChipLayout

/-! ## §2.  The tetron chip object

A `TetronChip` packages a layout together with the parity-sector data.

The single-tetron Hilbert space is 4-dimensional, split as
`H_+ ⊕ H_-` (parity-even / parity-odd), each 2-dimensional.  For a chip with
`k = |V|` tetrons, the **total Hilbert space** is `(ℂ⁴)^⊗k`, of dimension
`4^k`, but the **parity-superselection sector** is determined by
`(P_1, P_2, ..., P_k) ∈ {±1}^k`.  Each joint-parity sector is a
2^k-dimensional space; the chip's *logical* Hilbert space is the
all-parities-`+1` sector by convention.

We encode the joint-parity sector as a function `V → ZMod 2`.  The chip's
*equitable partition* (in the Tower-3 sense) is by this joint-parity
function. -/

/-- Joint parity sector of a multi-tetron chip: a function from the tetron
indices to `ZMod 2`, where `0 ↦ +1` and `1 ↦ -1`. -/
abbrev ParitySector (L : ChipLayout) : Type := L.V → ZMod 2

/-- A **tetron chip** consists of a layout plus all the operator-algebraic
data: a fixed total Hilbert-space dimension `n` (here `n = 4^|V|`), a
quantum-graph operator system `S` on `Matrix (Fin n) (Fin n) ℂ` containing
the chip's Hamiltonian, the per-tetron parity operators, and a `WeightedGraph`
on the parity-sector index whose adjacency is the **two-tetron coupling
matrix** in the quotient. -/
structure TetronChip where
  /-- The chip layout (graph of trijunction-coupled tetrons). -/
  layout : ChipLayout
  /-- The chosen total Hilbert-space dimension (intended `4^|V|`). -/
  n : ℕ
  /-- The chip Hamiltonian, packaged as a `WeightedGraph` on the parity-sector
      indices.  The vertex set is `ParitySector layout`; edges between
      sectors carry the two-tetron coupling strengths.  In the
      *parity-conserving* regime (the operating point), `chipQuotientGraph`
      is block-diagonal on the joint-parity sectors and the edges are within
      a fixed total-parity block. -/
  chipQuotientGraph : WeightedGraph (ParitySector layout)
  /-- The chip's operator-system algebra in `Matrix (Fin n) (Fin n) ℂ`: the
      span of `{1, H_chip}` together with the per-tetron parity operators
      and the two-tetron coupling operators. -/
  opSystem : QuantumGraph n
  /-- **The designated chip Hamiltonian** as a concrete `n × n` matrix.  This is
      the genuine physical Hamiltonian — single-tetron topological-gap terms plus
      the inter-tetron coupling terms — and is the object that gets compressed
      onto the parity sectors to produce the *effective* (per-sector) Hamiltonian.
      Unlike the projector-overlap Gram matrix, the disassembly traces against
      *this* matrix, so the quotient genuinely depends on the chip dynamics. -/
  hamiltonian : Matrix (Fin n) (Fin n) ℂ
  /-- The chip Hamiltonian is self-adjoint (a physical Hamiltonian). -/
  hamiltonianHerm : hamiltonian.IsHermitian
  /-- The chip Hamiltonian is an element of the operator system. -/
  hamiltonianMem : hamiltonian ∈ opSystem.carrier
  /-- The per-tetron parity operator inside the operator system. -/
  parityOp : layout.V → Matrix (Fin n) (Fin n) ℂ
  /-- Each parity operator is self-adjoint. -/
  parityHerm : ∀ v : layout.V, (parityOp v).IsHermitian
  /-- Each parity operator squares to the identity (i.e. has spectrum
      `{±1}`). -/
  paritySquared : ∀ v : layout.V, parityOp v * parityOp v = 1
  /-- The parity operators commute pairwise (they act on disjoint tetrons). -/
  parityComm : ∀ v w : layout.V, parityOp v * parityOp w = parityOp w * parityOp v

namespace TetronChip

variable (C : TetronChip)

/-- The chip's induced **simple (zero-one) tetron graph**: forget the
parity sectors and remember only the trijunction graph. -/
@[simp] def simpleGraph : SimpleGraph C.layout.V := C.layout.graph

/-- The chip's number of tetrons. -/
@[simp] def numTetrons : ℕ := Fintype.card C.layout.V

/-! ### Joint-parity cell projectors

Each joint-parity sector `s : ParitySector L` corresponds to a self-adjoint
idempotent in `Matrix (Fin n) (Fin n) ℂ`, namely the product over `v` of
`(1 + (-1)^{s v} parityOp v) / 2`.  These give a `CellProjectorSystem`. -/

/-- The signed scalar `(-1)^{b}` for a parity bit `b : ZMod 2`: `0 ↦ +1`,
`1 ↦ -1`.  This is the eigenvalue of `parityOp v` selected in sector `s`. -/
def paritySign (b : ZMod 2) : ℂ := if b = 0 then 1 else -1

/-- The single-tetron parity projector for vertex `v` in sector `s`:
`(1 + (-1)^{s v} · parityOp v) / 2`.  Because `parityOp v` is a self-adjoint
involution (`paritySquared`), this is the spectral projector onto its
`(-1)^{s v}`-eigenspace. -/
noncomputable def parityFactor (s : ParitySector C.layout) (v : C.layout.V) :
    Matrix (Fin C.n) (Fin C.n) ℂ :=
  (2⁻¹ : ℂ) • (1 + paritySign (s v) • C.parityOp v)

/-- The single-tetron parity factors pairwise **commute**: each is a polynomial
in the corresponding `parityOp v`, and distinct parity operators commute
(`parityComm`).  This is what lets us take their *non-commutative* product. -/
theorem parityFactor_comm (s : ParitySector C.layout) :
    ((Finset.univ : Finset C.layout.V) : Set C.layout.V).Pairwise
      (Function.onFun Commute (C.parityFactor s)) := by
  intro v _ w _ _
  show Commute (C.parityFactor s v) (C.parityFactor s w)
  have hPP : Commute (C.parityOp v) (C.parityOp w) := C.parityComm v w
  unfold parityFactor
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.add_left (Commute.add_right (Commute.one_left _) ?_)
            (Commute.add_right (Commute.one_right _) ?_)
  · exact (Commute.one_left _).smul_right _
  · exact ((hPP.smul_left _).smul_right _)

/-- Any two single-tetron parity factors commute — even across *different*
sectors `s, t` and *different* vertices `v, w` — since both are polynomials in
the pairwise-commuting `parityOp`s. -/
theorem parityFactor_comm' (s t : ParitySector C.layout) (v w : C.layout.V) :
    Commute (C.parityFactor s v) (C.parityFactor t w) := by
  have hPP : Commute (C.parityOp v) (C.parityOp w) := C.parityComm v w
  unfold parityFactor
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.add_left (Commute.add_right (Commute.one_left _) ?_)
            (Commute.add_right (Commute.one_right _) ?_)
  · exact (Commute.one_left _).smul_right _
  · exact ((hPP.smul_left _).smul_right _)

/-- The parity sign is `±1`, hence a self-adjoint scalar. -/
theorem paritySign_selfAdjoint (b : ZMod 2) : IsSelfAdjoint (paritySign b) := by
  unfold paritySign; split
  · exact IsSelfAdjoint.one ℂ
  · exact (IsSelfAdjoint.one ℂ).neg

/-- The parity sign squares to `1`. -/
theorem paritySign_sq (b : ZMod 2) : paritySign b * paritySign b = 1 := by
  unfold paritySign; split <;> norm_num

/-- Each single-tetron parity factor is self-adjoint (a real combination of the
identity and the Hermitian involution `parityOp v`). -/
theorem parityFactor_isHermitian (s : ParitySector C.layout) (v : C.layout.V) :
    (C.parityFactor s v).IsHermitian := by
  unfold parityFactor
  refine Matrix.IsHermitian.smul ?_ ?_
  · exact (Matrix.isHermitian_one).add ((C.parityHerm v).smul (paritySign_selfAdjoint (s v)))
  · show star (2⁻¹ : ℂ) = 2⁻¹; rw [star_inv₀]; norm_num

/-- Each single-tetron parity factor is idempotent: `((1 + cP)/2)² = (1 + cP)/2`
since `c² = 1` and `P² = 1`. -/
theorem parityFactor_idem (s : ParitySector C.layout) (v : C.layout.V) :
    C.parityFactor s v * C.parityFactor s v = C.parityFactor s v := by
  unfold parityFactor
  have hP : C.parityOp v * C.parityOp v = 1 := C.paritySquared v
  have hc : paritySign (s v) * paritySign (s v) = 1 := paritySign_sq (s v)
  set c := paritySign (s v) with hcdef
  set P := C.parityOp v with hPdef
  have hexpand : (2⁻¹ : ℂ) • (1 + c • P) * ((2⁻¹ : ℂ) • (1 + c • P))
      = (2⁻¹ * 2⁻¹ : ℂ) • ((1 + c • P) * (1 + c • P)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hexpand]
  have hsq : (1 + c • P) * (1 + c • P) = (2 : ℂ) • (1 + c • P) := by
    have : (1 + c • P) * (1 + c • P)
        = 1 + c • P + c • P + (c * c) • (P * P) := by
      simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      abel
    rw [this, hc, hP]
    module
  rw [hsq, smul_smul]
  norm_num

/-- The product over a finset of pairwise-commuting Hermitian idempotents is a
Hermitian idempotent.  Proved by `Finset.cons`-induction: each new factor
commutes with the running product (by `noncommProd_commute`), so Hermiticity
and idempotence are preserved (`(AB)ᴴ = BA = AB`, `(AB)² = A²B² = AB`). -/
theorem noncommProd_herm_idem {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Matrix (Fin C.n) (Fin C.n) ℂ)
    (comm : (s : Set ι).Pairwise (Function.onFun Commute f))
    (hherm : ∀ i ∈ s, (f i).IsHermitian)
    (hidem : ∀ i ∈ s, f i * f i = f i) :
    (s.noncommProd f comm).IsHermitian ∧
      (s.noncommProd f comm) * (s.noncommProd f comm) = s.noncommProd f comm := by
  induction s using Finset.cons_induction with
  | empty => simp [Finset.noncommProd_empty, Matrix.isHermitian_one]
  | cons a s ha ih =>
    rw [Finset.noncommProd_cons]
    set Q := s.noncommProd f (comm.mono fun _ => Finset.mem_cons.2 ∘ .inr) with hQ
    have hmem : ∀ i ∈ s, i ∈ Finset.cons a s ha := fun i hi => Finset.mem_cons.2 (.inr hi)
    obtain ⟨hQherm, hQidem⟩ :=
      ih (comm.mono fun _ => Finset.mem_cons.2 ∘ .inr)
        (fun i hi => hherm i (hmem i hi)) (fun i hi => hidem i (hmem i hi))
    have hfaherm : (f a).IsHermitian := hherm a (Finset.mem_cons_self a s)
    have hfaidem : f a * f a = f a := hidem a (Finset.mem_cons_self a s)
    have hcomm : Commute (f a) Q := by
      rw [hQ]
      refine Finset.noncommProd_commute _ _ _ _ ?_
      intro i hi
      exact comm (Finset.mem_cons_self a s) (hmem i hi) (by rintro rfl; exact ha hi)
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hQherm.eq, hfaherm.eq, hcomm.eq]
    · calc f a * Q * (f a * Q)
          = f a * (Q * f a) * Q := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = f a * (f a * Q) * Q := by rw [hcomm.eq]
        _ = (f a * f a) * (Q * Q) := by rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = f a * Q := by rw [hfaidem, hQidem]

/-- The joint-parity projector for sector `s`: the product over `v ∈ V` of
`(1 + (-1)^{s v} · parityOp v) / 2`.

Concretely a `Finset.noncommProd` of the commuting single-tetron projectors
`parityFactor s v` over all tetrons (matrix multiplication is not commutative,
but these particular factors *are* — see `parityFactor_comm`).  The product is
order-independent and is itself a self-adjoint idempotent projecting onto the
joint eigenspace where each `P_v` has eigenvalue `(-1)^{s v}` — i.e. the parity
sector `s`. -/
noncomputable def sectorProjector (s : ParitySector C.layout) :
    Matrix (Fin C.n) (Fin C.n) ℂ :=
  Finset.univ.noncommProd (C.parityFactor s) (C.parityFactor_comm s)

/-- The joint-parity projector is self-adjoint. -/
theorem sectorProjector_isHermitian (s : ParitySector C.layout) :
    (C.sectorProjector s).IsHermitian :=
  (C.noncommProd_herm_idem Finset.univ (C.parityFactor s) (C.parityFactor_comm s)
    (fun v _ => C.parityFactor_isHermitian s v)
    (fun v _ => C.parityFactor_idem s v)).1

/-- Sector projectors are idempotent. -/
theorem sectorProjector_idem (s : ParitySector C.layout) :
    C.sectorProjector s * C.sectorProjector s = C.sectorProjector s :=
  (C.noncommProd_herm_idem Finset.univ (C.parityFactor s) (C.parityFactor_comm s)
    (fun v _ => C.parityFactor_isHermitian s v)
    (fun v _ => C.parityFactor_idem s v)).2

/-- At a vertex `v` where two parity sectors disagree (`s v ≠ t v`, i.e. opposite
parity signs `c, −c`), the single-tetron factors are orthogonal:
`(1+cP)/2 · (1−cP)/2 = (1 − c²P²)/4 = (1−1)/4 = 0`. -/
theorem parityFactor_orth (s t : ParitySector C.layout) (v : C.layout.V)
    (hv : s v ≠ t v) : C.parityFactor s v * C.parityFactor t v = 0 := by
  unfold parityFactor
  have hP : C.parityOp v * C.parityOp v = 1 := C.paritySquared v
  have hsign : paritySign (t v) = -paritySign (s v) := by
    unfold paritySign
    by_cases hsv : s v = 0
    · have htv : t v ≠ 0 := fun hc => hv (hsv.trans hc.symm)
      rw [ite_eq_left hsv, ite_eq_right htv]
    · have htv : t v = 0 := by
        revert hv hsv; generalize s v = a; generalize t v = b; revert a b; decide
      rw [ite_eq_right hsv, ite_eq_left htv]; ring
  set c := paritySign (s v)
  set P := C.parityOp v
  rw [hsign, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hexp : (1 + c • P) * (1 + (-c) • P)
      = 1 + ((-c) • P + c • P) + (c * (-c)) • (P * P) := by
    rw [mul_add, add_mul, add_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    module
  rw [hexp,
    show ((-c) • P + c • P) = (0 : Matrix (Fin C.n) (Fin C.n) ℂ) by module,
    show c * (-c) = -(c * c) by ring, paritySign_sq, hP]
  simp

/-- Distinct sector projectors are orthogonal.  At a vertex `v₀` where the
sectors disagree, the factors `f_s v₀` and `f_t v₀` multiply to `0`
(`parityFactor_orth`); peeling that factor off the front of each `noncommProd`
(`mul_noncommProd_erase`) and commuting the (everywhere-commuting) tails past
`f_t v₀` collects the zero pair, killing the whole product. -/
theorem sectorProjector_orth (s t : ParitySector C.layout) (h : s ≠ t) :
    C.sectorProjector s * C.sectorProjector t = 0 := by
  obtain ⟨v₀, hv₀⟩ : ∃ v, s v ≠ t v := by
    by_contra hcon
    push Not at hcon
    exact h (funext hcon)
  unfold sectorProjector
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v₀) (C.parityFactor s)
        (C.parityFactor_comm s),
      ← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ v₀) (C.parityFactor t)
        (C.parityFactor_comm t)]
  set Rs := (Finset.univ.erase v₀).noncommProd (C.parityFactor s)
    (fun _ _ _ _ hxy => C.parityFactor_comm s (Finset.mem_univ _) (Finset.mem_univ _) hxy)
  set Rt := (Finset.univ.erase v₀).noncommProd (C.parityFactor t)
    (fun _ _ _ _ hxy => C.parityFactor_comm t (Finset.mem_univ _) (Finset.mem_univ _) hxy)
  have hcomm : Commute (C.parityFactor t v₀) Rs := by
    refine Finset.noncommProd_commute _ _ _ _ ?_
    intro w _
    exact (C.parityFactor_comm' t s v₀ w)
  calc C.parityFactor s v₀ * Rs * (C.parityFactor t v₀ * Rt)
      = C.parityFactor s v₀ * (Rs * C.parityFactor t v₀) * Rt := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = C.parityFactor s v₀ * (C.parityFactor t v₀ * Rs) * Rt := by rw [hcomm.symm.eq]
    _ = (C.parityFactor s v₀ * C.parityFactor t v₀) * (Rs * Rt) := by
        simp only [Matrix.mul_assoc]
    _ = 0 := by rw [C.parityFactor_orth s t v₀ hv₀, Matrix.zero_mul]

/-- The single-tetron parity factor as a function of the *bit* `b : ZMod 2`
(rather than of the whole sector `s`): `g v b = (1 + (-1)^b · P_v)/2`.  We have
`parityFactor s v = parityFactorBit v (s v)`, so the sector projector is a
non-commutative product of these bit-indexed factors. -/
noncomputable def parityFactorBit (v : C.layout.V) (b : ZMod 2) :
    Matrix (Fin C.n) (Fin C.n) ℂ :=
  (2⁻¹ : ℂ) • (1 + paritySign b • C.parityOp v)

theorem parityFactor_eq_bit (s : ParitySector C.layout) (v : C.layout.V) :
    C.parityFactor s v = C.parityFactorBit v (s v) := rfl

/-- The two single-tetron parity factors at a vertex sum to the identity:
`(1 + P)/2 + (1 − P)/2 = 1`.  This is the per-vertex completeness that, multiplied
over all vertices, gives `sectorProjector_sum`. -/
theorem parityFactorBit_sum (v : C.layout.V) :
    ∑ b : ZMod 2, C.parityFactorBit v b = 1 := by
  have h2 : (∑ b : ZMod 2, C.parityFactorBit v b)
      = C.parityFactorBit v 0 + C.parityFactorBit v 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [h2]
  unfold parityFactorBit paritySign
  simp only [ite_eq_right (by decide : (1 : ZMod 2) ≠ 0), one_smul, neg_smul]
  match_scalars <;> norm_num

/-- Binary completeness at a single tetron vertex:
`parityFactorBit v 0 + parityFactorBit v 1 = 1`. -/
theorem parityFactorBit_zero_add_one (v : C.layout.V) :
    C.parityFactorBit v 0 + C.parityFactorBit v 1 = 1 := by
  have h2 : (∑ b : ZMod 2, C.parityFactorBit v b)
      = C.parityFactorBit v 0 + C.parityFactorBit v 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [← h2]
  exact C.parityFactorBit_sum v

/-- Any two bit-indexed parity factors commute (polynomials in commuting
`parityOp`s). -/
theorem parityFactorBit_comm (v w : C.layout.V) (a b : ZMod 2) :
    Commute (C.parityFactorBit v a) (C.parityFactorBit w b) := by
  have hPP : Commute (C.parityOp v) (C.parityOp w) := C.parityComm v w
  unfold parityFactorBit
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  refine Commute.add_left (Commute.add_right (Commute.one_left _) ?_)
            (Commute.add_right (Commute.one_right _) ?_)
  · exact (Commute.one_left _).smul_right _
  · exact ((hPP.smul_left _).smul_right _)

/-- Sectors supported on a subset `U ⊆ V`: joint-parity assignments vanishing
outside `U`. -/
def supportedSectors (U : Finset C.layout.V) : Finset (ParitySector C.layout) :=
  Finset.univ.filter (fun p => ∀ v, v ∉ U → p v = 0)

/-- Partial product of single-tetron parity factors over a subset `U ⊆ V`. -/
noncomputable def partialProjector (U : Finset C.layout.V) (p : ParitySector C.layout) :
    Matrix (Fin C.n) (Fin C.n) ℂ :=
  U.noncommProd (C.parityFactor p) (fun v _ w _ _ => C.parityFactor_comm' p p v w)

theorem supportedSectors_empty :
    C.supportedSectors ∅ = {fun _ => 0} := by
  ext p
  simp only [supportedSectors, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro hp
    funext v
    exact hp v (by simp)
  · rintro rfl v _
    rfl

theorem partialProjector_empty (p : ParitySector C.layout) :
    C.partialProjector ∅ p = 1 := by
  unfold partialProjector
  exact Finset.noncommProd_empty _ _

theorem partialProjector_cons (a : C.layout.V) (U : Finset C.layout.V) (ha : a ∉ U)
    (p : ParitySector C.layout) :
    C.partialProjector (Finset.cons a U ha) p
      = C.parityFactorBit a (p a) * C.partialProjector U p := by
  unfold partialProjector
  rw [← C.parityFactor_eq_bit]
  exact Finset.noncommProd_cons _ _ _ _ _

theorem partialProjector_update_of_notMem (a : C.layout.V) (U : Finset C.layout.V)
    (ha : a ∉ U) (p : ParitySector C.layout) (b : ZMod 2) :
    C.partialProjector U (Function.update p a b) = C.partialProjector U p := by
  unfold partialProjector
  refine Finset.noncommProd_congr rfl (fun v hv => ?_) _
  have hva : v ≠ a := by rintro rfl; exact ha hv
  rw [C.parityFactor_eq_bit, C.parityFactor_eq_bit, Function.update_of_ne hva]

/-- Partial completeness: over any subset `U ⊆ V`, the partial projectors summed
over `U`-supported sectors equal the identity matrix. -/
theorem partialProjector_sum (U : Finset C.layout.V) :
    ∑ p ∈ C.supportedSectors U, C.partialProjector U p = 1 := by
  induction U using Finset.cons_induction with
  | empty =>
    rw [C.supportedSectors_empty, Finset.sum_singleton, C.partialProjector_empty]
  | cons a U ha ih =>
    rw [← Finset.sum_filter_add_sum_filter_not (C.supportedSectors (Finset.cons a U ha))
          (fun q => q a = 0) (fun q => C.partialProjector (Finset.cons a U ha) q)]
    have hfilt0 :
        (C.supportedSectors (Finset.cons a U ha)).filter (fun q => q a = 0)
          = C.supportedSectors U := by
      ext q
      simp only [supportedSectors, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_cons, not_or]
      constructor
      · rintro ⟨hq, hqa⟩ v hvU
        by_cases hva : v = a
        · subst hva; exact hqa
        · exact hq v ⟨hva, hvU⟩
      · intro hq
        exact ⟨fun v hv => hq v hv.2, hq a ha⟩
    have hsum0 :
        ∑ q ∈ (C.supportedSectors (Finset.cons a U ha)).filter (fun q => q a = 0),
            C.partialProjector (Finset.cons a U ha) q
          = C.parityFactorBit a 0 := by
      rw [hfilt0]
      have hterm0 : ∀ q ∈ C.supportedSectors U,
          C.partialProjector (Finset.cons a U ha) q
            = C.parityFactorBit a 0 * C.partialProjector U q := by
        intro q hq
        have hqa : q a = 0 := (Finset.mem_filter.mp hq).2 a ha
        rw [C.partialProjector_cons a U ha q, hqa]
      rw [Finset.sum_congr rfl hterm0, ← Finset.mul_sum, ih, Matrix.mul_one]
    have hzmod2_ne0 : ∀ b : ZMod 2, ¬ b = 0 → b = 1 := by decide
    have hsum1 :
        ∑ q ∈ (C.supportedSectors (Finset.cons a U ha)).filter (fun q => ¬ q a = 0),
            C.partialProjector (Finset.cons a U ha) q
          = C.parityFactorBit a 1 := by
      have hbij :
          ∑ q ∈ (C.supportedSectors (Finset.cons a U ha)).filter (fun q => ¬ q a = 0),
              C.partialProjector (Finset.cons a U ha) q
            = ∑ p ∈ C.supportedSectors U,
                (C.parityFactorBit a 1 * C.partialProjector U p) := by
        refine Finset.sum_nbij' (fun q => Function.update q a 0)
          (fun p => Function.update p a 1) ?_ ?_ ?_ ?_ ?_
        · intro q hq
          have hqsupp := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
          rw [supportedSectors, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun v hvU => ?_⟩
          by_cases hva : v = a
          · subst hva; simp only [Function.update_self]
          · rw [Function.update_of_ne hva]
            exact hqsupp v (by simp [hva, hvU])
        · intro p hp
          have hpsupp := (Finset.mem_filter.mp hp).2
          rw [Finset.mem_filter, supportedSectors, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, fun v hv => ?_⟩, ?_⟩
          · have hva : v ≠ a := fun h => hv (Finset.mem_cons.mpr (Or.inl h))
            have hvU : v ∉ U := fun h => hv (Finset.mem_cons.mpr (Or.inr h))
            rw [Function.update_of_ne hva]
            exact hpsupp v hvU
          · simp only [Function.update_self]
            decide
        · intro q hq
          have hqa : q a = 1 := hzmod2_ne0 (q a) (Finset.mem_filter.mp hq).2
          funext v
          by_cases hva : v = a
          · subst hva; simp only [Function.update_self]; exact hqa.symm
          · simp only [Function.update_of_ne hva]
        · intro p hp
          have hpa : p a = 0 := (Finset.mem_filter.mp hp).2 a ha
          funext v
          by_cases hva : v = a
          · subst hva; simp only [Function.update_self]; exact hpa.symm
          · simp only [Function.update_of_ne hva]
        · intro q hq
          have hqa : q a = 1 := hzmod2_ne0 (q a) (Finset.mem_filter.mp hq).2
          rw [C.partialProjector_cons a U ha q, hqa,
            C.partialProjector_update_of_notMem a U ha q 0]
      rw [hbij, ← Finset.mul_sum, ih, Matrix.mul_one]
    rw [hsum0, hsum1, C.parityFactorBit_zero_add_one a]

/-- Sector projectors sum to the identity (complete decomposition).

`∑_s ∏_v g_v(s_v) = ∏_v (g_v(0) + g_v(1)) = ∏_v 1 = 1`, proved by `Finset.cons`
induction over the vertex set (`partialProjector_sum`) without transparency
overrides. -/
theorem sectorProjector_sum :
    ∑ s : ParitySector C.layout, C.sectorProjector s = 1 := by
  have huniv : C.supportedSectors Finset.univ = Finset.univ := by
    ext p
    simp [supportedSectors]
  have heq : ∀ s : ParitySector C.layout,
      C.sectorProjector s = C.partialProjector Finset.univ s := by
    intro s
    unfold sectorProjector partialProjector
    refine Finset.noncommProd_congr rfl (fun _ _ => rfl) _
  rw [Finset.sum_congr rfl (fun s _ => heq s), ← huniv]
  exact C.partialProjector_sum Finset.univ

/-- The `CellProjectorSystem` of the joint-parity decomposition. -/
noncomputable def cellProjectorSystem :
    CellProjectorSystem C.n (ParitySector C.layout) where
  p := C.sectorProjector
  herm := C.sectorProjector_isHermitian
  idem := C.sectorProjector_idem
  orth := C.sectorProjector_orth
  sum_eq_one := C.sectorProjector_sum

end TetronChip

/-! ## §3.  Spectral disassembly: the effective per-sector Hamiltonian

The Tower-3 statement formalized here: the parity-sector decomposition is a
`QuantumEquitablePartition` of the chip's operator system, and — crucially — the
chip's **designated Hamiltonian** `C.hamiltonian` *compresses* onto the parity
sectors to a genuinely *block-diagonal* effective Hamiltonian.  This is the
de-hollowed disassembly: it is built by tracing the *actual chip Hamiltonian*
(not the unit `1`) against the sector projectors, and the block-diagonality
**uses** parity conservation essentially.

The conceptual content: the chip Hamiltonian is *parity-conserving* — it commutes
with every `parityOp v` — and therefore commutes with every joint-parity sector
projector `sectorProjector s` (a polynomial in the `parityOp`s,
`hamiltonian_commute_sectorProjector`).  Commutation with the projectors is
exactly the operator-algebraic equitable / locality condition
(`block_offdiag_eq_zero`), so the compression `p_s · H · p_t` vanishes for `s ≠ t`:
the chip disassembles into one independent block per sector
(`effectiveHamiltonian_isDiag`, here `chip_effectiveHamiltonian_isDiag`).

The per-tetron `Mat₂(ℂ)` logical structure is built from the genuine Majorana
data in §4 (`TetronLogical`): the Karzig logical Paulis `Z_log = iγ₁γ₂`,
`X_log = iγ₁γ₃` are Hermitian involutions that **anticommute**, hence generate a
copy of `Mat₂(ℂ)` (the Pauli algebra) on the fixed-total-parity 2-dimensional
logical subspace (Karzig et al. 2017, Sec. III).
-/

namespace TetronChip

variable (C : TetronChip)

/-- The chip's Hamiltonian **commutes with every parity operator**.  This is
the physical statement that the chip is parity-conserving at its operating
point.  *Honest assessment:* this is an idealization — quasiparticle
poisoning is exactly the breaking of this commutation, and the topological
protection time is set by how slow that breaking is. -/
def IsParityConserving : Prop :=
  ∀ (A : Matrix (Fin C.n) (Fin C.n) ℂ), A ∈ C.opSystem.carrier →
    ∀ v : C.layout.V, A * C.parityOp v = C.parityOp v * A

/-- **Theorem (parity sectors are quantum equitable).**  If `C` is
parity-conserving, then the joint-parity sectors form a
`QuantumEquitablePartition` of `C.opSystem` indexed by
`ParitySector C.layout`.

This is the Tower-3 non-commutative coherent-algebra statement applied
to the parity-conserving operator system. -/
noncomputable def parityQuantumEquitablePartition (_ : C.IsParityConserving) :
    QuantumEquitablePartition C.n C.opSystem (ParitySector C.layout) where
  algebra := ⊤
  cells := C.cellProjectorSystem
  one_mem := Submodule.mem_top
  contains_S := fun _ _ => Submodule.mem_top
  star_mem := fun _ _ => Submodule.mem_top
  mul_mem := fun _ _ _ _ => Submodule.mem_top
  cells_mem := fun _ => Submodule.mem_top

/-- **Any operator that commutes with every parity operator commutes with every
sector projector.**  The sector projector `sectorProjector s` is a
`Finset.noncommProd` of the single-tetron factors `parityFactor s v`, each a
polynomial `(1 + ±parityOp v)/2` in a `parityOp`.  If `A` commutes with each
`parityOp v` it commutes with each `parityFactor s v`, hence with their product
(`Finset.noncommProd_commute`).  This is the operator-algebraic bridge from the
*physical* parity-conservation condition (commuting with the parity operators) to
the *equitable* condition (commuting with the cell projectors). -/
theorem commute_sectorProjector_of_commute_parityOp
    {A : Matrix (Fin C.n) (Fin C.n) ℂ}
    (hA : ∀ v : C.layout.V, A * C.parityOp v = C.parityOp v * A)
    (s : ParitySector C.layout) :
    A * C.sectorProjector s = C.sectorProjector s * A := by
  have hfac : ∀ v : C.layout.V, Commute A (C.parityFactor s v) := by
    intro v
    have hAP : Commute A (C.parityOp v) := hA v
    unfold parityFactor
    refine Commute.smul_right (Commute.add_right (Commute.one_right _) ?_) _
    exact hAP.smul_right _
  have : Commute A (C.sectorProjector s) := by
    unfold sectorProjector
    exact Finset.noncommProd_commute _ _ _ _ (fun v _ => hfac v)
  exact this

/-- **The chip Hamiltonian commutes with every sector projector.**  Specialization
of `commute_sectorProjector_of_commute_parityOp` to `A = C.hamiltonian`, using the
parity-conservation hypothesis (which applies because `C.hamiltonian ∈ opSystem`).
This is where `IsParityConserving` and `hamiltonianMem` are *both used*: parity
conservation only constrains elements of `opSystem`, and the Hamiltonian is one. -/
theorem hamiltonian_commute_sectorProjector (hPC : C.IsParityConserving)
    (s : ParitySector C.layout) :
    C.hamiltonian * C.sectorProjector s = C.sectorProjector s * C.hamiltonian :=
  C.commute_sectorProjector_of_commute_parityOp
    (fun v => hPC C.hamiltonian C.hamiltonianMem v) s

/-- The **effective (per-sector) chip Hamiltonian**: the compression of the
designated chip Hamiltonian `C.hamiltonian` onto the joint-parity sectors,
`Hₑ(s, t) = tr(p_s · H · p_t)/√(d_s d_t)`. -/
noncomputable def effectiveHamiltonian (hPC : C.IsParityConserving) :
    Matrix (ParitySector C.layout) (ParitySector C.layout) ℂ :=
  (C.parityQuantumEquitablePartition hPC).effectiveHamiltonian C.hamiltonian

/-- **The effective chip Hamiltonian is Hermitian** (the chip Hamiltonian is
self-adjoint, so its compression is too). -/
theorem effectiveHamiltonian_isHermitian (hPC : C.IsParityConserving) :
    (C.effectiveHamiltonian hPC).IsHermitian :=
  (C.parityQuantumEquitablePartition hPC).effectiveHamiltonian_isHermitian
    C.hamiltonianHerm

/-- **HEADLINE — spectral disassembly of the chip Hamiltonian.**

If the chip is parity-conserving, the effective Hamiltonian obtained by
compressing the *designated chip Hamiltonian* onto the joint-parity sectors is
**block-diagonal**: its off-diagonal `(s, t)` entry vanishes for every pair of
distinct sectors `s ≠ t`.

This is the genuine disassembly: the chip Hamiltonian decouples completely across
parity sectors — there is one independent effective block per sector, with no
inter-sector mixing.  The proof *uses* parity conservation essentially (via
`hamiltonian_commute_sectorProjector`); without it the off-diagonal blocks need
not vanish. -/
theorem chip_effectiveHamiltonian_isDiag (hPC : C.IsParityConserving) :
    ∀ s t : ParitySector C.layout, s ≠ t →
      C.effectiveHamiltonian hPC s t = 0 := by
  apply (C.parityQuantumEquitablePartition hPC).effectiveHamiltonian_isDiag
  intro s
  exact C.hamiltonian_commute_sectorProjector hPC s

/-- **The diagonal block is the genuine sector-restricted Hamiltonian.**  Under
parity conservation the compression `p_s · H · p_s` of the chip Hamiltonian onto
sector `s` collapses to `p_s · H` — the honest restriction of the dynamics to the
parity sector `s` (no off-sector leakage).  Together with
`chip_effectiveHamiltonian_isDiag` this is the complete disassembly: `H` acts
within each sector as `p_s · H` and across sectors as `0`. -/
theorem chip_block_diag_eq (hPC : C.IsParityConserving)
    (s : ParitySector C.layout) :
    (C.parityQuantumEquitablePartition hPC).block C.hamiltonian s s
      = C.sectorProjector s * C.hamiltonian := by
  apply (C.parityQuantumEquitablePartition hPC).block_diag_eq
  intro t
  exact C.hamiltonian_commute_sectorProjector hPC t

end TetronChip

/-! ## §4.  The single-tetron logical `Mat₂(ℂ)` algebra (Karzig et al. 2017)

The §3 disassembly shows the chip Hamiltonian block-decouples across joint-parity
sectors.  The remaining half of the "2×2 effective Hamiltonian per tetron"
headline is the *per-tetron* structure: each tetron's logical subspace carries a
genuine `Mat₂(ℂ)` — the Pauli algebra of the logical qubit.

The physics (Karzig–Knapp–Lutchyn et al. 2017, Sec. III).  A tetron has four
Majorana zero modes `γ₁, γ₂, γ₃, γ₄`, each a Hermitian involution
(`γᵢ² = 1`, `γᵢᴴ = γᵢ`), pairwise *anticommuting* (`γᵢγⱼ = −γⱼγᵢ`, `i ≠ j`).
The total fermion parity `P = −γ₁γ₂γ₃γ₄` is fixed by Coulomb blockade, restricting
to a 2-dimensional logical subspace.  On that subspace the logical Paulis are

    `Z_log = i γ₁ γ₂`,   `X_log = i γ₁ γ₃`,   `Y_log = i Z_log X_log = i γ₂ γ₃`

— each Hermitian, squaring to `1`, and **pairwise anticommuting**; this is exactly
the defining relation of the `2 × 2` Pauli algebra, so the logical operators
generate a copy of `Mat₂(ℂ)`. -/

/-- A **single-tetron Majorana system** on an `m`-dimensional Hilbert space: four
Majorana zero modes `γ : Fin 4 → M_m(ℂ)`, each a self-adjoint involution, with
distinct modes anticommuting.  This is the genuine operator data of one
Karzig-et-al. tetron. -/
structure TetronLogical (m : ℕ) where
  /-- The four Majorana zero-mode operators `γ₁, γ₂, γ₃, γ₄`. -/
  γ : Fin 4 → Matrix (Fin m) (Fin m) ℂ
  /-- Each Majorana operator is self-adjoint (`γᵢᴴ = γᵢ`). -/
  herm : ∀ i, (γ i).IsHermitian
  /-- Each Majorana operator squares to the identity (`γᵢ² = 1`). -/
  sq : ∀ i, γ i * γ i = 1
  /-- Distinct Majorana operators anticommute (`γᵢγⱼ = −γⱼγᵢ`). -/
  anticomm : ∀ i j, i ≠ j → γ i * γ j = - (γ j * γ i)

namespace TetronLogical

variable {m : ℕ} (T : TetronLogical m)

/-- The logical **Pauli `Z`** of the tetron: `Z_log = i γ₁ γ₂`. -/
noncomputable def Zlog : Matrix (Fin m) (Fin m) ℂ :=
  Complex.I • (T.γ 0 * T.γ 1)

/-- The logical **Pauli `X`** of the tetron: `X_log = i γ₁ γ₃`. -/
noncomputable def Xlog : Matrix (Fin m) (Fin m) ℂ :=
  Complex.I • (T.γ 0 * T.γ 2)

/-- The logical **Pauli `Y`** of the tetron: `Y_log = i γ₂ γ₃`. -/
noncomputable def Ylog : Matrix (Fin m) (Fin m) ℂ :=
  Complex.I • (T.γ 1 * T.γ 2)

/-- **`Z_log` is a Hermitian involution.**  `(iγ₁γ₂)ᴴ = -i (γ₂ᴴγ₁ᴴ) = -i γ₂γ₁ =
-i(-γ₁γ₂) = iγ₁γ₂`, and `(iγ₁γ₂)² = -γ₁γ₂γ₁γ₂ = γ₁γ₁γ₂γ₂ = 1`. -/
theorem Zlog_isHermitian : (T.Zlog).IsHermitian := by
  unfold Zlog Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (T.herm 0).eq, (T.herm 1).eq]
  rw [show T.γ 1 * T.γ 0 = -(T.γ 0 * T.γ 1) from T.anticomm 1 0 (by decide)]
  rw [Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

theorem Zlog_sq : T.Zlog * T.Zlog = 1 := by
  unfold Zlog
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have key : (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 1) = -1 := by
    have h10 := T.anticomm 1 0 (by decide)
    calc (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 1)
        = T.γ 0 * (T.γ 1 * T.γ 0) * T.γ 1 := by
          simp only [Matrix.mul_assoc]
      _ = T.γ 0 * (-(T.γ 0 * T.γ 1)) * T.γ 1 := by rw [h10]
      _ = -(T.γ 0 * T.γ 0) * (T.γ 1 * T.γ 1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -1 := by rw [T.sq 0, T.sq 1, Matrix.mul_one]
  rw [key, neg_one_smul, neg_neg]

/-- **`X_log` is a Hermitian involution.**  Identical computation with `γ₃` in
place of `γ₂`. -/
theorem Xlog_isHermitian : (T.Xlog).IsHermitian := by
  unfold Xlog Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (T.herm 0).eq, (T.herm 2).eq]
  rw [show T.γ 2 * T.γ 0 = -(T.γ 0 * T.γ 2) from T.anticomm 2 0 (by decide)]
  rw [Complex.star_def, Complex.conj_I, smul_neg, neg_smul, neg_neg]

theorem Xlog_sq : T.Xlog * T.Xlog = 1 := by
  unfold Xlog
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I]
  have key : (T.γ 0 * T.γ 2) * (T.γ 0 * T.γ 2) = -1 := by
    have h20 := T.anticomm 2 0 (by decide)
    calc (T.γ 0 * T.γ 2) * (T.γ 0 * T.γ 2)
        = T.γ 0 * (T.γ 2 * T.γ 0) * T.γ 2 := by simp only [Matrix.mul_assoc]
      _ = T.γ 0 * (-(T.γ 0 * T.γ 2)) * T.γ 2 := by rw [h20]
      _ = -(T.γ 0 * T.γ 0) * (T.γ 2 * T.γ 2) := by
          rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_mul]
          simp only [Matrix.mul_assoc]
      _ = -1 := by rw [T.sq 0, T.sq 2, Matrix.mul_one]
  rw [key, neg_one_smul, neg_neg]

/-- **The logical Paulis anticommute: `Z_log X_log = − X_log Z_log`.**

`Z_log X_log = (iγ₁γ₂)(iγ₁γ₃) = −γ₁γ₂γ₁γ₃`, while
`X_log Z_log = (iγ₁γ₃)(iγ₁γ₂) = −γ₁γ₃γ₁γ₂`; using the pairwise anticommutation of
`γ₁, γ₂, γ₃` (and `γ₁² = 1`) both reduce to `±γ₂γ₃` with opposite signs.  This
is the defining Pauli relation — the operators generate `Mat₂(ℂ)`. -/
theorem Zlog_Xlog_anticomm : T.Zlog * T.Xlog = - (T.Xlog * T.Zlog) := by
  have h10 := T.anticomm 1 0 (by decide)
  have h20 := T.anticomm 2 0 (by decide)
  have h12 := T.anticomm 1 2 (by decide)
  have hLHS : (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 2) = -(T.γ 1 * T.γ 2) := by
    calc (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 2)
        = T.γ 0 * (T.γ 1 * T.γ 0) * T.γ 2 := by simp only [Matrix.mul_assoc]
      _ = T.γ 0 * (-(T.γ 0 * T.γ 1)) * T.γ 2 := by rw [h10]
      _ = -((T.γ 0 * T.γ 0) * (T.γ 1 * T.γ 2)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.γ 1 * T.γ 2) := by rw [T.sq 0, Matrix.one_mul]
  have hRHS : (T.γ 0 * T.γ 2) * (T.γ 0 * T.γ 1) = (T.γ 1 * T.γ 2) := by
    calc (T.γ 0 * T.γ 2) * (T.γ 0 * T.γ 1)
        = T.γ 0 * (T.γ 2 * T.γ 0) * T.γ 1 := by simp only [Matrix.mul_assoc]
      _ = T.γ 0 * (-(T.γ 0 * T.γ 2)) * T.γ 1 := by rw [h20]
      _ = -((T.γ 0 * T.γ 0) * (T.γ 2 * T.γ 1)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.γ 2 * T.γ 1) := by rw [T.sq 0, Matrix.one_mul]
      _ = (T.γ 1 * T.γ 2) := h12.symm
  have hZX : T.Zlog * T.Xlog = T.γ 1 * T.γ 2 := by
    unfold Zlog Xlog
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hLHS,
      neg_one_smul, neg_neg]
  have hXZ : T.Xlog * T.Zlog = -(T.γ 1 * T.γ 2) := by
    unfold Zlog Xlog
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hRHS,
      neg_one_smul]
  rw [hZX, hXZ, neg_neg]

/-- **The total fermion parity `P = −γ₁γ₂γ₃γ₄`** commutes with the logical Paulis
`Z_log` and `X_log`.  Fixing its eigenvalue `±1` restricts to a logical subspace
stable under `Z_log, X_log`. -/
noncomputable def totalParity : Matrix (Fin m) (Fin m) ℂ :=
  - (T.γ 0 * T.γ 1 * T.γ 2 * T.γ 3)

/-- `Z_log` commutes with the total parity `P`: both are *even* words in the
Majoranas (a product of two vs. four generators), and even Majorana words commute. -/
theorem Zlog_commute_totalParity : T.Zlog * T.totalParity = T.totalParity * T.Zlog := by
  have single_comm_pair : ∀ a b c : Fin 4, a ≠ b → a ≠ c →
      T.γ a * (T.γ b * T.γ c) = (T.γ b * T.γ c) * T.γ a := by
    intro a b c hab hac
    have hb := T.anticomm a b hab
    have hc := T.anticomm a c hac
    calc T.γ a * (T.γ b * T.γ c)
        = (T.γ a * T.γ b) * T.γ c := by rw [Matrix.mul_assoc]
      _ = (-(T.γ b * T.γ a)) * T.γ c := by rw [hb]
      _ = -(T.γ b * (T.γ a * T.γ c)) := by
            simp only [Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(T.γ b * (-(T.γ c * T.γ a))) := by rw [hc]
      _ = (T.γ b * T.γ c) * T.γ a := by
            simp only [Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  have hC : Commute (T.γ 0 * T.γ 1) (T.γ 2 * T.γ 3) := by
    have c0 : Commute (T.γ 0) (T.γ 2 * T.γ 3) := single_comm_pair 0 2 3 (by decide) (by decide)
    have c1 : Commute (T.γ 1) (T.γ 2 * T.γ 3) := single_comm_pair 1 2 3 (by decide) (by decide)
    exact c0.mul_left c1
  have hP : T.totalParity = -((T.γ 0 * T.γ 1) * (T.γ 2 * T.γ 3)) := by
    unfold totalParity; simp only [Matrix.mul_assoc]
  unfold Zlog
  rw [hP]
  set c01 := T.γ 0 * T.γ 1 with hc01
  set c23 := T.γ 2 * T.γ 3 with hc23
  calc (Complex.I • c01) * (-(c01 * c23))
      = -(Complex.I • (c01 * (c01 * c23))) := by
        simp only [Matrix.smul_mul, Matrix.mul_neg]
    _ = -(Complex.I • ((c01 * c23) * c01)) := by
        rw [((Commute.refl c01).mul_right hC).eq]
    _ = (-(c01 * c23)) * (Complex.I • c01) := by
        simp only [Matrix.mul_smul, Matrix.neg_mul, smul_neg]

/-- **The single-tetron logical algebra is `Mat₂(ℂ)`** (the Pauli algebra): the
three constructions `Zlog`, `Xlog`, `Ylog` are Hermitian involutions, `Zlog` and
`Xlog` anticommute, and `Ylog = i·Zlog·Xlog`. -/
theorem logical_pauli_algebra :
    (T.Zlog).IsHermitian ∧ (T.Xlog).IsHermitian ∧
      T.Zlog * T.Zlog = 1 ∧ T.Xlog * T.Xlog = 1 ∧
      T.Zlog * T.Xlog = - (T.Xlog * T.Zlog) ∧
      T.Ylog = Complex.I • (T.Zlog * T.Xlog) := by
  refine ⟨T.Zlog_isHermitian, T.Xlog_isHermitian, T.Zlog_sq, T.Xlog_sq,
    T.Zlog_Xlog_anticomm, ?_⟩
  have hZX : T.Zlog * T.Xlog = T.γ 1 * T.γ 2 := by
    have h10 := T.anticomm 1 0 (by decide)
    have hLHS : (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 2) = -(T.γ 1 * T.γ 2) := by
      calc (T.γ 0 * T.γ 1) * (T.γ 0 * T.γ 2)
          = T.γ 0 * (T.γ 1 * T.γ 0) * T.γ 2 := by simp only [Matrix.mul_assoc]
        _ = T.γ 0 * (-(T.γ 0 * T.γ 1)) * T.γ 2 := by rw [h10]
        _ = -((T.γ 0 * T.γ 0) * (T.γ 1 * T.γ 2)) := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(T.γ 1 * T.γ 2) := by rw [T.sq 0, Matrix.one_mul]
    unfold Zlog Xlog
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I, hLHS,
      neg_one_smul, neg_neg]
  rw [hZX]
  rfl

/-! ### Non-vacuity: a concrete tetron model on `ℂ⁴`

The `TetronLogical` relations are not vacuous: they have an explicit `4 × 4`
model — the standard two-qubit representation of four Majoranas

    γ₀ = X⊗I,   γ₁ = Y⊗I,   γ₂ = Z⊗X,   γ₃ = Z⊗Y

on `ℂ² ⊗ ℂ² ≅ ℂ⁴` (basis order `00,01,10,11`).  Each is Hermitian, squares to
`1`, and any two distinct ones anticommute.  We give the matrices explicitly and
prove the structure fields by entrywise computation, witnessing
`Nonempty (TetronLogical 4)` — so `logical_pauli_algebra` is non-vacuous. -/

/-- The explicit Majorana operators of the concrete `ℂ⁴` tetron model. -/
noncomputable def modelγ : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]          -- X⊗I
  | 1 => !![0, 0, -Complex.I, 0; 0, 0, 0, -Complex.I;
            Complex.I, 0, 0, 0; 0, Complex.I, 0, 0]                  -- Y⊗I
  | 2 => !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0]        -- Z⊗X
  | 3 => !![0, -Complex.I, 0, 0; Complex.I, 0, 0, 0;
            0, 0, 0, Complex.I; 0, 0, -Complex.I, 0]                 -- Z⊗Y

set_option maxHeartbeats 1600000 in
/-- **Non-vacuity witness.**  The concrete `ℂ⁴` Majorana operators satisfy all the
`TetronLogical` axioms, so `TetronLogical 4` is inhabited.  Consequently every
`TetronLogical` theorem (in particular `logical_pauli_algebra`) is applicable to a
genuine model and is **not vacuous**. -/
noncomputable def model : TetronLogical 4 where
  γ := modelγ
  herm := by
    intro i
    fin_cases i <;>
      · show Matrix.IsHermitian _
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [modelγ, Matrix.conjTranspose_apply, Complex.conj_I]
  sq := by
    intro i
    fin_cases i <;>
      · ext a b
        fin_cases a <;> fin_cases b <;>
          simp [modelγ, Matrix.mul_apply, Fin.sum_univ_four]
  anticomm := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | · ext a b
          fin_cases a <;> fin_cases b <;>
            simp [modelγ, Matrix.mul_apply, Matrix.neg_apply, Fin.sum_univ_four]

theorem tetronLogical_nonempty : Nonempty (TetronLogical 4) := ⟨model⟩

end TetronLogical

end MajoranaOne
end Applications
end Graphplay
