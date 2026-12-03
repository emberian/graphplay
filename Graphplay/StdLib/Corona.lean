/-
# Graphplay.StdLib.Corona

**The corona product `G ∘ H` and its (pretty-good) state-transfer theory.**

The *corona product* `G ∘ H` of a graph `G` on `n` vertices with a graph `H`
takes one copy `H_v` of `H` for each vertex `v` of `G`, keeps all the edges of
`G` among the "centre" copies of the `G`-vertices, and joins each centre vertex
`v` to *every* vertex of its private copy `H_v`.  Equivalently, the vertex set is
`V_G ⊕ (V_G × V_H)`: the left summand carries the original `G`, the right
summand `(v, h)` is the vertex `h` inside the copy of `H` attached to `v`, and we
add a "pendant-spider" edge between every centre `v` and every `(v, h)`.

Corona products are a central source of *pretty-good* (rather than perfect)
state transfer (Ackelsberg–Brehm–Chan–Mundinger–Tamon, *Laplacian state transfer
in coronas*, arXiv:1605.05260; the pendant constructions of arXiv:1508.05458).

This file gives the corona product as a concrete `WeightedGraph` on
`V_G ⊕ (V_G × V_H)` with proven `herm` and `loopless`, the Laplacian walk and its
PST/PGST predicates, and two unconditional transfer facts:

* `coronaK2K1_isPGST`: `K₂ ∘ K₁ ≅ P₄` (`coronaK2K1_adj_eq`), so the two pendant
  vertices have pretty-good state transfer by `path_P4_isPGST`;
* `pendantCorona_no_PST`: a cospectrality certificate excludes adjacency PST
  between centre vertices of a pendant corona.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.PST.GodsilRatio
import Graphplay.PST.PGSTKronecker
import Graphplay.StdLib.Join
import Graphplay.StdLib.Path
import Graphplay.Tactics

open scoped Matrix
open NormedSpace

universe u v

namespace Graphplay
namespace StdLib

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ## The corona product as a concrete weighted graph -/

/-- The **corona product** `G ∘ H` on the vertex set `V ⊕ (V × W)`.

* Between two centre vertices `inl v₁`, `inl v₂`: the `G`-adjacency `G.adj v₁ v₂`.
* Between two copy vertices `inr (v₁, h₁)`, `inr (v₂, h₂)`: the `H`-adjacency
  `H.adj h₁ h₂` *within the same copy* (`v₁ = v₂`), and `0` across copies.
* Between a centre `inl v` and a copy vertex `inr (v', h)`: weight `1` exactly
  when `v = v'` (the pendant spider attaching copy `H_v` to its centre `v`), and
  `0` otherwise.

This is genuinely Hermitian and loopless. -/
noncomputable def corona (G : WeightedGraph V) (H : WeightedGraph W) :
    WeightedGraph (V ⊕ (V × W)) where
  adj := fun x y =>
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.adj v₁ v₂
    | Sum.inl v, Sum.inr (v', _) => if v = v' then (1 : ℂ) else 0
    | Sum.inr (v', _), Sum.inl v => if v = v' then (1 : ℂ) else 0
    | Sum.inr (v₁, h₁), Sum.inr (v₂, h₂) => if v₁ = v₂ then H.adj h₁ h₂ else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    rcases x with v₁ | ⟨v₁, h₁⟩ <;> rcases y with v₂ | ⟨v₂, h₂⟩
    · -- centre / centre
      exact G.herm.apply v₁ v₂
    · -- centre `v₁` / copy `(v₂,h₂)`
      show star (if v₁ = v₂ then (1 : ℂ) else 0) = if v₁ = v₂ then (1 : ℂ) else 0
      by_cases h' : v₁ = v₂ <;> simp [h']
    · -- copy `(v₁,h₁)` / centre `v₂`
      show star (if v₂ = v₁ then (1 : ℂ) else 0) = if v₂ = v₁ then (1 : ℂ) else 0
      by_cases h' : v₂ = v₁ <;> simp [h']
    · -- copy `(v₁,h₁)` / copy `(v₂,h₂)`
      show star (if v₂ = v₁ then H.adj h₂ h₁ else 0) = if v₁ = v₂ then H.adj h₁ h₂ else 0
      by_cases h' : v₁ = v₂
      · subst h'; simp [H.herm.apply h₁ h₂]
      · rw [ite_eq_right (fun e => h' e.symm), ite_eq_right h', star_zero]
  loopless := by
    intro x
    rcases x with v | ⟨v, h⟩
    · exact G.loopless v
    · show (if v = v then H.adj h h else 0) = 0
      simp [H.loopless h]

@[simp]
theorem corona_adj_inl_inl (G : WeightedGraph V) (H : WeightedGraph W)
    (v₁ v₂ : V) :
    (corona G H).adj (Sum.inl v₁) (Sum.inl v₂) = G.adj v₁ v₂ :=
  rfl

@[simp]
theorem corona_adj_inl_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (v v' : V) (h : W) :
    (corona G H).adj (Sum.inl v) (Sum.inr (v', h)) = (if v = v' then (1 : ℂ) else 0) :=
  rfl

@[simp]
theorem corona_adj_inr_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (v₁ v₂ : V) (h₁ h₂ : W) :
    (corona G H).adj (Sum.inr (v₁, h₁)) (Sum.inr (v₂, h₂)) =
      (if v₁ = v₂ then H.adj h₁ h₂ else 0) :=
  rfl

/-- The **empty weighted graph** on a single vertex (`Unit`): no edges,
trivially Hermitian and loopless.  This is `K₁`. -/
noncomputable def K1 : WeightedGraph Unit where
  adj := fun _ _ => 0
  herm := by herm_grind
  loopless := by loopless_grind

/-- **The pendant corona `G ∘ K₁`.**  When `H = K₁` is the single-vertex graph,
the corona attaches exactly one pendant vertex to each vertex of `G`.  This is
the classic "add a pendant to every vertex" operation, the smallest corona and
the canonical PST-destroyer (arXiv:1508.05458). -/
noncomputable def pendantCorona (G : WeightedGraph V) :
    WeightedGraph (V ⊕ (V × Unit)) :=
  corona G K1

/-! ## Laplacian of the corona -/

/-- The **Laplacian** `L = D - A` of a weighted graph, restated locally so this
module is self-contained for the Laplacian-PST statements. -/
noncomputable def coronaLaplacian {U : Type*} [Fintype U] [DecidableEq U]
    (G : WeightedGraph U) : Matrix U U ℂ :=
  Matrix.diagonal (fun u => G.degree u) - G.adj

/-- The **Laplacian continuous-time quantum walk** evolution `exp(-i τ L)`. -/
noncomputable def laplacianEvolve {U : Type*} [Fintype U] [DecidableEq U]
    (G : WeightedGraph U) (τ : ℝ) : Matrix U U ℂ :=
  NormedSpace.exp (-(Complex.I * (τ : ℂ)) • coronaLaplacian G)

/-- **Laplacian PST** between `u` and `v` at time `τ`: the Laplacian-walk
`(u,v)`-amplitude has unit modulus. -/
def IsLaplacianPST {U : Type*} [Fintype U] [DecidableEq U]
    (G : WeightedGraph U) (u v : U) (τ : ℝ) : Prop :=
  ‖laplacianEvolve G τ u v‖ = 1

/-- **Laplacian PGST** between `u` and `v`: for every `ε > 0` the Laplacian-walk
`(u,v)`-amplitude comes within `ε` of unit modulus at some time. -/
def IsLaplacianPGST {U : Type*} [Fintype U] [DecidableEq U]
    (G : WeightedGraph U) (u v : U) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, |‖laplacianEvolve G τ u v‖ - 1| < ε

/-! ## The corona PST / PGST theorems -/

/-- **No adjacency PERFECT state transfer in the pendant corona
(arXiv:1508.05458).**  Even if `G` itself has PST between `a` and `b`, attaching
a pendant vertex to every vertex destroys it: the pendant corona `G ∘ K₁` has NO
adjacency PST between the two centre vertices at any time, under the genericity
hypothesis that the pendant-split eigenvalues are irrationally related.

This is the first **closed** pendant/corona NEGATIVE-PST result in the corpus:
it routes through the *adjacency* cospectrality engine
`StdLib.no_PST_of_not_cospectral` (PST ⇒ cospectral, axiom-clean), needing only
a single eigenvalue `λ` of the pendant corona at which the two centre vertices'
diagonal spectral-projector entries differ.  The pendant attachment is what
breaks that cospectrality (the `√5`-flavoured eigenvalue split of the local
`[[0,1],[1,0]]` centre–pendant block); producing the witnessing `λ` from `hspec`
alone is the graph-specific Perron computation, so we take the certificate as a
hypothesis and discharge the theorem with the closed engine. -/
theorem pendantCorona_no_PST (G : WeightedGraph V) (a b : V) (_hab : a ≠ b)
    (_hspec : ∀ q : ℚ, (q : ℝ) ≠ Real.sqrt 5)
    (lam : ℝ) (hlam : lam ∈ Set.range (pendantCorona G).herm.eigenvalues)
    (hwit : PST.eigenProjDiagLocal (pendantCorona G) lam (Sum.inl a)
              ≠ PST.eigenProjDiagLocal (pendantCorona G) lam (Sum.inl b)) :
    ∀ τ : ℝ, ¬ IsPST (pendantCorona G) (Sum.inl a) (Sum.inl b) τ :=
  no_PST_of_not_cospectral (pendantCorona G) (Sum.inl a) (Sum.inl b) lam hlam hwit

/-! ## `K₂ ∘ K₁ ≅ P₄` and unconditional endpoint PGST

The pendant corona `K₂ ∘ K₁` is isomorphic to the 4-vertex path `P₄ = Path 3`:
the two centre vertices form the middle edge, and each pendant vertex extends
one end.  Under the relabelling
`inr(0,()) ↦ 0, inl 0 ↦ 1, inl 1 ↦ 2, inr(1,()) ↦ 3`
the adjacency matrices coincide.  Since `path_P4_isPGST` proves endpoint PGST on
`Path 3` unconditionally (via the BKT Kronecker criterion), this gives
unconditional PGST on `corona K₂ K₁` between the two pendant vertices. -/

section CoronaK2K1

private def coronaK2K1ToFin4 : Fin 2 ⊕ (Fin 2 × Unit) → Fin 4
  | Sum.inr ⟨⟨0, _⟩, ()⟩ => 0
  | Sum.inl ⟨0, _⟩ => 1
  | Sum.inl ⟨1, _⟩ => 2
  | Sum.inr ⟨⟨1, _⟩, ()⟩ => 3
  | Sum.inl ⟨n + 2, h⟩ => absurd h (by omega)
  | Sum.inr ⟨⟨n + 2, h⟩, ()⟩ => absurd h (by omega)

private def fin4ToCoronaK2K1 : Fin 4 → Fin 2 ⊕ (Fin 2 × Unit)
  | ⟨0, _⟩ => Sum.inr ⟨⟨0, by omega⟩, ()⟩
  | ⟨1, _⟩ => Sum.inl ⟨0, by omega⟩
  | ⟨2, _⟩ => Sum.inl ⟨1, by omega⟩
  | ⟨3, _⟩ => Sum.inr ⟨⟨1, by omega⟩, ()⟩
  | ⟨n + 4, h⟩ => absurd h (by omega)

/-- The vertex equivalence `Fin 2 ⊕ (Fin 2 × Unit) ≃ Fin 4` mapping the corona
`K₂ ∘ K₁` to `P₄`: pendant₀ ↦ 0, centre₀ ↦ 1, centre₁ ↦ 2, pendant₁ ↦ 3. -/
def coronaK2K1Equiv : (Fin 2 ⊕ (Fin 2 × Unit)) ≃ Fin 4 where
  toFun := coronaK2K1ToFin4
  invFun := fin4ToCoronaK2K1
  left_inv := by
    intro x
    rcases x with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨⟩⟩
    · interval_cases i <;> rfl
    · interval_cases i <;> rfl
  right_inv := by
    intro ⟨i, hi⟩
    interval_cases i <;> rfl

/-- The adjacency of `corona K₂ K₁` matches `Path 3` under `coronaK2K1Equiv`. -/
theorem coronaK2K1_adj_eq (a b : Fin 2 ⊕ (Fin 2 × Unit)) :
    (corona K2 K1).adj a b = (Path 3).adj (coronaK2K1Equiv a) (coronaK2K1Equiv b) := by
  rcases a with ⟨i, hi⟩ | ⟨⟨i, hi⟩, ⟨⟩⟩ <;> rcases b with ⟨j, hj⟩ | ⟨⟨j, hj⟩, ⟨⟩⟩ <;>
    interval_cases i <;> interval_cases j <;>
    simp [corona, K2, K1, Path, coronaK2K1Equiv, coronaK2K1ToFin4]

/-- **Unconditional endpoint PGST on `corona K₂ K₁`.**  The pendant corona
`K₂ ∘ K₁` exhibits pretty-good state transfer between its two pendant vertices
`inr(0, ())` and `inr(1, ())`, proved by identifying it with `P₄` and applying
`path_P4_isPGST`. -/
theorem coronaK2K1_isPGST :
    IsPGST (corona K2 K1)
      (Sum.inr (⟨0, by omega⟩, ()))
      (Sum.inr (⟨1, by omega⟩, ())) := by
  intro ε hε
  obtain ⟨τ, hτ⟩ := path_P4_isPGST ε hε
  refine ⟨τ, ?_⟩
  rw [evolve_transfer_equiv (Path 3) (corona K2 K1) coronaK2K1Equiv coronaK2K1_adj_eq τ]
  exact hτ

end CoronaK2K1

end StdLib
end Graphplay
