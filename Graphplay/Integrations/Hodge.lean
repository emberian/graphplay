/-
# Combinatorial Hodge theory

Finite semi-simplicial sets, their complex cochains, the coboundary `d` and its
adjoint `d*`, the Hodge Laplacian `L = d d* + d* d`, and the Hodge theorem:

* `coboundary_comp_coboundary` : `d ∘ d = 0`;
* `hodgeDecomp` : `Cᵏ⁺¹ = im d ⊔ im d* ⊔ ker L`, the three summands pairwise
  orthogonal (`inner_coboundary_coboundaryAdj`, `inner_coboundary_harmonic`,
  `inner_coboundaryAdj_harmonic`) and independent (`hodge_components_eq_zero`);
* `harmonic_eq_ker_inf_ker` : `ker L = ker d ⊓ ker d*`;
* `harmonicEquivCohomology` : `ker L ≃ ker d ⧸ im d`.

`SemiSimplicialSet.ofHypergraph` is the complex of ordered tuples contained in a
hyperedge of a `k`-uniform hypergraph, and `circle` is the one-vertex, one-edge
model of `S¹`, whose first cohomology is one-dimensional.

## References

* B. Eckmann, *Harmonische Funktionen und Randwertaufgaben in einem
  Komplex*, Comment. Math. Helv. 17 (1944/45).
* L.-H. Lim, *Hodge Laplacians on graphs*, SIAM Review 62 (2020).
* J. Friedman, *Computing Betti numbers via combinatorial
  Laplacians*, Algorithmica 21 (1998).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic
import Graphplay.Weighted
import Graphplay.Relational

open scoped Matrix
open Complex

universe u v w

namespace Graphplay
namespace Hodge

/-! ### 1. Finite semi-simplicial sets -/

/-- A finite **semi-simplicial set**: a finite type of `k`-simplices in each
dimension and face maps `∂ᵢ : simplex (k+1) → simplex k` for `0 ≤ i ≤ k+1`
satisfying the simplicial identity `∂ᵢ ∂ⱼ = ∂ⱼ₋₁ ∂ᵢ` for `i < j`. -/
structure SemiSimplicialSet where
  /-- The type of `k`-simplices. -/
  simplex      : ℕ → Type u
  [fintype     : ∀ k, Fintype (simplex k)]
  [decEq       : ∀ k, DecidableEq (simplex k)]
  /-- `face i s` is the `i`-th face of the `(k+1)`-simplex `s`. -/
  face         : ∀ {k}, Fin (k + 2) → simplex (k + 1) → simplex k
  /-- The simplicial identity `∂ᵢ ∂ⱼ = ∂ⱼ₋₁ ∂ᵢ` for `i < j`. -/
  face_face    : ∀ k (i : Fin (k + 2)) (j : Fin (k + 3)) (_h : (i : ℕ) < j)
      (s : simplex (k + 2)),
    face i (face j s) = face ⟨(j : ℕ) - 1, by omega⟩ (face ⟨i, by omega⟩ s)

attribute [instance] SemiSimplicialSet.fintype SemiSimplicialSet.decEq

namespace SemiSimplicialSet

/-- Deleting two entries of a tuple in either order: for `i < j`,
`removeNth i ∘ removeNth j = removeNth (j-1) ∘ removeNth i`. -/
theorem removeNth_removeNth {α : Type*} {k : ℕ} (i : Fin (k + 2)) (j : Fin (k + 3))
    (h : (i : ℕ) < j) (s : Fin (k + 3) → α) :
    Fin.removeNth i (Fin.removeNth j s)
      = Fin.removeNth (⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2))
          (Fin.removeNth (⟨i, by omega⟩ : Fin (k + 3)) s) := by
  funext m
  simp only [Fin.removeNth]
  congr 1
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all <;> omega

/-- The semi-simplicial set of a `k`-uniform hypergraph `H` on `V`: a
`j`-simplex is an ordered `(j+1)`-tuple of vertices all lying in one hyperedge
of `H`, and the `i`-th face deletes the `i`-th entry.  Tuples with repeated
entries are included; this is the ordered complex of the downward closure of
`H`, which computes the same cohomology as the unordered one. -/
noncomputable def ofHypergraph
    {V : Type u} [Fintype V] [DecidableEq V]
    (k : ℕ) (H : Graphplay.Hypergraph.KUniform k V) :
    SemiSimplicialSet.{u} where
  simplex j := {s : Fin (j + 1) → V // ∃ e : Fin k → V, H.rel () e ∧ ∀ i, s i ∈ Set.range e}
  fintype _j := by classical exact Subtype.fintype _
  decEq _j := inferInstance
  face {_j} i s := ⟨Fin.removeNth i s.1, by
    obtain ⟨e, he, hs⟩ := s.2
    exact ⟨e, he, fun m => hs _⟩⟩
  face_face j i l h s := Subtype.ext (removeNth_removeNth i l h s.1)

/-- A vertex of a hyperedge gives a simplex of `ofHypergraph k H` in every
dimension. -/
example {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ)
    (H : Graphplay.Hypergraph.KUniform k V) (e : Fin k → V) (he : H.rel () e)
    (i : Fin k) (j : ℕ) : Nonempty ((ofHypergraph k H).simplex j) :=
  ⟨(⟨fun _ => e i, e, he, fun _ => ⟨i, rfl⟩⟩ :
    {s : Fin (j + 1) → V // ∃ e : Fin k → V, H.rel () e ∧ ∀ i, s i ∈ Set.range e})⟩

/-- A hypergraph without hyperedges has no simplices. -/
example {V : Type u} [Fintype V] [DecidableEq V] (k : ℕ)
    (H : Graphplay.Hypergraph.KUniform k V) (hH : ∀ e, ¬ H.rel () e) (j : ℕ) :
    IsEmpty ((ofHypergraph k H).simplex j) :=
  ⟨fun (s : {s : Fin (j + 1) → V // ∃ e : Fin k → V, H.rel () e ∧ ∀ i, s i ∈ Set.range e}) =>
    s.2.elim fun e he => hH e he.1⟩

/-- The **circle**: one vertex, one edge both of whose faces are the vertex, and
no simplices of dimension `≥ 2`. -/
def circle : SemiSimplicialSet.{0} where
  simplex
    | 0 => Unit
    | 1 => Unit
    | _ + 2 => Empty
  fintype
    | 0 => inferInstanceAs (Fintype Unit)
    | 1 => inferInstanceAs (Fintype Unit)
    | _ + 2 => inferInstanceAs (Fintype Empty)
  decEq
    | 0 => inferInstanceAs (DecidableEq Unit)
    | 1 => inferInstanceAs (DecidableEq Unit)
    | _ + 2 => inferInstanceAs (DecidableEq Empty)
  face {k} _ s :=
    match k, s with
    | 0, _ => ()
    | 1, s => s.elim
    | _ + 2, s => s.elim
  face_face _ _ _ _ s := s.elim

end SemiSimplicialSet


/-! ### 2. Cochains, coboundary, and the Hodge Laplacian

The `k`-cochains are `Cochain X k := X.simplex k → ℂ`.  The coboundary is

    (d_k φ)(σ) = Σᵢ (-1)^i · φ (face i σ),

`d_k*` is its adjoint for the inner product `⟨φ, ψ⟩ = Σ_s conj(φ s) · ψ s`, and

    L_k = d_{k-1} ∘ d_{k-1}*  +  d_k* ∘ d_k.
-/

/-- `k`-cochains: complex-valued functions on `k`-simplices. -/
def Cochain (X : SemiSimplicialSet.{u}) (k : ℕ) : Type u :=
  X.simplex k → ℂ

namespace Cochain

variable {X : SemiSimplicialSet.{u}} {k : ℕ}

noncomputable instance : AddCommGroup (Cochain X k) :=
  Pi.addCommGroup
noncomputable instance : Module ℂ (Cochain X k) :=
  Pi.module _ _ _

/-- Canonical inner product on cochains. -/
noncomputable def inner (φ ψ : Cochain X k) : ℂ :=
  ∑ s, star (φ s) * ψ s

/-- The inner product with `0` on the right vanishes. -/
theorem inner_zero_right (φ : Cochain X k) : inner φ (0 : Cochain X k) = 0 := by
  unfold inner
  exact Finset.sum_eq_zero (fun s _ => by show star (φ s) * (0 : ℂ) = 0; rw [mul_zero])

/-- The inner product with `0` on the left vanishes. -/
theorem inner_zero_left (φ : Cochain X k) : inner (0 : Cochain X k) φ = 0 := by
  unfold inner
  exact Finset.sum_eq_zero (fun s _ => by
    show star (0 : ℂ) * φ s = 0; rw [star_zero, zero_mul])


/-- Additivity of the inner product in the right argument. -/
theorem inner_add_right (φ ψ χ : Cochain X k) :
    inner φ (ψ + χ) = inner φ ψ + inner φ χ := by
  unfold inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  show star (φ s) * (ψ s + χ s) = star (φ s) * ψ s + star (φ s) * χ s
  ring

/-- Additivity of the inner product in the left argument. -/
theorem inner_add_left (φ ψ χ : Cochain X k) :
    inner (φ + ψ) χ = inner φ χ + inner ψ χ := by
  unfold inner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  show star (φ s + ψ s) * χ s = star (φ s) * χ s + star (ψ s) * χ s
  rw [star_add]; ring

/-- Conjugate symmetry of the canonical inner product. -/
theorem inner_conj_symm (φ ψ : Cochain X k) :
    star (inner ψ φ) = inner φ ψ := by
  unfold inner
  rw [star_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [star_mul', star_star, mul_comm]

/-- The inner product of a cochain with itself has nonnegative real part
(in fact it is a nonnegative real). -/
theorem inner_self_re_nonneg (φ : Cochain X k) : 0 ≤ (inner φ φ).re := by
  unfold inner
  rw [Complex.re_sum]
  refine Finset.sum_nonneg (fun s _ => ?_)
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (φ s).re, sq_nonneg (φ s).im]

/-- Definiteness: `⟨φ, φ⟩ = 0` (a nonnegative real) forces `φ = 0`. -/
theorem inner_self_eq_zero {φ : Cochain X k} (h : inner φ φ = 0) : φ = 0 := by
  funext s
  -- the real part of `⟨φ, φ⟩` is `∑ ‖φ t‖²`, a sum of nonnegatives equal to 0
  have hre : (inner φ φ).re = 0 := by rw [h, Complex.zero_re]
  have hterm : ∀ t : X.simplex k, 0 ≤ (star (φ t) * φ t).re := by
    intro t
    rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (φ t).re, sq_nonneg (φ t).im]
  have hsum0 : (star (φ s) * φ s).re = 0 := by
    have hzero : ∀ t ∈ Finset.univ, (star (φ t) * φ t).re = 0 := by
      have := hre
      unfold inner at this
      rw [Complex.re_sum] at this
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hterm t)).mp this
    exact hzero s (Finset.mem_univ s)
  -- `(star (φ s) * φ s).re = ‖φ s‖²`, so it being 0 forces `φ s = 0`
  rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hsum0
  have : (φ s).re ^ 2 + (φ s).im ^ 2 = 0 := by nlinarith [hsum0]
  have hre0 : (φ s).re = 0 := by nlinarith [sq_nonneg (φ s).re, sq_nonneg (φ s).im]
  have him0 : (φ s).im = 0 := by nlinarith [sq_nonneg (φ s).re, sq_nonneg (φ s).im]
  have : φ s = 0 := by apply Complex.ext <;> simp [hre0, him0]
  exact this

end Cochain

/-- The coboundary operator `d_k : Cochain X k → Cochain X (k+1)`,
defined by the alternating-sum formula. -/
noncomputable def coboundary (X : SemiSimplicialSet.{u}) (k : ℕ) :
    Cochain X k →ₗ[ℂ] Cochain X (k + 1) where
  toFun φ := fun s =>
    ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i s)
  map_add' φ ψ := by
    funext s
    show (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * (φ + ψ) (X.face i s))
        = (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i s))
          + ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * ψ (X.face i s)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show ((-1 : ℂ) ^ (i : ℕ)) * (φ (X.face i s) + ψ (X.face i s))
        = ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i s)
          + ((-1 : ℂ) ^ (i : ℕ)) * ψ (X.face i s)
    ring
  map_smul' c φ := by
    funext s
    show (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * (c • φ) (X.face i s))
        = c • ∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i s)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    show ((-1 : ℂ) ^ (i : ℕ)) * (c * φ (X.face i s))
        = c • (((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i s))
    rw [smul_eq_mul]; ring

/-- Two consecutive coboundaries compose to zero: `d_{k+1} ∘ d_k = 0`. -/
theorem coboundary_comp_coboundary
    (X : SemiSimplicialSet.{u}) (k : ℕ)
    (φ : Cochain X k) :
    (coboundary X (k + 1)) (coboundary X k φ) = 0 := by
  funext s
  -- `(d (d φ)) s = ∑_{j,i} (-1)^(j+i) · φ (face i (face j s))`; a sign-reversing
  -- involution on pairs `(j, i)` (swapping the order of face deletion via the
  -- simplicial identity) cancels the whole sum.
  show (∑ j : Fin (k + 3), ((-1 : ℂ) ^ (j : ℕ)) *
        (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i (X.face j s)))) = (0 : Cochain X (k + 2)) s
  show (∑ j : Fin (k + 3), ((-1 : ℂ) ^ (j : ℕ)) *
        (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i (X.face j s)))) = 0
  -- collapse the double sum into a single sum over the product index set
  have hprod : (∑ j : Fin (k + 3), ((-1 : ℂ) ^ (j : ℕ)) *
        (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i (X.face j s))))
      = ∑ p : Fin (k + 3) × Fin (k + 2),
          ((-1 : ℂ) ^ ((p.1 : ℕ) + (p.2 : ℕ))) * φ (X.face p.2 (X.face p.1 s)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [pow_add]; ring
  rw [hprod]
  -- the sign-reversing involution
  apply Finset.sum_involution
    (g := fun (p : Fin (k + 3) × Fin (k + 2)) _ =>
      if hp : (p.2 : ℕ) < (p.1 : ℕ)
      then ((⟨(p.2 : ℕ), by omega⟩ : Fin (k + 3)), (⟨(p.1 : ℕ) - 1, by omega⟩ : Fin (k + 2)))
      else ((⟨(p.2 : ℕ) + 1, by omega⟩ : Fin (k + 3)), (⟨(p.1 : ℕ), by omega⟩ : Fin (k + 2))))
  · -- cancellation `f p + f (g p) = 0`
    rintro ⟨j, i⟩ _
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · simp only [dite_eq_left hlt]
      -- partner term, by the simplicial identity: face i (face j s) = face (j-1) (face i s)
      have hcc := X.face_face k i j hlt s
      show ((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) * φ (X.face i (X.face j s))
          + ((-1 : ℂ) ^ ((i : ℕ) + ((j : ℕ) - 1))) *
              φ (X.face ⟨(j : ℕ) - 1, by omega⟩ (X.face ⟨(i : ℕ), by omega⟩ s)) = 0
      rw [← hcc]
      -- signs `(-1)^(j+i)` and `(-1)^(i+(j-1))` are opposite (exponents differ by 1)
      have hsign : (-1 : ℂ) ^ ((i : ℕ) + ((j : ℕ) - 1)) = -((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) := by
        rw [show (j : ℕ) + (i : ℕ) = ((i : ℕ) + ((j : ℕ) - 1)) + 1 by omega, pow_succ]
        ring
      rw [hsign]; ring
    · simp only [dite_eq_right hlt]
      push Not at hlt
      -- here `i ≥ j`; partner is `(i+1, j)` and the simplicial identity runs the other way
      have hjlt : (j : ℕ) < (i : ℕ) + 1 := by omega
      have hcc := X.face_face k ⟨(j : ℕ), by omega⟩ ⟨(i : ℕ) + 1, by omega⟩ hjlt s
      show ((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) * φ (X.face i (X.face j s))
          + ((-1 : ℂ) ^ (((i : ℕ) + 1) + (j : ℕ))) *
              φ (X.face ⟨(j : ℕ), by omega⟩ (X.face ⟨(i : ℕ) + 1, by omega⟩ s)) = 0
      -- `hcc : face ⟨j⟩ (face ⟨i+1⟩ s) = face ⟨(i+1)-1⟩ (face ⟨j⟩ s) = face i (face j s)`
      rw [hcc]
      -- match the inner faces with the first term
      have hidx1 : (⟨(i + 1 : ℕ) - 1, by omega⟩ : Fin (k + 2)) = i := Fin.ext (by simp)
      have hidx2 : (⟨(j : ℕ), by omega⟩ : Fin (k + 3)) = j := Fin.ext (by simp)
      have hface : X.face (⟨(i + 1 : ℕ) - 1, by omega⟩ : Fin (k + 2))
            (X.face (⟨(j : ℕ), by omega⟩ : Fin (k + 3)) s)
          = X.face i (X.face j s) := by
        rw [hidx1, hidx2]
      rw [hface]
      rw [show ((i : ℕ) + 1) + (j : ℕ) = ((j : ℕ) + (i : ℕ)) + 1 by omega, pow_succ]
      ring
  · -- `f p ≠ 0 → g p ≠ p`: the involution has no fixed points (it changes the pair)
    rintro ⟨j, i⟩ _ _
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · simp only [dite_eq_left hlt]
      intro hcontra
      rw [Prod.mk.injEq] at hcontra
      have := hcontra.1
      have : (i : ℕ) = (j : ℕ) := by
        have h2 := congrArg Fin.val this; simpa using h2
      omega
    · simp only [dite_eq_right hlt]
      intro hcontra
      rw [Prod.mk.injEq] at hcontra
      have := hcontra.1
      have : (i : ℕ) + 1 = (j : ℕ) := by
        have h2 := congrArg Fin.val this; simpa using h2
      push Not at hlt; omega
  · -- `g (g p) = p` (the involution is its own inverse)
    rintro ⟨j, i⟩ _
    by_cases hlt : (i : ℕ) < (j : ℕ)
    · simp only [dite_eq_left hlt]
      -- partner `(i, j-1)`: since `j-1 ≥ i`, its branch is the `else` branch
      have hge : ¬ ((⟨(j : ℕ) - 1, by omega⟩ : Fin (k + 2)) : ℕ) < ((⟨(i : ℕ), by omega⟩ : Fin (k + 3)) : ℕ) := by
        show ¬ ((j : ℕ) - 1 < (i : ℕ)); omega
      simp only [dite_eq_right hge]
      (apply Prod.ext <;> apply Fin.ext <;> simp); omega
    · simp only [dite_eq_right hlt]
      push Not at hlt
      -- partner `(i+1, j)`: since `j ≤ i < i+1`, its branch is the `then` branch
      have hlt2 : ((⟨(j : ℕ), by omega⟩ : Fin (k + 2)) : ℕ) < ((⟨(i : ℕ) + 1, by omega⟩ : Fin (k + 3)) : ℕ) := by
        show (j : ℕ) < (i : ℕ) + 1; omega
      simp only [dite_eq_left hlt2]
      apply Prod.ext <;> apply Fin.ext <;> simp
  · -- `g p ∈ univ` trivially
    intro p _; apply Finset.mem_univ

/-- The adjoint coboundary `d_k* : Cochain X (k+1) → Cochain X k` is the
formal transpose with respect to the canonical inner product. -/
noncomputable def coboundaryAdj (X : SemiSimplicialSet.{u}) (k : ℕ) :
    Cochain X (k + 1) →ₗ[ℂ] Cochain X k where
  -- The explicit transpose of `coboundary X k` for the canonical inner
  -- product `⟨φ, ψ⟩ = Σ_s star(φ s) * ψ s`:
  --   `(d_k* ψ)(τ) = Σ_{σ : k+1-simplex} Σ_{i : face i σ = τ} (-1)^i · ψ σ`.
  -- The coefficients `(-1)^i` are real, so `⟨d_k φ, ψ⟩ = ⟨φ, d_k* ψ⟩`
  -- (`coboundary_adjoint`).
  toFun ψ := fun τ =>
    ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
      (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0)
  map_add' ψ χ := by
    funext τ
    show (∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * (ψ + χ) σ else 0))
        = (∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0))
          + ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * χ σ else 0)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : X.face i σ = τ
    · simp only [ite_eq_left h]
      show ((-1 : ℂ) ^ (i : ℕ)) * (ψ σ + χ σ)
          = ((-1 : ℂ) ^ (i : ℕ)) * ψ σ + ((-1 : ℂ) ^ (i : ℕ)) * χ σ
      ring
    · simp only [ite_eq_right h, add_zero]
  map_smul' c ψ := by
    funext τ
    show (∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * (c • ψ) σ else 0))
        = c • ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : X.face i σ = τ
    · simp only [ite_eq_left h]
      show ((-1 : ℂ) ^ (i : ℕ)) * (c * ψ σ)
          = c • (((-1 : ℂ) ^ (i : ℕ)) * ψ σ)
      rw [smul_eq_mul]; ring
    · simp only [ite_eq_right h, smul_zero]

/-- **Adjointness of the coboundary**: `⟨d_k φ, ψ⟩ = ⟨φ, d_k* ψ⟩` for the
canonical inner product on cochains.  Both sides expand to the same double
sum `∑_{σ, i} (-1)^i · star(φ (face i σ)) · ψ σ`. -/
theorem coboundary_adjoint (X : SemiSimplicialSet.{u}) (k : ℕ)
    (φ : Cochain X k) (ψ : Cochain X (k + 1)) :
    Cochain.inner (coboundary X k φ) ψ = Cochain.inner φ (coboundaryAdj X k ψ) := by
  -- LHS: `∑_σ star((d φ) σ) · ψ σ`; RHS: `∑_τ star(φ τ) · (d* ψ) τ`.
  show (∑ σ : X.simplex (k + 1),
        star (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i σ)) * ψ σ)
      = (∑ τ : X.simplex k, star (φ τ) *
          ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0))
  -- expand `star` of the sum on the LHS
  have hL : (∑ σ : X.simplex (k + 1),
        star (∑ i : Fin (k + 2), ((-1 : ℂ) ^ (i : ℕ)) * φ (X.face i σ)) * ψ σ)
      = ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
          ((-1 : ℂ) ^ (i : ℕ)) * star (φ (X.face i σ)) * ψ σ := by
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_mul', star_pow]
    simp only [star_neg, star_one]
  -- push the `star (φ τ)` into the inner double sum on the RHS, then collapse τ
  have hR : (∑ τ : X.simplex k, star (φ τ) *
          ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0))
      = ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
          ((-1 : ℂ) ^ (i : ℕ)) * star (φ (X.face i σ)) * ψ σ := by
    -- distribute `star (φ τ)` into the double sum, then reorder with `τ` innermost
    have hdist : (∑ τ : X.simplex k, star (φ τ) *
            ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
              (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0))
        = ∑ τ : X.simplex k, ∑ σ : X.simplex (k + 1), ∑ i : Fin (k + 2),
            star (φ τ) * (if X.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * ψ σ else 0) := by
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      rw [Finset.mul_sum]
    rw [hdist, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    -- `∑_τ star(φ τ) · (if face i σ = τ then (-1)^i ψ σ else 0)` collapses to `τ = face i σ`
    rw [Finset.sum_eq_single (X.face i σ)]
    · rw [ite_eq_left rfl]; ring
    · intro τ _ hτ; rw [ite_eq_right (fun h => hτ h.symm), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hL, hR]

/-- **Adjointness, other side**: `⟨d_k* ψ, φ⟩ = ⟨ψ, d_k φ⟩`. -/
theorem coboundaryAdj_adjoint (X : SemiSimplicialSet.{u}) (k : ℕ)
    (ψ : Cochain X (k + 1)) (φ : Cochain X k) :
    Cochain.inner (coboundaryAdj X k ψ) φ = Cochain.inner ψ (coboundary X k φ) := by
  rw [← Cochain.inner_conj_symm, ← coboundary_adjoint, Cochain.inner_conj_symm]

/-- **The Hodge Laplacian in dimension `k`:

    L_k = d_{k-1} ∘ d_{k-1}*  +  d_k* ∘ d_k.

For the `k = 0` case the first term is taken to be zero (no `d_{-1}`). -/
noncomputable def hodgeLaplacian (X : SemiSimplicialSet.{u}) (k : ℕ) :
    Cochain X k →ₗ[ℂ] Cochain X k :=
  match k with
  | 0       => (coboundaryAdj X 0).comp (coboundary X 0)
  | (k + 1) =>
      (coboundary X k).comp (coboundaryAdj X k)
        + (coboundaryAdj X (k + 1)).comp (coboundary X (k + 1))

/-- The Hodge Laplacian is Hermitian (self-adjoint with respect to the
canonical inner product on cochains).  This is immediate from `(A*A +
B*B)* = A*A + B*B`. -/
theorem hodgeLaplacian_isHermitian
    (X : SemiSimplicialSet.{u}) (k : ℕ) :
    ∀ φ ψ : Cochain X k,
      Cochain.inner (hodgeLaplacian X k φ) ψ
        = Cochain.inner φ (hodgeLaplacian X k ψ) := by
  intro φ ψ
  match k with
  | 0 =>
    -- `L = d* ∘ d`; move `d*` to the right then `d` back.
    show Cochain.inner ((coboundaryAdj X 0) ((coboundary X 0) φ)) ψ
        = Cochain.inner φ ((coboundaryAdj X 0) ((coboundary X 0) ψ))
    rw [coboundaryAdj_adjoint, ← coboundary_adjoint]
  | (k + 1) =>
    -- `L = d_k ∘ d_k*  +  d_{k+1}* ∘ d_{k+1}`; each summand is self-adjoint.
    show Cochain.inner
          ((coboundary X k) ((coboundaryAdj X k) φ)
            + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ)) ψ
        = Cochain.inner φ
          ((coboundary X k) ((coboundaryAdj X k) ψ)
            + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) ψ))
    -- inner is additive in each argument; split into the two summands
    rw [Cochain.inner_add_left, Cochain.inner_add_right]
    -- reduce back to the two adjoint identities, applied termwise
    have h1 : Cochain.inner ((coboundary X k) ((coboundaryAdj X k) φ)) ψ
        = Cochain.inner φ ((coboundary X k) ((coboundaryAdj X k) ψ)) := by
      rw [coboundary_adjoint, ← coboundaryAdj_adjoint]
    have h2 : Cochain.inner ((coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ)) ψ
        = Cochain.inner φ ((coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) ψ)) := by
      rw [coboundaryAdj_adjoint, ← coboundary_adjoint]
    rw [h1, h2]

/-- The Hodge Laplacian is positive semidefinite. -/
theorem hodgeLaplacian_psd
    (X : SemiSimplicialSet.{u}) (k : ℕ) (φ : Cochain X k) :
    (Cochain.inner φ (hodgeLaplacian X k φ)).re ≥ 0 := by
  match k with
  | 0 =>
    -- `⟨φ, d* d φ⟩ = ⟨d φ, d φ⟩ ≥ 0`
    show 0 ≤ (Cochain.inner φ ((coboundaryAdj X 0) ((coboundary X 0) φ))).re
    rw [← coboundary_adjoint]
    exact Cochain.inner_self_re_nonneg _
  | (k + 1) =>
    show 0 ≤ (Cochain.inner φ
        ((coboundary X k) ((coboundaryAdj X k) φ)
          + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ))).re
    -- split into the two PSD summands `⟨d* φ, d* φ⟩` and `⟨d φ, d φ⟩`
    have hadd : Cochain.inner φ
        ((coboundary X k) ((coboundaryAdj X k) φ)
          + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ))
        = Cochain.inner ((coboundaryAdj X k) φ) ((coboundaryAdj X k) φ)
          + Cochain.inner ((coboundary X (k + 1)) φ) ((coboundary X (k + 1)) φ) := by
      rw [Cochain.inner_add_right]
      congr 1
      · -- `⟨φ, d (d* φ)⟩ = ⟨d* φ, d* φ⟩`
        rw [← Cochain.inner_conj_symm, coboundaryAdj_adjoint, Cochain.inner_conj_symm]
      · -- `⟨φ, d* (d φ)⟩ = ⟨d φ, d φ⟩`
        rw [← coboundary_adjoint]
    rw [hadd, Complex.add_re]
    exact add_nonneg (Cochain.inner_self_re_nonneg _) (Cochain.inner_self_re_nonneg _)

/-- The space of **harmonic** `k`-cochains: the kernel of the Hodge
Laplacian. -/
noncomputable def harmonic (X : SemiSimplicialSet.{u}) (k : ℕ) :
    Submodule ℂ (Cochain X k) :=
  LinearMap.ker (hodgeLaplacian X k)


/-! ### 3. The Hodge theorem -/

/-- A cochain with `⟨φ, φ⟩ = 0` in real part is zero. -/
theorem Cochain.eq_zero_of_inner_self_re {X : SemiSimplicialSet.{u}} {k : ℕ}
    {φ : Cochain X k} (h : (Cochain.inner φ φ).re = 0) : φ = 0 := by
  apply Cochain.inner_self_eq_zero
  apply Complex.ext h
  have := Cochain.inner_conj_symm φ φ
  have h' := congrArg Complex.im this
  rw [Complex.star_def, Complex.conj_im] at h'
  rw [Complex.zero_im]; linarith

/-- **Harmonic = closed and co-closed.**  A `(k+1)`-cochain is in `ker L` iff
`d φ = 0` and `d* φ = 0`. -/
theorem harmonic_eq_ker_inf_ker (X : SemiSimplicialSet.{u}) (k : ℕ) :
    harmonic X (k + 1)
      = LinearMap.ker (coboundary X (k + 1)) ⊓ LinearMap.ker (coboundaryAdj X k) := by
  apply le_antisymm
  · intro φ hφ
    have hLφ : hodgeLaplacian X (k + 1) φ = 0 := hφ
    have hexpand : Cochain.inner φ (hodgeLaplacian X (k + 1) φ)
        = Cochain.inner ((coboundaryAdj X k) φ) ((coboundaryAdj X k) φ)
          + Cochain.inner ((coboundary X (k + 1)) φ) ((coboundary X (k + 1)) φ) := by
      have hLdef : hodgeLaplacian X (k + 1) φ
          = (coboundary X k) ((coboundaryAdj X k) φ)
            + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ) := rfl
      rw [hLdef, Cochain.inner_add_right]
      congr 1
      · rw [← Cochain.inner_conj_symm, coboundaryAdj_adjoint, Cochain.inner_conj_symm]
      · rw [← coboundary_adjoint]
    rw [hLφ, Cochain.inner_zero_right] at hexpand
    have hre := congrArg Complex.re hexpand.symm
    rw [Complex.add_re, Complex.zero_re] at hre
    have h1 := Cochain.inner_self_re_nonneg ((coboundaryAdj X k) φ)
    have h2 := Cochain.inner_self_re_nonneg ((coboundary X (k + 1)) φ)
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · exact Cochain.eq_zero_of_inner_self_re (by linarith)
    · exact Cochain.eq_zero_of_inner_self_re (by linarith)
  · intro φ hφ
    obtain ⟨hclosed, hcoclosed⟩ := Submodule.mem_inf.mp hφ
    have hd : (coboundary X (k + 1)) φ = 0 := hclosed
    have hdstar : (coboundaryAdj X k) φ = 0 := hcoclosed
    show (coboundary X k) ((coboundaryAdj X k) φ)
        + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) φ) = 0
    rw [hd, hdstar, map_zero, map_zero, add_zero]

/-- Exact and co-exact cochains are orthogonal: `⟨d α, d* β⟩ = ⟨d d α, β⟩ = 0`. -/
theorem inner_coboundary_coboundaryAdj (X : SemiSimplicialSet.{u}) (k : ℕ)
    (α : Cochain X k) (β : Cochain X (k + 2)) :
    Cochain.inner (coboundary X k α) (coboundaryAdj X (k + 1) β) = 0 := by
  rw [← coboundary_adjoint, coboundary_comp_coboundary, Cochain.inner_zero_left]

/-- Exact cochains are orthogonal to harmonic ones. -/
theorem inner_coboundary_harmonic (X : SemiSimplicialSet.{u}) (k : ℕ)
    (α : Cochain X k) {η : Cochain X (k + 1)} (hη : η ∈ harmonic X (k + 1)) :
    Cochain.inner (coboundary X k α) η = 0 := by
  rw [harmonic_eq_ker_inf_ker] at hη
  have h : coboundaryAdj X k η = 0 := (Submodule.mem_inf.mp hη).2
  rw [coboundary_adjoint, h, Cochain.inner_zero_right]

/-- Co-exact cochains are orthogonal to harmonic ones. -/
theorem inner_coboundaryAdj_harmonic (X : SemiSimplicialSet.{u}) (k : ℕ)
    (β : Cochain X (k + 2)) {η : Cochain X (k + 1)} (hη : η ∈ harmonic X (k + 1)) :
    Cochain.inner (coboundaryAdj X (k + 1) β) η = 0 := by
  rw [harmonic_eq_ker_inf_ker] at hη
  have h : coboundary X (k + 1) η = 0 := (Submodule.mem_inf.mp hη).1
  rw [coboundaryAdj_adjoint, h, Cochain.inner_zero_right]

/-- `ker L ⊔ im L = ⊤` for the self-adjoint Hodge Laplacian. -/
theorem harmonic_sup_range_hodgeLaplacian (X : SemiSimplicialSet.{u}) (k : ℕ) :
    harmonic X k ⊔ LinearMap.range (hodgeLaplacian X k) = ⊤ := by
  classical
  let : FiniteDimensional ℂ (Cochain X k) :=
    inferInstanceAs (FiniteDimensional ℂ (X.simplex k → ℂ))
  set L := hodgeLaplacian X k with hL
  show LinearMap.ker L ⊔ LinearMap.range L = ⊤
  have hdisj : Disjoint (LinearMap.ker L) (LinearMap.range L) := by
    rw [disjoint_iff_inf_le]
    intro φ hφ
    obtain ⟨hker, ψ, hψ⟩ := Submodule.mem_inf.mp hφ
    have hLφ : L φ = 0 := hker
    have hself : Cochain.inner φ φ = 0 := by
      have h1 : Cochain.inner φ φ = Cochain.inner (L ψ) φ := by rw [hψ]
      rw [h1, hodgeLaplacian_isHermitian X k ψ φ, hLφ, Cochain.inner_zero_right]
    have : φ = 0 := Cochain.inner_self_eq_zero hself
    rw [this]; exact Submodule.zero_mem _
  have hdim : Module.finrank ℂ (Cochain X k)
      ≤ Module.finrank ℂ (LinearMap.ker L) + Module.finrank ℂ (LinearMap.range L) := by
    rw [add_comm, LinearMap.finrank_range_add_finrank_ker]
  exact Submodule.eq_top_of_disjoint (LinearMap.ker L) (LinearMap.range L) hdim hdisj

/-- **Hodge decomposition** (Eckmann).  Every `(k+1)`-cochain is the sum of an
exact cochain `d α`, a co-exact cochain `d* β`, and a harmonic cochain. -/
theorem hodgeDecomp (X : SemiSimplicialSet.{u}) (k : ℕ) :
    LinearMap.range (coboundary X k) ⊔ LinearMap.range (coboundaryAdj X (k + 1))
      ⊔ harmonic X (k + 1) = ⊤ := by
  rw [eq_top_iff, ← harmonic_sup_range_hodgeLaplacian X (k + 1)]
  refine sup_le le_sup_right (le_sup_of_le_left ?_)
  rintro _ ⟨ψ, rfl⟩
  show (coboundary X k) ((coboundaryAdj X k) ψ)
      + (coboundaryAdj X (k + 1)) ((coboundary X (k + 1)) ψ) ∈ _
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨_, rfl⟩)
    (Submodule.mem_sup_right ⟨_, rfl⟩)

/-- **Uniqueness of the Hodge components.**  If an exact, a co-exact and a
harmonic cochain sum to zero then each of them is zero, so the decomposition of
`hodgeDecomp` is a direct sum. -/
theorem hodge_components_eq_zero (X : SemiSimplicialSet.{u}) (k : ℕ)
    (α : Cochain X k) (β : Cochain X (k + 2)) {η : Cochain X (k + 1)}
    (hη : η ∈ harmonic X (k + 1))
    (hsum : coboundary X k α + coboundaryAdj X (k + 1) β + η = 0) :
    coboundary X k α = 0 ∧ coboundaryAdj X (k + 1) β = 0 ∧ η = 0 := by
  set a := coboundary X k α with ha
  set b := coboundaryAdj X (k + 1) β with hb
  have hab : Cochain.inner a b = 0 := inner_coboundary_coboundaryAdj X k α β
  have haη : Cochain.inner a η = 0 := inner_coboundary_harmonic X k α hη
  have hbη : Cochain.inner b η = 0 := inner_coboundaryAdj_harmonic X k β hη
  have hba : Cochain.inner b a = 0 := by
    rw [← Cochain.inner_conj_symm, hab, star_zero]
  have hηa : Cochain.inner η a = 0 := by
    rw [← Cochain.inner_conj_symm, haη, star_zero]
  have hηb : Cochain.inner η b = 0 := by
    rw [← Cochain.inner_conj_symm, hbη, star_zero]
  have key : ∀ x : Cochain X (k + 1),
      Cochain.inner x (a + b + η) = 0 := fun x => by
    rw [hsum, Cochain.inner_zero_right]
  have ha0 : a = 0 := by
    apply Cochain.inner_self_eq_zero
    have := key a
    rwa [Cochain.inner_add_right, Cochain.inner_add_right, hab, haη, add_zero, add_zero] at this
  have hb0 : b = 0 := by
    apply Cochain.inner_self_eq_zero
    have := key b
    rwa [Cochain.inner_add_right, Cochain.inner_add_right, hba, hbη, zero_add, add_zero] at this
  have hη0 : η = 0 := by
    apply Cochain.inner_self_eq_zero
    have := key η
    rwa [Cochain.inner_add_right, Cochain.inner_add_right, hηa, hηb, zero_add, zero_add] at this
  exact ⟨ha0, hb0, hη0⟩

/-- Harmonic cochains are closed. -/
theorem harmonic_le_ker_coboundary (X : SemiSimplicialSet.{u}) (k : ℕ) :
    harmonic X (k + 1) ≤ LinearMap.ker (coboundary X (k + 1)) := by
  rw [harmonic_eq_ker_inf_ker]; exact inf_le_left

/-- The `(k+1)`-st cohomology `ker d_{k+1} ⧸ im d_k`. -/
abbrev Cohomology (X : SemiSimplicialSet.{u}) (k : ℕ) : Type u :=
  LinearMap.ker (coboundary X (k + 1)) ⧸
    (LinearMap.range (coboundary X k)).comap (LinearMap.ker (coboundary X (k + 1))).subtype

/-- The map sending a harmonic cochain to its cohomology class. -/
noncomputable def harmonicToCohomology (X : SemiSimplicialSet.{u}) (k : ℕ) :
    harmonic X (k + 1) →ₗ[ℂ] Cohomology X k :=
  (Submodule.mkQ _).comp (Submodule.inclusion (harmonic_le_ker_coboundary X k))

/-- Every cohomology class has exactly one harmonic representative. -/
theorem harmonicToCohomology_bijective (X : SemiSimplicialSet.{u}) (k : ℕ) :
    Function.Bijective (harmonicToCohomology X k) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨η, hη⟩ h0
    have hmem : (Submodule.inclusion (harmonic_le_ker_coboundary X k) ⟨η, hη⟩)
        ∈ (LinearMap.range (coboundary X k)).comap
            (LinearMap.ker (coboundary X (k + 1))).subtype :=
      (Submodule.Quotient.mk_eq_zero _).mp h0
    obtain ⟨α, hα⟩ : η ∈ LinearMap.range (coboundary X k) := hmem
    have hzero : Cochain.inner η η = 0 := by
      have := inner_coboundary_harmonic X k α hη
      rwa [hα] at this
    exact Subtype.ext (Cochain.inner_self_eq_zero hzero)
  · intro c
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.mkQ_surjective _ c
    have hz0 : coboundary X (k + 1) z = 0 := hz
    have htop : z ∈ LinearMap.range (coboundary X k)
        ⊔ LinearMap.range (coboundaryAdj X (k + 1)) ⊔ harmonic X (k + 1) := by
      rw [hodgeDecomp]; trivial
    obtain ⟨ab, hab, η, hη, rfl⟩ := Submodule.mem_sup.mp htop
    obtain ⟨a, ⟨α, rfl⟩, b, ⟨β, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hab
    have hηd : coboundary X (k + 1) η = 0 := harmonic_le_ker_coboundary X k hη
    have hb0 : coboundaryAdj X (k + 1) β = 0 := by
      have hdb : coboundary X (k + 1) (coboundaryAdj X (k + 1) β) = 0 := by
        have := hz0
        rwa [map_add, map_add, coboundary_comp_coboundary, hηd, zero_add, add_zero] at this
      apply Cochain.inner_self_eq_zero
      rw [coboundaryAdj_adjoint, hdb, Cochain.inner_zero_right]
    refine ⟨⟨η, hη⟩, ?_⟩
    show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq]
    refine ⟨-α, ?_⟩
    show coboundary X k (-α) = η - (coboundary X k α + coboundaryAdj X (k + 1) β + η)
    rw [hb0, map_neg]; abel

/-- **The Hodge isomorphism**: the harmonic `(k+1)`-cochains are isomorphic to
the `(k+1)`-st cohomology. -/
noncomputable def harmonicEquivCohomology (X : SemiSimplicialSet.{u}) (k : ℕ) :
    harmonic X (k + 1) ≃ₗ[ℂ] Cohomology X k :=
  LinearEquiv.ofBijective (harmonicToCohomology X k) (harmonicToCohomology_bijective X k)

/-- On the circle the coboundary `d₀` vanishes, so every `1`-cochain is
harmonic: `H¹(S¹) = C¹ ≠ 0`. -/
example : harmonic SemiSimplicialSet.circle 1 = ⊤ := by
  rw [harmonic_eq_ker_inf_ker, eq_top_iff]
  intro φ _
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  · show coboundary SemiSimplicialSet.circle 1 φ = 0
    funext s; exact s.elim
  · show coboundaryAdj SemiSimplicialSet.circle 0 φ = 0
    funext τ
    show (∑ σ : Unit, ∑ i : Fin 2,
        if SemiSimplicialSet.circle.face i σ = τ then ((-1 : ℂ) ^ (i : ℕ)) * φ σ else 0) = 0
    have h : ∀ (i : Fin 2) (σ : Unit), SemiSimplicialSet.circle.face i σ = τ := fun _ _ => rfl
    simp [Fin.sum_univ_two, h]

end Hodge
end Graphplay
