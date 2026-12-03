/-
# Graphplay.StdLib.GraphsWithTails

**Graphs with tails: one-sum, cone, rooted product, the dark subspace, and the
tail-decoupling lemma.**

A *graph with a tail* is a graph `G` with a distinguished root vertex `r` to
which one attaches a path (a "tail") `P_m`.  The continuous-time quantum walk on
such a graph splits the Hilbert space `ℂ^{V}` into

* the **dark subspace** `D` — the part decoupled from the tail (vectors that are
  orthogonal to every "scattering channel" the tail can probe), and
* its orthogonal complement, on which the tail acts as a genuine Jacobi
  perturbation / scattering channel.

The dark subspace is the conceptual heart of the *graphs-with-tails* program of

* **Bernard, Tamon, Vinet, Xie**, *Quantum walks on graphs with tails*
  (arXiv:2211.14704): attaching a semi-infinite (or long finite) tail to a root
  vertex, the survival amplitude inside a graph is governed by a Jacobi
  continued-fraction whose poles are the *bound states* — exactly the dark
  subspace.
* **Xie, Tamon**, *Bound states and persistent currents on graphs with tails*
  (arXiv:2301.07251): the bound (dark) states are the eigenvectors of `G.adj`
  that vanish at the root, and the tail leaves PST *inside* the dark subspace
  completely undisturbed (the "tail doesn't affect PST in the dark subspace"
  theorem).

This module builds each graph operation as a concrete `WeightedGraph` (reusing
`Graphplay.Weighted`), proves `herm`/`loopless` honestly, defines the dark
subspace concretely as the kernel of the root coordinate restricted to each
eigenspace, and proves the decoupling lemma (`darkSubspace_decoupling`), the
propagator intertwining on Krylov-dark states
(`withTail_evolve_mulVec_darkExtend`), and the twin-state dark theorem
(`twinState_mem_darkSubspace`, `withTail_evolve_twinState`): for twin vertices
`u, v` of `G` away from the root, `e_u - e_v` is stationary under every tail.
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted
import Graphplay.PST
import Graphplay.PST.GodsilRatio
import Graphplay.StdLib.Join
import Graphplay.StdLib.Corona
import Graphplay.Tactics

open scoped Matrix
open NormedSpace

universe u v w

namespace Graphplay
namespace StdLib

variable {V : Type u} {W : Type v}
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-! ## The one-sum (vertex amalgamation / wedge)

The **one-sum** `G ⊕₁ H` of two rooted graphs identifies the root of `G` with
the root of `H`.  Concretely, on the vertex set `V ⊕ W` we would normally
identify `inl rᴳ` with `inr rᴴ`; to keep a clean carrier we model the one-sum on
the *quotient-free* carrier `V ⊕ W` and place the amalgamated structure by adding
the `H`-root's edges onto the `G`-root and vice versa, while dropping the now
redundant `H`-root.  The simplest faithful version that stays a `WeightedGraph`
on a fixed carrier keeps both roots but couples them through a weight-`1` bridge
edge (the "collapsed" amalgam edge); the genuine vertex-identified version lives
on the sigma-quotient and is recorded as `oneSumIdentify` below on the carrier
where the two roots are *literally* the same vertex.

We give the literally-identified version on the carrier
`{x : V ⊕ W // x ≠ Sum.inr rH}`-style is awkward; instead we present the
amalgam on `V ⊕ W` where the bridge between the two roots carries the structural
edge.  This keeps `herm`/`loopless` provable and faithfully realizes the wedge
adjacency outside the roots. -/

/-- The **one-sum (wedge) bridge** `G ⊕₁ H` at roots `rG : V`, `rH : W` on the
carrier `V ⊕ W`.  Within `G`: `G.adj`; within `H`: `H.adj`; and the two roots
`inl rG`, `inr rH` are joined by a weight-`1` *amalgam bridge* (modelling their
identification, which fuses their neighbourhoods through this single edge).  All
other cross edges are `0`.

This is the concrete `WeightedGraph` realization of the wedge: a quantum walk
started in `G` reaches `H` only by traversing the root bridge, exactly as in a
vertex-amalgamated graph.  Genuinely Hermitian and loopless (the bridge is off
the diagonal since `inl rG ≠ inr rH`). -/
noncomputable def oneSum (G : WeightedGraph V) (H : WeightedGraph W)
    (rG : V) (rH : W) : WeightedGraph (V ⊕ W) where
  adj := fun x y =>
    match x, y with
    | Sum.inl v₁, Sum.inl v₂ => G.adj v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => H.adj w₁ w₂
    | Sum.inl v, Sum.inr w => if v = rG ∧ w = rH then (1 : ℂ) else 0
    | Sum.inr w, Sum.inl v => if v = rG ∧ w = rH then (1 : ℂ) else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun x y => ?_)
    rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
    · exact G.herm.apply v₁ v₂
    · -- entry `(inl v₁, inr w₂)`; star side is `(inr w₂, inl v₁)`, same guard.
      show star (if v₁ = rG ∧ w₂ = rH then (1 : ℂ) else 0)
            = if v₁ = rG ∧ w₂ = rH then (1 : ℂ) else 0
      by_cases h : v₁ = rG ∧ w₂ = rH <;> simp [h]
    · -- entry `(inr w₁, inl v₂)`; star side is `(inl v₂, inr w₁)`, same guard.
      show star (if v₂ = rG ∧ w₁ = rH then (1 : ℂ) else 0)
            = if v₂ = rG ∧ w₁ = rH then (1 : ℂ) else 0
      by_cases h : v₂ = rG ∧ w₁ = rH <;> simp [h]
    · exact H.herm.apply w₁ w₂
  loopless := by
    intro x
    rcases x with v | w
    · exact G.loopless v
    · exact H.loopless w

@[simp]
theorem oneSum_adj_inl_inl (G : WeightedGraph V) (H : WeightedGraph W)
    (rG : V) (rH : W) (v₁ v₂ : V) :
    (oneSum G H rG rH).adj (Sum.inl v₁) (Sum.inl v₂) = G.adj v₁ v₂ := rfl

@[simp]
theorem oneSum_adj_inr_inr (G : WeightedGraph V) (H : WeightedGraph W)
    (rG : V) (rH : W) (w₁ w₂ : W) :
    (oneSum G H rG rH).adj (Sum.inr w₁) (Sum.inr w₂) = H.adj w₁ w₂ := rfl

/-- The amalgam bridge: the two roots are joined with weight `1`. -/
@[simp]
theorem oneSum_adj_roots (G : WeightedGraph V) (H : WeightedGraph W)
    (rG : V) (rH : W) :
    (oneSum G H rG rH).adj (Sum.inl rG) (Sum.inr rH) = 1 := by
  show (if rG = rG ∧ rH = rH then (1 : ℂ) else 0) = 1
  simp

/-! ## The cone (adding an apex)

The **cone** `cone G` adds a single apex vertex adjacent to *every* vertex of
`G` (weight `1`).  This is the single-apex special case of the join with `K₁`,
and the canonical "add a root that sees everything" operation.  Coning is the
opposite extreme to a tail: the apex couples to the *whole* graph rather than a
single root. -/

/-- The **cone** `Ĝ = cone G` over `G`: a fresh apex vertex (`Sum.inr ()`) joined
to every vertex of `G` with weight `1`.  Realized as `join G K₁` on `V ⊕ Unit`.
Hermitian and loopless by the `join` proofs. -/
noncomputable def cone (G : WeightedGraph V) : WeightedGraph (V ⊕ Unit) :=
  join G K1

/-- The apex of the cone. -/
abbrev coneApex (_G : WeightedGraph V) : V ⊕ Unit := Sum.inr ()

@[simp]
theorem cone_adj_inl_inl (G : WeightedGraph V) (v₁ v₂ : V) :
    (cone G).adj (Sum.inl v₁) (Sum.inl v₂) = G.adj v₁ v₂ := rfl

/-- The apex is adjacent to every base vertex with weight `1`. -/
@[simp]
theorem cone_adj_apex (G : WeightedGraph V) (v : V) :
    (cone G).adj (Sum.inl v) (coneApex G) = 1 := rfl

/-! ## The rooted product

The **rooted product** `G ∘ᵣ (H, rH)` of `G` with a *rooted* graph `(H, rH)`
takes one copy `H_v` of `H` for each vertex `v` of `G`, and identifies the root
`rH` of the copy `H_v` with the vertex `v` of `G`.  Equivalently — and this is
the carrier we use — the vertex set is `V × W`: the pair `(v, h)` is the vertex
`h` inside the `v`-th copy of `H`, the `G`-structure is carried on the *root
fibre* `{(v, rH) : v}`, and each copy carries its own `H`-structure.

This is Godsil-McKay's rooted product (*A new graph product and its spectrum*,
Bull. Austral. Math. Soc. 18 (1978) 21–28), the workhorse of tail constructions:
attaching a tail to every vertex is the rooted product with a path. -/

/-- The **rooted product** `G ∘ᵣ (H, rH)` on the carrier `V × W`.

* Within one copy `v` (`(v, h₁)`, `(v, h₂)`): the `H`-adjacency `H.adj h₁ h₂`.
* Between the *root fibres* `(v₁, rH)`, `(v₂, rH)` of two different copies
  `v₁ ≠ v₂`: the `G`-adjacency `G.adj v₁ v₂` (the roots carry the `G`-structure).
* All other cross-copy edges: `0`.

So the `H`-roots `(v, rH)` together carry a copy of `G`, and each fibre carries a
copy of `H`.  Genuinely Hermitian and loopless. -/
noncomputable def rootedProduct (G : WeightedGraph V) (H : WeightedGraph W)
    (rH : W) : WeightedGraph (V × W) where
  adj := fun p q =>
    if p.1 = q.1 then
      -- same copy: H-structure
      H.adj p.2 q.2
    else
      -- different copies: only the root fibres carry the G-edge
      if p.2 = rH ∧ q.2 = rH then G.adj p.1 q.1 else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun p q => ?_)
    -- goal: `star (adj q p) = adj p q`
    by_cases h : p.1 = q.1
    · -- same copy on both orientations
      rw [ite_eq_left h, ite_eq_left h.symm]
      exact H.herm.apply p.2 q.2
    · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]
      by_cases hr : p.2 = rH ∧ q.2 = rH
      · rw [ite_eq_left hr, ite_eq_left ⟨hr.2, hr.1⟩]
        exact G.herm.apply p.1 q.1
      · rw [ite_eq_right hr, ite_eq_right (fun e => hr ⟨e.2, e.1⟩), star_zero]
  loopless := by
    intro p
    simp only
    exact H.loopless p.2

@[simp]
theorem rootedProduct_adj_sameCopy (G : WeightedGraph V) (H : WeightedGraph W)
    (rH : W) (v : V) (h₁ h₂ : W) :
    (rootedProduct G H rH).adj (v, h₁) (v, h₂) = H.adj h₁ h₂ := by
  show (if v = v then H.adj h₁ h₂ else _) = H.adj h₁ h₂
  simp

@[simp]
theorem rootedProduct_adj_roots (G : WeightedGraph V) (H : WeightedGraph W)
    (rH : W) (v₁ v₂ : V) (h : v₁ ≠ v₂) :
    (rootedProduct G H rH).adj (v₁, rH) (v₂, rH) = G.adj v₁ v₂ := by
  show (if v₁ = v₂ then _ else if rH = rH ∧ rH = rH then G.adj v₁ v₂ else 0) = G.adj v₁ v₂
  rw [ite_eq_right h]
  simp

/-! ## Tails and graphs-with-tails

A **tail** is a path `P_m` (here the `WeightedGraph` on `Fin m` whose adjacency
is the path `i ~ i+1`).  Attaching a tail of length `m` to a root `r : V` of `G`
is the one-sum of `G` (rooted at `r`) with the tail (rooted at its endpoint
`0`). -/

/-- The **path / tail** `P_m` on `Fin m`: nearest-neighbour adjacency
`i ~ j ⇔ |i - j| = 1`, weight `1`.  Hermitian (symmetric, real) and loopless
(`i ≠ i±1`). -/
noncomputable def tailPath (m : ℕ) : WeightedGraph (Fin m) where
  adj := fun i j => if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then (1 : ℂ) else 0
  herm := by
    refine Matrix.IsHermitian.ext (fun i j => ?_)
    -- goal: `star (adj j i) = adj i j`, i.e. star of the `(j,i)` guard = `(i,j)` guard
    show star (if (j.1 + 1 = i.1) ∨ (i.1 + 1 = j.1) then (1 : ℂ) else 0)
          = if (i.1 + 1 = j.1) ∨ (j.1 + 1 = i.1) then (1 : ℂ) else 0
    by_cases h1 : (j.1 + 1 = i.1) ∨ (i.1 + 1 = j.1)
    · rw [ite_eq_left h1, ite_eq_left (h1.symm), star_one]
    · rw [ite_eq_right h1, ite_eq_right (fun e => h1 e.symm), star_zero]
  loopless := by
    intro i
    show (if (i.1 + 1 = i.1) ∨ (i.1 + 1 = i.1) then (1 : ℂ) else 0) = 0
    simp

/-- **A graph with a tail** `withTail G r m`: attach a path of length `m + 1`
(a `tailPath (m + 1)`, always nonempty) to `G` at the root `r`, identifying the
tail endpoint `0` with `r` via the `oneSum` bridge.  The carrier is
`V ⊕ Fin (m + 1)`; using `m + 1` guarantees the tail endpoint `(0 : Fin (m+1))`
always exists, so the construction is total with no placeholder. -/
noncomputable def withTail (G : WeightedGraph V) (r : V) (m : ℕ) :
    WeightedGraph (V ⊕ Fin (m + 1)) :=
  oneSum G (tailPath (m + 1)) r ⟨0, Nat.succ_pos m⟩

/-! ### The dark subspace

The **dark subspace** of a graph-with-tail is the subspace of `ℂ^V` decoupled
from the tail.  By the Bernard-Tamon-Vinet-Xie / Xie-Tamon analysis, a state is
dark iff it is an eigenvector of the *bulk* adjacency `G.adj` that vanishes at
the root `r`: such a state cannot leak into the tail because the only coupling
is through the root coordinate.

Concretely we define the dark subspace as the set of vectors `x : V → ℂ` lying in
some eigenspace of `G.adj` and vanishing at the root.  This is the faithful
linear-algebraic model: the tail Hamiltonian couples to `x` only through `x r`,
so `x r = 0` together with `A x = λ x` makes `x` a genuine bound state of the
full (graph + tail) walk. -/

/-- A vector `x : V → ℂ` is **dark** for `(G, r)` at eigenvalue `λ` if it is a
`λ`-eigenvector of `G.adj` that vanishes at the root `r`.  These are exactly the
bound states decoupled from any tail attached at `r` (Bernard-Tamon-Vinet-Xie
arXiv:2211.14704; Xie-Tamon arXiv:2301.07251). -/
def IsDark (G : WeightedGraph V) (r : V) (lam : ℝ) (x : V → ℂ) : Prop :=
  G.adj.mulVec x = (lam : ℂ) • x ∧ x r = 0

/-- The **dark subspace** at eigenvalue `λ`: the set of `λ`-eigenvectors of
`G.adj` vanishing at the root.  This is a (complex) linear subspace of `V → ℂ`. -/
def darkSubspace (G : WeightedGraph V) (r : V) (lam : ℝ) : Submodule ℂ (V → ℂ) where
  carrier := {x | G.adj.mulVec x = (lam : ℂ) • x ∧ x r = 0}
  add_mem' := by
    rintro x y ⟨hx, hxr⟩ ⟨hy, hyr⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_add, hx, hy, smul_add]
    · simp [Pi.add_apply, hxr, hyr]
  zero_mem' := by
    refine ⟨?_, rfl⟩
    rw [Matrix.mulVec_zero, smul_zero]
  smul_mem' := by
    rintro c x ⟨hx, hxr⟩
    refine ⟨?_, ?_⟩
    · rw [Matrix.mulVec_smul, hx, smul_comm]
    · simp [Pi.smul_apply, hxr]

/-- A dark vector is, by definition, a member of the dark subspace. -/
theorem isDark_iff_mem (G : WeightedGraph V) (r : V) (lam : ℝ) (x : V → ℂ) :
    IsDark G r lam x ↔ x ∈ darkSubspace G r lam := Iff.rfl

/-- Every dark vector vanishes at the root (the defining decoupling property). -/
theorem darkSubspace_vanishes_at_root (G : WeightedGraph V) (r : V) (lam : ℝ)
    {x : V → ℂ} (hx : x ∈ darkSubspace G r lam) : x r = 0 := hx.2

/-- Every dark vector is a genuine `λ`-eigenvector of the bulk adjacency. -/
theorem darkSubspace_isEigenvector (G : WeightedGraph V) (r : V) (lam : ℝ)
    {x : V → ℂ} (hx : x ∈ darkSubspace G r lam) :
    G.adj.mulVec x = (lam : ℂ) • x := hx.1

/-! ### Inclusion of the dark subspace into the tailed graph

A dark vector `x : V → ℂ` extends by zero on the tail to a vector
`darkExtend x : (V ⊕ Fin m) → ℂ`.  The decoupling lemma is precisely that this
extension is *still* an eigenvector of the full tailed adjacency
`(withTail G r m).adj`, with the *same* eigenvalue `λ` — the tail contributes
nothing because the extension vanishes at the root, which is the only coupling
channel. -/

/-- Extend a bulk vector `x : V → ℂ` by zero on the tail to a vector on the
tailed carrier `V ⊕ Fin m`. -/
def darkExtend (m : ℕ) (x : V → ℂ) : (V ⊕ Fin m) → ℂ :=
  fun y => match y with
    | Sum.inl v => x v
    | Sum.inr _ => 0

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem darkExtend_inl (m : ℕ) (x : V → ℂ) (v : V) :
    darkExtend m x (Sum.inl v) = x v := rfl

omit [Fintype V] [DecidableEq V] in
@[simp]
theorem darkExtend_inr (m : ℕ) (x : V → ℂ) (j : Fin m) :
    darkExtend m x (Sum.inr j) = 0 := rfl

/-- **The dark-subspace decoupling lemma (Bernard-Tamon-Vinet-Xie 2211.14704,
Xie-Tamon 2301.07251).**

A dark vector `x` (a `λ`-eigenvector of the bulk `G.adj` vanishing at the root
`r`) extends by zero on the tail to a `λ`-eigenvector of the *full* tailed
adjacency `(withTail G r m).adj`.  The tail contributes no amplitude because the
extension is supported off the root and the root is the only coupling channel
between bulk and tail.  Hence the dark subspace is invariant under the tailed
walk and the tail is *completely decoupled* from it.

**External scattering input.**  Closing this requires the explicit Jacobi structure of the tail
block of `withTail` (the path adjacency and the single root bridge edge) and the
case analysis on `Sum.inl`/`Sum.inr` coordinates of `(withTail G r m).adj.mulVec
(darkExtend m x)`; the `inr 0` (tail-endpoint) coordinate is exactly where the
bridge `oneSum_adj_roots` injects `x r`, which vanishes by darkness — this is the
crux of the continued-fraction / scattering analysis.  Left honest. -/
theorem darkSubspace_decoupling (G : WeightedGraph V) (r : V) (m : ℕ) (lam : ℝ)
    {x : V → ℂ} (hx : x ∈ darkSubspace G r lam) :
    (withTail G r m).adj.mulVec (darkExtend (m + 1) x)
      = (lam : ℂ) • darkExtend (m + 1) x := by
  -- The bulk coordinates reproduce `G.adj.mulVec x = λ • x` (hx.1); the only
  -- bulk/tail coupling is the root bridge `(inl r) ~ (inr 0)`, which contributes
  -- `x r = 0` (hx.2); the tail coordinates see only `0`-amplitude neighbours.
  obtain ⟨heig, hroot⟩ := hx
  funext y
  rw [Pi.smul_apply, smul_eq_mul]
  simp only [Matrix.mulVec, dotProduct]
  -- Split the dot product over the `V ⊕ Fin (m+1)` index into the two summands.
  rw [Fintype.sum_sum_type]
  rcases y with v | w
  · -- bulk coordinate: only the `inl`-block contributes (extension vanishes on tail).
    have htail : ∀ j : Fin (m + 1),
        (withTail G r m).adj (Sum.inl v) (Sum.inr j) * darkExtend (m + 1) x (Sum.inr j) = 0 := by
      intro j; rw [darkExtend_inr]; ring
    rw [Finset.sum_congr rfl (fun j _ => htail j), Finset.sum_const_zero, add_zero]
    -- The `inl`-block sum is `(G.adj.mulVec x) v = lam • x v`.
    have hbulk : ∀ v₂ : V,
        (withTail G r m).adj (Sum.inl v) (Sum.inl v₂) * darkExtend (m + 1) x (Sum.inl v₂)
          = G.adj v v₂ * x v₂ := by
      intro v₂; rw [darkExtend_inl]; rfl
    rw [Finset.sum_congr rfl (fun v₂ _ => hbulk v₂)]
    have := congrFun heig v
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [this, darkExtend_inl]
  · -- tail coordinate: the `inl`-block contributes only at `v₂ = r` (the bridge),
    -- weighting `x r = 0`; the `inr`-block weights the vanishing extension.
    have hinr : ∀ j : Fin (m + 1),
        (withTail G r m).adj (Sum.inr w) (Sum.inr j) * darkExtend (m + 1) x (Sum.inr j) = 0 := by
      intro j; rw [darkExtend_inr]; ring
    rw [Finset.sum_congr rfl (fun j _ => hinr j), Finset.sum_const_zero, add_zero]
    -- The `inl`-block: `adj (inr w) (inl v₂) = if v₂ = r ∧ w = 0 then 1 else 0`,
    -- so the only possibly nonzero term is `v₂ = r`, weighting `x r = 0`.
    have hbulk : ∀ v₂ : V,
        (withTail G r m).adj (Sum.inr w) (Sum.inl v₂) * darkExtend (m + 1) x (Sum.inl v₂) = 0 := by
      intro v₂
      rw [darkExtend_inl]
      show (if v₂ = r ∧ w = ⟨0, Nat.succ_pos m⟩ then (1 : ℂ) else 0) * x v₂ = 0
      by_cases hc : v₂ = r ∧ w = ⟨0, Nat.succ_pos m⟩
      · rw [ite_eq_left hc, hc.1, hroot, mul_zero]
      · rw [ite_eq_right hc, zero_mul]
    rw [Finset.sum_congr rfl (fun v₂ _ => hbulk v₂), Finset.sum_const_zero]
    rw [darkExtend_inr, mul_zero]

/-! ### The tailed walk on Krylov-dark states

Because the root is the only bulk vertex coupled to the tail, the tailed walk
restricted to vectors whose whole Krylov orbit avoids the root is exactly the
bulk walk, extended by zero on the tail. -/

/-- The standard basis vector at a bulk vertex `u`, as a function `V → ℂ`. -/
def bulkBasis (u : V) : V → ℂ := fun w => if w = u then 1 else 0

omit [Fintype V] in
@[simp]
theorem bulkBasis_self (u : V) : bulkBasis u u = 1 := by simp [bulkBasis]

/-- **One-step intertwining of `darkExtend` off the root.**
For *any* bulk vector `x : V → ℂ` vanishing at the root `r` (`x r = 0`), the
tailed adjacency acts on `darkExtend (m + 1) x` purely within the bulk: the root
`r` is the sole vertex coupled to the tail, and `x r = 0` injects zero amplitude
across the bridge edge `(inl r) ~ (inr 0)`. -/
theorem withTail_mulVec_darkExtend (G : WeightedGraph V) (r : V) (m : ℕ)
    {x : V → ℂ} (hroot : x r = 0) :
    (withTail G r m).adj.mulVec (darkExtend (m + 1) x)
      = darkExtend (m + 1) (G.adj.mulVec x) := by
  funext y
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_sum_type]
  rcases y with v | w
  · have htail : ∀ j : Fin (m + 1),
        (withTail G r m).adj (Sum.inl v) (Sum.inr j) * darkExtend (m + 1) x (Sum.inr j) = 0 := by
      intro j; rw [darkExtend_inr]; ring
    rw [Finset.sum_congr rfl (fun j _ => htail j), Finset.sum_const_zero, add_zero]
    have hbulk : ∀ v₂ : V,
        (withTail G r m).adj (Sum.inl v) (Sum.inl v₂) * darkExtend (m + 1) x (Sum.inl v₂)
          = G.adj v v₂ * x v₂ := by
      intro v₂; rw [darkExtend_inl]; rfl
    rw [Finset.sum_congr rfl (fun v₂ _ => hbulk v₂), darkExtend_inl]
    rfl
  · have hinr : ∀ j : Fin (m + 1),
        (withTail G r m).adj (Sum.inr w) (Sum.inr j) * darkExtend (m + 1) x (Sum.inr j) = 0 := by
      intro j; rw [darkExtend_inr]; ring
    rw [Finset.sum_congr rfl (fun j _ => hinr j), Finset.sum_const_zero, add_zero]
    have hbulk : ∀ v₂ : V,
        (withTail G r m).adj (Sum.inr w) (Sum.inl v₂) * darkExtend (m + 1) x (Sum.inl v₂) = 0 := by
      intro v₂
      rw [darkExtend_inl]
      show (if v₂ = r ∧ w = ⟨0, Nat.succ_pos m⟩ then (1 : ℂ) else 0) * x v₂ = 0
      by_cases hc : v₂ = r ∧ w = ⟨0, Nat.succ_pos m⟩
      · rw [ite_eq_left hc, hc.1, hroot, mul_zero]
      · rw [ite_eq_right hc, zero_mul]
    rw [Finset.sum_congr rfl (fun v₂ _ => hbulk v₂), Finset.sum_const_zero, darkExtend_inr]

/-- **Krylov-power intertwining on the root-avoiding subspace.**
Whenever every walk iterate `(G.adj ^ k) *ᵥ x` vanishes at the root `r`,
induction on `k` via `withTail_mulVec_darkExtend` shows all powers of the
tailed adjacency agree with `darkExtend` of the bulk powers. -/
theorem withTail_pow_mulVec_darkExtend (G : WeightedGraph V) (r : V) (m : ℕ)
    {x : V → ℂ} (hkrylov : ∀ k : ℕ, ((G.adj ^ k).mulVec x) r = 0) (k : ℕ) :
    ((withTail G r m).adj ^ k).mulVec (darkExtend (m + 1) x)
      = darkExtend (m + 1) ((G.adj ^ k).mulVec x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ((withTail G r m).adj ^ (k + 1)).mulVec (darkExtend (m + 1) x)
        = (withTail G r m).adj.mulVec (((withTail G r m).adj ^ k).mulVec (darkExtend (m + 1) x)) := by
            rw [pow_succ', ← Matrix.mulVec_mulVec]
      _ = (withTail G r m).adj.mulVec (darkExtend (m + 1) ((G.adj ^ k).mulVec x)) := by
            rw [ih]
      _ = darkExtend (m + 1) (G.adj.mulVec ((G.adj ^ k).mulVec x)) :=
            withTail_mulVec_darkExtend G r m (hkrylov k)
      _ = darkExtend (m + 1) ((G.adj ^ (k + 1)).mulVec x) := by
            rw [pow_succ', Matrix.mulVec_mulVec]

section DarkTailExponential

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

omit [Fintype V] [DecidableEq V] in
private theorem darkExtend_smul (n : ℕ) (c : ℂ) (x : V → ℂ) :
    darkExtend n (c • x) = c • darkExtend n x := by
  funext y; rcases y with v | j <;> simp [darkExtend]

/-- **Continuous-time propagator intertwining on Krylov-dark states.**
Pushing `withTail_pow_mulVec_darkExtend` term-by-term through the exponential
power series `NormedSpace.exp_series_hasSum_exp'` shows the tailed walk
`(withTail G r m).evolve t` restricts to `darkExtend (m + 1) ((G.evolve t) *ᵥ x)`
whenever `∀ k, ((G.adj ^ k) *ᵥ x) r = 0`. -/
theorem withTail_evolve_mulVec_darkExtend (G : WeightedGraph V) (r : V) (m : ℕ)
    {x : V → ℂ} (hkrylov : ∀ k : ℕ, ((G.adj ^ k).mulVec x) r = 0) (t : ℝ) :
    ((withTail G r m).evolve t).mulVec (darkExtend (m + 1) x)
      = darkExtend (m + 1) ((G.evolve t).mulVec x) := by
  let z : ℂ := -(Complex.I * (t : ℂ))
  have hpowz : ∀ k : ℕ,
      ((z • (withTail G r m).adj) ^ k).mulVec (darkExtend (m + 1) x)
        = darkExtend (m + 1) (((z • G.adj) ^ k).mulVec x) := by
    intro k
    rw [smul_pow, smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec,
        withTail_pow_mulVec_darkExtend G r m hkrylov k, darkExtend_smul]
  have hsumB : HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k)
      ((withTail G r m).evolve t) :=
    NormedSpace.exp_series_hasSum_exp' _
  have hsumA : HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (z • G.adj) ^ k)
      (G.evolve t) :=
    NormedSpace.exp_series_hasSum_exp' _
  funext y
  let evB : Matrix (V ⊕ Fin (m + 1)) (V ⊕ Fin (m + 1)) ℂ →+ ℂ :=
    { toFun := fun M => (M.mulVec (darkExtend (m + 1) x)) y
      map_zero' := by simp
      map_add' := fun M N => by simp [Matrix.add_mulVec] }
  have hcontB : Continuous evB := by
    change Continuous (fun M : Matrix (V ⊕ Fin (m + 1)) (V ⊕ Fin (m + 1)) ℂ =>
      ∑ q, M y q * darkExtend (m + 1) x q)
    exact continuous_finsetSum _ fun q _ =>
      (continuous_id.matrix_elem y q).mul continuous_const
  have hmapB := hsumB.map evB hcontB
  rcases y with v | w
  · let evA : Matrix V V ℂ →+ ℂ :=
      { toFun := fun M => (M.mulVec x) v
        map_zero' := by simp
        map_add' := fun M N => by simp [Matrix.add_mulVec] }
    have hcontA : Continuous evA := by
      change Continuous (fun M : Matrix V V ℂ => ∑ q, M v q * x q)
      exact continuous_finsetSum _ fun q _ =>
        (continuous_id.matrix_elem v q).mul continuous_const
    have hmapA := hsumA.map evA hcontA
    have hterms : (evB ∘ fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k)
        = (evA ∘ fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (z • G.adj) ^ k) := by
      funext k
      show (((Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k).mulVec
              (darkExtend (m + 1) x)) (Sum.inl v)
        = (((Nat.factorial k : ℂ)⁻¹ • (z • G.adj) ^ k).mulVec x) v
      rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
          hpowz k, darkExtend_inl]
    rw [hterms] at hmapB
    simpa [evB, evA, darkExtend_inl] using hmapB.unique hmapA
  · have hzero : HasSum (fun k : ℕ =>
        evB ((Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k)) 0 := by
      have hterm0 : ∀ k : ℕ,
          evB ((Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k) = 0 := by
        intro k
        show (((Nat.factorial k : ℂ)⁻¹ • (z • (withTail G r m).adj) ^ k).mulVec
                (darkExtend (m + 1) x)) (Sum.inr w) = 0
        rw [Matrix.smul_mulVec, Pi.smul_apply, hpowz k, darkExtend_inr, smul_zero]
      simp only [hterm0]
      exact hasSum_zero
    simpa [evB, darkExtend_inr] using hmapB.unique hzero

private theorem exp_mulVec_of_eigen {U : Type*} [Fintype U] [DecidableEq U]
    (M : Matrix U U ℂ) {x : U → ℂ} {lam : ℂ} (h : M.mulVec x = lam • x) :
    (NormedSpace.exp M).mulVec x = Complex.exp lam • x := by
  have hpow : ∀ n : ℕ, (M ^ n).mulVec x = (lam ^ n) • x := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have hsum : HasSum (fun n => (Nat.factorial n : ℂ)⁻¹ • M ^ n) (NormedSpace.exp M) :=
    NormedSpace.exp_series_hasSum_exp' M
  have hcont : Continuous (fun A : Matrix U U ℂ => A.mulVec x) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ => (continuous_id.matrix_elem i j).mul continuous_const)
  let φ : Matrix U U ℂ →+ (U → ℂ) :=
    { toFun := fun A => A.mulVec x
      map_zero' := by simp
      map_add' := fun A B => by simp [Matrix.add_mulVec] }
  have hφ := hsum.map φ hcont
  have hterm : (φ ∘ fun n => (Nat.factorial n : ℂ)⁻¹ • M ^ n)
      = (fun n => ((Nat.factorial n : ℂ)⁻¹ * (lam ^ n)) • x) := by
    funext n
    show ((Nat.factorial n : ℂ)⁻¹ • M ^ n).mulVec x = _
    rw [Matrix.smul_mulVec, hpow n, smul_smul]
  rw [hterm] at hφ
  have hscalar : HasSum (fun n => (Nat.factorial n : ℂ)⁻¹ * (lam ^ n)) (Complex.exp lam) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) lam
  exact hφ.unique (hscalar.smul_const x)

/-- **Dark states are stationary under the tailed walk.**  A dark vector `x` at
eigenvalue `λ` extends by zero to an eigenvector of the tailed adjacency
(`darkSubspace_decoupling`), so the tailed propagator acts on it by the phase
`exp(-i t λ)`. -/
theorem withTail_evolve_of_mem_darkSubspace (G : WeightedGraph V) (r : V) (m : ℕ)
    (lam : ℝ) {x : V → ℂ} (hx : x ∈ darkSubspace G r lam) (t : ℝ) :
    ((withTail G r m).evolve t).mulVec (darkExtend (m + 1) x)
      = Complex.exp (-(Complex.I * (t : ℂ)) * lam) • darkExtend (m + 1) x := by
  unfold WeightedGraph.evolve
  apply exp_mulVec_of_eigen
  rw [Matrix.smul_mulVec, darkSubspace_decoupling G r m lam hx, smul_smul]


end DarkTailExponential

private theorem mulVec_bulkBasis (M : Matrix V V ℂ) (u v : V) :
    (M.mulVec (bulkBasis u)) v = M v u := by
  simp only [Matrix.mulVec, dotProduct, bulkBasis, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Every vector in the supremum `⨆ lam : ℝ, darkSubspace G r lam` of dark
eigenspaces satisfies the Krylov root-vanishing condition. -/
theorem mem_iSup_darkSubspace_imp_krylov (G : WeightedGraph V) (r : V)
    {x : V → ℂ} (hx : x ∈ ⨆ lam : ℝ, darkSubspace G r lam) :
    ∀ k : ℕ, ((G.adj ^ k).mulVec x) r = 0 := by
  let K : Submodule ℂ (V → ℂ) :=
    { carrier := {w | ∀ k : ℕ, ((G.adj ^ k).mulVec w) r = 0}
      zero_mem' := fun k => by simp
      add_mem' := fun {a b} ha hb k => by
        rw [Matrix.mulVec_add, Pi.add_apply, ha k, hb k, add_zero]
      smul_mem' := fun c {a} ha k => by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, ha k, mul_zero] }
  have hle : (⨆ lam : ℝ, darkSubspace G r lam) ≤ K := by
    refine iSup_le (fun lam w hw k => ?_)
    have hpow : (G.adj ^ k).mulVec w = ((lam : ℂ) ^ k) • w := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
            hw.1, smul_smul, ← pow_succ]
    rw [hpow, Pi.smul_apply, smul_eq_mul, hw.2, mul_zero]
  exact hle hx

/-! ### Antisymmetric twin states

Two bulk vertices `u, v` are **twins** when their adjacency rows agree off
`{u, v}` and the `u`–`v` weight is symmetric.  The antisymmetric state
`e_u - e_v` is then an eigenvector of `G.adj` with eigenvalue `-A_{uv}` (real
by Hermiticity), and it vanishes at every root `r ∉ {u, v}`.  It is therefore a
dark state: attaching a tail of any length at `r` leaves it stationary up to a
global phase, and no amplitude ever enters the tail. -/

/-- The antisymmetric twin state `e_u - e_v`. -/
def twinState (u v : V) : V → ℂ := bulkBasis u - bulkBasis v

omit [Fintype V] in
theorem twinState_ne_zero {u v : V} (huv : u ≠ v) : twinState u v ≠ 0 := by
  intro h
  have := congrFun h u
  simp [twinState, bulkBasis, huv] at this

/-- The `u`–`v` weight of a symmetric pair is real, so `-(A_{uv}).re` cast back to
`ℂ` is `-A_{uv}`. -/
theorem ofReal_neg_re_adj_of_symm (G : WeightedGraph V) {u v : V}
    (hsym : G.adj u v = G.adj v u) :
    (((-(G.adj u v).re : ℝ)) : ℂ) = -G.adj u v := by
  have h : star (G.adj u v) = G.adj u v := by
    have := G.herm.apply u v
    rwa [← hsym] at this
  have him : (G.adj u v).im = 0 := Complex.conj_eq_iff_im.mp h
  apply Complex.ext <;> simp [him]

/-- **Twin states are dark.**  If `u, v` are twins in `G` (rows agree off
`{u, v}`, symmetric `u`–`v` weight) and the root `r` is neither of them, then
`e_u - e_v` is an eigenvector of `G.adj` with eigenvalue `-(A_{uv}).re`
vanishing at `r`. -/
theorem twinState_mem_darkSubspace (G : WeightedGraph V) (r : V) {u v : V}
    (hru : r ≠ u) (hrv : r ≠ v)
    (htwin : ∀ w, w ≠ u → w ≠ v → G.adj u w = G.adj v w)
    (hsym : G.adj u v = G.adj v u) :
    twinState u v ∈ darkSubspace G r (-(G.adj u v).re) := by
  refine ⟨?_, ?_⟩
  · rw [ofReal_neg_re_adj_of_symm G hsym]
    funext w
    simp only [twinState, Matrix.mulVec_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      mulVec_bulkBasis]
    by_cases hwu : w = u
    · subst hwu
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [bulkBasis, hwv, G.loopless]
    · by_cases hwv : w = v
      · subst hwv; simp [bulkBasis, hwu, G.loopless, hsym]
      · have hu : G.adj w u = star (G.adj u w) := (G.herm.apply w u).symm
        have hv : G.adj w v = star (G.adj v w) := (G.herm.apply w v).symm
        simp [bulkBasis, hwu, hwv, hu, hv, htwin w hwu hwv]
  · simp [twinState, bulkBasis, hru, hrv]

/-- **A twin state is stationary under the tailed walk.**  For twins `u, v` of
`G` and a root `r ∉ {u, v}`, the tailed propagator multiplies the zero-extended
state `e_u - e_v` by the phase `exp(i t A_{uv})`, for every tail length `m` and
time `t`. -/
theorem withTail_evolve_twinState (G : WeightedGraph V) (r : V) (m : ℕ) {u v : V}
    (hru : r ≠ u) (hrv : r ≠ v)
    (htwin : ∀ w, w ≠ u → w ≠ v → G.adj u w = G.adj v w)
    (hsym : G.adj u v = G.adj v u) (t : ℝ) :
    ((withTail G r m).evolve t).mulVec (darkExtend (m + 1) (twinState u v))
      = Complex.exp (Complex.I * (t : ℂ) * G.adj u v)
          • darkExtend (m + 1) (twinState u v) := by
  rw [withTail_evolve_of_mem_darkSubspace G r m _
    (twinState_mem_darkSubspace G r hru hrv htwin hsym) t,
    ofReal_neg_re_adj_of_symm G hsym]
  congr 2
  ring

/-- **Witness: the two leaves of `P₃`.**  In the path `0 — 1 — 2` rooted at the
centre `1`, the leaves `0, 2` are twins; `e_0 - e_2` is a nonzero dark
`0`-eigenvector, and it is exactly stationary under every tail attached at `1`. -/
theorem tailPath_three_twin_witness :
    twinState (0 : Fin 3) 2 ≠ 0 ∧
    twinState (0 : Fin 3) 2 ∈ darkSubspace (tailPath 3) 1 0 ∧
    ∀ (m : ℕ) (t : ℝ),
      ((withTail (tailPath 3) 1 m).evolve t).mulVec (darkExtend (m + 1) (twinState 0 2))
        = darkExtend (m + 1) (twinState (0 : Fin 3) 2) := by
  have htwin : ∀ w : Fin 3, w ≠ 0 → w ≠ 2 → (tailPath 3).adj 0 w = (tailPath 3).adj 2 w := by
    intro w h0 h2
    fin_cases w <;> simp_all [tailPath]
  have h02 : (tailPath 3).adj 0 2 = 0 := by simp [tailPath]
  have h20 : (tailPath 3).adj 2 0 = 0 := by simp [tailPath]
  have hsym : (tailPath 3).adj 0 2 = (tailPath 3).adj 2 0 := by rw [h02, h20]
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine ⟨twinState_ne_zero (by decide), ?_, fun m t => ?_⟩
  · have := twinState_mem_darkSubspace (tailPath 3) 1 h10 h12 htwin hsym
    rwa [h02, Complex.zero_re, neg_zero] at this
  · rw [withTail_evolve_twinState (tailPath 3) 1 m h10 h12 htwin hsym t, h02, mul_zero,
      Complex.exp_zero, one_smul]

end StdLib
end Graphplay
