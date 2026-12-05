/-
# Graphplay.ManyBody

**Second-quantized hopping matrices in the occupation-number basis.**

For a weighted graph `G` on `V` and `N` particles, the hopping Hamiltonian
`H_N = ∑_{u ≠ v} A(u,v) a†_u a_v` is written out as a matrix for three
statistics:

* **bosons**, indexed by occupation vectors `n : V → ℕ` with `∑ n = N`, with
  matrix elements `A(u,v) · √((n_u + 1) n_v)`;
* **fermions**, indexed by `0/1` occupation vectors, with the Jordan–Wigner sign
  `(-1)^{#occupied sites strictly between u and v}` in a fixed site order;
* **hard-core bosons**, indexed by injective tuples `Fin N → V`, with the bare
  hop amplitude.

`NParticleAdjacency_isHermitian` proves each of these matrices Hermitian and
`NParticleAdjacency_diag_zero` that its diagonal vanishes.

The walk of `N` distinguishable particles on tuple space, its propagator
factorization, the bosonic and fermionic state-transfer lifts and the product
equitable partition are in `Graphplay.StdLib.Feder`.

References:

  * D. M. Feder, "Perfect quantum state transfer with bosons",
    *Phys. Rev. Lett.* **97**, 180502 (2006).
  * Lieb, Schultz, Mattis, "Two soluble models of an antiferromagnetic
    chain", *Ann. Phys.* **16**, 407 (1961).
-/

import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Combinatorics.SimpleGraph.Basic
import Graphplay.Weighted

open scoped Matrix

universe u v w

namespace Graphplay

/-! ## 1.  Particle statistics -/

/-- The statistics of `N` indistinguishable walkers on a graph.

* `Boson` — symmetric under exchange, arbitrary occupation per site.
* `Fermion` — antisymmetric under exchange, at most one particle per site.
* `HardCore` — bosons with infinite on-site repulsion: at most one particle per
  site, no exchange sign.
-/
inductive ParticleStatistics
  | Boson
  | Fermion
  | HardCore
  deriving DecidableEq, Repr

/-! ## 2.  The N-particle hopping matrix -/

/-- An occupation-number basis state of `N` indistinguishable particles on `V`:
a function `V → ℕ` summing to `N`. -/
structure OccupationVector (V : Type u) [Fintype V] (N : ℕ) where
  occ : V → ℕ
  totalEq : (∑ v, occ v) = N

namespace OccupationVector

variable {V : Type u} [Fintype V] [DecidableEq V] {N : ℕ}

/-- Apply a single hop `v ← u` between **distinct** sites `u ≠ v`: decrement
`u`, increment `v`. Returns `none` if `u` is unoccupied.

The `u ≠ v` hypothesis is the physical content of a hop: a particle moves
from one site to a *different* site.  Without it, the `if w = u` branch (which
is tested first) would shadow the increment at `v` when `u = v`, decreasing
the total occupation by one — so total-occupation conservation
requires `u ≠ v`. -/
noncomputable def hop (n : OccupationVector V N) (u v : V) (huv : u ≠ v) :
    Option (OccupationVector V N) :=
  if h : n.occ u = 0 then none
  else some
    { occ := fun w => if w = u then n.occ u - 1
                      else if w = v then n.occ v + 1
                      else n.occ w
      totalEq := by
        -- The total occupation is preserved by a hop between distinct sites.
        have hu : 1 ≤ n.occ u := Nat.one_le_iff_ne_zero.mpr h
        classical
        have hv_mem : v ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        -- On the doubly-erased index set the modified occupation equals `n.occ`.
        have hrest : (∑ w ∈ (Finset.univ.erase u).erase v,
              (if w = u then n.occ u - 1 else if w = v then n.occ v + 1 else n.occ w))
            = ∑ w ∈ (Finset.univ.erase u).erase v, n.occ w := by
          refine Finset.sum_congr rfl (fun w hw => ?_)
          rw [Finset.mem_erase] at hw
          obtain ⟨hwv, hw'⟩ := hw
          rw [Finset.mem_erase] at hw'
          obtain ⟨hwu, _⟩ := hw'
          rw [ite_eq_right hwu, ite_eq_right hwv]
        -- Extract sites `u` and `v` from both the new sum and `n.totalEq`.
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ _ hv_mem, hrest]
        rw [ite_eq_left rfl, ite_eq_right huv.symm, ite_eq_left rfl]
        have htot := n.totalEq
        rw [← Finset.add_sum_erase Finset.univ n.occ (Finset.mem_univ u),
            ← Finset.add_sum_erase _ n.occ hv_mem] at htot
        omega }

/-- The bosonic matrix element of the hop `u ← v`: `√((n_u + 1) n_v)` (with
the convention that the destination occupation increases by one). -/
noncomputable def bosonicHopAmpl (n : OccupationVector V N) (u v : V) : ℂ :=
  Real.sqrt ((n.occ u + 1 : ℝ) * (n.occ v : ℝ))

/-- The canonical linear index of a vertex, using the choice-fixed
`Fintype.equivFin` ordering on `V`.  This pins down the "site order" needed for
the Jordan–Wigner string. -/
noncomputable def siteIndex (w : V) : ℕ := ((Fintype.equivFin V) w).val

/-- The set of sites that lie **strictly between** `u` and `v` in the fixed
linear order (`min < · < max` of the two site indices). -/
noncomputable def betweenSites (u v : V) : Finset V :=
  Finset.univ.filter (fun w =>
    min (siteIndex u) (siteIndex v) < siteIndex w ∧
    siteIndex w < max (siteIndex u) (siteIndex v))

/-- The fermionic matrix element of the hop `u ← v`: the Jordan–Wigner string
sign `(-1)^(number of occupied sites strictly between u and v)`, with the
result `0` when either the source `v` is empty (no particle to move) or the
destination `u` is already occupied (Pauli exclusion), since fermions have
occupation in `{0,1}`.

Concretely: list the occupied sites strictly between `u` and `v` (in the fixed
site order from `siteIndex`); the creation/annihilation operators must
anticommute past each of those occupied modes, contributing one factor of `-1`
each.  The total sign is `(-1)^k` with `k` the count of such occupied sites. -/
noncomputable def fermionicHopSign (n : OccupationVector V N) (u v : V) : ℂ :=
  if n.occ v = 0 ∨ 1 ≤ n.occ u then 0
  else
    (-1 : ℂ) ^ ((betweenSites u v).filter (fun w => n.occ w = 1)).card

end OccupationVector

/-- The **`N`-particle hopping matrix** of a weighted graph `G`,
`H_N = ∑_{u ≠ v} A(u,v) a†_u a_v`, indexed by occupation vectors (`Boson`), by
`0/1` occupation vectors (`Fermion`) or by injective tuples (`HardCore`).  The
index type depends on the statistics, so the result is a pair
`⟨Idx, Matrix Idx Idx ℂ⟩`. -/
noncomputable def NParticleAdjacency
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (N : ℕ) (s : ParticleStatistics) :
    Σ (Idx : Type u), Matrix Idx Idx ℂ :=
  match s with
  | .HardCore =>
    -- One particle moves, the others stay; configurations are injective tuples.
    ⟨{x : Fin N → V // Function.Injective x},
     fun x y =>
       ∑ k : Fin N,
         (if (∀ i ≠ k, x.val i = y.val i) then G.adj (x.val k) (y.val k) else 0)⟩
  | .Boson =>
    -- Indexed by occupation vectors; matrix element of `a†_u a_v` is
    -- `√((n_u + 1) n_v) · A(u,v)` between `n` and `n - e_v + e_u`.
    --
    -- Concretely we sum over ordered pairs `(u, v)` of *distinct* sites: a
    -- pair contributes `A u v · √((n_u+1) n_v)` exactly when hopping a boson
    -- from `v` to `u` carries the source configuration `n` onto the target
    -- configuration `m` (compared on the underlying occupation functions).
    ⟨OccupationVector V N,
     fun n m =>
       ∑ u : V, ∑ v : V,
         if huv : u ≠ v then
           (match OccupationVector.hop n v u (huv.symm) with
            | some n' => if n'.occ = m.occ then
                           G.adj u v * OccupationVector.bosonicHopAmpl n u v
                         else 0
            | none => 0)
         else 0⟩
  | .Fermion =>
    -- Indexed by 0/1 occupation vectors; matrix element of `c†_u c_v` is the
    -- Jordan–Wigner sign (`fermionicHopSign`) times `A(u,v)`, summed over the
    -- distinct ordered pairs `(u, v)` whose hop carries `n` onto `m`.
    ⟨{n : OccupationVector V N // ∀ v, n.occ v ≤ 1},
     fun n m =>
       ∑ u : V, ∑ v : V,
         if huv : u ≠ v then
           (match OccupationVector.hop n.val v u (huv.symm) with
            | some n' => if n'.occ = m.val.occ then
                           G.adj u v * OccupationVector.fermionicHopSign n.val u v
                         else 0
            | none => 0)
         else 0⟩

/-- The occupation count, at site `w`, produced by a successful hop `u → v`
(i.e. when `hop n u v huv = some n'`): one removed from `u`, one added to `v`. -/
theorem OccupationVector.hop_some_occ_apply
    {V : Type u} [Fintype V] [DecidableEq V] {N : ℕ}
    (n : OccupationVector V N) (u v : V) (huv : u ≠ v) (n' : OccupationVector V N)
    (h : OccupationVector.hop n u v huv = some n') (w : V) :
    n'.occ w = if w = u then n.occ u - 1
               else if w = v then n.occ v + 1 else n.occ w := by
  unfold OccupationVector.hop at h
  by_cases h0 : n.occ u = 0
  · rw [dite_eq_left h0] at h; exact absurd h (by simp)
  · rw [dite_eq_right h0] at h
    have : n'.occ = fun w => if w = u then n.occ u - 1
                      else if w = v then n.occ v + 1 else n.occ w :=
      ((Option.some.injEq _ _).mp h.symm) ▸ rfl
    rw [this]

/-- A successful hop `u → v` requires the source `u` to be occupied. -/
theorem OccupationVector.hop_some_pos
    {V : Type u} [Fintype V] [DecidableEq V] {N : ℕ}
    (n : OccupationVector V N) (u v : V) (huv : u ≠ v) (n' : OccupationVector V N)
    (h : OccupationVector.hop n u v huv = some n') :
    n.occ u ≠ 0 := by
  unfold OccupationVector.hop at h
  by_cases h0 : n.occ u = 0
  · rw [dite_eq_left h0] at h; exact absurd h (by simp)
  · exact h0

/-- **Bosonic hopping matrix is Hermitian.**  The reverse hop `u → v` from `m`
matches the forward hop `v → u` from `n` (they are inverse hops carrying the
same configurations), the bosonic amplitudes coincide (both equal
`√((n_u+1) n_v)` once the configurations are pinned), and `G.adj` is Hermitian;
so swapping the summation indices `u ↔ v` and using `star (G.adj u v) = G.adj v u`
gives the conjugate-symmetry of the matrix. -/
theorem NParticleAdjacency_boson_isHermitian
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (N : ℕ) :
    ((NParticleAdjacency G N .Boson).2).IsHermitian := by
  classical
  refine Matrix.IsHermitian.ext ?_
  intro n m
  -- Reduce to the entrywise conjugate-symmetry of the bosonic hopping matrix.
  show star ((NParticleAdjacency G N .Boson).2 m n)
      = (NParticleAdjacency G N .Boson).2 n m
  show star (∑ u : V, ∑ v : V,
        if huv : u ≠ v then
          (match OccupationVector.hop m v u huv.symm with
           | some m' => if m'.occ = n.occ then
                          G.adj u v * OccupationVector.bosonicHopAmpl m u v else 0
           | none => 0) else 0)
      = ∑ u : V, ∑ v : V,
        if huv : u ≠ v then
          (match OccupationVector.hop n v u huv.symm with
           | some n' => if n'.occ = m.occ then
                          G.adj u v * OccupationVector.bosonicHopAmpl n u v else 0
           | none => 0) else 0
  -- Push `star` through both sums.
  rw [star_sum]
  simp only [star_sum]
  -- Swap the order of summation on the left so we can match index `(u,v)` of
  -- the left with `(v,u)` of the right.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
  -- Goal (after sum_comm): `star (term_{m n}(v, u)) = term_{n m}(u, v)`, where
  -- `term_{a b}(p, q)` is the `(p,q)`-summand.  We prove it for arbitrary `u, v`.
  by_cases huv : u ≠ v
  · -- both dite-guards (`v ≠ u` on the left, `u ≠ v` on the right) are positive.
    rw [dite_eq_left huv.symm, dite_eq_left huv]
    -- Analyse the two hops.
    cases hm : OccupationVector.hop m u v huv with
    | none =>
      -- Left summand is 0; show the right is too.
      simp only [star_zero]
      cases hn : OccupationVector.hop n v u huv.symm with
      | none => rfl
      | some n' =>
        -- If the right hop succeeds with `n'.occ = m.occ`, then `m.occ u ≥ 1`,
        -- contradicting `hop m u v = none` (which forces `m.occ u = 0`).
        by_cases hcond : n'.occ = m.occ
        · exfalso
          -- `n'.occ u = n.occ u + 1` (since `u ≠ v`), and `= m.occ u`.
          have hu := OccupationVector.hop_some_occ_apply n v u huv.symm n' hn u
          rw [ite_eq_right huv, ite_eq_left rfl] at hu
          have hmu := congrFun hcond u
          -- but `hop m u v = none` means `m.occ u = 0`.
          unfold OccupationVector.hop at hm
          by_cases hm0 : m.occ u = 0
          · omega
          · rw [dite_eq_right hm0] at hm; exact absurd hm (by simp)
        · simp only [ite_eq_right hcond]
    | some m' =>
      -- Left hop succeeds (`m.occ u ≠ 0`).  `m'.occ = m with u↓ v↑`.
      cases hn : OccupationVector.hop n v u huv.symm with
      | none =>
        -- Right hop fails: `n.occ v = 0`.  Then left condition `m'.occ = n.occ`
        -- would force `n.occ v = m.occ v + 1 ≥ 1`, contradiction; so left is 0.
        by_cases hcond : m'.occ = n.occ
        · exfalso
          have hv := OccupationVector.hop_some_occ_apply m u v huv m' hm v
          rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl] at hv
          have hmv := congrFun hcond v
          unfold OccupationVector.hop at hn
          by_cases hn0 : n.occ v = 0
          · omega
          · rw [dite_eq_right hn0] at hn; exact absurd hn (by simp)
        · simp only [ite_eq_right hcond, star_zero]
      | some n' =>
        -- The two conditions `m'.occ = n.occ` and `n'.occ = m.occ` are equivalent.
        -- `m'.occ w = if w=u then m_u-1 else if w=v then m_v+1 else m_w`
        -- `n'.occ w = if w=v then n_v-1 else if w=u then n_u+1 else n_w`
        have hmu : m.occ u ≠ 0 := OccupationVector.hop_some_pos m u v huv m' hm
        have hnv : n.occ v ≠ 0 := OccupationVector.hop_some_pos n v u huv.symm n' hn
        by_cases hcond : m'.occ = n.occ
        · -- Left condition holds; derive the right condition and amplitude equality.
          have hright : n'.occ = m.occ := by
            funext w
            have hnw := OccupationVector.hop_some_occ_apply n v u huv.symm n' hn w
            have hmw := congrFun hcond w
            rw [OccupationVector.hop_some_occ_apply m u v huv m' hm w] at hmw
            rw [hnw]
            by_cases hwu : w = u
            · subst hwu
              rw [ite_eq_right huv, ite_eq_left rfl]
              rw [ite_eq_left rfl] at hmw; omega
            · by_cases hwv : w = v
              · subst hwv
                rw [ite_eq_left rfl]
                rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl] at hmw; omega
              · rw [ite_eq_right hwv, ite_eq_right hwu]
                rw [ite_eq_right hwu, ite_eq_right hwv] at hmw; omega
          simp only [ite_eq_left hcond, ite_eq_left hright]
          rw [star_mul']
          -- `star (G.adj v u) = G.adj u v` and the amplitudes are equal reals.
          have hadj : star (G.adj v u) = G.adj u v := G.herm.apply u v
          have hampl : star (OccupationVector.bosonicHopAmpl m v u)
              = OccupationVector.bosonicHopAmpl n u v := by
            unfold OccupationVector.bosonicHopAmpl
            -- `m'.occ u = m_u - 1 = n_u` and `m'.occ v = m_v + 1 = n_v`.
            have hmu_eq : m.occ u = n.occ u + 1 := by
              have := congrFun hcond u
              rw [OccupationVector.hop_some_occ_apply m u v huv m' hm u, ite_eq_left rfl] at this
              omega
            have hmv_eq : m.occ v = n.occ v - 1 := by
              have := congrFun hcond v
              rw [OccupationVector.hop_some_occ_apply m u v huv m' hm v,
                ite_eq_right (Ne.symm huv), ite_eq_left rfl] at this
              omega
            rw [Complex.star_def, Complex.conj_ofReal]
            congr 2
            have hnv1 : 1 ≤ n.occ v := Nat.one_le_iff_ne_zero.mpr hnv
            rw [hmu_eq, hmv_eq]
            push_cast [Nat.cast_sub hnv1]
            ring
          rw [hadj, hampl, mul_comm]
        · -- Left condition fails; show the right one fails too.
          have hrightfail : n'.occ ≠ m.occ := by
            intro hr
            apply hcond
            funext w
            have hnw := congrFun hr w
            rw [OccupationVector.hop_some_occ_apply n v u huv.symm n' hn w] at hnw
            rw [OccupationVector.hop_some_occ_apply m u v huv m' hm w]
            by_cases hwu : w = u
            · subst hwu
              rw [ite_eq_left rfl]
              rw [ite_eq_right huv, ite_eq_left rfl] at hnw; omega
            · by_cases hwv : w = v
              · subst hwv
                rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl]
                rw [ite_eq_left rfl] at hnw; omega
              · rw [ite_eq_right hwu, ite_eq_right hwv]
                rw [ite_eq_right hwv, ite_eq_right hwu] at hnw; omega
          simp only [ite_eq_right hcond, ite_eq_right hrightfail, star_zero]
  · -- `u = v`: both dite-guards are negative.
    push Not at huv
    rw [dite_eq_right (by simp [huv]), dite_eq_right (by simp [huv]), star_zero]

/-- **The `N`-particle hopping matrix is Hermitian** for every statistics: the
reverse hop carries the conjugate host amplitude and the same bosonic amplitude
or Jordan–Wigner sign. -/
theorem NParticleAdjacency_isHermitian
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (N : ℕ) (s : ParticleStatistics) :
    ((NParticleAdjacency G N s).2).IsHermitian := by
  cases s with
  | Boson => exact NParticleAdjacency_boson_isHermitian G N
  | HardCore =>
    classical
    dsimp only [NParticleAdjacency]
    refine Matrix.IsHermitian.ext ?_
    intro x y
    rw [star_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases h : ∀ i ≠ k, x.val i = y.val i
    · have h' : ∀ i ≠ k, y.val i = x.val i := fun i hi => (h i hi).symm
      rw [ite_eq_left h, ite_eq_left h', G.herm.apply (x.val k) (y.val k)]
    · have h' : ¬ (∀ i ≠ k, y.val i = x.val i) := by
        intro hc; exact h (fun i hi => (hc i hi).symm)
      rw [ite_eq_right h, ite_eq_right h', star_zero]
  | Fermion =>
    -- The Jordan–Wigner string sign `fermionicHopSign` matches between
    -- forward/reverse hops: `betweenSites` is symmetric in `u, v`, the occupied
    -- sites strictly between `u` and `v` are unchanged by a hop on `u/v`, and the
    -- fermion exclusion constraint makes both sign guards inactive when the hops
    -- succeed.  The structure mirrors the bosonic case.
    refine Matrix.IsHermitian.ext ?_
    intro n m
    show star ((NParticleAdjacency G N .Fermion).2 m n)
        = (NParticleAdjacency G N .Fermion).2 n m
    show star (∑ u : V, ∑ v : V,
          if huv : u ≠ v then
            (match OccupationVector.hop m.val v u huv.symm with
             | some m' => if m'.occ = n.val.occ then
                            G.adj u v * OccupationVector.fermionicHopSign m.val u v else 0
             | none => 0) else 0)
        = ∑ u : V, ∑ v : V,
          if huv : u ≠ v then
            (match OccupationVector.hop n.val v u huv.symm with
             | some n' => if n'.occ = m.val.occ then
                            G.adj u v * OccupationVector.fermionicHopSign n.val u v else 0
             | none => 0) else 0
    rw [star_sum]
    simp only [star_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    by_cases huv : u ≠ v
    · rw [dite_eq_left huv.symm, dite_eq_left huv]
      cases hm : OccupationVector.hop m.val u v huv with
      | none =>
        simp only [star_zero]
        cases hn : OccupationVector.hop n.val v u huv.symm with
        | none => rfl
        | some n' =>
          by_cases hcond : n'.occ = m.val.occ
          · exfalso
            have hu := OccupationVector.hop_some_occ_apply n.val v u huv.symm n' hn u
            rw [ite_eq_right huv, ite_eq_left rfl] at hu
            have hmu := congrFun hcond u
            unfold OccupationVector.hop at hm
            by_cases hm0 : m.val.occ u = 0
            · omega
            · rw [dite_eq_right hm0] at hm; exact absurd hm (by simp)
          · simp only [ite_eq_right hcond]
      | some m' =>
        cases hn : OccupationVector.hop n.val v u huv.symm with
        | none =>
          by_cases hcond : m'.occ = n.val.occ
          · exfalso
            have hv := OccupationVector.hop_some_occ_apply m.val u v huv m' hm v
            rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl] at hv
            have hmv := congrFun hcond v
            unfold OccupationVector.hop at hn
            by_cases hn0 : n.val.occ v = 0
            · omega
            · rw [dite_eq_right hn0] at hn; exact absurd hn (by simp)
          · simp only [ite_eq_right hcond, star_zero]
        | some n' =>
          have hmu : m.val.occ u ≠ 0 := OccupationVector.hop_some_pos m.val u v huv m' hm
          have hnv : n.val.occ v ≠ 0 := OccupationVector.hop_some_pos n.val v u huv.symm n' hn
          by_cases hcond : m'.occ = n.val.occ
          · have hright : n'.occ = m.val.occ := by
              funext w
              have hnw := OccupationVector.hop_some_occ_apply n.val v u huv.symm n' hn w
              have hmw := congrFun hcond w
              rw [OccupationVector.hop_some_occ_apply m.val u v huv m' hm w] at hmw
              rw [hnw]
              by_cases hwu : w = u
              · subst hwu
                rw [ite_eq_right huv, ite_eq_left rfl]
                rw [ite_eq_left rfl] at hmw; omega
              · by_cases hwv : w = v
                · subst hwv
                  rw [ite_eq_left rfl]
                  rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl] at hmw; omega
                · rw [ite_eq_right hwv, ite_eq_right hwu]
                  rw [ite_eq_right hwu, ite_eq_right hwv] at hmw; omega
            simp only [ite_eq_left hcond, ite_eq_left hright]
            rw [star_mul']
            have hadj : star (G.adj v u) = G.adj u v := G.herm.apply u v
            -- The two relevant occupation values, via the hop relations and the
            -- fermion exclusion constraint, satisfy `n.occ u = 0`, `m.occ v = 0`.
            have hmu_eq : m.val.occ u = n.val.occ u + 1 := by
              have := congrFun hcond u
              rw [OccupationVector.hop_some_occ_apply m.val u v huv m' hm u, ite_eq_left rfl] at this
              omega
            have hmv_eq : m.val.occ v = n.val.occ v - 1 := by
              have := congrFun hcond v
              rw [OccupationVector.hop_some_occ_apply m.val u v huv m' hm v,
                ite_eq_right (Ne.symm huv), ite_eq_left rfl] at this
              omega
            have hnu0 : n.val.occ u = 0 := by
              have := m.property u; omega
            have hmv0 : m.val.occ v = 0 := by
              have := n.property v; omega
            -- Sign equality: both guards inactive, and the between-occupied counts agree.
            have hsign : OccupationVector.fermionicHopSign m.val v u
                = OccupationVector.fermionicHopSign n.val u v := by
              unfold OccupationVector.fermionicHopSign
              have hg1 : ¬ (m.val.occ u = 0 ∨ 1 ≤ m.val.occ v) := by
                push Not; exact ⟨hmu, by omega⟩
              have hg2 : ¬ (n.val.occ v = 0 ∨ 1 ≤ n.val.occ u) := by
                push Not; exact ⟨hnv, by omega⟩
              rw [ite_eq_right hg1, ite_eq_right hg2]
              congr 1
              -- `betweenSites v u = betweenSites u v`; and on between sites
              -- (which exclude `u, v`) the two occupations agree.
              have hbtw : OccupationVector.betweenSites (V := V) v u
                  = OccupationVector.betweenSites u v := by
                unfold OccupationVector.betweenSites
                refine Finset.filter_congr (fun w _ => ?_)
                rw [min_comm, max_comm]
              rw [hbtw]
              congr 1
              apply Finset.filter_congr
              intro w hw
              -- `w ∈ betweenSites u v` forces `w ≠ u` and `w ≠ v` (strict order).
              unfold OccupationVector.betweenSites at hw
              rw [Finset.mem_filter] at hw
              obtain ⟨_, hlo, hhi⟩ := hw
              have hwu : w ≠ u := by
                intro he
                have : OccupationVector.siteIndex w = OccupationVector.siteIndex u := by rw [he]
                omega
              have hwv : w ≠ v := by
                intro he
                have : OccupationVector.siteIndex w = OccupationVector.siteIndex v := by rw [he]
                omega
              -- On `w ∉ {u,v}` the occupations agree: `m.occ w = n.occ w`.
              have hmweq : m.val.occ w = n.val.occ w := by
                have := congrFun hcond w
                rw [OccupationVector.hop_some_occ_apply m.val u v huv m' hm w,
                  ite_eq_right hwu, ite_eq_right hwv] at this
                exact this
              rw [hmweq]
            rw [hadj, hsign]
            -- The sign is a real `±1`, so `star` fixes it; then commute the product.
            have hstarS : star (OccupationVector.fermionicHopSign n.val u v)
                = OccupationVector.fermionicHopSign n.val u v := by
              unfold OccupationVector.fermionicHopSign
              by_cases hg : n.val.occ v = 0 ∨ 1 ≤ n.val.occ u
              · rw [ite_eq_left hg, star_zero]
              · rw [ite_eq_right hg]
                rw [show ((-1 : ℂ) ^ _) = (((-1 : ℝ) ^ _ : ℝ) : ℂ) by push_cast; ring]
                rw [Complex.star_def, Complex.conj_ofReal]
            rw [hstarS, mul_comm]
          · have hrightfail : n'.occ ≠ m.val.occ := by
              intro hr
              apply hcond
              funext w
              have hnw := congrFun hr w
              rw [OccupationVector.hop_some_occ_apply n.val v u huv.symm n' hn w] at hnw
              rw [OccupationVector.hop_some_occ_apply m.val u v huv m' hm w]
              by_cases hwu : w = u
              · subst hwu
                rw [ite_eq_left rfl]
                rw [ite_eq_right huv, ite_eq_left rfl] at hnw; omega
              · by_cases hwv : w = v
                · subst hwv
                  rw [ite_eq_right (Ne.symm huv), ite_eq_left rfl]
                  rw [ite_eq_left rfl] at hnw; omega
                · rw [ite_eq_right hwu, ite_eq_right hwv]
                  rw [ite_eq_right hwv, ite_eq_right hwu] at hnw; omega
            simp only [ite_eq_right hcond, ite_eq_right hrightfail, star_zero]
    · push Not at huv
      rw [dite_eq_right (by simp [huv]), dite_eq_right (by simp [huv]), star_zero]

/-- **The N-particle adjacency has zero diagonal for all statistics.**  The
hopping operator only connects *distinct* configurations: for the tuple-indexed
hard-core statistics the diagonal is a sum of loopless
single-particle diagonals `G.adj (x k) (x k) = 0`, and for the occupation-vector
(boson / fermion) statistics every contributing hop between distinct sites
changes the occupation, so the `n'.occ = n.occ` guard never fires. -/
theorem NParticleAdjacency_diag_zero
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : WeightedGraph V) (N : ℕ) (s : ParticleStatistics)
    (x : (NParticleAdjacency G N s).1) :
    (NParticleAdjacency G N s).2 x x = 0 := by
  cases s with
  | HardCore =>
    classical
    dsimp only [NParticleAdjacency] at x ⊢
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [ite_eq_left (fun _ _ => rfl), G.loopless]
  | Boson =>
    -- A successful hop `v → u` (distinct sites) sets `n'.occ u = n.occ u + 1 ≠ n.occ u`.
    show (∑ u : V, ∑ v : V,
        if huv : u ≠ v then
          (match OccupationVector.hop x v u huv.symm with
           | some n' => if n'.occ = x.occ then
                          G.adj u v * OccupationVector.bosonicHopAmpl x u v else 0
           | none => 0) else 0) = 0
    refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
    by_cases huv : u ≠ v
    · rw [dite_eq_left huv]
      cases hhop : OccupationVector.hop x v u huv.symm with
      | none => rfl
      | some n' =>
        have hval : n'.occ u = x.occ u + 1 := by
          have := OccupationVector.hop_some_occ_apply x v u huv.symm n' hhop u
          rwa [ite_eq_right huv, ite_eq_left rfl] at this
        have hne : n'.occ ≠ x.occ := fun hc => by
          have : n'.occ u = x.occ u := by rw [hc]
          omega
        simp [hne]
    · rw [dite_eq_right huv]
  | Fermion =>
    show (∑ u : V, ∑ v : V,
        if huv : u ≠ v then
          (match OccupationVector.hop x.val v u huv.symm with
           | some n' => if n'.occ = x.val.occ then
                          G.adj u v * OccupationVector.fermionicHopSign x.val u v else 0
           | none => 0) else 0) = 0
    refine Finset.sum_eq_zero (fun u _ => Finset.sum_eq_zero (fun v _ => ?_))
    by_cases huv : u ≠ v
    · rw [dite_eq_left huv]
      cases hhop : OccupationVector.hop x.val v u huv.symm with
      | none => rfl
      | some n' =>
        have hval : n'.occ u = x.val.occ u + 1 := by
          have := OccupationVector.hop_some_occ_apply x.val v u huv.symm n' hhop u
          rwa [ite_eq_right huv, ite_eq_left rfl] at this
        have hne : n'.occ ≠ x.val.occ := fun hc => by
          have : n'.occ u = x.val.occ u := by rw [hc]
          omega
        simp [hne]
    · rw [dite_eq_right huv]

end Graphplay
