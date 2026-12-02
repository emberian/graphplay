import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Normed.Group.ZeroAtInfty
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

set_option autoImplicit false

/-!
# Cubical Kuhn–Sperner Lemma and `m`-Dimensional Brouwer Fixed-Point Theorem

A self-contained combinatorial parity proof of Kuhn's cubical Sperner lemma on subdivided grids
`(Fin m → Fin (N + 1))`, yielding the `m`-dimensional Brouwer fixed-point theorem on `[0, 1]^m`,
its finite-product form `(ι → Set.Icc (0 : ℝ) 1)`, and a continuous probability-simplex retraction
`cubeToSimplex`, depending only on Mathlib.

## Main definitions

* `KuhnSimplex m N`, `kuhnVert`: Kuhn's triangulation of `{0, …, N}^m` into `N^m · m!` simplices
  indexed by `(base, σ) : (Fin m → Fin N) × Equiv.Perm (Fin m)`.
* `IsKuhnLabeling N L`, `IsPanchromatic L`: cubical boundary admissibility and panchromaticity.
* `IsLocalDoor`, `IsKuhnDoor`, `IsInteriorFacet`, `kuhnNeighbor`: local and global Sperner doors
  together with the fixed-point-free interior facet pairing involution.
* `cubeToSimplex`: continuous retraction from the unit cube `α → Set.Icc (0 : ℝ) 1` onto the
  probability simplex `{p | ∑ a, (p a : ℝ) = 1}`.

## Main results

* `even_card_of_involution`: a finite set admitting a fixed-point-free involution has even
  cardinality.
* `odd_card_panchromatic_kuhnSimplex`, `exists_panchromatic_kuhnSimplex`: **Cubical Kuhn–Sperner
  Lemma** — every Kuhn-admissible labeling on `{0, …, N}^m` (`N ≥ 1`) has an odd number of
  panchromatic Kuhn `m`-simplices.
* `exists_fixedPoint_iccCube`, `exists_fixedPoint_pi_icc`: **`m`-dimensional Brouwer Fixed-Point
  Theorem** on `[0, 1]^m` and `ι → [0, 1]` for every finite `ι`.
* `continuous_cubeToSimplex`, `sum_cubeToSimplex`, `cubeToSimplex_retract`: properties of the
  unit-cube to probability-simplex retraction.

## References

* H. W. Kuhn, *Some Combinatorial Lemmas in Topology*, IBM J. Res. Dev. 4 (1960), 518–524.
-/

open Filter Topology Finset

namespace Graphplay.ForMathlib.Brouwer

/-! ## 1. Finite Involutions and Local Sperner Doors -/

/-- A finite set admitting a fixed-point-free involution has even cardinality. -/
theorem even_card_of_involution {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  suffices h : ∀ n : ℕ, ∀ t : Finset α, t.card = n →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even t.card from
    h s.card s rfl hmem hinv hne
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t hcard htmem htinv htne
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · set y := f x
      have hy : y ∈ t := htmem x hx
      have hyx : y ≠ x := htne x hx
      set t' := (t.erase y).erase x
      have hx_er : x ∈ t.erase y := Finset.mem_erase.2 ⟨hyx.symm, hx⟩
      have hcard' : t'.card + 2 = t.card := by
        have h1 : (t.erase y).card + 1 = t.card := Finset.card_erase_add_one hy
        have h2 : t'.card + 1 = (t.erase y).card := Finset.card_erase_add_one hx_er
        omega
      have ht'mem : ∀ z ∈ t', f z ∈ t' := by
        intro z hz
        have hz1 : z ≠ x := (Finset.mem_erase.1 hz).1
        have hz2 : z ≠ y := (Finset.mem_erase.1 (Finset.mem_erase.1 hz).2).1
        have hzt : z ∈ t := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        have hfz_ne_x : f z ≠ x := by
          intro heq
          have : z = y := by rw [← htinv z hzt, heq]
          exact hz2 this
        have hfz_ne_y : f z ≠ y := by
          intro heq
          have : z = x := by rw [← htinv z hzt, heq, htinv x hx]
          exact hz1 this
        exact Finset.mem_erase.2 ⟨hfz_ne_x, Finset.mem_erase.2 ⟨hfz_ne_y, htmem z hzt⟩⟩
      have hsub : ∀ z ∈ t', z ∈ t := fun z hz =>
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
      have heven' : Even t'.card :=
        ih t'.card (by omega) t' rfl ht'mem (fun z hz => htinv z (hsub z hz))
          (fun z hz => htne z (hsub z hz))
      rw [← hcard']
      exact heven'.add (by decide)

/-- Index `k : Fin (m + 1)` is a door of `g : Fin (m + 1) → Fin (m + 1)` when the `m` values
`g (k.succAbove r)` cover `{0, …, m - 1}` (`Set.range Fin.castSucc`). -/
def IsLocalDoor {m : ℕ} (g : Fin (m + 1) → Fin (m + 1)) (k : Fin (m + 1)) : Prop :=
  ∀ c : Fin m, ∃ r : Fin m, g (k.succAbove r) = c.castSucc

instance {m : ℕ} (g : Fin (m + 1) → Fin (m + 1)) : DecidablePred (IsLocalDoor g) := by
  unfold IsLocalDoor; infer_instance

/-- If `g : Fin (m + 1) → Fin (m + 1)` is surjective, it has a unique door. -/
theorem card_localDoor_eq_one_of_surjective {m : ℕ} {g : Fin (m + 1) → Fin (m + 1)}
    (hsurj : Function.Surjective g) :
    (Finset.univ.filter (IsLocalDoor g)).card = 1 := by
  obtain ⟨k₀, hk₀⟩ := hsurj (Fin.last m)
  have hmem₀ : IsLocalDoor g k₀ := by
    intro c
    obtain ⟨j, hj⟩ := hsurj c.castSucc
    have hne : j ≠ k₀ := by
      rintro rfl
      exact Fin.castSucc_ne_last c (hj.symm.trans hk₀)
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hne
    exact ⟨r, hj⟩
  have huniq : ∀ k, IsLocalDoor g k → k = k₀ := by
    intro k hk
    by_contra hne
    obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
    have himg : Finset.univ ⊆ Finset.univ.image (fun r : Fin m => g (k.succAbove r)) := by
      intro y _
      refine Fin.lastCases ?_ ?_ y
      · exact Finset.mem_image.2 ⟨r₀, Finset.mem_univ _, by rw [hr₀, hk₀]⟩
      · intro c
        obtain ⟨r, hr⟩ := hk c
        exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
    have h1 : m + 1 ≤ (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card := by
      simpa using Finset.card_le_card himg
    have h2 : (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card ≤ m := by
      simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin m)))
        (f := fun r : Fin m => g (k.succAbove r))
    omega
  have heq : Finset.univ.filter (IsLocalDoor g) = {k₀} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨huniq k, fun h => h ▸ hmem₀⟩
  rw [heq, Finset.card_singleton]

/-- If `g : Fin (m + 1) → Fin (m + 1)` is not surjective, its number of doors is even. -/
theorem even_card_localDoor_of_not_surjective {m : ℕ} {g : Fin (m + 1) → Fin (m + 1)}
    (hnsurj : ¬ Function.Surjective g) :
    Even (Finset.univ.filter (IsLocalDoor g)).card := by
  classical
  have hex_partner : ∀ k, IsLocalDoor g k → ∃! j : Fin (m + 1), j ≠ k ∧ g j = g k := by
    intro k hk
    have hne_last : g k ≠ Fin.last m := by
      intro hlast
      apply hnsurj
      intro y
      refine Fin.lastCases ?_ ?_ y
      · exact ⟨k, hlast⟩
      · intro c
        obtain ⟨r, hr⟩ := hk c
        exact ⟨k.succAbove r, hr⟩
    have hex_cast : ∃ d : Fin m, g k = d.castSucc := by
      have hlt : (g k).val < m :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (g k).isLt) (Fin.val_ne_of_ne hne_last)
      exact ⟨⟨(g k).val, hlt⟩, by ext; rfl⟩
    obtain ⟨d, hd⟩ := hex_cast
    have hsub : Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1)) ⊆
        Finset.univ.image (fun r : Fin m => g (k.succAbove r)) := by
      intro y hy
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨r, hr⟩ := hk c
      exact Finset.mem_image.2 ⟨r, Finset.mem_univ _, hr⟩
    have hcard_cast : (Finset.univ.image (Fin.castSucc : Fin m → Fin (m + 1))).card = m := by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m), Finset.card_fin]
    have hcard_eq : (Finset.univ.image (fun r : Fin m => g (k.succAbove r))).card =
        (Finset.univ : Finset (Fin m)).card := by
      apply le_antisymm Finset.card_image_le
      have hle := Finset.card_le_card hsub
      rw [Finset.card_fin]
      omega
    have hinj_r : Function.Injective (fun r : Fin m => g (k.succAbove r)) := by
      have hinjOn := Finset.injOn_of_card_image_eq hcard_eq
      intro r₁ r₂ heq
      exact hinjOn (Finset.mem_univ r₁) (Finset.mem_univ r₂) heq
    obtain ⟨r₀, hr₀⟩ := hk d
    refine ⟨k.succAbove r₀, ⟨Fin.succAbove_ne k r₀, hr₀.trans hd.symm⟩, ?_⟩
    rintro j ⟨hjk, hjg⟩
    obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hjk
    congr 1
    exact hinj_r (hjg.trans (hd.trans hr₀.symm))
  let partner : Fin (m + 1) → Fin (m + 1) := fun k =>
    if hk : IsLocalDoor g k then Classical.choose (hex_partner k hk) else k
  have hspec : ∀ {k}, (hk : IsLocalDoor g k) →
      partner k ≠ k ∧ g (partner k) = g k ∧
      ∀ j, j ≠ k → g j = g k → j = partner k := by
    intro k hk
    have h := Classical.choose_spec (hex_partner k hk)
    simp only [partner, dite_eq_left hk]
    exact ⟨h.1.1, h.1.2, fun j hj1 hj2 => h.2 j ⟨hj1, hj2⟩⟩
  refine even_card_of_involution (Finset.univ.filter (IsLocalDoor g)) partner ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, fun c => ?_⟩
    obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
    obtain ⟨r, hr⟩ := hk.2 c
    by_cases heq : k.succAbove r = partner k
    · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_k.symm
      exact ⟨r', by rw [hr', ← hgk, ← heq, hr]⟩
    · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq heq
      exact ⟨r', by rw [hr', hr]⟩
  · intro k hk
    rw [Finset.mem_filter] at hk
    have hk' : IsLocalDoor g (partner k) := by
      obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
      intro c
      obtain ⟨r, hr⟩ := hk.2 c
      by_cases heq : k.succAbove r = partner k
      · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hne_k.symm
        exact ⟨r', by rw [hr', ← hgk, ← heq, hr]⟩
      · obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq heq
        exact ⟨r', by rw [hr', hr]⟩
    obtain ⟨hne_k, hgk, _⟩ := hspec hk.2
    obtain ⟨_, _, huniq'⟩ := hspec hk'
    exact (huniq' k hne_k.symm hgk.symm).symm
  · intro k hk
    rw [Finset.mem_filter] at hk
    exact (hspec hk.2).1

/-! ## 2. Cubical Kuhn Triangulation and Interior Facet Involution -/

/-- A Kuhn `m`-simplex in `{0, …, N}^m` (`Fin m → Fin (N + 1)`). -/
abbrev KuhnSimplex (m N : ℕ) := (Fin m → Fin N) × Equiv.Perm (Fin m)

/-- The `k`-th vertex (`k : Fin (m + 1)`) of a Kuhn `m`-simplex `(base, σ)`. -/
def kuhnVert {m N : ℕ} (s : KuhnSimplex m N) (k : Fin (m + 1)) (i : Fin m) : Fin (N + 1) :=
  ⟨(s.1 i).val + if (s.2.symm i).val < k.val then 1 else 0, by
    have := (s.1 i).isLt
    split_ifs <;> omega⟩

/-- Cubical Kuhn boundary conditions on a grid labeling `L`. -/
structure IsKuhnLabeling {m : ℕ} (N : ℕ) (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) : Prop where
  zero_face : ∀ (v : Fin m → Fin (N + 1)) (i : Fin m), (v i).val = 0 → L v ≠ i.castSucc
  last_face : ∀ (v : Fin m → Fin (N + 1)) (i : Fin m), (v i).val = N → L v ≤ i.castSucc

/-- A Kuhn `m`-simplex is panchromatic when its `m + 1` vertices carry all `m + 1` colors. -/
def IsPanchromatic {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1))
    (s : KuhnSimplex m N) : Prop :=
  Function.Surjective (fun k : Fin (m + 1) => L (kuhnVert s k))

instance {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) :
    DecidablePred (IsPanchromatic L) := by
  intro s
  unfold IsPanchromatic Function.Surjective
  infer_instance

/-- A pair `(s, k)` is a global Kuhn door when `k` is a local door of `j ↦ L (kuhnVert s j)`. -/
def IsKuhnDoor {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1))
    (p : KuhnSimplex m N × Fin (m + 1)) : Prop :=
  IsLocalDoor (fun j => L (kuhnVert p.1 j)) p.2

instance {m N : ℕ} (L : (Fin m → Fin (N + 1)) → Fin (m + 1)) :
    DecidablePred (IsKuhnDoor L) := by
  unfold IsKuhnDoor; infer_instance

/-- Whether `(s, k)` in dimension `m' + 1` is an interior facet. -/
def IsInteriorFacet {m' N : ℕ} (p : KuhnSimplex (m' + 1) N × Fin (m' + 2)) : Prop :=
  (0 < p.2.val ∧ p.2.val < m' + 1) ∨
  (p.2 = 0 ∧ (p.1.1 (p.1.2 0)).val + 1 < N) ∨
  (p.2 = Fin.last (m' + 1) ∧ 0 < (p.1.1 (p.1.2 (Fin.last m'))).val)

instance {m' N : ℕ} : DecidablePred (@IsInteriorFacet m' N) := by
  unfold IsInteriorFacet; infer_instance

/-- Total forward shift across facet `k = 0` (`N ≥ 1`), clamping at `N - 1`. -/
def shiftFwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N) : KuhnSimplex (m' + 1) N :=
  (fun i => if i = s.2 0 then ⟨min ((s.1 i).val + 1) (N - 1), by omega⟩ else s.1 i,
   (finRotate (m' + 1)).trans s.2)

/-- Total backward shift across facet `k = last`. -/
def shiftBwd {m' N : ℕ} (s : KuhnSimplex (m' + 1) N) : KuhnSimplex (m' + 1) N :=
  (fun i => if i = s.2 (Fin.last m') then
      ⟨(s.1 i).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s.1 i).isLt⟩
    else s.1 i,
   (finRotate (m' + 1)).symm.trans s.2)

private theorem shiftFwd_verts {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) (r : Fin (m' + 1)) :
    kuhnVert (shiftFwd hN s) ((Fin.last (m' + 1)).succAbove r) =
      kuhnVert s ((0 : Fin (m' + 2)).succAbove r) := by
  ext i
  rw [Fin.succAbove_last, Fin.succAbove_zero]
  simp only [kuhnVert, shiftFwd, Equiv.symm_trans_apply]
  by_cases hi : i = s.2 0
  · subst hi
    simp only [↓reduceIte, Equiv.symm_apply_apply]
    have hrot0 : ((finRotate (m' + 1)).symm 0).val = m' := by
      have heq : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
        (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
      exact congrArg Fin.val heq
    have hmin : min ((s.1 (s.2 0)).val + 1) (N - 1) = (s.1 (s.2 0)).val + 1 := by omega
    have hr : ¬ m' < r.val := by have := r.isLt; omega
    simp only [hrot0, hmin, Fin.val_castSucc, Fin.val_zero, Fin.val_succ, hr, ↓reduceIte,
      Nat.zero_lt_succ]
  · simp only [ite_eq_right hi]
    have hu0 : s.2.symm i ≠ 0 := fun hu => hi ((Equiv.symm_apply_eq s.2).1 hu)
    have hu_pos : 0 < (s.2.symm i).val := Fin.pos_iff_ne_zero.2 hu0
    have hrot_u : ((finRotate (m' + 1)).symm (s.2.symm i)).val = (s.2.symm i).val - 1 := by
      have heq : (finRotate (m' + 1)).symm (s.2.symm i) = ⟨(s.2.symm i).val - 1, by omega⟩ := by
        apply (Equiv.symm_apply_eq _).2
        have hlt : (s.2.symm i).val - 1 < m' := by omega
        have hstep := finRotate_of_lt (n := m') hlt
        convert hstep.symm using 1
        ext; dsimp; omega
      exact congrArg Fin.val heq
    simp only [hrot_u, Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> omega

private theorem shiftBwd_shiftFwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) :
    shiftBwd (shiftFwd hN s) = s := by
  rcases s with ⟨base, σ⟩
  have hlast : ((finRotate (m' + 1)).trans σ) (Fin.last m') = σ 0 := by
    change σ (finRotate (m' + 1) (Fin.last m')) = σ 0
    rw [finRotate_last]
  refine Prod.ext ?_ ?_
  · funext i
    ext
    simp only [shiftBwd, shiftFwd, hlast]
    by_cases hi : i = σ 0
    · subst hi
      simp only [↓reduceIte]
      dsimp at h
      omega
    · simp [hi]
  · ext i
    exact congrArg (fun x => (σ x).val) ((finRotate (m' + 1)).apply_symm_apply i)

private theorem shiftFwd_shiftBwd {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : 0 < (s.1 (s.2 (Fin.last m'))).val) :
    shiftFwd hN (shiftBwd s) = s := by
  rcases s with ⟨base, σ⟩
  have hzero : ((finRotate (m' + 1)).symm.trans σ) 0 = σ (Fin.last m') := by
    have hrot0 : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
      (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
    change σ ((finRotate (m' + 1)).symm 0) = σ (Fin.last m')
    rw [hrot0]
  refine Prod.ext ?_ ?_
  · funext i
    ext
    simp only [shiftFwd, shiftBwd, hzero]
    by_cases hi : i = σ (Fin.last m')
    · subst hi
      simp only [↓reduceIte]
      dsimp at h
      have hlt := (base (σ (Fin.last m'))).isLt
      omega
    · simp [hi]
  · ext i
    exact congrArg (fun x => (σ x).val) ((finRotate (m' + 1)).symm_apply_apply i)

/-- Involution pairing interior facets `(s, k)` in dimension `m' + 1`. -/
def kuhnNeighbor {m' N : ℕ} (hN : 1 ≤ N) (p : KuhnSimplex (m' + 1) N × Fin (m' + 2)) :
    KuhnSimplex (m' + 1) N × Fin (m' + 2) :=
  if hmid : 0 < p.2.val ∧ p.2.val < m' + 1 then
    let a : Fin (m' + 1) := ⟨p.2.val - 1, by omega⟩
    let b : Fin (m' + 1) := ⟨p.2.val, by omega⟩
    ((p.1.1, (Equiv.swap a b).trans p.1.2), p.2)
  else if p.2 = 0 ∧ (p.1.1 (p.1.2 0)).val + 1 < N then
    (shiftFwd hN p.1, Fin.last (m' + 1))
  else if p.2 = Fin.last (m' + 1) ∧ 0 < (p.1.1 (p.1.2 (Fin.last m'))).val then
    (shiftBwd p.1, 0)
  else p

theorem kuhnNeighbor_of_ne {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    {k : Fin (m' + 2)} (hk0 : k ≠ 0) (hklast : k ≠ Fin.last (m' + 1)) :
    kuhnNeighbor hN (s, k) =
      ((s.1, (Equiv.swap
          ⟨k.val - 1, by
            have := k.isLt; have : k.val ≠ m' + 1 := Fin.val_ne_of_ne hklast; omega⟩
          ⟨k.val, by
            have := k.isLt; have : k.val ≠ m' + 1 := Fin.val_ne_of_ne hklast; omega⟩).trans s.2),
        k) := by
  have hmid : 0 < k.val ∧ k.val < m' + 1 := by
    have hlt := k.isLt
    have h0 : k.val ≠ 0 := Fin.val_ne_of_ne hk0
    have hl : k.val ≠ m' + 1 := Fin.val_ne_of_ne hklast
    omega
  simp only [kuhnNeighbor, dite_eq_left hmid]

theorem kuhnNeighbor_zero {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) :
    kuhnNeighbor hN (s, 0) = (shiftFwd hN s, Fin.last (m' + 1)) := by
  unfold kuhnNeighbor
  rw [dite_eq_right (by simp), ite_eq_left ⟨rfl, h⟩]

theorem kuhnNeighbor_last {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : 0 < (s.1 (s.2 (Fin.last m'))).val) :
    kuhnNeighbor hN (s, Fin.last (m' + 1)) = (shiftBwd s, 0) := by
  unfold kuhnNeighbor
  have hnotmid : ¬ (0 < (Fin.last (m' + 1)).val ∧ (Fin.last (m' + 1)).val < m' + 1) := by
    simp [Fin.last]
  have hnot0 : ¬ (Fin.last (m' + 1) = 0 ∧ (s.1 (s.2 0)).val + 1 < N) :=
    fun hc => Fin.last_pos.ne' hc.1
  rw [dite_eq_right hnotmid, ite_eq_right hnot0, ite_eq_left ⟨rfl, h⟩]

private theorem shiftFwd_last_pos {m' N : ℕ} (hN : 1 ≤ N) (s : KuhnSimplex (m' + 1) N)
    (h : (s.1 (s.2 0)).val + 1 < N) :
    0 < ((shiftFwd hN s).1 ((shiftFwd hN s).2 (Fin.last m'))).val := by
  rcases s with ⟨base, σ⟩
  have hlast : ((finRotate (m' + 1)).trans σ) (Fin.last m') = σ 0 := by
    change σ (finRotate (m' + 1) (Fin.last m')) = σ 0
    rw [finRotate_last]
  simp only [shiftFwd, hlast, ↓reduceIte]
  dsimp at h
  omega

private theorem shiftBwd_zero_lt {m' N : ℕ} (s : KuhnSimplex (m' + 1) N)
    (h : 0 < (s.1 (s.2 (Fin.last m'))).val) :
    ((shiftBwd s).1 ((shiftBwd s).2 0)).val + 1 < N := by
  rcases s with ⟨base, σ⟩
  have hzero : ((finRotate (m' + 1)).symm.trans σ) 0 = σ (Fin.last m') := by
    have hrot0 : (finRotate (m' + 1)).symm 0 = Fin.last m' :=
      (Equiv.symm_apply_eq _).2 (finRotate_last (n := m')).symm
    change σ ((finRotate (m' + 1)).symm 0) = σ (Fin.last m')
    rw [hrot0]
  simp only [shiftBwd, hzero, ↓reduceIte]
  dsimp at h
  have := (base (σ (Fin.last m'))).isLt
  omega

private theorem kuhnNeighbor_verts {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) (r : Fin (m' + 1)) :
    kuhnVert (kuhnNeighbor hN p).1 ((kuhnNeighbor hN p).2.succAbove r) =
      kuhnVert p.1 (p.2.succAbove r) := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  dsimp only [IsInteriorFacet] at hp
  rcases hp with hmid | ⟨rfl, h0lt⟩ | ⟨rfl, hpos⟩
  · have hk0 : k ≠ 0 := fun h => by subst h; simp at hmid
    have hklast : k ≠ Fin.last (m' + 1) := Fin.ne_of_val_ne (by simp [Fin.last]; omega)
    rw [kuhnNeighbor_of_ne hN (base, σ) hk0 hklast]
    ext i
    simp only [kuhnVert, Equiv.symm_trans_apply, Equiv.symm_swap]
    set a : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
    set b : Fin (m' + 1) := ⟨k.val, by omega⟩
    have hne : (k.succAbove r).val ≠ k.val := Fin.val_ne_of_ne (Fin.succAbove_ne k r)
    by_cases hua : σ.symm i = a
    · have hsw : (Equiv.swap a b (σ.symm i)).val = k.val := by
        rw [hua, Equiv.swap_apply_left]
      have huval : (σ.symm i).val = k.val - 1 := congrArg Fin.val hua
      simp only [hsw, huval]
      split_ifs <;> omega
    · by_cases hub : σ.symm i = b
      · have hsw : (Equiv.swap a b (σ.symm i)).val = k.val - 1 := by
          rw [hub, Equiv.swap_apply_right]
        have huval : (σ.symm i).val = k.val := congrArg Fin.val hub
        simp only [hsw, huval]
        split_ifs <;> omega
      · have hsw : Equiv.swap a b (σ.symm i) = σ.symm i :=
          Equiv.swap_apply_of_ne_of_ne hua hub
        simp only [hsw]
  · rw [kuhnNeighbor_zero hN (base, σ) h0lt]
    exact shiftFwd_verts hN (base, σ) h0lt r
  · rw [kuhnNeighbor_last hN (base, σ) hpos]
    have heq := shiftFwd_verts hN (shiftBwd (base, σ)) (shiftBwd_zero_lt (base, σ) hpos) r
    rw [shiftFwd_shiftBwd hN (base, σ) hpos] at heq
    exact heq.symm

theorem isInteriorFacet_kuhnNeighbor {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) :
    IsInteriorFacet (kuhnNeighbor hN p) := by
  rcases p with ⟨s, k⟩
  dsimp only [IsInteriorFacet] at hp
  rcases hp with hmid | ⟨rfl, h0lt⟩ | ⟨rfl, hpos⟩
  · have hk0 : k ≠ 0 := fun h => by subst h; simp at hmid
    have hklast : k ≠ Fin.last (m' + 1) := Fin.ne_of_val_ne (by simp [Fin.last]; omega)
    rw [kuhnNeighbor_of_ne hN s hk0 hklast]
    exact .inl hmid
  · rw [kuhnNeighbor_zero hN s h0lt]
    exact .inr (.inr ⟨rfl, shiftFwd_last_pos hN s h0lt⟩)
  · rw [kuhnNeighbor_last hN s hpos]
    exact .inr (.inl ⟨rfl, shiftBwd_zero_lt s hpos⟩)

theorem kuhnNeighbor_kuhnNeighbor {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) :
    kuhnNeighbor hN (kuhnNeighbor hN p) = p := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  dsimp only [IsInteriorFacet] at hp
  rcases hp with hmid | ⟨rfl, h0lt⟩ | ⟨rfl, hpos⟩
  · have hk0 : k ≠ 0 := fun h => by subst h; simp at hmid
    have hklast : k ≠ Fin.last (m' + 1) := Fin.ne_of_val_ne (by simp [Fin.last]; omega)
    rw [kuhnNeighbor_of_ne hN (base, σ) hk0 hklast,
      kuhnNeighbor_of_ne hN _ hk0 hklast]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    ext i
    exact congrArg (fun x => (σ x).val) (Equiv.swap_apply_self _ _ i)
  · rw [kuhnNeighbor_zero hN (base, σ) h0lt,
      kuhnNeighbor_last hN _ (shiftFwd_last_pos hN (base, σ) h0lt),
      shiftBwd_shiftFwd hN (base, σ) h0lt]
  · rw [kuhnNeighbor_last hN (base, σ) hpos,
      kuhnNeighbor_zero hN _ (shiftBwd_zero_lt (base, σ) hpos),
      shiftFwd_shiftBwd hN (base, σ) hpos]

theorem kuhnNeighbor_ne_self {m' N : ℕ} (hN : 1 ≤ N)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hp : IsInteriorFacet p) :
    kuhnNeighbor hN p ≠ p := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  dsimp only [IsInteriorFacet] at hp
  rcases hp with hmid | ⟨rfl, h0lt⟩ | ⟨rfl, hpos⟩
  · have hk0 : k ≠ 0 := fun h => by subst h; simp at hmid
    have hklast : k ≠ Fin.last (m' + 1) := Fin.ne_of_val_ne (by simp [Fin.last]; omega)
    rw [kuhnNeighbor_of_ne hN (base, σ) hk0 hklast]
    set a : Fin (m' + 1) := ⟨k.val - 1, by omega⟩
    set b : Fin (m' + 1) := ⟨k.val, by omega⟩
    intro heq
    have hperm : (Equiv.swap a b).trans σ = σ := (Prod.mk.inj (Prod.mk.inj heq).1).2
    have hswap : Equiv.swap a b a = a := by
      have := congrArg (fun e : Equiv.Perm (Fin (m' + 1)) => σ.symm (e a)) hperm
      simpa using this
    rw [Equiv.swap_apply_left] at hswap
    have : b.val = a.val := congrArg Fin.val hswap
    dsimp [a, b] at this
    omega
  · rw [kuhnNeighbor_zero hN (base, σ) h0lt]
    intro heq
    exact Fin.last_pos.ne' (Prod.mk.inj heq).2
  · rw [kuhnNeighbor_last hN (base, σ) hpos]
    intro heq
    exact Fin.last_pos.ne' (Prod.mk.inj heq).2.symm

/-! ## 3. Top-Face Restriction and Cubical Kuhn–Sperner Parity -/

/-- Restriction of a `(m' + 1)`-dimensional Kuhn labeling `L` to the top face `v (last m') = N`. -/
def restrictKuhnLabeling {m' N : ℕ} {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) (w : Fin m' → Fin (N + 1)) : Fin (m' + 1) :=
  let v : Fin (m' + 1) → Fin (N + 1) := Fin.snoc w (Fin.last N)
  have hv : (v (Fin.last m')).val = N := by simp [v, Fin.snoc_last]
  have hle : L v ≤ (Fin.last m').castSucc := hL.last_face v (Fin.last m') hv
  ⟨(L v).val, Nat.lt_succ_of_le (Fin.le_iff_val_le_val.1 hle)⟩

private theorem castSucc_restrictKuhnLabeling {m' N : ℕ}
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) (w : Fin m' → Fin (N + 1)) :
    (restrictKuhnLabeling hL w).castSucc = L (Fin.snoc w (Fin.last N)) := by
  ext; rfl

private theorem isKuhnLabeling_restrict {m' N : ℕ}
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)}
    (hL : IsKuhnLabeling N L) :
    IsKuhnLabeling N (restrictKuhnLabeling hL) where
  zero_face w j hj := by
    intro heq
    have hv0 : (Fin.snoc (α := fun _ => Fin (N + 1)) w (Fin.last N) j.castSucc).val = 0 := by
      simpa [Fin.snoc_castSucc] using hj
    have hneq := hL.zero_face (Fin.snoc w (Fin.last N)) j.castSucc hv0
    rw [← castSucc_restrictKuhnLabeling hL w, heq] at hneq
    exact hneq rfl
  last_face w j hj := by
    have hvN : (Fin.snoc (α := fun _ => Fin (N + 1)) w (Fin.last N) j.castSucc).val = N := by
      simpa [Fin.snoc_castSucc] using hj
    have hle := hL.last_face (Fin.snoc w (Fin.last N)) j.castSucc hvN
    rw [← castSucc_restrictKuhnLabeling hL w] at hle
    exact Fin.castSucc_le_castSucc_iff.1 hle

/-- Embed a permutation of `Fin m'` into `Equiv.Perm (Fin (m' + 1))` sending `0 ↦ Fin.last m'`
and `r.succ ↦ (σ₀ r).castSucc`. -/
def liftPermTop {m' : ℕ} (σ₀ : Equiv.Perm (Fin m')) : Equiv.Perm (Fin (m' + 1)) where
  toFun := Fin.cases (Fin.last m') (fun r => (σ₀ r).castSucc)
  invFun := Fin.lastCases 0 (fun j => (σ₀.symm j).succ)
  left_inv k := by
    refine Fin.cases ?_ ?_ k
    · simp [Fin.lastCases_last]
    · intro r
      simp [Fin.lastCases_castSucc]
  right_inv i := by
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.lastCases_castSucc]

private theorem liftTopSimplex_verts {m' N : ℕ} (hN : 1 ≤ N) (s₀ : KuhnSimplex m' N)
    (r : Fin (m' + 1)) :
    kuhnVert (Fin.snoc s₀.1 ⟨N - 1, by omega⟩, liftPermTop s₀.2) r.succ =
      Fin.snoc (kuhnVert s₀ r) (Fin.last N) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [Fin.snoc_last]
    simp only [kuhnVert, Fin.snoc_last, liftPermTop, Equiv.coe_fn_symm_mk, Fin.lastCases_last,
      Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte]
    change N - 1 + 1 = N
    omega
  · intro j
    simp only [kuhnVert, Fin.snoc_castSucc, liftPermTop, Equiv.coe_fn_symm_mk,
      Fin.lastCases_castSucc, Fin.val_succ, Nat.succ_lt_succ_iff]

/-- Inverse of `liftPermTop` on permutations sending `0 ↦ Fin.last m'`. -/
private def unliftPermTop {m' : ℕ} (σ : Equiv.Perm (Fin (m' + 1))) (hσ0 : σ 0 = Fin.last m') :
    Equiv.Perm (Fin m') :=
  have hσ_succ : ∀ r : Fin m', σ r.succ ≠ Fin.last m' := fun r heq =>
    Fin.succ_ne_zero r (σ.injective (heq.trans hσ0.symm))
  have hσ_symm_cast : ∀ j : Fin m', σ.symm j.castSucc ≠ 0 := fun j heq =>
    Fin.castSucc_ne_last j (by rw [← hσ0, ← heq, Equiv.apply_symm_apply])
  { toFun := fun r => ⟨(σ r.succ).val, by
      have hlt := (σ r.succ).isLt
      have hne : (σ r.succ).val ≠ m' := Fin.val_ne_of_ne (hσ_succ r)
      omega⟩
    invFun := fun j => ⟨(σ.symm j.castSucc).val - 1, by
      have hlt := (σ.symm j.castSucc).isLt
      have hpos := Fin.pos_iff_ne_zero.2 (hσ_symm_cast j)
      omega⟩
    left_inv := fun r => by
      have hcast : (⟨(σ r.succ).val, by
          have hlt := (σ r.succ).isLt
          have hne : (σ r.succ).val ≠ m' := Fin.val_ne_of_ne (hσ_succ r)
          omega⟩ : Fin m').castSucc = σ r.succ := by
        ext; rfl
      ext
      dsimp only
      rw [hcast, Equiv.symm_apply_apply, Fin.val_succ]
      omega
    right_inv := fun j => by
      have hpos := Fin.pos_iff_ne_zero.2 (hσ_symm_cast j)
      have hsucc : (⟨(σ.symm j.castSucc).val - 1, by
          have hlt := (σ.symm j.castSucc).isLt; omega⟩ : Fin m').succ =
          σ.symm j.castSucc := by
        ext; dsimp; omega
      ext
      dsimp only
      rw [hsucc, Equiv.apply_symm_apply, Fin.val_castSucc] }

private theorem liftPermTop_unliftPermTop {m' : ℕ} (σ : Equiv.Perm (Fin (m' + 1)))
    (hσ0 : σ 0 = Fin.last m') :
    liftPermTop (unliftPermTop σ hσ0) = σ := by
  ext t
  refine Fin.cases ?_ ?_ t
  · simp [liftPermTop, hσ0]
  · intro r
    simp [liftPermTop, unliftPermTop]

/-- Every boundary Kuhn door lies on the top face `x_{m'} = N` at facet `k = 0`. -/
private theorem boundary_kuhnDoor_spec {m' N : ℕ}
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)} (hL : IsKuhnLabeling N L)
    {p : KuhnSimplex (m' + 1) N × Fin (m' + 2)}
    (hdoor : IsKuhnDoor L p) (hnint : ¬ IsInteriorFacet p) :
    p.2 = 0 ∧ p.1.2 0 = Fin.last m' ∧ (p.1.1 (Fin.last m')).val = N - 1 := by
  rcases p with ⟨⟨base, σ⟩, k⟩
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hk_eq : k = 0 := Fin.ext hk0
    subst hk_eq
    have hbaseN : (base (σ 0)).val = N - 1 := by
      have hlt := (base (σ 0)).isLt
      have hnlt : ¬ ((base (σ 0)).val + 1 < N) := fun h => hnint (.inr (.inl ⟨rfl, h⟩))
      omega
    have hσ_eq : σ 0 = Fin.last m' := by
      by_contra hσ0
      have hlt_last : (σ 0).castSucc < (Fin.last m').castSucc :=
        Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_ne (Fin.le_last _) hσ0)
      obtain ⟨r, hr⟩ := hdoor (Fin.last m')
      dsimp only at hr
      have hvN : (kuhnVert (base, σ) ((0 : Fin (m' + 2)).succAbove r) (σ 0)).val = N := by
        rw [Fin.succAbove_zero]
        simp only [kuhnVert, Equiv.symm_apply_apply, Fin.val_zero, Fin.val_succ,
          Nat.zero_lt_succ, ↓reduceIte]
        omega
      have hle := hL.last_face _ (σ 0) hvN
      rw [hr] at hle
      exact absurd hle (not_le.2 hlt_last)
    refine ⟨rfl, hσ_eq, ?_⟩
    dsimp only
    rwa [← hσ_eq]
  · have hk_last : k = Fin.last (m' + 1) := by
      have hlt := k.isLt
      have hnmid : ¬ (0 < k.val ∧ k.val < m' + 1) := fun h => hnint (.inl h)
      ext; simp [Fin.last]; omega
    subst hk_last
    have hbase0 : (base (σ (Fin.last m'))).val = 0 := by
      have hn0 : ¬ (0 < (base (σ (Fin.last m'))).val) := fun h => hnint (.inr (.inr ⟨rfl, h⟩))
      omega
    exfalso
    obtain ⟨r, hr⟩ := hdoor (σ (Fin.last m'))
    dsimp only at hr
    have hv0 : (kuhnVert (base, σ) ((Fin.last (m' + 1)).succAbove r)
        (σ (Fin.last m'))).val = 0 := by
      rw [Fin.succAbove_last]
      simp only [kuhnVert, Equiv.symm_apply_apply, Fin.val_castSucc, Fin.last]
      have hnr : ¬ (m' < r.val) := by omega
      simp only [hnr, ↓reduceIte, add_zero]
      exact hbase0
    exact hL.zero_face _ (σ (Fin.last m')) hv0 hr

/-- Boundary Kuhn doors in dimension `m' + 1` biject with panchromatic `m'`-simplices on the
top face `x_{m'} = N`. -/
private theorem card_boundary_kuhnDoors_eq {m' N : ℕ} (hN : 1 ≤ N)
    {L : (Fin (m' + 1) → Fin (N + 1)) → Fin (m' + 2)} (hL : IsKuhnLabeling N L) :
    ((Finset.univ.filter (IsKuhnDoor L)).filter (fun p => ¬ IsInteriorFacet p)).card =
      (Finset.univ.filter (IsPanchromatic (restrictKuhnLabeling hL))).card := by
  classical
  set L' := restrictKuhnLabeling hL
  let liftMap : KuhnSimplex m' N → KuhnSimplex (m' + 1) N × Fin (m' + 2) := fun s₀ =>
    ((Fin.snoc s₀.1 ⟨N - 1, by omega⟩, liftPermTop s₀.2), 0)
  symm
  refine Finset.card_bij (fun s₀ _ => liftMap s₀) ?_ ?_ ?_
  · intro s₀ hs₀
    have hpan₀ : IsPanchromatic L' s₀ := (Finset.mem_filter.1 hs₀).2
    have hdoor₀ : IsKuhnDoor L (liftMap s₀) := by
      intro c
      obtain ⟨r, hr⟩ := hpan₀ c
      refine ⟨r, ?_⟩
      dsimp only [liftMap]
      rw [Fin.succAbove_zero, liftTopSimplex_verts hN s₀ r, ← castSucc_restrictKuhnLabeling hL]
      exact congrArg Fin.castSucc hr
    have hnint₀ : ¬ IsInteriorFacet (liftMap s₀) := by
      dsimp only [liftMap, IsInteriorFacet]
      have hσ0 : liftPermTop s₀.2 0 = Fin.last m' := rfl
      have hbN : (Fin.snoc (α := fun _ => Fin N) s₀.1 ⟨N - 1, by omega⟩
          (liftPermTop s₀.2 0)).val = N - 1 := by
        rw [hσ0, Fin.snoc_last]
      rintro (hm | ⟨_, hlt⟩ | ⟨hl, _⟩)
      · simp at hm
      · omega
      · exact Fin.last_pos.ne' hl.symm
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hdoor₀⟩, hnint₀⟩
  · intro s₁ _ s₂ _ heq
    obtain ⟨hbase, hperm⟩ := Prod.mk.inj (Prod.mk.inj heq).1
    refine Prod.ext ?_ ?_
    · funext j
      simpa [Fin.snoc_castSucc] using congrFun hbase j.castSucc
    · ext j
      have h := congrArg (fun e : Equiv.Perm (Fin (m' + 1)) => e j.succ) hperm
      have hj : s₁.2 j = s₂.2 j := Fin.castSucc_injective m' (by simpa [liftPermTop] using h)
      exact congrArg Fin.val hj
  · rintro ⟨⟨base, σ⟩, k⟩ hp
    obtain ⟨hp_all, hnint⟩ := Finset.mem_filter.1 hp
    have hdoor : IsKuhnDoor L ((base, σ), k) := (Finset.mem_filter.1 hp_all).2
    obtain ⟨rfl, hσ0, hbN⟩ := boundary_kuhnDoor_spec hL hdoor hnint
    dsimp only at hσ0 hbN
    let base₀ : Fin m' → Fin N := fun j => base j.castSucc
    let σ₀ : Equiv.Perm (Fin m') := unliftPermTop σ hσ0
    have hbase_eq : Fin.snoc base₀ ⟨N - 1, by omega⟩ = base := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · ext; simp only [Fin.snoc_last]; exact hbN.symm
      · intro j; simp [Fin.snoc_castSucc, base₀]
    have hlift : liftMap (base₀, σ₀) = ((base, σ), 0) := by
      simp [liftMap, hbase_eq, liftPermTop_unliftPermTop σ hσ0, σ₀]
    have hpan₀ : IsPanchromatic L' (base₀, σ₀) := by
      rw [← hlift] at hdoor
      intro c
      obtain ⟨r, hr⟩ := hdoor c
      dsimp only [liftMap] at hr
      rw [Fin.succAbove_zero, liftTopSimplex_verts hN (base₀, σ₀) r,
        ← castSucc_restrictKuhnLabeling hL] at hr
      exact ⟨r, Fin.ext (by simpa [L'] using congrArg Fin.val hr)⟩
    exact ⟨(base₀, σ₀), Finset.mem_filter.2 ⟨Finset.mem_univ _, hpan₀⟩, hlift⟩

/-- **Cubical Kuhn–Sperner Parity Theorem**: for every `N ≥ 1` and every Kuhn-admissible labeling
`L` on `Fin m → Fin (N + 1)`, the number of panchromatic Kuhn `m`-simplices is odd. -/
theorem odd_card_panchromatic_kuhnSimplex {N : ℕ} (hN : 1 ≤ N) :
    ∀ (m : ℕ) (L : (Fin m → Fin (N + 1)) → Fin (m + 1)),
      IsKuhnLabeling N L → Odd (Finset.univ.filter (IsPanchromatic L)).card
  | 0, L, _ => by
    have hpan : ∀ s : KuhnSimplex 0 N, IsPanchromatic L s := fun s c => ⟨0, by ext; omega⟩
    have hfilt : Finset.univ.filter (IsPanchromatic L) = (Finset.univ : Finset (KuhnSimplex 0 N)) :=
      Finset.filter_eq_self.2 fun s _ => hpan s
    rw [hfilt, Finset.card_univ]
    have hcard : Fintype.card (KuhnSimplex 0 N) = 1 := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_perm]
      simp
    rw [hcard]
    exact odd_one
  | m' + 1, L, hL => by
    classical
    let allDoors : Finset (KuhnSimplex (m' + 1) N × Fin (m' + 2)) :=
      Finset.univ.filter (IsKuhnDoor L)
    have hsum_doors : allDoors.card =
        ∑ s : KuhnSimplex (m' + 1) N,
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card := by
      change (Finset.univ.filter (IsKuhnDoor L)).card = _
      rw [← Finset.univ_product_univ, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_product]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rfl
    have hmod_lhs : allDoors.card % 2 = (Finset.univ.filter (IsPanchromatic L)).card % 2 := by
      rw [hsum_doors]
      set pan := Finset.univ.filter (IsPanchromatic L)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (IsPanchromatic L)]
      have hpan_sum : ∑ s ∈ pan,
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card = pan.card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_congr rfl fun s hs =>
          card_localDoor_eq_one_of_surjective (Finset.mem_filter.1 hs).2
      have hnpan_even : Even (∑ s ∈ Finset.univ.filter (fun s => ¬ IsPanchromatic L s),
          (Finset.univ.filter (IsLocalDoor fun j => L (kuhnVert s j))).card) :=
        Finset.even_sum _ fun s hs =>
          even_card_localDoor_of_not_surjective (Finset.mem_filter.1 hs).2
      rw [hpan_sum]
      obtain ⟨r, hr⟩ := hnpan_even
      omega
    set intDoors := allDoors.filter IsInteriorFacet
    set bdryDoors := allDoors.filter (fun p => ¬ IsInteriorFacet p)
    have hsplit : allDoors.card = intDoors.card + bdryDoors.card :=
      (Finset.card_filter_add_card_filter_not (p := IsInteriorFacet) (s := allDoors)).symm
    have hint_even : Even intDoors.card := by
      refine even_card_of_involution intDoors (kuhnNeighbor hN) ?_ ?_ ?_
      · intro p hp
        obtain ⟨hp_door, hp_int⟩ := Finset.mem_filter.1 hp
        have hp_d : IsKuhnDoor L p := (Finset.mem_filter.1 hp_door).2
        refine Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, isInteriorFacet_kuhnNeighbor hN hp_int⟩
        intro c
        obtain ⟨r, hr⟩ := hp_d c
        exact ⟨r, by dsimp only; rw [kuhnNeighbor_verts hN hp_int r]; exact hr⟩
      · intro p hp
        exact kuhnNeighbor_kuhnNeighbor hN (Finset.mem_filter.1 hp).2
      · intro p hp
        exact kuhnNeighbor_ne_self hN (Finset.mem_filter.1 hp).2
    have hodd' : Odd (Finset.univ.filter (IsPanchromatic (restrictKuhnLabeling hL))).card :=
      odd_card_panchromatic_kuhnSimplex hN m' (restrictKuhnLabeling hL) (isKuhnLabeling_restrict hL)
    have hodd_all : Odd allDoors.card := by
      rw [hsplit, card_boundary_kuhnDoors_eq hN hL]
      exact hint_even.add_odd hodd'
    rw [Nat.odd_iff] at hodd_all ⊢
    rwa [← hmod_lhs]

/-- **Cubical Kuhn–Sperner Lemma**: every Kuhn-admissible labeling on `Fin m → Fin (N + 1)`
(`N ≥ 1`) admits at least one panchromatic Kuhn `m`-simplex. -/
theorem exists_panchromatic_kuhnSimplex {m N : ℕ} (hN : 1 ≤ N)
    {L : (Fin m → Fin (N + 1)) → Fin (m + 1)} (hL : IsKuhnLabeling N L) :
    ∃ s : KuhnSimplex m N, IsPanchromatic L s := by
  obtain ⟨k, hk⟩ := odd_card_panchromatic_kuhnSimplex hN m L hL
  have hpos : 0 < (Finset.univ.filter (IsPanchromatic L)).card := by omega
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

/-! ## 4. `m`-Dimensional Brouwer Fixed-Point Theorem and Simplex Retraction -/

/-- Embed a grid point `v : Fin m → Fin (N + 1)` (`N ≥ 1`) into `[0, 1]^m` via `v i / N`. -/
noncomputable def gridToCube {m N : ℕ} (hN : 1 ≤ N) (v : Fin m → Fin (N + 1)) :
    Fin m → Set.Icc (0 : ℝ) 1 :=
  fun i => ⟨(v i : ℝ) / (N : ℝ),
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast (show 0 < N by omega))).2
      (by exact_mod_cast Nat.le_of_lt_succ (v i).isLt)⟩

private theorem abs_gridToCube_kuhnVert_sub_le {m N : ℕ} (hN : 1 ≤ N)
    (s : KuhnSimplex m N) (k₁ k₂ : Fin (m + 1)) (i : Fin m) :
    |((gridToCube hN (kuhnVert s k₁) i : Set.Icc (0 : ℝ) 1) : ℝ) -
      ((gridToCube hN (kuhnVert s k₂) i : Set.Icc (0 : ℝ) 1) : ℝ)| ≤ 1 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  simp only [gridToCube]
  rw [← sub_div, abs_div, abs_of_pos hNpos]
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  simp only [kuhnVert, Nat.cast_add]
  split_ifs <;> norm_num

/-- **`m`-Dimensional Brouwer Fixed-Point Theorem on `[0, 1]^m`**, proved unconditionally from
combinatorial Kuhn–Sperner and sequential compactness of `[0, 1]^m`. -/
theorem exists_fixedPoint_iccCube {m : ℕ}
    (f : (Fin m → Set.Icc (0 : ℝ) 1) → (Fin m → Set.Icc (0 : ℝ) 1))
    (hf : Continuous f) :
    ∃ x : Fin m → Set.Icc (0 : ℝ) 1, f x = x := by
  classical
  have hex_approx : ∀ n : ℕ, ∃ x : Fin m → Set.Icc (0 : ℝ) 1,
      (∀ i : Fin m, (x i : ℝ) ≤ (f x i : ℝ)) ∧
      (∀ i : Fin m, ∃ y : Fin m → Set.Icc (0 : ℝ) 1,
        (f y i : ℝ) ≤ (y i : ℝ) ∧
        ∀ j : Fin m, |(y j : ℝ) - (x j : ℝ)| ≤ 1 / (n + 1 : ℝ)) := by
    intro n
    set N := n + 1
    have hN : 1 ≤ N := Nat.le_add_left 1 n
    let P : (Fin m → Fin (N + 1)) → Fin m → Prop := fun v i =>
      0 < (v i).val ∧ (f (gridToCube hN v) i : ℝ) ≤ (gridToCube hN v i : ℝ)
    let L : (Fin m → Fin (N + 1)) → Fin (m + 1) := fun v =>
      if h : ∃ i : Fin m, P v i then (Fin.find (P v) h).castSucc else Fin.last m
    have hL : IsKuhnLabeling N L :=
      { zero_face := fun v i hv0 heq => by
          dsimp only [L] at heq
          split_ifs at heq with h
          · have hfind : Fin.find (P v) h = i := Fin.castSucc_injective m heq
            have hspec : P v i := hfind ▸ Fin.find_spec h
            exact absurd hv0 hspec.1.ne'
          · exact Fin.castSucc_ne_last i heq.symm
        last_face := fun v i hvN => by
          have hPi : P v i := by
            refine ⟨by omega, ?_⟩
            have hgrid : (gridToCube hN v i : ℝ) = 1 := by
              simp only [gridToCube, hvN]
              exact div_self (by positivity)
            rw [hgrid]
            exact (f (gridToCube hN v) i).2.2
          have hex : ∃ j : Fin m, P v j := ⟨i, hPi⟩
          dsimp only [L]
          rw [dite_eq_left hex]
          exact Fin.castSucc_le_castSucc_iff.2 (Fin.find_le hPi) }
    obtain ⟨s, hpan⟩ := exists_panchromatic_kuhnSimplex hN hL
    obtain ⟨k_last, hk_last⟩ := hpan (Fin.last m)
    refine ⟨gridToCube hN (kuhnVert s k_last), ?_, ?_⟩
    · intro i
      have hnone : ¬ ∃ j : Fin m, P (kuhnVert s k_last) j := by
        intro hex
        dsimp only [L] at hk_last
        rw [dite_eq_left hex] at hk_last
        exact Fin.castSucc_ne_last _ hk_last
      by_cases hv0 : (kuhnVert s k_last i).val = 0
      · have hx0 : (gridToCube hN (kuhnVert s k_last) i : ℝ) = 0 := by
          simp [gridToCube, hv0]
        rw [hx0]
        exact (f (gridToCube hN (kuhnVert s k_last)) i).2.1
      · have hpos : 0 < (kuhnVert s k_last i).val := Nat.pos_of_ne_zero hv0
        have hnle : ¬ (f (gridToCube hN (kuhnVert s k_last)) i : ℝ) ≤
            (gridToCube hN (kuhnVert s k_last) i : ℝ) := fun hle => hnone ⟨i, hpos, hle⟩
        exact le_of_not_ge hnle
    · intro i
      obtain ⟨k_i, hk_i⟩ := hpan i.castSucc
      have hex : ∃ j : Fin m, P (kuhnVert s k_i) j := by
        by_contra hno
        dsimp only [L] at hk_i
        rw [dite_eq_right hno] at hk_i
        exact Fin.castSucc_ne_last i hk_i.symm
      dsimp only [L] at hk_i
      rw [dite_eq_left hex] at hk_i
      have hfind : Fin.find (P (kuhnVert s k_i)) hex = i := Fin.castSucc_injective m hk_i
      have hPi : P (kuhnVert s k_i) i := hfind ▸ Fin.find_spec hex
      refine ⟨gridToCube hN (kuhnVert s k_i), hPi.2, fun j => ?_⟩
      simpa [N] using abs_gridToCube_kuhnVert_sub_le hN s k_i k_last j
  choose x hx_le hy_ex using hex_approx
  obtain ⟨x_star, _, φ, hφ_mono, hφ_tend⟩ :=
    isCompact_univ.tendsto_subseq (x := x) (fun n => Set.mem_univ (x n))
  refine ⟨x_star, ?_⟩
  ext i
  have hproj : ∀ k : Fin m, Continuous fun z : Fin m → Set.Icc (0 : ℝ) 1 => (z k : ℝ) :=
    fun k => continuous_subtype_val.comp (continuous_apply k)
  have hle₁ : (x_star i : ℝ) ≤ (f x_star i : ℝ) :=
    le_of_tendsto_of_tendsto
      ((hproj i).tendsto x_star |>.comp hφ_tend)
      (((hproj i).comp hf).tendsto x_star |>.comp hφ_tend)
      (Eventually.of_forall fun n => hx_le (φ n) i)
  choose y hy_le hy_dist using fun n => hy_ex n i
  have hy_tend : Tendsto (fun n => y (φ n)) atTop (𝓝 x_star) := by
    rw [tendsto_pi_nhds]
    intro j
    rw [tendsto_subtype_rng]
    have hx_j : Tendsto (fun n => (x (φ n) j : ℝ)) atTop (𝓝 (x_star j : ℝ)) :=
      (hproj j).tendsto x_star |>.comp hφ_tend
    have hzero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    have hdiff : Tendsto (fun n => (y (φ n) j : ℝ) - (x (φ n) j : ℝ)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 <|
        squeeze_zero (fun _ => norm_nonneg _)
          (fun n => by simpa [Real.norm_eq_abs] using hy_dist (φ n) j) hzero
    simpa using hdiff.add hx_j
  have hle₂ : (f x_star i : ℝ) ≤ (x_star i : ℝ) :=
    le_of_tendsto_of_tendsto
      (((hproj i).comp hf).tendsto x_star |>.comp hy_tend)
      ((hproj i).tendsto x_star |>.comp hy_tend)
      (Eventually.of_forall fun n => hy_le (φ n))
  exact le_antisymm hle₂ hle₁

/-- **Brouwer Fixed-Point Theorem on `(ι → Set.Icc (0 : ℝ) 1)`** for any finite index type `ι`. -/
theorem exists_fixedPoint_pi_icc {ι : Type*} [Fintype ι]
    (f : (ι → Set.Icc (0 : ℝ) 1) → (ι → Set.Icc (0 : ℝ) 1))
    (hf : Continuous f) :
    ∃ x : ι → Set.Icc (0 : ℝ) 1, f x = x := by
  set e := Fintype.equivFin ι
  let toCube : (ι → Set.Icc (0 : ℝ) 1) ≃ₜ (Fin (Fintype.card ι) → Set.Icc (0 : ℝ) 1) :=
    Homeomorph.piCongrLeft (Y := fun _ => Set.Icc (0 : ℝ) 1) e
  obtain ⟨y, hy⟩ := exists_fixedPoint_iccCube (toCube ∘ f ∘ toCube.symm)
    (toCube.continuous.comp (hf.comp toCube.symm.continuous))
  refine ⟨toCube.symm y, ?_⟩
  apply toCube.injective
  simpa using hy

/-- Continuous retraction from the unit cube `α → Set.Icc (0 : ℝ) 1` onto the probability simplex
`{ p | ∑ a, (p a : ℝ) = 1 }` with distinguished coordinate `a₀ : α`. -/
noncomputable def cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (x : α → Set.Icc (0 : ℝ) 1) : α → Set.Icc (0 : ℝ) 1 :=
  let s : ℝ := ∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)
  let m : ℝ := max 1 s
  fun a =>
    if ha : a = a₀ then
      ⟨1 - s / m,
        sub_nonneg.2 ((div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))).2 (le_max_right 1 s)),
        sub_le_self 1 (div_nonneg (Finset.sum_nonneg fun b _ => (x b).2.1)
          (le_trans zero_le_one (le_max_left 1 s)))⟩
    else
      ⟨(x a : ℝ) / m,
        div_nonneg (x a).2.1 (le_trans zero_le_one (le_max_left 1 s)),
        (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))).2 <|
          ((Finset.single_le_sum (f := fun b => (x b : ℝ)) (fun b _ => (x b).2.1)
            (Finset.mem_erase.2 ⟨ha, Finset.mem_univ a⟩)).trans (le_max_right 1 s))⟩

theorem continuous_cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α) :
    Continuous (cubeToSimplex a₀) := by
  refine continuous_pi fun a => continuous_iff_continuousAt.2 fun x => tendsto_subtype_rng.2 ?_
  have hs : Continuous fun y : α → Set.Icc (0 : ℝ) 1 =>
      ∑ b ∈ Finset.univ.erase a₀, (y b : ℝ) :=
    continuous_finsetSum _ fun b _ => continuous_subtype_val.comp (continuous_apply b)
  have hm : Continuous fun y : α → Set.Icc (0 : ℝ) 1 =>
      max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) :=
    continuous_const.max hs
  have hm_ne : ∀ y : α → Set.Icc (0 : ℝ) 1,
      max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) ≠ 0 :=
    fun _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)).ne'
  by_cases ha : a = a₀
  · have hval : ∀ y : α → Set.Icc (0 : ℝ) 1, (cubeToSimplex a₀ y a : ℝ) =
        1 - (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) /
          max 1 (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) := by
      intro y; simp [cubeToSimplex, ha]
    simp only [hval]
    exact (continuous_const.sub (hs.div hm hm_ne)).tendsto x
  · have hval : ∀ y : α → Set.Icc (0 : ℝ) 1, (cubeToSimplex a₀ y a : ℝ) =
        (y a : ℝ) / max 1 (∑ b ∈ Finset.univ.erase a₀, (y b : ℝ)) := by
      intro y; simp [cubeToSimplex, ha]
    simp only [hval]
    exact ((continuous_subtype_val.comp (continuous_apply a)).div hm hm_ne).tendsto x

theorem sum_cubeToSimplex {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    (x : α → Set.Icc (0 : ℝ) 1) :
    ∑ a : α, (cubeToSimplex a₀ x a : ℝ) = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
  have hhead : (cubeToSimplex a₀ x a₀ : ℝ) =
      1 - (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) /
        max 1 (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) := by
    simp [cubeToSimplex]
  have hrest : ∑ a ∈ Finset.univ.erase a₀, (cubeToSimplex a₀ x a : ℝ) =
      (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) /
        max 1 (∑ b ∈ Finset.univ.erase a₀, (x b : ℝ)) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a ha => ?_
    have hne : a ≠ a₀ := Finset.ne_of_mem_erase ha
    simp [cubeToSimplex, hne]
  rw [hhead, hrest]
  ring

theorem cubeToSimplex_retract {α : Type*} [Fintype α] [DecidableEq α] (a₀ : α)
    {p : α → Set.Icc (0 : ℝ) 1} (hp : ∑ a : α, (p a : ℝ) = 1) :
    cubeToSimplex a₀ p = p := by
  have hs_le : ∑ b ∈ Finset.univ.erase a₀, (p b : ℝ) ≤ 1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => (p b : ℝ)) (Finset.mem_univ a₀)
    linarith [(p a₀).2.1]
  have hm : max (1 : ℝ) (∑ b ∈ Finset.univ.erase a₀, (p b : ℝ)) = 1 := max_eq_left hs_le
  ext a
  by_cases ha : a = a₀
  · subst ha
    have hval : (cubeToSimplex a p a : ℝ) = 1 - ∑ b ∈ Finset.univ.erase a, (p b : ℝ) := by
      simp only [cubeToSimplex, ↓reduceDIte, hm, div_one]
    rw [hval]
    have hsplit := Finset.add_sum_erase Finset.univ (fun b => (p b : ℝ)) (Finset.mem_univ a)
    linarith
  · simp only [cubeToSimplex, dite_eq_right ha, hm, div_one]

end Graphplay.ForMathlib.Brouwer
