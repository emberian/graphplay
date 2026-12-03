/-
# Graphplay.OperatorSystem.PPTSquared.Combinatorial

**Real unit vectors with forced orthogonality** (`openai/math` `f272`,
Section 10.1).

Put `p = 257` and `k = 4p = 1028`.  The base family `Base` consists of the
`2p`-subsets of `Fin 1028` containing `0`; each carries the sign vector
`signVec A = (2 · 1_A - 1) / √k`, and two sign vectors are orthogonal exactly
when the sets meet in `p` points (`sum_signVec_mul`).

* `card_le_a0_of_inter_ne` (restricted intersections, Frankl–Wilson in the
  multilinear form of Alon–Babai–Suzuki): a subfamily with no two members
  meeting in exactly `p` points has at most `a0 = ∑ j < p, choose k j` members.
  The functions `B ↦ 1 - |A ∩ B| ^ (p - 1)` over `ZMod p` are linearly
  independent and lie in the span of the superset indicators of sets of size
  less than `p`.
* `card_le_of_free_prod` (fiber amplification): a family in a product with no
  `2m` pairwise orthogonal members is controlled by the pair bound on the
  first factor and the `m` bound on the second.
* `card_le_kappa_of_no_orthogonal_eight`: a set of questions (triples of base
  sets, with the tensor vectors `questionVec`) containing no eight pairwise
  orthogonal members has at most `kappa = 3 a0 b²` elements, `b = |Base|`.
* `kappa_mul_card_lt`: `kappa · k³ < b³`.
-/

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared
namespace Combinatorial

universe u

/-! ## Superset indicators and their low-degree span -/

section Span

variable {α : Type*} [DecidableEq α] (K : Type*) [Field K]

/-- The indicator of the supersets of `S`, the squarefree monomial `∏ h ∈ S, x h`
restricted to the Boolean cube. -/
def supInd (S : Finset α) : Finset α → K := fun B => if S ⊆ B then 1 else 0

theorem supInd_mul (S T : Finset α) : supInd K S * supInd K T = supInd K (S ∪ T) := by
  funext B
  simp only [Pi.mul_apply, supInd, Finset.union_subset_iff]
  by_cases hS : S ⊆ B <;> by_cases hT : T ⊆ B <;> simp [hS, hT]

/-- The span of the superset indicators of sets with at most `d` elements. -/
def lowSpan (d : ℕ) : Submodule K (Finset α → K) :=
  Submodule.span K (supInd K '' {S : Finset α | S.card ≤ d})

theorem supInd_mem_lowSpan {S : Finset α} {d : ℕ} (h : S.card ≤ d) :
    supInd K S ∈ lowSpan K d :=
  Submodule.subset_span ⟨S, h, rfl⟩

theorem lowSpan_mono {d e : ℕ} (h : d ≤ e) : lowSpan K (α := α) d ≤ lowSpan K e :=
  Submodule.span_mono (Set.image_mono fun _ hS => le_trans hS h)

theorem one_mem_lowSpan : (1 : Finset α → K) ∈ lowSpan K 0 := by
  have h : (1 : Finset α → K) = supInd K ∅ := by
    funext B
    simp [supInd]
  rw [h]
  exact supInd_mem_lowSpan K (by simp)

theorem single_mul_mem_lowSpan (h : α) {d : ℕ} {f : Finset α → K} (hf : f ∈ lowSpan K d) :
    supInd K {h} * f ∈ lowSpan K (d + 1) := by
  have hle : lowSpan K d ≤
      (lowSpan K (d + 1)).comap (LinearMap.mulLeft K (supInd K ({h} : Finset α))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨S, hS, rfl⟩
    change supInd K {h} * supInd K S ∈ lowSpan K (d + 1)
    rw [supInd_mul]
    refine supInd_mem_lowSpan K ?_
    have hS' : S.card ≤ d := hS
    calc ({h} ∪ S).card ≤ ({h} : Finset α).card + S.card := Finset.card_union_le _ _
      _ ≤ d + 1 := by rw [Finset.card_singleton]; omega
  exact hle hf

/-- The intersection size `B ↦ |A ∩ B|`, the linear form `∑ h ∈ A, x h` on the
Boolean cube. -/
def interCount (A : Finset α) : Finset α → K := fun B => ((A ∩ B).card : K)

theorem interCount_eq_sum (A : Finset α) : interCount K A = ∑ h ∈ A, supInd K {h} := by
  funext B
  simp only [interCount, Finset.sum_apply, supInd, Finset.singleton_subset_iff]
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

theorem interCount_mul_mem (A : Finset α) {d : ℕ} {f : Finset α → K} (hf : f ∈ lowSpan K d) :
    interCount K A * f ∈ lowSpan K (d + 1) := by
  rw [interCount_eq_sum, Finset.sum_mul]
  exact Submodule.sum_mem _ fun h _ => single_mul_mem_lowSpan K h hf

theorem interCount_pow_mem (A : Finset α) (d : ℕ) : interCount K A ^ d ∈ lowSpan K d := by
  induction d with
  | zero => simpa using one_mem_lowSpan (α := α) K
  | succ d ih =>
    rw [pow_succ']
    exact interCount_mul_mem K A ih

/-- The low-degree span has dimension at most the number of sets of size at most `d`. -/
theorem finrank_lowSpan_le [Fintype α] (d : ℕ) :
    Module.finrank K (lowSpan K (α := α) d) ≤
      ∑ j ∈ Finset.range (d + 1), (Fintype.card α).choose j := by
  classical
  have hset : supInd K '' {S : Finset α | S.card ≤ d} =
      (((Finset.univ.filter fun S : Finset α => S.card ≤ d).image (supInd K) :
        Finset (Finset α → K)) : Set (Finset α → K)) := by
    ext f
    simp
  have h1 : Module.finrank K (lowSpan K (α := α) d) ≤
      ((Finset.univ.filter fun S : Finset α => S.card ≤ d).image (supInd K)).card := by
    unfold lowSpan
    rw [hset]
    exact finrank_span_finset_le_card _
  refine h1.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := Finset.range (d + 1))
    (fun S hS => by simpa [Nat.lt_succ_iff] using hS)]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.card_univ (α := α), ← Finset.card_powersetCard]
  refine Finset.card_le_card fun S hS => ?_
  simp only [Finset.mem_filter] at hS
  simp [Finset.mem_powersetCard, hS.2]

end Span

/-! ## Restricted intersections -/

instance fact_prime_257 : Fact (Nat.Prime 257) := ⟨by norm_num⟩

/-- The base point `0` of `Fin 1028`. -/
def basePt : Fin 1028 := 0

/-- The base family: the `514`-subsets of `Fin 1028` containing `0`. -/
abbrev Base : Type := {A : Finset (Fin 1028) // A.card = 514 ∧ basePt ∈ A}

/-- The number of subsets of `Fin 1028` with fewer than `257` elements. -/
@[irreducible] def a0 : ℕ := ∑ j ∈ Finset.range 257, Nat.choose 1028 j

/-- **Restricted intersections.**  A family of base sets no two of which meet in
exactly `257` points has at most `a0` members. -/
theorem card_le_a0_of_inter_ne (F : Finset Base)
    (hF : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A.1 ∩ B.1).card ≠ 257) : F.card ≤ a0 := by
  let v : F → (Finset (Fin 1028) → ZMod 257) := fun A =>
    1 - interCount (ZMod 257) A.1.1 ^ 256
  have hval : ∀ A B : F, v A B.1.1 = if A = B then 1 else 0 := by
    intro A B
    by_cases hAB : A = B
    · subst hAB
      have h0 : ((A.1.1).card : ZMod 257) = 0 := by
        rw [A.1.2.1, ZMod.natCast_eq_zero_iff]
        norm_num
      simp [v, interCount, h0]
    · have hne : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
      have hc := hF A.1 A.2 B.1 B.2 hne
      have h0 : basePt ∈ A.1.1 ∩ B.1.1 := Finset.mem_inter.2 ⟨A.1.2.2, B.1.2.2⟩
      have hpos : 0 < (A.1.1 ∩ B.1.1).card := Finset.card_pos.2 ⟨_, h0⟩
      have hle : (A.1.1 ∩ B.1.1).card ≤ 514 :=
        (Finset.card_le_card Finset.inter_subset_left).trans_eq A.1.2.1
      have hlt : (A.1.1 ∩ B.1.1).card < 514 := by
        by_contra hge
        have hA : A.1.1 ∩ B.1.1 = A.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [A.1.2.1]; omega)
        have hB : A.1.1 ∩ B.1.1 = B.1.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [B.1.2.1]; omega)
        exact hne (Subtype.ext (hA.symm.trans hB))
      have hnz : ((A.1.1 ∩ B.1.1).card : ZMod 257) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        omega
      have hpow : ((A.1.1 ∩ B.1.1).card : ZMod 257) ^ 256 = 1 :=
        ZMod.pow_card_sub_one_eq_one hnz
      simp [v, interCount, hpow, hAB]
  have hli : LinearIndependent (ZMod 257) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg B
    have h := congrFun hg B.1.1
    simpa [Finset.sum_apply, hval] using h
  have hmem : ∀ A : F, v A ∈ lowSpan (ZMod 257) (α := Fin 1028) 256 := fun A =>
    Submodule.sub_mem _ (lowSpan_mono _ (Nat.zero_le _) (one_mem_lowSpan _))
      (interCount_pow_mem _ _ _)
  have h1 : Fintype.card F ≤ (Set.range v).finrank (ZMod 257) :=
    linearIndependent_iff_card_le_finrank_span.1 hli
  have h2 : (Set.range v).finrank (ZMod 257) ≤
      Module.finrank (ZMod 257) (lowSpan (ZMod 257) (α := Fin 1028) 256) :=
    Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨A, rfl⟩; exact hmem A))
  have h3 := finrank_lowSpan_le (ZMod 257) (α := Fin 1028) 256
  rw [Fintype.card_fin] at h3
  rw [Fintype.card_coe] at h1
  unfold a0
  exact h1.trans (h2.trans h3)

/-! ## Fiber amplification -/

section Fiber

/-- `R` contains no `m` distinct members that are pairwise related. -/
def Free {X : Type*} (rel : X → X → Prop) (m : ℕ) (R : Finset X) : Prop :=
  ¬ ∃ S ⊆ R, S.card = m ∧ ∀ q ∈ S, ∀ r ∈ S, q ≠ r → rel q r

/-- **Fiber amplification.**  If pair-free families in `α` have at most `a`
members and `m`-free families in `β` have at most `c` members, then a family in
`α × β` with no `2m` members pairwise related in the first or in the second
coordinate has at most `a |β| + |α| c` members. -/
theorem card_le_of_free_prod {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (rα : α → α → Prop) (rβ : β → β → Prop)
    (hsymm : ∀ x y, rα x y → rα y x) {a c m : ℕ}
    (hα : ∀ F : Finset α, Free rα 2 F → F.card ≤ a)
    (hβ : ∀ T : Finset β, Free rβ m T → T.card ≤ c)
    (R : Finset (α × β))
    (hR : Free (fun x y : α × β => rα x.1 y.1 ∨ rβ x.2 y.2) (2 * m) R) :
    R.card ≤ a * Fintype.card β + Fintype.card α * c := by
  classical
  let fib : α → Finset β := fun A => (R.filter fun x => x.1 = A).image Prod.snd
  have hfib : ∀ A b, b ∈ fib A ↔ (A, b) ∈ R := by
    intro A b
    simp only [fib, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨A', b'⟩, ⟨hx, rfl⟩, rfl⟩
      exact hx
    · intro h
      exact ⟨(A, b), ⟨h, rfl⟩, rfl⟩
  have hcardfib : ∀ A, (R.filter fun x => x.1 = A).card = (fib A).card := by
    intro A
    refine (Finset.card_image_of_injOn ?_).symm
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx hy
    exact Prod.ext (hx.2.trans hy.2.symm) hxy
  let G : Finset α := Finset.univ.filter fun A => ¬ Free rβ m (fib A)
  have hG : Free rα 2 G := by
    rintro ⟨S, hSG, hS2, hSr⟩
    obtain ⟨A, B, hAB, rfl⟩ := Finset.card_eq_two.1 hS2
    have hA : A ∈ G := hSG (by simp)
    have hB : B ∈ G := hSG (by simp)
    have hrAB : rα A B := hSr A (by simp) B (by simp) hAB
    simp only [G, Finset.mem_filter, Finset.mem_univ, true_and, Free, not_not] at hA hB
    obtain ⟨SA, hSA, hSAc, hSAr⟩ := hA
    obtain ⟨SB, hSB, hSBc, hSBr⟩ := hB
    refine hR ⟨SA.image (fun b => (A, b)) ∪ SB.image (fun b => (B, b)), ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        exact (hfib A b).1 (hSA hb)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        exact (hfib B b).1 (hSB hb)
    · have hdisj : Disjoint (SA.image fun b => (A, b)) (SB.image fun b => (B, b)) := by
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
        exact hAB (Prod.mk.inj h).1.symm
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun b b' h => (Prod.mk.inj h).2),
        Finset.card_image_of_injective _ (fun b b' h => (Prod.mk.inj h).2)]
      omega
    · intro x hx y hy hxy
      rcases Finset.mem_union.1 hx with hx | hx <;> rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
        exact Or.inr (hSAr b hb b' hb' fun h => hxy (by rw [h]))
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
        exact Or.inl hrAB
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
        exact Or.inl (hsymm _ _ hrAB)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 hy
        exact Or.inr (hSBr b hb b' hb' fun h => hxy (by rw [h]))
  have hsum : R.card = ∑ A, (fib A).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun A _ => hcardfib A
  have hbound : ∀ A, (fib A).card ≤ (if A ∈ G then Fintype.card β else 0) + c := by
    intro A
    by_cases hA : A ∈ G
    · simp only [hA, ite_true]
      exact (Finset.card_le_univ _).trans (Nat.le_add_right _ _)
    · have hfree : Free rβ m (fib A) := by simpa [G] using hA
      simp only [hA, ite_false, zero_add]
      exact hβ _ hfree
  rw [hsum]
  calc ∑ A, (fib A).card
      ≤ ∑ A, ((if A ∈ G then Fintype.card β else 0) + c) :=
        Finset.sum_le_sum fun A _ => hbound A
    _ = G.card * Fintype.card β + Fintype.card α * c := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
          Finset.sum_const, smul_eq_mul, smul_eq_mul, Finset.card_univ]
    _ ≤ a * Fintype.card β + Fintype.card α * c := by
        gcongr
        exact hα G hG

end Fiber

/-! ## Orthogonality of base sets and questions -/

/-- Questions: triples of base sets. -/
abbrev Question : Type := Base × Base × Base

/-- Coordinates of the question vectors. -/
abbrev Coord : Type := Fin 1028 × Fin 1028 × Fin 1028

/-- Two base sets are orthogonal when they meet in exactly `257` points. -/
def Orth (A B : Base) : Prop := (A.1 ∩ B.1).card = 257

theorem Orth.symm {A B : Base} (h : Orth A B) : Orth B A := by
  unfold Orth at h ⊢
  rwa [Finset.inter_comm]

/-- Two questions are orthogonal when some pair of coordinates is. -/
def QOrth (q r : Question) : Prop :=
  Orth q.1 r.1 ∨ Orth q.2.1 r.2.1 ∨ Orth q.2.2 r.2.2

theorem card_le_of_free_orth (F : Finset Base) (h : Free Orth 2 F) : F.card ≤ a0 := by
  refine card_le_a0_of_inter_ne F fun A hA B hB hAB hc => h ⟨{A, B}, ?_, Finset.card_pair hAB, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]; exact hA
    · rw [Finset.mem_singleton.1 hx]; exact hB
  · intro q hq r hr hqr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq hr
    rcases hq with hq | hq <;> rcases hr with hr | hr
    · exact absurd (hq.trans hr.symm) hqr
    · rw [hq, hr]; exact hc
    · rw [hq, hr]; exact Orth.symm hc
    · exact absurd (hq.trans hr.symm) hqr

theorem card_le_of_free_pair (T : Finset (Base × Base))
    (h : Free (fun x y : Base × Base => Orth x.1 y.1 ∨ Orth x.2 y.2) 4 T) :
    T.card ≤ a0 * Fintype.card Base + Fintype.card Base * a0 :=
  card_le_of_free_prod Orth Orth (fun _ _ => Orth.symm) card_le_of_free_orth
    card_le_of_free_orth T h

/-- **Fiber amplification for questions.**  A set of questions with no eight
pairwise orthogonal members has at most `3 a0 b²` elements. -/
theorem card_le_of_free_question (R : Finset Question) (h : Free QOrth 8 R) :
    R.card ≤ 3 * a0 * Fintype.card Base ^ 2 := by
  have h' := card_le_of_free_prod (α := Base) (β := Base × Base) (m := 4) Orth
    (fun x y : Base × Base => Orth x.1 y.1 ∨ Orth x.2 y.2) (fun _ _ => Orth.symm)
    card_le_of_free_orth card_le_of_free_pair R h
  have e : ∀ a b : ℕ, a * (b * b) + b * (a * b + b * a) = 3 * a * b ^ 2 := fun a b => by ring
  rw [Fintype.card_prod, e] at h'
  exact h'

/-! ## Sign vectors -/

/-- The unit sign vector `(2 · 1_A - 1) / √1028` of a subset of `Fin 1028`. -/
noncomputable def signVec (A : Finset (Fin 1028)) (h : Fin 1028) : ℝ :=
  (if h ∈ A then 1 else -1) / Real.sqrt 1028

/-- Inner products of base sign vectors: `⟨s_A, s_B⟩ = |A ∩ B| / 257 - 1`. -/
theorem sum_signVec_mul (A B : Base) :
    ∑ h, signVec A.1 h * signVec B.1 h = ((A.1 ∩ B.1).card : ℝ) / 257 - 1 := by
  have hs : Real.sqrt 1028 * Real.sqrt 1028 = 1028 := Real.mul_self_sqrt (by norm_num)
  have hpt : ∀ h : Fin 1028, signVec A.1 h * signVec B.1 h =
      (1 - 2 * (if h ∈ A.1 then 1 else 0) - 2 * (if h ∈ B.1 then 1 else 0) +
        4 * (if h ∈ A.1 ∩ B.1 then 1 else 0)) / 1028 := by
    intro h
    unfold signVec
    rw [div_mul_div_comm, hs]
    congr 1
    by_cases hA : h ∈ A.1 <;> by_cases hB : h ∈ B.1 <;> simp [hA, hB, Finset.mem_inter] <;>
      norm_num
  have hA : ((A.1.card : ℕ) : ℝ) = 514 := by rw [A.2.1]; norm_num
  have hB : ((B.1.card : ℕ) : ℝ) = 514 := by rw [B.2.1]; norm_num
  simp_rw [hpt]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, hA, hB]
  ring

/-- The unit vector of a question: the tensor product of its three sign vectors. -/
noncomputable def questionVec (q : Question) (k : Coord) : ℝ :=
  signVec q.1.1 k.1 * signVec q.2.1.1 k.2.1 * signVec q.2.2.1 k.2.2

/-- Inner products of question vectors. -/
theorem sum_questionVec_mul (q r : Question) :
    ∑ k, questionVec q k * questionVec r k =
      (((q.1.1 ∩ r.1.1).card : ℝ) / 257 - 1) * (((q.2.1.1 ∩ r.2.1.1).card : ℝ) / 257 - 1) *
        (((q.2.2.1 ∩ r.2.2.1).card : ℝ) / 257 - 1) := by
  have hpt : ∀ a b c : Fin 1028, questionVec q (a, b, c) * questionVec r (a, b, c) =
      (signVec q.1.1 a * signVec r.1.1 a) * (signVec q.2.1.1 b * signVec r.2.1.1 b) *
        (signVec q.2.2.1 c * signVec r.2.2.1 c) := by
    intro a b c
    simp only [questionVec]
    ring
  rw [← sum_signVec_mul q.1 r.1, ← sum_signVec_mul q.2.1 r.2.1, ← sum_signVec_mul q.2.2 r.2.2]
  simp_rw [Fintype.sum_prod_type, hpt, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Finset.sum_mul_sum]

theorem questionVec_unit (q : Question) : ∑ k, questionVec q k ^ 2 = 1 := by
  have h := sum_questionVec_mul q q
  simp only [Finset.inter_self, q.1.2.1, q.2.1.2.1, q.2.2.2.1] at h
  simp_rw [pow_two]
  rw [h]
  norm_num

theorem sum_questionVec_mul_eq_zero_iff (q r : Question) :
    ∑ k, questionVec q k * questionVec r k = 0 ↔ QOrth q r := by
  rw [sum_questionVec_mul]
  have key : ∀ c : ℕ, (c : ℝ) / 257 - 1 = 0 ↔ c = 257 := by
    intro c
    constructor
    · intro h
      have h' : (c : ℝ) = 257 := by linarith
      exact_mod_cast h'
    · rintro rfl
      norm_num
  simp only [mul_eq_zero, key, QOrth, Orth, or_assoc]

/-- The support bound `3 a0 b²`. -/
noncomputable def kappa : ℝ := ((3 * a0 * Fintype.card Base ^ 2 : ℕ) : ℝ)

/-- A set of questions containing no eight pairwise orthogonal question vectors
has at most `kappa` elements. -/
theorem card_le_kappa_of_no_orthogonal_eight (R : Finset Question)
    (h : ¬ ∃ S ⊆ R, S.card = 8 ∧ ∀ q ∈ S, ∀ r ∈ S, q ≠ r →
      ∑ k, questionVec q k * questionVec r k = 0) :
    (R.card : ℝ) ≤ kappa := by
  have hfree : Free QOrth 8 R := by
    rintro ⟨S, hS, hc, hr⟩
    exact h ⟨S, hS, hc, fun q hq r hr' hqr =>
      (sum_questionVec_mul_eq_zero_iff q r).2 (hr q hq r hr' hqr)⟩
  unfold kappa
  exact_mod_cast card_le_of_free_question R hfree

/-! ## The analytic estimate -/

/-- Complementation pairs the `k`-subsets containing `x` with those avoiding it. -/
theorem two_mul_card_subtype {α : Type*} [Fintype α] [DecidableEq α] (x : α) (n k : ℕ)
    (hn : n = 2 * k) (hk : Fintype.card α = n) :
    2 * Fintype.card {A : Finset α // A.card = k ∧ x ∈ A} = Nat.choose n k := by
  have hcard : Fintype.card {A : Finset α // A.card = k ∧ x ∈ A} =
      ((Finset.powersetCard k (Finset.univ : Finset α)).filter fun A => x ∈ A).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext A
    simp [Finset.mem_powersetCard]
  have himg : ((Finset.powersetCard k (Finset.univ : Finset α)).filter fun A => x ∈ A).image
        compl = (Finset.powersetCard k (Finset.univ : Finset α)).filter fun A => ¬ x ∈ A := by
    ext A
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    constructor
    · rintro ⟨B, ⟨hB, h0⟩, rfl⟩
      exact ⟨by rw [Finset.card_compl, hB, hk]; omega, by simpa using h0⟩
    · rintro ⟨hA, h0⟩
      exact ⟨Aᶜ, ⟨by rw [Finset.card_compl, hA, hk]; omega, by simpa using h0⟩, compl_compl A⟩
  have hcompl := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ compl_injective] at hcompl
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.powersetCard k (Finset.univ : Finset α)) (fun A => x ∈ A)
  rw [Finset.card_powersetCard, Finset.card_univ, hk] at hsplit
  omega

/-- `two_mul_card_subtype` for any type equal to the subtype, with any `Fintype` structure. -/
theorem two_mul_card_of_eq {α : Type u} [Fintype α] [DecidableEq α] (x : α) (n k : ℕ)
    (hn : n = 2 * k) (hk : Fintype.card α = n) (β : Type u) [instβ : Fintype β]
    (hβ : β = {A : Finset α // A.card = k ∧ x ∈ A}) :
    2 * Fintype.card β = Nat.choose n k := by
  subst hβ
  obtain rfl : instβ = Subtype.fintype _ := Subsingleton.elim _ _
  exact two_mul_card_subtype x n k hn hk

theorem two_mul_card_base : 2 * Fintype.card Base = Nat.choose 1028 514 :=
  two_mul_card_of_eq basePt 1028 514 rfl (Fintype.card_fin 1028) Base rfl

/-- A single term of the binomial expansion of `(1 + b) ^ n`. -/
theorem choose_mul_pow_le (n j b : ℕ) (hj : j ≤ n) :
    Nat.choose n j * b ^ (n - j) ≤ (1 + b) ^ n := by
  have h := add_pow (1 : ℕ) b n
  simp only [Nat.cast_id, one_pow, one_mul] at h
  rw [h, mul_comm]
  exact Finset.single_le_sum (f := fun m => b ^ (n - m) * Nat.choose n m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))

theorem sum_choose_mul_pow_le (n p e b : ℕ) (he : ∀ j < p, e ≤ n - j) (hp : p ≤ n + 1)
    (hb : 0 < b) : (∑ j ∈ Finset.range p, Nat.choose n j) * b ^ e ≤ p * (1 + b) ^ n := by
  rw [Finset.sum_mul]
  calc ∑ j ∈ Finset.range p, Nat.choose n j * b ^ e
      ≤ ∑ _j ∈ Finset.range p, (1 + b) ^ n := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' : j < p := Finset.mem_range.1 hj
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb (he j hj')))
          (choose_mul_pow_le n j b (by omega))
    _ = p * (1 + b) ^ n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

set_option exponentiation.threshold 2048 in
theorem a0_mul_le : a0 * 3 ^ 772 ≤ 257 * 4 ^ 1028 := by
  have h := sum_choose_mul_pow_le 1028 257 772 3 (fun j hj => by omega) (by norm_num)
    (by norm_num)
  unfold a0
  exact h

theorem four_pow_le_of_two_mul (n k b : ℕ) (hn : 2 * k = n) (hb : 2 * b = Nat.choose n k) :
    4 ^ k ≤ (n + 1) * (2 * b) := by
  have h := Nat.four_pow_le_two_mul_add_one_mul_centralBinom k
  rwa [Nat.centralBinom_eq_two_mul_choose, hn, ← hb] at h

set_option exponentiation.threshold 2048 in
theorem four_pow_le_card_base : 4 ^ 514 ≤ 2058 * Fintype.card Base := by
  have h := four_pow_le_of_two_mul 1028 514 (Fintype.card Base) rfl two_mul_card_base
  have e : ∀ b : ℕ, (1028 + 1) * (2 * b) = 2058 * b := fun b => by ring
  rwa [e] at h

set_option exponentiation.threshold 2048 in
/-- The scalar estimate in the variables `a = a0` and `b = |Base|`. -/
theorem three_mul_lt_of_bounds (a b : ℕ) (h1 : a * 3 ^ 772 ≤ 257 * 4 ^ 1028)
    (h2 : 4 ^ 514 ≤ 2058 * b) : 3 * a * 1028 ^ 3 < b := by
  norm_num at h1 h2 ⊢
  omega

/-- The scalar estimate `3 a0 k³ < b`. -/
theorem three_mul_a0_lt_card_base : 3 * a0 * 1028 ^ 3 < Fintype.card Base :=
  three_mul_lt_of_bounds _ _ a0_mul_le four_pow_le_card_base

theorem cube_bound_of_lt (a b : ℕ) (h : 3 * a * 1028 ^ 3 < b) :
    3 * a * b ^ 2 * (1028 * (1028 * 1028)) < b * (b * b) := by
  have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) h
  calc 3 * a * b ^ 2 * (1028 * (1028 * 1028)) = b ^ 2 * (3 * a * 1028 ^ 3) := by ring
    _ < b ^ 2 * b := (Nat.mul_lt_mul_left (pow_pos hb 2)).2 h
    _ = b * (b * b) := by ring

/-- The support bound is strictly below `|Question| / |Coord|`. -/
theorem kappa_mul_card_lt : kappa * Fintype.card Coord < Fintype.card Question := by
  have hnat : 3 * a0 * Fintype.card Base ^ 2 * Fintype.card Coord < Fintype.card Question := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact cube_bound_of_lt _ _ three_mul_a0_lt_card_base
  unfold kappa
  exact_mod_cast hnat

end Combinatorial
end PPTSquared
end OperatorSystem
end Graphplay
