/-
Graphplay/Bisimulation.lean

Moore coalgebras, bisimulations and run invariants.

A transition coalgebra is a carrier with a map `X → Obs × (Turn → X)`: an
observation of the current state and a successor for every turn.  This file
contains

* `IsBisim`, `Bisimilar`: bisimulations between two such coalgebras;
* `IsCoalgMorphism` and `isBisim_of_coalgMorphism`: the kernel of a coalgebra
  morphism is a bisimulation;
* `Reachable` and `stepInv_preserved`: a predicate preserved by every
  transition holds along every run.

The identification of 1-WL colour refinement with the coarsest counting
bisimulation of a graph is `bagBisimilar_iff_wlStable` in
`Graphplay.Algorithm.RefinementDeductionDuality`.

References:
  * Milner, *Communication and Concurrency*, Prentice Hall 1989.
  * Sangiorgi, *Introduction to Bisimulation and Coinduction*, CUP 2011.
-/

import Mathlib.Logic.Relation

universe u

namespace Graphplay
namespace Bisimulation

/-- The Moore behaviour functor `F X = Obs × (Turn → X)`. -/
abbrev Beh (Obs Turn : Type u) (X : Type u) : Type u := Obs × (Turn → X)

/-- A **transition coalgebra**: a carrier with a one-step map into the
behaviour functor. -/
structure TransitionCoalg (Obs Turn : Type u) where
  /-- The state space. -/
  Carrier : Type u
  /-- The one-step map `x ↦ (observation, successors)`. -/
  step : Carrier → Beh Obs Turn Carrier

namespace TransitionCoalg

variable {Obs Turn : Type u}

/-- The observation at a state. -/
def obs (T : TransitionCoalg Obs Turn) (x : T.Carrier) : Obs := (T.step x).1

/-- The successor state after a turn. -/
def next (T : TransitionCoalg Obs Turn) (x : T.Carrier) (t : Turn) : T.Carrier :=
  (T.step x).2 t

/-- A **bisimulation** between two coalgebras over the same signature: related
states have equal observations and related successors after every turn. -/
structure IsBisim
    (S T : TransitionCoalg Obs Turn)
    (R : S.Carrier → T.Carrier → Prop) : Prop where
  /-- Equal observation. -/
  obs_eq : ∀ x y, R x y → S.obs x = T.obs y
  /-- Related successors after every turn. -/
  step_rel : ∀ x y, R x y → ∀ t : Turn, R (S.next x t) (T.next y t)

/-- **Bisimilarity**: `x` and `y` are related by some bisimulation. -/
def Bisimilar (S T : TransitionCoalg Obs Turn)
    (x : S.Carrier) (y : T.Carrier) : Prop :=
  ∃ R : S.Carrier → T.Carrier → Prop, IsBisim S T R ∧ R x y

/-- Equality is a bisimulation of a coalgebra with itself. -/
theorem isBisim_eq (T : TransitionCoalg Obs Turn) :
    IsBisim T T (fun a b => a = b) where
  obs_eq := by rintro x y rfl; rfl
  step_rel := by rintro x y rfl t; rfl

/-- Bisimilarity is reflexive. -/
theorem bisimilar_refl (T : TransitionCoalg Obs Turn) (x : T.Carrier) :
    Bisimilar T T x x :=
  ⟨(fun a b => a = b), isBisim_eq T, rfl⟩

/-- `cmap : S.Carrier → Q.Carrier` is a **coalgebra morphism**: it preserves the
observation and commutes with every transition. -/
structure IsCoalgMorphism
    (S Q : TransitionCoalg Obs Turn) (cmap : S.Carrier → Q.Carrier) : Prop where
  /-- Observation is preserved. -/
  obs_map : ∀ x, S.obs x = Q.obs (cmap x)
  /-- The image of a successor is the successor of the image. -/
  next_map : ∀ x t, cmap (S.next x t) = Q.next (cmap x) t

/-- The kernel of a coalgebra morphism is a bisimulation. -/
theorem isBisim_of_coalgMorphism
    {S Q : TransitionCoalg Obs Turn} {cmap : S.Carrier → Q.Carrier}
    (h : IsCoalgMorphism S Q cmap) :
    IsBisim S S (fun x y => cmap x = cmap y) where
  obs_eq := by
    intro x y hxy
    rw [h.obs_map x, h.obs_map y, hxy]
  step_rel := by
    intro x y hxy t
    rw [h.next_map x t, h.next_map y t, hxy]

/-- One step of the induced transition system: `x'` is a successor of `x` under
some turn. -/
def Step (T : TransitionCoalg Obs Turn) (x x' : T.Carrier) : Prop :=
  ∃ t : Turn, x' = T.next x t

/-- Reachability: the reflexive–transitive closure of `Step`. -/
def Reachable (T : TransitionCoalg Obs Turn) : T.Carrier → T.Carrier → Prop :=
  Relation.ReflTransGen T.Step

/-- A predicate preserved by every transition is preserved along every run. -/
theorem stepInv_preserved (T : TransitionCoalg Obs Turn)
    (Good : T.Carrier → Prop)
    (hpres : ∀ x t, Good x → Good (T.next x t))
    {x y : T.Carrier} (hreach : T.Reachable x y) (hx : Good x) : Good y := by
  induction hreach with
  | refl => exact hx
  | tail _ hstep ih =>
      obtain ⟨t, rfl⟩ := hstep
      exact hpres _ t ih

end TransitionCoalg

end Bisimulation
end Graphplay
