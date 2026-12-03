/-
# Graphplay.OperatorSystem.PPTSquared.ProjectionData

**Input data of the rectangular projection criterion** (`openai/math` `f272`,
Proposition 9.1 with the reality assumption of Corollary 9.2 and the dimension
comparison of Corollary 9.3).

A family of real unit vectors `u q`, one for each question `q : Q`, together
with a real symmetric projective measurement `P q · ` on `ℂ^D` for each
question, all with the same label set.  Measurements of questions with
nonorthogonal vectors commute, and every family of labels with pairwise
positive trace overlap has at most `κ < |Q| / |K|` members.
-/

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

open scoped Matrix ComplexOrder

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared

/-- Real unit vectors and real symmetric projective measurements satisfying
the hypotheses of the rectangular projection criterion. -/
structure RectangularProjectionData (Q Label D K : Type) [Fintype Q] [Fintype Label]
    [Fintype D] [DecidableEq D] [Fintype K] where
  /-- The vector of a question. -/
  u : Q → K → ℝ
  /-- Each vector has unit length. -/
  u_unit : ∀ q, ∑ k, u q k ^ 2 = 1
  /-- The projection of a question and a label. -/
  P : Q → Label → Matrix D D ℂ
  /-- The projections have real entries. -/
  P_real : ∀ q a x y, (P q a x y).im = 0
  /-- The projections are symmetric. -/
  P_symm : ∀ q a, (P q a)ᵀ = P q a
  /-- The projections are idempotent. -/
  P_idem : ∀ q a, P q a * P q a = P q a
  /-- Distinct labels of one question give orthogonal projections. -/
  P_orth : ∀ q a b, a ≠ b → P q a * P q b = 0
  /-- The projections of one question sum to the identity. -/
  P_sum : ∀ q, ∑ a, P q a = 1
  /-- Projections of questions with nonorthogonal vectors commute. -/
  P_comm : ∀ q r a b, ∑ k, u q k * u r k ≠ 0 → P q a * P r b = P r b * P q a
  /-- The support bound. -/
  κ : ℝ
  /-- The support bound is strictly below `|Q| / |K|`. -/
  κ_lt : κ * Fintype.card K < Fintype.card Q
  /-- Every family of labels with pairwise positive trace overlap has at most
  `κ` members. -/
  card_le_κ : ∀ J : Finset (Q × Label),
    (∀ i ∈ J, ∀ j ∈ J, i ≠ j → 0 < (P i.1 i.2 * P j.1 j.2).trace) → (J.card : ℝ) ≤ κ
  /-- There are at least as many labels as dimensions. -/
  card_le : Fintype.card D ≤ Fintype.card Q * Fintype.card Label

end PPTSquared
end OperatorSystem
end Graphplay
