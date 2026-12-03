/-
# Graphplay.OperatorSystem.PPTSquared.Unconditional

**A PPT channel whose square is not entanglement breaking** (`openai/math` `f272`,
Sections 8–10).

The finite combinatorial data of Section 10 (`TensorAssembly.data`) satisfy the
rectangular projection criterion, which yields two PPT maps on a common matrix
algebra whose composite Choi matrix is not separable (Corollary 9.3,
`exists_pptMap_pair_not_isSeparable`).  The absorbing-flag construction of
Proposition 8.1 turns such a pair into a trace-preserving PPT channel `Θ` with
`Θ ∘ Θ` not entanglement breaking
(`exists_pptChannel_comp_self_not_entanglementBreaking`).  No hypotheses remain.
-/

import Graphplay.OperatorSystem.PPTSquared.TensorAssembly
import Graphplay.OperatorSystem.PPTSquared.Rectangular
import Graphplay.OperatorSystem.PPTSquared.Absorbing

open scoped Matrix

namespace Graphplay
namespace OperatorSystem
namespace PPTSquared

/-- Two PPT maps on a common matrix algebra whose composition has a nonseparable
Choi matrix. -/
theorem exists_pptMap_pair_not_isSeparable :
    ∃ (m : ℕ) (Ξ₁ Ξ₂ : Matrix (Fin m) (Fin m) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
      IsPPTMap Ξ₁ ∧ IsPPTMap Ξ₂ ∧ ¬ IsSeparable (choiMatrix (Ξ₂ ∘ₗ Ξ₁)) :=
  TensorAssembly.data.exists_pptMap_pair_not_isSeparable

/-- **The PPT-squared conjecture fails for channels.** There is a trace-preserving
PPT channel `Θ` such that `Θ ∘ Θ` is not entanglement breaking. -/
theorem exists_pptChannel_comp_self_not_entanglementBreaking :
    ∃ (N : ℕ) (Θ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ),
      IsPPTChannel Θ ∧ ¬ IsEntanglementBreaking (Θ ∘ₗ Θ) := by
  obtain ⟨m, Ξ₁, Ξ₂, h₁, h₂, hns⟩ := exists_pptMap_pair_not_isSeparable
  obtain ⟨Θ, hΘ, hEB⟩ := exists_pptChannel_sq_not_entanglementBreaking h₁ h₂ hns
  exact ⟨m + m + 1, Θ, hΘ, hEB⟩

end PPTSquared
end OperatorSystem
end Graphplay
