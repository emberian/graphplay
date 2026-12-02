/-
# Graphplay.Applications.CompileML

## Compiling an ML primitive INTO a real chip — a falsifiable experiment.

The companion file `Graphplay/Applications/IBMHeavyHex.lean` runs the
*disassembly* direction: chip → equitable quotient → CTQW primitive.  This file
runs the **inverse** direction — *compilation*:

>   ML primitive  ──►  small quotient  ──►  native chip couplings + schedule.

Concretely we pick a clean ML primitive that maps to a CTQW observable:

* a **2-class structured-attention / associative-recall** task.  Recall =
  perfect transfer between a *query-uniform* state and a *key-uniform* state.
  In an attention layer whose query/key structure is invariant under a
  symmetry, the token graph carries an equitable partition into two roles
  ("query side" / "key side"); the structured attention pattern is encoded by
  the `2×2` Hermitian matrix `[[0, couplingSign·q], [conj(couplingSign)·q, 0]]`
  that the symmetry induces on those two roles.

The pipeline:

1. `MLTarget` — carries the primitive's unit-modulus off-diagonal phase
   `couplingSign : ℂ` (`‖couplingSign‖ = 1`) on the two roles
   `{data = query, flag = key}`.
2. `compileToHeavyHex : ℕ → ℕ → MLTarget → HardwareSpec × Schedule` — genuinely
   wires `T.couplingSign` onto every `data → flag` tunable coupler (and
   `star T.couplingSign` onto `flag → data`) via a cross-constant chiral
   signing `compiledSigning n m T`, producing `compiledWeightedGraph n m T` and
   `compiledHamiltonian n m T` together with the static CTQW schedule of
   duration `t = π/(2q)`.
3. **Phase-control faithfulness** (`compiledHamiltonian_neg`,
   `compiledWeightedGraph_evolve_neg`, `compiledHamiltonian_eq_iff`): flipping
   `T.couplingSign` to `-T.couplingSign` negates the compiled adjacency matrix
   and time-reverses its CTQW propagator (`U_{T.neg}(t) = U_T(-t)`), and on any
   nonempty lattice distinct coupling phases compile to distinct Hamiltonians.
4. **Compilation-correctness** (`compiled_cellUniform_realizes_target`,
   `compiled_schedule_realizes_target`): for *every* `T : MLTarget`, the
   compiled phase-dressed graph `compiledWeightedGraph n m T` preserves the
   data/flag equitable partition (`compiledPartition n m T`) and realizes
   cell-uniform PST between the data and flag cells at `t = π/(2q)`.
5. **Falsifiable prediction** (`compiled_experiment_prediction`): for every
   `T : MLTarget`, the Born-rule flag-uniform population at time `t` is
   `sin²(t·q)` (equal to `1` at `t = π/(2q)`), and any partition-respecting
   noise model (`BreakingScore = 0`) has every positive-rate Lindblad
   block-diagonal across the data/flag partition.
-/

import Graphplay.Applications.IBMHeavyHex
import Graphplay.Chiral
import Graphplay.Toolkit.Scheduler
import Graphplay.Frontier.NoiseEquitable

open scoped Matrix
open NormedSpace

universe u v

namespace Graphplay
namespace Applications
namespace CompileML

open Graphplay.Applications.IBMHeavyHex

/-! ## 1. The ML target: a 2-class structured-attention primitive. -/

/-- A **2-class structured-attention / associative-recall target**.  Carries
`couplingSign`, the unit-modulus off-diagonal coupling phase that the attention
structure induces on `{data = query, flag = key}`.  The quotient matrix induced
on the chip is `[[0, couplingSign·q], [star(couplingSign)·q, 0]]`. -/
structure MLTarget where
  /-- Unit-modulus phase on the query↔key coupling (`1` = plain real recall). -/
  couplingSign : ℂ
  /-- The coupling phase is unit-modulus (a genuine tunable-coupler setting). -/
  couplingSign_unimod : ‖couplingSign‖ = 1

/-- The canonical plain-recall target: real `K₂`, coupling phase `1`. -/
def MLTarget.recall : MLTarget where
  couplingSign := 1
  couplingSign_unimod := by simp

/-- Negate the coupling sign of an `MLTarget` (`couplingSign ↦ -couplingSign`). -/
def MLTarget.neg (T : MLTarget) : MLTarget where
  couplingSign := -T.couplingSign
  couplingSign_unimod := by rw [norm_neg]; exact T.couplingSign_unimod

/-- The anti-recall target (`couplingSign = -1`). -/
def MLTarget.antiRecall : MLTarget := MLTarget.recall.neg

/-! ## 2. Wiring `T.couplingSign` into the HeavyHex tunable couplers. -/

/-- The native transfer time the compiler emits for an `(n, m)`-heavy-hex
device: `t = π/(2q)`, `q = 2√(N−1)`. -/
noncomputable def compiledTime (n m : ℕ) : ℝ :=
  Real.pi / (2 * dataFlagCoupling n m)

/-- Hermitian quotient phase induced by `T` on `{data, flag}`: `T.couplingSign`
on `data → flag`, `star T.couplingSign` on `flag → data`, and `1` on intra-role
pairs. -/
def targetRolePhase (T : MLTarget) : Role → Role → ℂ
  | Role.data, Role.flag => T.couplingSign
  | Role.flag, Role.data => star T.couplingSign
  | Role.data, Role.data => 1
  | Role.flag, Role.flag => 1

/-- The cross-constant tunable-coupler chiral signing on `HeavyHexVertex n m`
determined by `T : MLTarget`. -/
def compiledSigning (n m : ℕ) (T : MLTarget) : ChiralSigning (HeavyHexVertex n m) where
  σ x y := targetRolePhase T ((dataFlagPartition n m).cells x) ((dataFlagPartition n m).cells y)
  unimod x y := by
    generalize (dataFlagPartition n m).cells x = rx
    generalize (dataFlagPartition n m).cells y = ry
    cases rx <;> cases ry <;> simp [targetRolePhase, T.couplingSign_unimod]
  herm x y := by
    generalize (dataFlagPartition n m).cells x = rx
    generalize (dataFlagPartition n m).cells y = ry
    cases rx <;> cases ry <;> simp [targetRolePhase]
  diag x := by
    generalize (dataFlagPartition n m).cells x = rx
    cases rx <;> simp [targetRolePhase]

/-- `compiledSigning n m T` is cross-constant on the data/flag partition. -/
theorem compiledSigning_crossConstant (n m : ℕ) (T : MLTarget) :
    (compiledSigning n m T).CrossConstant (dataFlagPartition n m).cells :=
  ⟨targetRolePhase T, fun _ _ => rfl⟩

/-- The compiled heavy-hex weighted graph with `T.couplingSign` wired onto every
`data → flag` coupler (and `star T.couplingSign` onto `flag → data`). -/
noncomputable def compiledWeightedGraph (n m : ℕ) (T : MLTarget) :
    WeightedGraph (HeavyHexVertex n m) :=
  (heavyHexWeighted n m).signedBy (compiledSigning n m T)

/-- Because `compiledSigning n m T` is cross-constant, the data/flag role
partition remains equitable on `compiledWeightedGraph n m T` for every `T`. -/
noncomputable def compiledPartition (n m : ℕ) (T : MLTarget) :
    EquitablePartition (compiledWeightedGraph n m T) Role :=
  (heavyHexWeighted n m).signedBy_preserves_equitable
    (dataFlagPartition n m) (compiledSigning n m T) (compiledSigning_crossConstant n m T)

@[simp] theorem compiledPartition_cells (n m : ℕ) (T : MLTarget) :
    (compiledPartition n m T).cells = (dataFlagPartition n m).cells := rfl

@[simp] theorem compiledPartition_cellCard (n m : ℕ) (T : MLTarget) (r : Role) :
    (compiledPartition n m T).cellCard r = (dataFlagPartition n m).cellCard r := rfl

/-- The native CTQW Hamiltonian emitted for target `T`: the heavy-hex adjacency
dressed by `T.couplingSign` on `data → flag` couplers and `star T.couplingSign`
on `flag → data` couplers. -/
noncomputable def compiledHamiltonian (n m : ℕ) (T : MLTarget) :
    Matrix (HeavyHexVertex n m) (HeavyHexVertex n m) ℂ :=
  (compiledWeightedGraph n m T).adj

/-- For the plain-recall target (`couplingSign = 1`), the compiled Hamiltonian
is the bare real heavy-hex adjacency. -/
@[simp] theorem compiledHamiltonian_recall (n m : ℕ) :
    compiledHamiltonian n m MLTarget.recall = (heavyHexWeighted n m).adj := by
  ext x y
  simp only [compiledHamiltonian, compiledWeightedGraph, WeightedGraph.signedBy_adj,
    compiledSigning]
  generalize (dataFlagPartition n m).cells x = rx
  generalize (dataFlagPartition n m).cells y = ry
  cases rx <;> cases ry <;> simp [targetRolePhase, MLTarget.recall]

/-- Heavy-hex is bipartite across `{data, flag}`: intra-role adjacency entries vanish. -/
theorem heavyHexWeighted_adj_eq_zero_of_cells_eq (n m : ℕ)
    {x y : HeavyHexVertex n m}
    (hxy : (dataFlagPartition n m).cells x = (dataFlagPartition n m).cells y) :
    (heavyHexWeighted n m).adj x y = 0 := by
  rcases x with u | e <;> rcases y with v | d
  · unfold heavyHexWeighted Graphplay.SimpleGraph.toWeighted
    simp only [SimpleGraph.adjMatrix_apply]
    exact ite_eq_right id
  · simp [dataFlagPartition, Illustrative.role] at hxy
  · simp [dataFlagPartition, Illustrative.role] at hxy
  · unfold heavyHexWeighted Graphplay.SimpleGraph.toWeighted
    simp only [SimpleGraph.adjMatrix_apply]
    exact ite_eq_right id

/-- **Coupler-sign control (adjacency negation).**  Flipping `T.couplingSign`
to `-T.couplingSign` (`T.neg`) negates the entire compiled heavy-hex adjacency
matrix: every data↔flag coupler flips sign while intra-role entries vanish by
bipartiteness. -/
theorem compiledHamiltonian_neg (n m : ℕ) (T : MLTarget) :
    compiledHamiltonian n m T.neg = -compiledHamiltonian n m T := by
  ext x y
  simp only [compiledHamiltonian, compiledWeightedGraph, WeightedGraph.signedBy_adj,
    Matrix.neg_apply, compiledSigning]
  by_cases hcell : (dataFlagPartition n m).cells x = (dataFlagPartition n m).cells y
  · rw [heavyHexWeighted_adj_eq_zero_of_cells_eq n m hcell]
    simp
  · generalize (dataFlagPartition n m).cells x = rx at hcell ⊢
    generalize (dataFlagPartition n m).cells y = ry at hcell ⊢
    cases rx <;> cases ry
    · exact absurd rfl hcell
    · simp [targetRolePhase, MLTarget.neg]
    · simp [targetRolePhase, MLTarget.neg]
    · exact absurd rfl hcell

/-- **Coupler-sign control (time-reversed evolution).**  Flipping `T.couplingSign`
to `-T.couplingSign` time-reverses (conjugates) the compiled CTQW propagator:
`U_{T.neg}(t) = U_T(-t)`. -/
theorem compiledWeightedGraph_evolve_neg (n m : ℕ) (T : MLTarget) (t : ℝ) :
    (compiledWeightedGraph n m T.neg).evolve t
      = (compiledWeightedGraph n m T).evolve (-t) := by
  unfold WeightedGraph.evolve
  have hadj : (compiledWeightedGraph n m T.neg).adj = -(compiledWeightedGraph n m T).adj :=
    compiledHamiltonian_neg n m T
  rw [hadj, smul_neg]
  congr 1
  push_cast
  module

/-- Evaluation of `compiledHamiltonian n m T` on a canonical `data → flag` edge
recovers `T.couplingSign` directly. -/
theorem compiledHamiltonian_sample_edge (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) :
    compiledHamiltonian n m T
        (.data (⟨0, hn⟩, ⟨0, hm⟩, false))
        (.flag (Illustrative.someDart n m hn hm))
      = T.couplingSign := by
  have hadj : (heavyHexWeighted n m).adj
      (.data (⟨0, hn⟩, ⟨0, hm⟩, false))
      (.flag (Illustrative.someDart n m hn hm)) = 1 := by
    unfold heavyHexWeighted Graphplay.SimpleGraph.toWeighted
    simp only [SimpleGraph.adjMatrix_apply]
    exact ite_eq_left (Or.inl rfl)
  simp only [compiledHamiltonian, compiledWeightedGraph, WeightedGraph.signedBy_adj,
    compiledSigning, dataFlagPartition, Illustrative.role, targetRolePhase, hadj, mul_one]

/-- **Faithfulness of `compiledHamiltonian` in `T.couplingSign`.**  On any
nonempty lattice (`0 < n, 0 < m`), two targets compile to the same Hamiltonian
iff they carry the same `couplingSign`. -/
theorem compiledHamiltonian_eq_iff (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T₁ T₂ : MLTarget) :
    compiledHamiltonian n m T₁ = compiledHamiltonian n m T₂ ↔
      T₁.couplingSign = T₂.couplingSign := by
  constructor
  · intro h
    have hsample := congrFun (congrFun h (.data (⟨0, hn⟩, ⟨0, hm⟩, false)))
      (.flag (Illustrative.someDart n m hn hm))
    rwa [compiledHamiltonian_sample_edge n m hn hm T₁,
         compiledHamiltonian_sample_edge n m hn hm T₂] at hsample
  · intro h
    cases T₁; cases T₂
    simp only at h
    subst h
    rfl

/-- **The heavy-hex compiler.**  An `MLTarget` compiles to the IBM-Heron
hardware spec together with the static CTQW schedule running the `T.couplingSign`-dressed
heavy-hex Hamiltonian `compiledHamiltonian n m T` for `t = π/(2q)`. -/
noncomputable def compileToHeavyHex (n m : ℕ) (T : MLTarget) :
    HardwareSpec × Schedule (HeavyHexVertex n m) :=
  (ibmHeronSpec,
   Schedule.staticSchedule (compiledHamiltonian n m T) (compiledTime n m))

/-- The emitted schedule's duration is the compiled transfer time. -/
@[simp] theorem compileToHeavyHex_duration (n m : ℕ) (T : MLTarget) :
    (compileToHeavyHex n m T).2.duration = compiledTime n m := by
  simp [compileToHeavyHex, Schedule.staticSchedule, Schedule.duration]

/-- The emitted schedule's instantaneous Hamiltonian is `compiledHamiltonian n m T`. -/
@[simp] theorem compileToHeavyHex_hamiltonianAt (n m : ℕ) (T : MLTarget) (t : ℝ) :
    (compileToHeavyHex n m T).2.hamiltonianAt t = compiledHamiltonian n m T := rfl

/-- The emitted schedule is well-formed (`0 < t`, Hermitian Hamiltonian) for
every `T : MLTarget` on a genuine device `0 < n, 0 < m`. -/
theorem compileToHeavyHex_wellFormed (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) :
    (compileToHeavyHex n m T).2.isWellFormed := by
  refine ⟨?_, ?_⟩
  · simp only [compileToHeavyHex, Schedule.staticSchedule]
    have hq : 0 < dataFlagCoupling n m := dataFlagCoupling_pos n m hn hm
    have : 0 < compiledTime n m := by
      unfold compiledTime; positivity
    simpa [compiledTime] using this
  · intro t
    simp only [compileToHeavyHex, Schedule.staticSchedule, compiledHamiltonian]
    exact (compiledWeightedGraph n m T).herm

/-! ## 3. Compilation correctness for arbitrary `T : MLTarget`.

We diagonalize / gauge-conjugate the `2×2` symmetric quotient of
`compiledPartition n m T` by `diag(T.couplingSign, 1)` on `Role` to show that
for *every* `T : MLTarget`, the phase-dressed quotient walk has off-diagonal
amplitude `star T.couplingSign · (-i sin(tq))` (modulus `|sin(tq)|`), hence
achieves cell-uniform PST at `t = π/(2q)`. -/

section QuotientPhaseConjugation

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- Each quotient entry of `compiledPartition n m T` equals the bare quotient
entry multiplied by `targetRolePhase T r s`. -/
theorem compiledPartition_quotient_apply (n m : ℕ) (T : MLTarget) (r s : Role) :
    (compiledPartition n m T).quotient r s
      = targetRolePhase T r s * (dataFlagPartition n m).quotient r s := by
  classical
  by_cases hex : ∃ x : HeavyHexVertex n m, (dataFlagPartition n m).cells x = r
  · obtain ⟨x, hx⟩ := hex
    rw [(compiledPartition n m T).quotient_apply r s x hx,
      (dataFlagPartition n m).quotient_apply r s x hx]
    unfold EquitablePartition.branching
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (dataFlagPartition n m).cells z = s
    · have hz' : (compiledPartition n m T).cells z = s := hz
      rw [ite_eq_left hz', ite_eq_left hz]
      simp only [compiledWeightedGraph, WeightedGraph.signedBy_adj, compiledSigning, hx, hz]
    · have hz' : ¬(compiledPartition n m T).cells z = s := hz
      rw [ite_eq_right hz', ite_eq_right hz, mul_zero]
  · have hex' : ¬∃ x : HeavyHexVertex n m, (compiledPartition n m T).cells x = r := hex
    unfold EquitablePartition.quotient
    rw [dite_eq_right hex', dite_eq_right hex, mul_zero]

/-- Each symmetric-quotient entry of `compiledPartition n m T` equals the bare
symmetric-quotient entry multiplied by `targetRolePhase T r s`. -/
theorem compiledPartition_symmQuotient_apply (n m : ℕ) (T : MLTarget) (r s : Role) :
    (compiledPartition n m T).symmQuotient r s
      = targetRolePhase T r s * (dataFlagPartition n m).symmQuotient r s := by
  unfold EquitablePartition.symmQuotient
  rw [compiledPartition_cellCard, compiledPartition_cellCard,
    compiledPartition_quotient_apply]
  ring

/-- Role-level gauge diagonal `diag(T.couplingSign, 1)` conjugating the bare
`2×2` symmetric quotient into the `T`-compiled symmetric quotient. -/
def rolePhaseDiag (T : MLTarget) : Matrix Role Role ℂ :=
  Matrix.diagonal (fun r => match r with | Role.data => T.couplingSign | Role.flag => 1)

/-- Inverse role-level gauge diagonal `diag(star T.couplingSign, 1)`. -/
def rolePhaseDiagInv (T : MLTarget) : Matrix Role Role ℂ :=
  Matrix.diagonal (fun r => match r with | Role.data => star T.couplingSign | Role.flag => 1)

private theorem couplingSign_mul_star (T : MLTarget) :
    T.couplingSign * (starRingEnd ℂ) T.couplingSign = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, T.couplingSign_unimod]
  norm_num

private theorem star_mul_couplingSign (T : MLTarget) :
    (starRingEnd ℂ) T.couplingSign * T.couplingSign = 1 := by
  rw [mul_comm, couplingSign_mul_star]

private theorem rolePhaseDiag_mul_inv (T : MLTarget) :
    rolePhaseDiag T * rolePhaseDiagInv T = 1 := by
  ext i j
  rw [Matrix.mul_apply, Role.sum_univ]
  cases i <;> cases j <;>
    simp [rolePhaseDiag, rolePhaseDiagInv, couplingSign_mul_star]

private theorem rolePhaseDiag_inv_mul (T : MLTarget) :
    rolePhaseDiagInv T * rolePhaseDiag T = 1 := by
  ext i j
  rw [Matrix.mul_apply, Role.sum_univ]
  cases i <;> cases j <;>
    simp [rolePhaseDiag, rolePhaseDiagInv, star_mul_couplingSign]

private theorem rolePhaseDiag_isUnit (T : MLTarget) : IsUnit (rolePhaseDiag T) :=
  ⟨⟨rolePhaseDiag T, rolePhaseDiagInv T, rolePhaseDiag_mul_inv T, rolePhaseDiag_inv_mul T⟩, rfl⟩

private theorem rolePhaseDiag_inv_eq (T : MLTarget) :
    (rolePhaseDiag T)⁻¹ = rolePhaseDiagInv T :=
  Matrix.inv_eq_right_inv (rolePhaseDiag_mul_inv T)

/-- On any nonempty lattice, `(compiledPartition n m T).symmQuotient` is
conjugate to `(dataFlagPartition n m).symmQuotient` via `rolePhaseDiag T`. -/
theorem compiledPartition_symmQuotient_eq_conj (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) :
    (compiledPartition n m T).symmQuotient
      = rolePhaseDiag T * (dataFlagPartition n m).symmQuotient * (rolePhaseDiag T)⁻¹ := by
  have hform := Illustrative.dataFlag_symmQuotient_form n m hn hm
  rw [rolePhaseDiag_inv_eq]
  ext i j
  rw [compiledPartition_symmQuotient_apply,
    Matrix.mul_apply, Role.sum_univ, Matrix.mul_apply, Matrix.mul_apply,
    Role.sum_univ, Role.sum_univ]
  cases i <;> cases j <;>
    simp only [rolePhaseDiag, rolePhaseDiagInv, targetRolePhase, Matrix.diagonal_apply,
      ite_true, ite_false, reduceCtorEq]
  · rw [hform.2.1]; ring
  · ring
  · ring
  · rw [hform.2.2]; ring

/-- The `(flag, data)` off-diagonal entry of the `T`-compiled quotient walk
acquires the exact tunable-coupler phase `star T.couplingSign`. -/
theorem exp_compiledSymmQuotient_flag_data (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) (τ : ℝ) :
    NormedSpace.exp (-(Complex.I * (τ : ℂ)) • (compiledPartition n m T).symmQuotient)
        Role.flag Role.data
      = star T.couplingSign *
          NormedSpace.exp (-(Complex.I * (τ : ℂ)) • (dataFlagPartition n m).symmQuotient)
            Role.flag Role.data := by
  set c : ℂ := -(Complex.I * (τ : ℂ))
  rw [compiledPartition_symmQuotient_eq_conj n m hn hm T,
    show c • (rolePhaseDiag T * (dataFlagPartition n m).symmQuotient * (rolePhaseDiag T)⁻¹)
      = rolePhaseDiag T * (c • (dataFlagPartition n m).symmQuotient) * (rolePhaseDiag T)⁻¹ by
        rw [Matrix.mul_smul, Matrix.smul_mul],
    Matrix.exp_conj _ _ (rolePhaseDiag_isUnit T), rolePhaseDiag_inv_eq]
  rw [Matrix.mul_apply, Role.sum_univ, Matrix.mul_apply, Matrix.mul_apply,
    Role.sum_univ, Role.sum_univ]
  simp only [rolePhaseDiag, rolePhaseDiagInv, Matrix.diagonal_apply,
    ite_true, ite_false, reduceCtorEq]
  ring

/-- The off-diagonal modulus of the `T`-compiled symmetric-quotient walk equals
`|sin(τ · q)|` for every `T : MLTarget`. -/
theorem norm_exp_compiledSymmQuotient_flag_data (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) (τ : ℝ) :
    ‖NormedSpace.exp (-(Complex.I * (τ : ℂ)) • (compiledPartition n m T).symmQuotient)
        Role.flag Role.data‖
      = |Real.sin (τ * dataFlagCoupling n m)| := by
  rw [exp_compiledSymmQuotient_flag_data n m hn hm T τ, norm_mul, norm_star,
    T.couplingSign_unimod, one_mul, norm_exp_symmQuotient_flag_data n m hn hm τ]

end QuotientPhaseConjugation

/-- **Compilation correctness (core).**  On a genuine heavy-hex device
(`0 < n, 0 < m`), for *every* `T : MLTarget`, the compiled `T.couplingSign`-dressed
graph `compiledWeightedGraph n m T` realizes cell-uniform PST between the data
(query) cell and the flag (key) cell at `compiledTime n m = π/(2q)`. -/
theorem compiled_cellUniform_realizes_target (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) :
    IsCellUniformPST (compiledWeightedGraph n m T) (compiledPartition n m T)
      Role.data Role.flag (compiledTime n m) := by
  have hne : ∀ k : Role, (compiledPartition n m T).cellCard k ≠ 0 := by
    intro k
    rw [compiledPartition_cellCard]
    exact Illustrative.dataFlag_cells_nonempty n m hn hm k
  apply (compiledPartition n m T).pst_lift hne
  rw [norm_exp_compiledSymmQuotient_flag_data n m hn hm T (compiledTime n m)]
  have hq : dataFlagCoupling n m ≠ 0 := (dataFlagCoupling_pos n m hn hm).ne'
  unfold compiledTime
  rw [show Real.pi / (2 * dataFlagCoupling n m) * dataFlagCoupling n m
        = Real.pi / 2 by field_simp]
  rw [Real.sin_pi_div_two, abs_one]

/-- **Compilation correctness, packaged at the emitted schedule's duration.** -/
theorem compiled_schedule_realizes_target (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) :
    IsCellUniformPST (compiledWeightedGraph n m T) (compiledPartition n m T)
      Role.data Role.flag ((compileToHeavyHex n m T).2.duration) := by
  rw [compileToHeavyHex_duration]
  exact compiled_cellUniform_realizes_target n m hn hm T

/-! ## 4. The falsifiable prediction. -/

/-- **The predicted key (flag-uniform) population** at time `t` on an
`(n, m)`-heavy-hex device: `sin²(t·q)`, `q = 2√(N−1)`. -/
noncomputable def predictedKeyPopulation (n m : ℕ) (t : ℝ) : ℝ :=
  Real.sin (t * dataFlagCoupling n m) ^ 2

/-- For every `T : MLTarget`, the predicted key population equals the squared
modulus of the `T`-compiled two-cell off-diagonal walk amplitude. -/
theorem predictedKeyPopulation_eq_amplitude_sq (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) (t : ℝ) :
    predictedKeyPopulation n m t
      = ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) •
          (compiledPartition n m T).symmQuotient)) Role.flag Role.data‖ ^ 2 := by
  rw [norm_exp_compiledSymmQuotient_flag_data n m hn hm T t, predictedKeyPopulation, sq_abs]

/-- At the compiled time `t = π/(2q)` the predicted key population is `1`. -/
theorem predictedKeyPopulation_at_compiledTime (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    predictedKeyPopulation n m (compiledTime n m) = 1 := by
  unfold predictedKeyPopulation compiledTime
  have hq : dataFlagCoupling n m ≠ 0 := (dataFlagCoupling_pos n m hn hm).ne'
  rw [show Real.pi / (2 * dataFlagCoupling n m) * dataFlagCoupling n m
        = Real.pi / 2 by field_simp]
  rw [Real.sin_pi_div_two, one_pow]

/-- **The falsifiable experiment prediction.** -/
theorem compiled_experiment_prediction (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (T : MLTarget) (N : NoiseModel (HeavyHexVertex n m))
    (hN : N.BreakingScore (compiledPartition n m T) = 0) (t : ℝ) :
    (predictedKeyPopulation n m t
        = ‖(NormedSpace.exp (-(Complex.I * (t : ℂ)) •
            (compiledPartition n m T).symmQuotient)) Role.flag Role.data‖ ^ 2)
    ∧ predictedKeyPopulation n m (compiledTime n m) = 1
    ∧ (∀ L ∈ N.lindblad_operators,
        (N.coherence_rates L : ℝ) = 0 ∨
          (∀ x y : HeavyHexVertex n m,
            (compiledPartition n m T).cells x ≠ (compiledPartition n m T).cells y →
              L x y = 0)) := by
  refine ⟨predictedKeyPopulation_eq_amplitude_sq n m hn hm T t,
          predictedKeyPopulation_at_compiledTime n m hn hm, ?_⟩
  exact (NoiseEquitable.breakingScore_zero_iff_blockDiagonal
    (compiledPartition n m T) N).1 hN

/-- **The breaking-score governance, isolated.** -/
theorem compiled_breakingScore_zero_blockDiagonal (n m : ℕ)
    (T : MLTarget) (N : NoiseModel (HeavyHexVertex n m))
    (hN : N.BreakingScore (compiledPartition n m T) = 0) :
    ∀ L ∈ N.lindblad_operators,
      (N.coherence_rates L : ℝ) = 0 ∨
        (∀ x y : HeavyHexVertex n m,
          (compiledPartition n m T).cells x ≠ (compiledPartition n m T).cells y →
            L x y = 0) :=
  (NoiseEquitable.breakingScore_zero_iff_blockDiagonal (compiledPartition n m T) N).1 hN

/-- **Falsification witness.**  A noise model with positive breaking score on a
`2 × 2` device exists. -/
theorem compiled_positive_breakingScore_exists (T : MLTarget) :
    ∃ N : NoiseModel (HeavyHexVertex 2 2),
      N.BreakingScore (compiledPartition 2 2 T) > 0 := by
  classical
  set x₀ : HeavyHexVertex 2 2 :=
    .data (⟨0, by norm_num⟩, ⟨0, by norm_num⟩, false) with hx₀
  set e₀ : HoneyDart 2 2 :=
    ⟨((⟨0, by norm_num⟩, ⟨0, by norm_num⟩, false),
      (⟨0, by norm_num⟩, ⟨0, by norm_num⟩, true)), by simp⟩ with he₀
  set y₀ : HeavyHexVertex 2 2 := .flag e₀ with hy₀
  have hxy : (compiledPartition 2 2 T).cells x₀ ≠ (compiledPartition 2 2 T).cells y₀ := by
    rw [compiledPartition_cells, hx₀, hy₀]; decide
  obtain ⟨_, N₁, _, hN₁⟩ :=
    NoiseEquitable.exists_zero_and_positive_breaking_model (compiledPartition 2 2 T) x₀ y₀ hxy
  exact ⟨N₁, hN₁⟩

/-! ## 5. End-to-end summary fact. -/

/-- **Heron worked example.**  For *any* target `T : MLTarget` compiled onto an
IBM-Heron-sized `(7, 19)` device, the emitted spec is `ibmHeronSpec`, the
schedule is well-formed, running it end-to-end performs recall on the
`T.couplingSign`-dressed graph `compiledWeightedGraph 7 19 T`, flipping `T` to
`T.neg` negates the compiled Hamiltonian, and the predicted key population at
the emitted time is `1`. -/
theorem compile_target_to_heron (T : MLTarget) :
    (compileToHeavyHex 7 19 T).1 = ibmHeronSpec
    ∧ (compileToHeavyHex 7 19 T).2.isWellFormed
    ∧ IsCellUniformPST (compiledWeightedGraph 7 19 T) (compiledPartition 7 19 T)
        Role.data Role.flag ((compileToHeavyHex 7 19 T).2.duration)
    ∧ compiledHamiltonian 7 19 T.neg = -compiledHamiltonian 7 19 T
    ∧ predictedKeyPopulation 7 19 (compiledTime 7 19) = 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · exact compileToHeavyHex_wellFormed 7 19 (by norm_num) (by norm_num) T
  · exact compiled_schedule_realizes_target 7 19 (by norm_num) (by norm_num) T
  · exact compiledHamiltonian_neg 7 19 T
  · exact predictedKeyPopulation_at_compiledTime 7 19 (by norm_num) (by norm_num)

/-- Specialization of `compile_target_to_heron` to plain associative recall
(`MLTarget.recall`). -/
theorem compile_recall_to_heron :
    (compileToHeavyHex 7 19 MLTarget.recall).1 = ibmHeronSpec
    ∧ (compileToHeavyHex 7 19 MLTarget.recall).2.isWellFormed
    ∧ IsCellUniformPST (compiledWeightedGraph 7 19 MLTarget.recall)
        (compiledPartition 7 19 MLTarget.recall)
        Role.data Role.flag ((compileToHeavyHex 7 19 MLTarget.recall).2.duration)
    ∧ predictedKeyPopulation 7 19 (compiledTime 7 19) = 1 := by
  obtain ⟨h1, h2, h3, _, h5⟩ := compile_target_to_heron MLTarget.recall
  exact ⟨h1, h2, h3, h5⟩

end CompileML
end Applications
end Graphplay
