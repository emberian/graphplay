> PDFs live in the local paper library. Restore exact saved versions with `python3 tools/paperbin.py restore`; see [PAPERS.txt](PAPERS.txt).

# Graphplay

**The equitable-partition quotient of quantum walks, formalized in Lean 4.**

Read enough of the perfect-state-transfer / mixing / spatial-search literature
and one structure recurs: the dynamics collapse onto a small invariant subspace,
and the apparent miracle is a spectral condition on an `r × r` matrix whose size
is independent of the host. Graphplay mechanizes that collapse. The lift — host
dynamics hold *iff* the small symmetric quotient does — is a machine-checked
theorem, and a stdlib of named families, a numerical simulator, and an
inverse-design toolkit hang off it.

The library is ~155 Lean files on **Lean `v4.36.0` + Mathlib `v4.36.0`** and
builds with zero errors, zero `sorry`s, zero `native_decide`s, and zero
non-`module` warnings.

## What's proven (axiom-clean)

The results below are `#print axioms`-clean: only `propext`,
`Classical.choice`, `Quot.sound` — no `sorryAx`, no custom axioms, no
`Lean.ofReduceBool`.

**The spine lift, finite and continuous.**
`EquitablePartition.cellUniformPST_iff_quotientPST` and
`GraphBundle.pst_iff_quotient`: cell-uniform perfect state transfer on a host
holds iff PST holds on its symmetric quotient `Q̃ = D^{1/2} Q D^{-1/2}`. The same
two-way lift is proven for pretty-good state transfer
(`cellUniformPGST_iff_quotientPGST`), peak state transfer
(`cellUniformPeakST_iff_symmQuotientGraph_isPeakST`), fractional revival
(`isCellUniformFR_iff_isQuotientFR`), mixing, looped Cesàro mixing, and spatial
search (`cellUniformSearch_iff_quotientSearch`). The graphon counterpart
(`Graphon.cellUniformPST_iff_quotientPST`, `op_restrict_eq_quotient`) is equally
clean, including the Hilbert–Schmidt `MemLp` closure (`kernelIntegralFun_memLp`)
and compact-operator approximation (`kernelIntegralCLM_isCompactOperator`).

**Godsil's necessary condition, ratio bridge, and complete PGST / Kronecker criterion.**
- `isPST_imp_isStronglyCospectral`: PST forces strong cospectrality, via a
  from-scratch spectral-projector calculus (`eigenProjEntry`, `E² = E`,
  `E_λ E_μ = 0`, `U(τ) = Σ_λ e^{-iτλ} E_λ`) for arbitrary Hermitian matrices —
  surviving the chiral/complex case, where the transferred phase has unit modulus
  rather than `±1`.
- **The Godsil PST ⇔ ratio-condition bridge** (`isPST_exists_iff_isGodsilPSTReady`):
  for a real-symmetric (`IsSymm`) graph with full eigenvalue support, PST occurs
  at some time iff the supported eigenvalues are integer-aligned with
  parity-matched signs.
- **Complete PGST spectral characterization (`PST/PGSTKronecker`)**: proves the
  continuous inhomogeneous Kronecker theorem (`continuous_kronecker_iff`, via
  Haar measure and Fourier density on `UnitAddTorus`) and derives the full
  bidirectional spectral characterizations of `IsPGST` for arbitrary Hermitian /
  chiral graphs (`isPGST_iff_kronecker`) and real-symmetric graphs
  (`isPGST_iff_bcgs_of_real`), irrational-period Cartesian product PGST
  (`isPGST_cartesianProduct_of_irrational_ratio`), and explicit PGST without PST
  on `P₃ □ P₂` (`P3_cartesianProduct_P2_isPGST`, `P3_cartesianProduct_P2_not_isPST`).

**Peak state transfer, the monogamy tetralogy, and graph complementation.**
- `PST/PeakStateTransfer` formalizes Coutinho–Guo–Schmeits peak state transfer:
  the spectral `boundingMatrix`, phase-alignment characterization
  (`isPeakST_iff_phase_aligned`), exact destructive-interference zero at double
  peak time (`evolve_two_mul_eq_zero_of_isPeakST`: `G.evolve (2 * τ) v u = 0`),
  sharp worst-case post-selected single-qubit fidelity `F² ≥ 4b/(1+b)²`
  (`postSelected_sqFidelity_ge`), sedentariness PGST exclusion
  (`IsSedentary.norm_evolve_le_and_not_isPGST`), and Cartesian product closure.
- `PST/MonogamyAndComplement` proves **unconditional real-symmetric PST monogamy**
  with no simple-spectrum assumption (`isPST_monogamous_of_isSymm`), contrasted
  with explicit 4-vertex / complete counterexamples proving non-monogamy of real
  PGST (`pgst_non_monogamous_K2_sqrt2` on `K₂(1) □ K₂(√2)`), real fractional
  revival (`fr_non_monogamous_K2_3_4` on `K₂(3) □ K₂(4)`), and peak state
  transfer (`peakST_non_monogamous_completeGraph` on `K_n`), alongside the exact
  propagator formula and `2/n` uniform bound for regular graph complements
  (`complement_evolve_eq`, `abs_norm_complement_evolve_sub_le_two_div_card`).

**Named families, classifications, and machine-checked negative-PST theorems.**
- Christandl-et-al. hypercube antipodal PST at `τ = π/2` (`isPST_hypercube_antipode`),
  Cartesian product PST (`cartesianProduct_pst`), and doubly-stochastic AAKV
  average mixing (`avgMixing_doublyStochastic`).
- **Unconditional cycle PST classification** (`cycle_PST_iff` in `StdLib/Cayley`):
  `C_n` (`n ≥ 2`) admits PST iff `n = 2 ∨ n = 4` (via reflection symmetry for odd
  `n`, Niven's irrationality theorem `irrational_cos_rat_mul_pi` for even `n ≥ 8`,
  and parity on `C_6`).
- Angeles-Canul odd-parity double-cone apex PST (`instDoubleConeApexPST`),
  complete-multipartite Laplacian integrality (`completeMultipartite_laplacian_integral`),
  unconditional Bose–Mesner association scheme reconstruction
  (`BMAlgebra_characterization`), and negative-PST obstructions
  (`dominatingVertex_no_PST`, `cone_apex_no_PST`,
  `join_no_PST_within_G_of_not_cospectral`, `pendantCorona_no_PST`).
- **A quadratic search separation on `K_n` and its quotient lift**
  (`quantum_search_quadratic_advantage`, `ml_structured_search_quantum_advantage`):
  continuous-time quantum search on an `r`-cell symmetric host costs `O(√r)` vs
  `Ω(r)` classical, independent of host size.

**Operator systems, quantum information, and decoherence-free dark subspaces.**
- `OperatorSystem` proves **Choi's theorem
  (`isCompletelyPositive_iff_choi_posSemidef`)** and **Stinespring's dilation
  theorem (`UCPMap.stinespring_dilation`)** unconditionally
  via explicit spectral Kraus factorization (`kraus_of_choi_posSemidef`);
  `QuantumCSP` proves **Tsirelson's `2√2` bound and two-qubit Bell
  tightness** unconditionally, the CHSH classical/quantum separation, and
  `QuantumValue_le_CommutingOperatorValue`; and `LovaszTheta` proves equitable
  quotient monotonicity (`lovaszTheta_via_equitable_partition`).
- `Information/EquitableEntanglementDFS` develops `physlib`-compatible partial
  trace (`traceRight`, `traceLeft`), `purity`, Wootters concurrence, and Rényi-2
  entropy:
  - **Equitable cut entanglement invariance** (`equitable_cut_entanglement_invariance`):
    across any union of cells, single-excitation cut purity and Rényi-2 entropy
    equal those of the `|I|`-vertex quotient walk at all times, achieving a
    maximal 1-ebit Bell cut iff balanced fractional revival holds
    (`bell_cut_one_ebit_of_isCellUniformFR`).
  - **Quotient–fiber decoupling** (`traceRight_ketBra_evolve_eq_add`): cross terms
    between symmetric and fiber-antisymmetric sectors vanish identically under
    partial trace, keeping cell-uniform states pure across `Quotient ⊗ Fiber`.
  - **Equitable dark subspaces as Lidar–Chuang–Whaley DFS**: `darkSubspace P`
    (`dim = |V| − |I|`) decouples completely from cell-uniform Lindblad baths
    (`lindbladDissipator_eq_zero_of_cellProj_zero`), and `moduleDarkSubspace P i₀`
    is immune simultaneously to collective cell emission and arbitrary
    cell-diagonal Lindblad dephasing (`moduleDark_lindbladDissipator_eq_zero`).

**Graphon cut-norm dynamics (`Graphon/CutNormDynamics`).**
Proves the Hilbert-space self-adjoint Duhamel bound
(`norm_exp_sub_exp_le_of_isSelfAdjoint`), a quantitative `C₄` cut-norm to
`L²`-operator-norm estimate (`op_sub_op_norm_pow_four_le_cutNormDiff`) yielding
**unconditional operator-norm convergence of graphon quantum walks under
`CutNormTendsto`** (`evolve_tendsto_of_cutNormTendsto`), an explicit dyadic Walsh
step-graphon sequence separating cut/operator-norm convergence from
Hilbert–Schmidt convergence (`walshStepSeq_hs_evolve_lower`), and sharp spectral
pinching / Mantel bounds for dense-scaled bipartite quantum transport
(`bipartite_transport_pinching`, `bipartite_transport_le_mantel`).

## Structured, ε-equitable, and metastable/sink attention

- **Exact symmetry & linear-in-`n` complexity**: `Integrations/MachineLearning`
  and `Integrations/AttentionComplexity` prove that block-equitable attention
  reduces to an `r × r` symmetric quotient (`multiHead_restrict_eq_symmQuotient`)
  and collapses `O(n²·d)` forward/backward apply to `O(n·r·d)`
  (`blockAttentionApply_eq_fullAttentionApply`, `training_step_linear_under_equitable`).
- **Kernel-checked GQA certificates**: `Integrations/EquitableCertChecker` and
  `Integrations/GQACertSmolLM2` certify an exact `9 → 3` equitable collapse on the
  dyadic-rational layer-0 `K∥V` Gram matrix of `SmolLM2-135M` via `decide +kernel`.
- **ε-equitable perturbation theory**: `EpsEquitable`, `EpsSoftmax`,
  `EpsSpectral`, and `EpsDynamics` carry approximate logit block structure through
  softmax (`exp(2ε) − 1` modulus, `softmaxRow_eps_block`), Weyl quotient
  eigenvalue bounds (`√n · ε`, `exists_eigenvalue_near_of_quotient_eigenpair`),
  and Hermitian Duhamel dynamics (`|t| · n · ε`, `epsEquitable_quotient_dynamics`).
- **Metastable clustering, rank collapse, attention sinks, and looped walks**
  (`Integrations/MetastableSinkAttention`): proves exact and metastable
  `δ`-cluster softmax quotients (`metastable_softmaxRow_eps_block`), exponential
  inter-cluster leak suppression under an overlap gap (`overlap_gap_leak_le_exp_neg`),
  Doeblin and self-consistent doubly-exponential rank collapse
  (`quadratic_softmax_contraction_sq`, `doubly_exponential_decay`), adaptive-NOP
  and broadcast attention-sink escape (`nop_sink_multilayer_drift`,
  `broadcastSink_isExactBlock`), and quantitative `O(1/K)` looped-walk Cesàro
  convergence to Godsil's AAKV matrix (`loopedCesaroMixing_sub_aakv_le`,
  `cellUniformLoopedCesaro_eq_symmQuotient`).

## Bridges to 2026 discrete & spectral breakthroughs (`Integrations/OpenAIMath`)

- **`𝔽₂` parity lifts as equitable fiber bundles**: formalizes `parityLiftGraph G b`
  (matching `OAI.ParityWL`), proves that for minimum degree `≥ 2` the base
  projection is an exact `EquitablePartition` whose `quotient`, `symmQuotient`,
  and cell-uniform CTQW evolution are independent of the parity assignment `b`
  (`parityLift_cellUniform_evolve_eq`), and proves non-isomorphism of the even and
  odd lifts over `K₃` (`parityLift_K3_zero_not_iso_odd`: `K₃ ⊔ K₃` vs `C₆`).
- **Real circulant Hadamard & uniform mixing**: proves `n = 1` and `n = 4`
  constructions, Ryser's `n = 4 m²` obstruction from scratch
  (`ryser_four_mul_sq_of_existsRealCirculantHadamard`, classifying all `0 < n < 16`
  unconditionally), and the bridge from real instantaneous uniform mixing on
  circulants (`existsRealCirculantHadamard_of_real_uniformMixing`).
- **Numerical range & constant-1 Lumer–Phillips contraction**: proves
  `‖exp(t • A)‖ ≤ exp(t * ω)` unconditionally in `L²`-operator norm from
  numerical-range abscissa `Re W(A) ≤ ω` (`norm_exp_le_of_numericalRange_re_le`),
  alongside the `OAI.DirectCrouzeix` complete Crouzeix interface (`UniversalBound 2`).
- **35-vertex, 66-edge Sidorenko incidence graph**: kernel-verified degree-3
  bipartite incidence construction (`sidorenkoGraph`, `sidorenkoGraph_edgeFinset_card`).

## It runs

```sh
lake exe graphplay-sim
```

A `Float`-backed CTQW simulator (`exp(-iτH)` via scaling-and-squaring), printing
probability-vs-time tables across 10 experiments (Childs–Goldstone search on
`K_16`, hypercube `Q_3` antipodal PST, chiral magnetic-flux transport, fractional
revival, Lindblad dephasing, and attention-quotient evolution).

## It engineers

```sh
lake exe graphplay-toolkit examples/k4_equal_fiber.json
```

`Toolkit/InverseDesign.synthesizePST` runs the spine backwards: pick a small
quotient with the property you want, inflate it through an equitable bundle, and
the host inherits the property with a machine-checked certificate
(`engineered_host_has_PST`).

## The nine-tower spine

The universal object at every level is the equitable partition; the universal
operation is the quotient (a small finite Hermitian matrix); the universal
theorem is the lift. Remaining external results (MIP\*=RE game separation,
Lovász orthonormal-representation strong duality, Villani Kantorovich duality,
BCLSV refined-spine stepping compactness, Birkhoff contraction, HHL convergence)
enter as **content-bearing typeclass assumptions** — cited hypotheses the
conditioned theorems depend on explicitly.

| Tower | Object | Status |
|-------|--------|--------|
| 1 | `SimpleGraph V` | proven, computable, `#eval`-able |
| 2 | `WeightedGraph V` (Hermitian ℂ) | spine lifts (PST / PGST / Peak ST / FR / mixing / search) axiom-clean |
| 3 | Operator system / quantum graph | Choi, Stinespring, Tsirelson `2√2`, and Bose–Mesner reconstruction proven unconditionally |
| 4 | `Graphon Ω μ` (Hilbert–Schmidt op) | operator layer, compact HS closure, and cut-norm → operator-norm CTQW convergence axiom-clean |
| 5 | Categorical (filtered colimits) | functors / quotient / adjunction concrete; Quotient preserves filtered colimits (proven) |
| 6 | Sheaves of `*`-algebras | `constSheaf` concrete; stalkwise PST lift and spectral inclusion proven |
| 7 | ∞-categorical / derived | finite-shadow scaffold; awaits Mathlib ∞-category library |
| 8 | Distributed / multi-agent quotients | concrete consensus & distributed-quotient reductions |
| 9 | Self-referential / meta-quotient | fixed-point quotient closure |

## Applied studies

- `Applications/IBMHeavyHex` builds a complete-site subdivision `K_N` with a
  role-equitable partition, proving its quotient spectrum `{±2√(N−1)}`, unit-cell
  quotient PST at `π/4`, and `heavyHexPSTTime = π/(4√(N−1))`.
- `Applications/MajoranaOne` builds the parity-sector projector system of a tetron
  chip (`cellProjectorSystem`): Hermitian, idempotent, mutually orthogonal,
  summing to the identity.
- `Applications/CompileML` and `Applications/SparseSearch` compile structured ML
  and sparse hypercube search instances onto hardware-realizable Hamiltonians.

## Build

```sh
lake build                       # library + executables: 0 errors, 0 sorrys
lake exe graphplay-sim           # numerical CTQW simulator
lake exe graphplay-toolkit <spec.json>
lake exe graphplay               # banner + usage
```

Depends on Mathlib `v4.36.0` (`leanprover-community/mathlib4` via `lakefile.toml`);
toolchain pinned to `leanprover/lean4:v4.36.0` in `lean-toolchain`.

## Status

- **0 build errors, 0 `sorry`s, 0 custom axioms, 0 `native_decide`s, 0 non-`module` warnings.**
- **Axiom-clean** across the finite and graphon spine lifts, PGST / Kronecker
  characterizations, Peak ST, real PST monogamy & counterexamples, `2/n`
  complementation, cycle / hypercube / multipartite / double-cone / Bose–Mesner
  theorems, Choi & Stinespring, Tsirelson, equitable-cut entanglement & dark-subspace
  DFS, graphon cut-norm CTQW convergence, ε-equitable / metastable / sink
  attention, and the `OpenAIMath` parity-lift / circulant-Hadamard / Lumer–Phillips
  theorems.
- **Conditioned on cited assumptions:** MIP\*=RE commuting-operator separation,
  Lovász SDP strong duality / Perfect Graph Theorem, BCLSV refined-spine
  compactness, Reed–Simon continuous-tail decay, CNO general spectral-ratio search,
  and HHL / CTQW matrix-inversion rates.

## Manuscripts & references

`paper/` holds the manuscripts (`quasi_infinite_adjoint_v3`, the collaborator
pitch, the research-program catalog), the applied disassembly studies
(`applied_ibm_heavy_hex.md`, `applied_majorana1.md`), and the coverage audits.
`references/` mirrors the CTQW literature.

## License

MIT and Apache 2.0. The portions under `Graphplay/ForMathlib` are CC0.

---

*The big matrix whispers what its quotient already knew.* ( ◕‿◕ )
