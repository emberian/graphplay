> PDFs live in the local paper library. Restore saved versions with `python3 tools/paperbin.py restore`; see [PAPERS.txt](PAPERS.txt).

# Graphplay

**Equitable-partition quotients, spectral quantum walks, non-commutative graphs, higher-order Weisfeiler–Leman expressivity, graphon limits, and metastable dynamics — mechanized in Lean 4.**

Across continuous-time and discrete-time quantum walks, quantum channels, constraint-propagation hierarchies, graphons, and structured/residual attention, apparent high-dimensional phenomena repeatedly factor through an **equitable (or $\varepsilon$-equitable) partition** onto a small symmetric quotient $\widetilde{Q} = D^{1/2} Q D^{-1/2}$. **Graphplay** mechanizes that exact and approximate reduction spine in **Lean `v4.36.0` + Mathlib `v4.36.0`** across 140 library modules and three executables, paired with unconditional resolutions and classifications across spectral graph theory, quantum information, Weisfeiler–Leman logic, and graphon extremal combinatorics.

Every theorem in `Graphplay` builds with **zero `sorry`s, zero custom axioms, zero `native_decide`s, zero theorem-wrapper `Prop` typeclasses, and zero non-`module` warnings**, depending strictly on Lean's standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Headline Formalized Results

### 1. The Equitable-Partition Spine & Spectral State-Transfer Classifications

- **Two-way spine lifts (`Equitable.lean`, `Bundle.lean`, `PST/*`, `Search.lean`, `DiscreteTime/*`):**
  Cell-uniform dynamics on a Hermitian weighted host hold **iff** the corresponding dynamics hold on the `r × r` symmetrized quotient $\widetilde{Q} = D^{1/2} Q D^{-1/2}$ — proved for perfect state transfer (`cellUniformPST_iff_quotientPST`), pretty-good state transfer (`cellUniformPGST_iff_quotientPGST`), Coutinho–Guo–Schmeits peak state transfer (`cellUniformPeakST_iff_symmQuotientGraph_isPeakST`), non-commutative fractional revival (`isCellUniformFR_iff_isQuotientFR`), average/Cesàro mixing, normalized spatial search (`optimal_search_lift` for $\sum_{m \in M} |\langle m | U(\tau) | s \rangle|^2 \ge 1/2$), normalized Szegedy discrete-time quantum walks (`toWeighted_randomWalkOp_eq_szDiscriminantMatrix`, `szegedy_spectrum_regular`), and Hilbert–Schmidt graphons (`Graphon.cellUniformPST_iff_quotientPST`).
- **Unconditional Circulant Hadamard & Even Barker Classifications (`PST/CirculantHadamard*.lean`):**
  Proves via cyclotomic algebraic-integer descent (Turyn–Cohn–Schmidt) that an $n \times n$ real circulant Hadamard matrix ($n > 0$) exists **iff $n \in \{1, 4\}$** (`existsRealCirculantHadamard_iff`), and classifies even-length Barker sequences (`existsEvenBarker_iff`, $n \in \{2, 4\}$).
- **Complete Real-Uniform-Mixing Classification on Circulants (`PST/CirculantUniformMixing.lean`):**
  Separates general Hermitian/chiral circulant walks from symmetric ones for all $n > 0$:
  - Real-weighted circulant instantaneous uniform mixing exists **iff $n \in \{1, 4\}$** (`existsRealCirculantUniformMixing_iff`, realized at $n = 4$ by the chiral $C_4$ $SO(4)$ walk at $\tau = \pi/4$);
  - **Symmetric** real circulant uniform mixing exists **iff $n = 1$** (`existsRealSymmCirculantUniformMixing_iff`, obstructed at $n = 4$ by $\det U(\tau) = 1$ vs. $\det(\pm\frac{1}{2}H_4) = -1$).
- **Unconditional Galois-Orbit Godsil Rationality (`StdLib/AverageMixing.lean`):**
  For *every* finite graph with rational adjacency entries — with zero integrality or simple-spectrum assumptions — the infinite-time average mixing matrix $\widehat{M} = \sum_\lambda E_\lambda \circ \overline{E_\lambda}$ has strictly rational entries (`avgMixing_rational_of_rat_adj`).
- **Kronecker PGST, Fundamental Peak Time, Monogamy, & Named Graph Families (`PST/*`, `StdLib/*`, `Frontier/HypergraphPST.lean`, `Integrations/QuantumAdvantage.lean`):**
  - Bidirectional Kronecker and BCGS spectral characterizations of PGST (`isPGST_iff_kronecker`, `isPGST_iff_bcgs_of_real`) via continuous inhomogeneous Kronecker density on `UnitAddTorus`;
  - Exact odd-multiple law for peak state transfer (`isPeakST_iff_odd_mul_fundamental_time` for all $m \in \mathbb{Z}$) and destructive interference $U(2\tau)_{vu} = 0$;
  - Unconditional real-symmetric PST monogamy (`isPST_monogamous_of_isSymm`) contrasted with 4-vertex / $K_n$ non-monogamy counterexamples for PGST, FR, and Peak ST, plus $2/n$ regular-complement propagator bounds;
  - Cycle PST iff $n \in \{2, 4\}$ (`cycle_PST_iff`), Tan–Feng–Cao abelian Cayley PST criterion, Hamming scheme $H(d, q)$ PST iff $q \le 4$, Christandl–Landahl–Wootters weighted paths (`isPST_CLWPath`), Feder multi-boson symmetric-power lifts (`feder_bosonic_pst_lift`), chiral $K_3$ universal directional PST (`chiralK3_universal_pst`), $K_2 \circ K_1$ corona PGST (`coronaK2K1_isPGST`), Steiner triple system no-PST for $|V| \ge 3$ (`steinerTriple_not_isPST`), twin dark states on graphs with tails (`twinState_mem_darkSubspace`), and exact $K_n$ Childs–Goldstone spatial search (`completeGraph_isOptimalCTQWSearch`).

### 2. Operator Systems, Nonlocal Games, Lovász $\vartheta$, & the Unconditional Single-Channel $\mathrm{PPT}^2$ Disproof

- **Unconditional Disproof of the Single-Channel $\mathrm{PPT}^2$ Conjecture (`OperatorSystem/PPTSquared/*`):**
  Proves **`exists_pptChannel_comp_self_not_entanglementBreaking`** with zero external hypotheses: constructs a trace-preserving completely positive PPT channel $\Theta$ whose self-composition $\Theta \circ \Theta$ is **not** entanglement-breaking. The mechanization comprises:
  - **Holevo's Entanglement-Breaking Characterization (`PPTSquared/Basic.lean`):** `isEntanglementBreaking_iff_choiMatrix_isSeparable` (via spectral partial pairing) and composition closure;
  - **Mermin–Peres Magic-Square Parity Obstruction (`PPTSquared/MagicSquare.lean`):** commuting real symmetric involutions, real PVM contexts, and `no_positive_selection`;
  - **Frankl–Rödl Restricted-Intersection Amplification & Tensor Assembly (`PPTSquared/{Combinatorial,TensorAssembly}.lean`):** explicit question-vector family over 8-element subsets with $\kappa k^3 < b^3$ and `RectangularProjectionData`;
  - **Rectangular Transpose-Kraus Nonseparability & Absorbing-Flag Channel (`PPTSquared/{Rectangular,Absorbing,Unconditional}.lean`):** PPT property of $\Psi$ and $\Psi^\dagger$, Choi nonseparability of $\Psi^\dagger \circ \Psi$, and corner embedding into a single TP-PPT channel $\Theta$.
- **Lovász $\vartheta$, Strong Sion SDP Duality, & the Commuting-Operator Quantum Sandwich (`LovaszTheta.lean`, `QuantumCSP.lean`, `OperatorSystem.lean`):**
  - Strong primal-dual Lovász SDP equality via Sion's minimax theorem, Hoffman's chromatic lower bound, and $\vartheta(C_5) = \sqrt{5}$ via explicit $\mathbb{Q}(\sqrt{5})$ rank-one SOS certificates (`lovaszTheta_cycleGraph5`);
  - Unconditional Tsirelson's bound $\omega^*(\mathrm{CHSH}) = \omega^{\mathrm{co}}(\mathrm{CHSH}) = (2+\sqrt{2})/4$, $\omega^*(G) \le \omega^{\mathrm{co}}(G)$, and the **full Cubitt–Mančinska–Newman–Severini–Winter quantum Lovász sandwich** even for commuting-operator strategies (`lovaszTheta_le_of_commutingOperatorValue_eq_one`, `lovaszTheta_le_quantumChromaticNumber_compl`, $\chi_q(K_k) = k$);
  - Choi's theorem (`isCompletelyPositive_iff_choi_posSemidef`), Stinespring dilation (`UCPMap.stinespring_dilation`), block conditional expectations (`OperatorSystem/BlockExpectation.lean`), and Stahlke non-commutative graph homomorphisms (`isQuantumColorable_K_n_quantum_iff`).
- **Native Mathlib-`CFC` Quantum Information, Numerical Range, & GKLS Semigroups (`Information/*`, `OperatorSystem/NumericalRange.lean`):**
  - Von Neumann entropy, Umegaki relative entropy, Petz/Donald identities, CPTP and cell-dephasing data processing (`Information/Entropy.lean`);
  - Toeplitz–Hausdorff convexity of the numerical range, **constant-$1$ Lumer–Phillips operator-norm contraction** (`norm_exp_le_of_numericalRange_re_le`), and Crouzeix's bound on $2 \times 2$ and normal operators (`OperatorSystem/NumericalRange.lean`);
  - GKLS Lindblad semigroups $\exp(t\mathcal{L})$, Hilbert–Schmidt contraction, dephasing-assisted 3-site transport, equitable cut entanglement invariance, and Lidar–Chuang–Whaley decoherence-free dark subspaces (`Information/{GKLSSemigroup,GKLSContraction,DephasingBridge,EquitableEntanglementDFS}.lean`).

### 3. Weisfeiler–Leman Expressivity, Parity Lifts, & Abstract-Interpretation Duality

- **Higher-Order $k$-WL Parity-Lift Duality & Unconditional CFI Lower Bound (`Algorithm/ParityWL.lean`, `Algorithm/WLOrbit.lean`, `Algorithm/WLRefinement.lean`, `Bisimulation.lean`):**
  - Proves that for every $k \ge 4$ on minimum-degree $\ge 2$ base graphs, both separate and joint $k$-WL equivalences on $\mathbb{F}_2$ parity lifts coincide with cycle-space cocycle equivalence, yielding the **unconditional Cai–Fürer–Immerman lower bound (`cfi_kwl_lower_bound`)** for all $k \ge 2$ across all rounds;
  - Computable 1-WL `wlStablePartition` (coarsest equitable partition) bridged to multiset coalgebra bisimulation (`bagBisimilar_iff_wlStable`);
  - Higman's non-trivial rank-3 vertex-transitivity / no-phantom theorem (`babai_mathon_rank3_no_phantom`) contrasted with concrete $C_6 \sqcup 2K_3$ phantom symmetry (`exists_phantomSymmetry_c6_2k3`).
- **Refinement–Deduction Duality & Pair-Domain Path Consistency (`Algorithm/RefinementDeductionDuality.lean`, `Integrations/LDT*`, `AbstractInterpretation.lean`):**
  - Proves per-coordinate tuple Galois abstraction $\gamma(\alpha(S)) = S$ is lossless **iff $S$ is rectangular** (`gamma_alpha_eq_iff_isProductSet`), semilattice width-1 relational arc-consistency completeness, and exact 2-step UNSAT refutation of unsatisfiable 3-XOR parity systems via pair-domain generalized arc consistency where binary path consistency stalls (`LDTPathConsistency.lean`).

### 4. Graphons, Sidorenko Violations, Forcing Failure, & Metastable Attention Dynamics

- **Counting Lemma, Two-Way Sidorenko Equivalence, & Non-Forcing (`Graphon/SidorenkoBridge.lean`, `Graphon/Forcing.lean`, `Graphon/Spectrum.lean`, `ForMathlib/HilbertSchmidt.lean`):**
  - Compactness of Hilbert–Schmidt integral operators (`kernelIntegralCLM_isCompactOperator`), the Borgs–Chayes–Lovász–Sós–Vesztergombi counting lemma, and two-way finite $\iff$ graphon Sidorenko equivalence (`sidorenko_iff_graphon`);
  - Kernel-verified 35-vertex, 66-edge girth-6 3-regular/2-regular bipartite incidence graph (`sidorenkoGraphFin35`) with no nontrivial equitable partition (`sidorenkoGraph_no_nontrivial_equitablePartition`);
  - **Forcing failure from Sidorenko violations (`not_isForcing_of_graphonViolation`):** proves via a two-clique affine perturbation on $[0, 1]^2$ and the intermediate value theorem that no bipartite graph admitting a positive-minimum graphon Sidorenko violation can be forcing.
- **Cut-Norm Dynamics, $\varepsilon$-Intertwiners, & Spherical Residual-Attention Metastability (`Graphon/CutNormDynamics.lean`, `Integrations/Eps*`, `Mixing/CesaroPlateau.lean`, `Integrations/MetastableSinkAttention.lean`, `Integrations/AttentionComplexity.lean`):**
  - Cut-norm $\to$ operator-norm CTQW continuity (`evolve_tendsto_of_cutNormTendsto`), dyadic Walsh Hilbert–Schmidt separation, and sharp bipartite quantum transport bounds (`bipartite_transport_pinching`, unique transition parameter $q_\tau$);
  - $\varepsilon$-intertwiner Duhamel & Cesàro plateau bounds (`EpsIntertwiner.lean`, `CesaroPlateau.lean`) and multi-dimensional Sylvester Davis–Kahan subspace perturbation (`EpsSpectral.lean`);
  - $O(n r d)$ exact block-equitable attention (`blockAttentionApply_eq_fullAttentionApply`), causal-mask row-sum equitability, $n$-independent `softmaxRow` $\ell_1$-Lipschitz continuity (`softmaxRow_l1_lipschitz`), $n$-free doubly-exponential Dong–Cordonnier–Loukas rank collapse (`pureAttnTraj_tokenOsc_doubly_exponential_nfree`), and **unit-sphere $\mathbb{S}^{d-1}$ residual-attention clustering metastability (`spherical_metastability`)**.

### 5. Discrete Geometry, Cohomology, Topological Codes, & Games

- **Combinatorial Hodge Theory, Toric Code `ModularData`, Mean-Field Games, & Surface Chromatic Bounds (`Integrations/{Hodge,TQFT,LatticeGauge,MeanFieldGames,EquitableMechanism,Connectome}.lean`, `Algorithm/Coloring.lean`, `Examples/*`):**
  - Discrete Hodge decomposition, CSS codes, and concrete $\mathbb{Z}_2$ Toric Code `ModularData (Fin 4)` satisfying unitary $S$-matrix nondegeneracy and $(ST)^3 = S^2$;
  - Unconditional Kuhn–Sperner / Brouwer finite-game Nash equilibrium existence and equitable mechanism reductions;
  - Rotation-system cellular embeddings, Heawood's surface chromatic bound, and explicit `K_7`-on-torus realizations (`Examples/HeawoodOnTorus.lean`).

---

## Executables & Build

```sh
# Build the full 140-module Lean library and all three executables
lake build

# Run the numerical CTQW scaling-and-squaring simulator across 10 benchmark regimes
lake exe graphplay-sim

# Compile a JSON bundle specification into its verified host-quotient diagnostic report
lake exe graphplay-toolkit examples/k4_equal_fiber.json

# Print library summary banner
lake exe graphplay
```

Pinned to **Lean `v4.36.0`** (`lean-toolchain`) and **Mathlib `v4.36.0`** (`lakefile.toml`). Dual-licensed under [Apache-2.0](LICENSE-APACHE) and [MIT](LICENSE-MIT).
