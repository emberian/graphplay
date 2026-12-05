> PDFs live in the local paper library. Restore saved versions with `python3 tools/paperbin.py restore`; see [PAPERS.txt](PAPERS.txt).

# Graphplay

**Equitable-partition quotients, quantum walks, operator systems, Weisfeiler–Leman expressivity and graphon limits, formalized in Lean 4.**

An equitable partition of a Hermitian weighted graph intertwines its adjacency matrix with a small symmetric quotient $\widetilde{Q} = D^{1/2} Q D^{-1/2}$ on the cell index. Graphplay proves that reduction for continuous-time and discrete-time quantum walks, for graphons, and in an approximate ($\varepsilon$-equitable) form, and uses it to classify state transfer and mixing on named graph families. It also contains self-contained developments in operator systems and nonlocal games, Weisfeiler–Leman refinement, and graphon homomorphism densities.

The library is 127 modules in **Lean `v4.36.0`** with **Mathlib `v4.36.0`**. It contains no `sorry`, no added axioms and no `native_decide`; some finite verdicts are checked by `decide +kernel`.

---

## Contents

### 1. Equitable partitions and state transfer

- **Reduction to the quotient (`Equitable.lean`, `Spectral.lean`, `PST/QuotientIff.lean`, `Search.lean`, `Mixing.lean`, `DiscreteTime/Lifts.lean`, `Graphon/PST.lean`).**
  Cell-uniform dynamics on the host hold iff the corresponding dynamics hold on the symmetric quotient: perfect state transfer (`cellUniformPST_iff_quotientPST`), pretty good state transfer (`cellUniformPGST_iff_quotientPGST`), peak state transfer (`cellUniformPeakST_iff_symmQuotientGraph_isPeakST`), cell-uniform fractional revival (`isCellUniformFR_iff_isQuotientFR`), cell-uniform mixing (`isCellUniformMixing_iff_quotient`), spatial search with success probability $\sum_{m \in M} |\langle m | U(\tau) | s \rangle|^2 \ge 1/2$ (`isOptimalSearch_iff_quotient`, `isOptimalCTQWSearch_iff_quotient`), Szegedy walks (`toWeighted_randomWalkOp_eq_szDiscriminantMatrix`, `szegedy_spectrum_regular`) and Hilbert–Schmidt graphons (`Graphon.cellUniformPST_iff_quotientPST`).
- **Strong cospectrality (`PST/Cospectrality.lean`, `PST/PeakStateTransfer.lean`, `PST/PGSTKronecker.lean`).**
  `IsStronglyCospectral` is cospectral and parallel, following Godsil–Smith. PST and PGST imply it (`isStronglyCospectral_of_isPST`, `isPGST_imp_isStronglyCospectral`); it is equivalent to the Coutinho–Guo–Schmeits bounding matrix entry being `1` (`boundingMatrix_eq_one_iff_isStronglyCospectral`); the endpoints of every path are strongly cospectral (`isStronglyCospectral_pathEndpoints`), while an endpoint and the centre of `P₃` are parallel but not cospectral (`path_P3_isParallel_not_isCospectral`).
- **PGST, peak state transfer, monogamy (`PST/*`).**
  Kronecker and Banchi–Coutinho–Godsil–Severini characterizations of PGST (`isPGST_iff_kronecker`, `isPGST_iff_bcgs_of_real`); the odd-multiple law for peak state transfer (`isPeakST_iff_odd_mul_fundamental_time`); monogamy of PST on real symmetric graphs (`isPST_monogamous_of_isSymm`); universal directional PST on a chiral `K₃` (`chiralK3_universal_pst`).
- **Circulants (`PST/CirculantHadamard*.lean`, `PST/CirculantUniformMixing.lean`).**
  An $n \times n$ real circulant Hadamard matrix exists iff $n \in \{1, 4\}$ (`existsRealCirculantHadamard_iff`); even Barker sequences (`existsEvenBarker_iff`); some Hermitian circulant on $\mathbb{Z}_n$ mixes uniformly with a real propagator iff $n \in \{1, 4\}$, and some real symmetric one does iff $n = 1$ (`existsRealCirculantUniformMixing_iff`, `existsRealSymmCirculantUniformMixing_iff`).
- **Named families (`StdLib/*`, `Frontier/*`, `Chiral.lean`).**
  Cycle PST iff $n \in \{2, 4\}$ (`cycle_PST_iff`); a sufficient spectral condition for PST on abelian Cayley graphs (`tanFengCao_pst_of_condition`); uniform mixing on the Hamming graph $H(n, q)$ iff $q \le 4$ (`hamming_uniformMixing_iff_q_le_4`); Christandl–Landahl–Wootters weighted paths (`isPST_CLWPath`); the tuple walk of a graph, with PST and uniform mixing lifted factorwise (`feder_bosonic_pst_lift`, `bosonicWalk_isUniformMixing`), its antisymmetrized propagator as a determinant (`evolve_antisymmetrized`, `feder_fermionic_pst_lift`) and the tuple power of an equitable partition (`EquitablePartition.tuplePower`); PGST on the corona $K_2 \circ K_1$ (`coronaK2K1_isPGST`); no PST on Steiner triple systems with at least three points (`steinerTriple_not_isPST`); twin dark states on graphs with tails (`twinState_mem_darkSubspace`); the quotient Laplacian of an equitable partition and its spectrum (`laplacianQuotient_spectrum_subset`, `laplacianQuotient_star12`); uniform mixing of the Levine et al. chiral `K₄` at $\pi/(3\sqrt{3})$ (`unitaryHammingChiralK4_uniformMixing`).
- **Average mixing (`StdLib/AverageMixing.lean`).**
  The average mixing matrix of a graph with rational adjacency entries is rational (`avgMixing_rational_of_rat_adj`).
- **Search (`Search/CNO.lean`, `Integrations/QuantumAdvantage.lean`, `Applications/SparseSearch.lean`).**
  Childs–Goldstone search on `K_n` (`completeGraph_isOptimalCTQWSearch`); a classical adaptive decision tree of depth below $|V| - 1$ cannot locate a marked vertex (`DecisionTree.not_correct_of_depth_lt`); search on the hypercube reduces to the Hamming-distance quotient (`hypercube_isOptimalSearch_iff_quotient`).

### 2. Operator systems, nonlocal games, Lovász $\vartheta$

- **PPT maps (`OperatorSystem/PPTSquared/*`).**
  `exists_pptChannel_comp_self_not_entanglementBreaking`: there is a trace-preserving PPT map $\Theta$ on a matrix algebra with $\Theta \circ \Theta$ not entanglement breaking. The ingredients are Holevo's characterization of entanglement-breaking maps (`isEntanglementBreaking_iff_choiMatrix_isSeparable`), the Mermin–Peres magic square (`no_positive_selection`), a restricted-intersection family of question vectors, and an absorbing-flag construction.
- **Lovász $\vartheta$ and quantum colourings (`LovaszTheta.lean`, `QuantumCSP.lean`, `OperatorSystem.lean`).**
  Primal–dual equality for the Lovász SDP via Sion's minimax theorem; $\vartheta(C_5) = \sqrt{5}$ (`lovaszTheta_cycleGraph5`); Tsirelson's bound for CHSH; the sandwich $\vartheta(\overline{G}) \le \chi_q(G)$ for commuting-operator strategies (`lovaszTheta_le_of_commutingOperatorValue_eq_one`, `lovaszTheta_le_quantumChromaticNumber_compl`); Choi's theorem (`isCompletelyPositive_iff_choi_posSemidef`), Stinespring dilation (`UCPMap.stinespring_dilation`), and `isQuantumColorable_K_n_quantum_iff`.
- **Entropy, numerical range, GKLS semigroups (`Information/*`, `OperatorSystem/NumericalRange.lean`).**
  Von Neumann and relative entropy with data processing; Toeplitz–Hausdorff convexity and the contraction bound `norm_exp_le_of_numericalRange_re_le`; GKLS semigroups, their Hilbert–Schmidt contraction, and dark subspaces of an equitable partition as decoherence-free subspaces.

### 3. Weisfeiler–Leman refinement

- **Parity lifts and the CFI lower bound (`Algorithm/ParityWL.lean`, `Algorithm/WLOrbit.lean`, `Algorithm/WLRefinement.lean`).**
  $k$-WL equivalence on $\mathbb{F}_2$ parity lifts and the Cai–Fürer–Immerman lower bound (`cfi_kwl_lower_bound`); the 1-WL stable partition as the coarsest equitable partition; rank-3 graphs with an edge and a non-edge, such as the 5-cycle (`c5_isRank3`), are vertex transitive (`rank3_vertexTransitive`), in contrast with `exists_phantomSymmetry_c6_2k3`.
- **Refinement and deduction (`Algorithm/RefinementDeductionDuality.lean`, `Integrations/LatticeDeduction.lean`, `Integrations/LDT*.lean`).**
  `bagBisimilar_iff_wlStable`; the coordinatewise Galois abstraction of a set of tuples is lossless iff the set is a product (`gamma_alpha_eq_iff_isProductSet`); arc and path consistency on relational templates.
- **Coherent algebras (`QuantumGraph.lean`, `Frontier/CoherentAlgebra.lean`).**
  Block algebras of partitions; a partition is coherent iff the adjacency matrix is block-constant (`isCoherentPartition_iff`), and then it is equitable (`IsCoherentPartition.toEquitablePartition`); the Bose–Mesner characterization (`boseMesner_characterization`), and `coherentAlgebra_le_orbitAlgebra`.

### 4. Graphons and attention dynamics

- **Homomorphism densities (`Graphon/SidorenkoBridge.lean`, `Graphon/Forcing.lean`, `ForMathlib/HilbertSchmidt.lean`).**
  Compactness of Hilbert–Schmidt integral operators (`kernelIntegralCLM_isCompactOperator`); a finite Sidorenko violation exists iff a graphon violation does (`exists_finiteViolation_iff_exists_graphonViolation`); a 35-vertex bipartite incidence graph all of whose equitable partitions are discrete (`sidorenkoGraph_no_nontrivial_equitablePartition`); a bipartite graph with a graphon Sidorenko violation is not forcing (`not_isForcing_of_graphonViolation`).
- **Cut norm and walks (`Graphon/CutNormDynamics.lean`, `Graphon/Limit.lean`).**
  Cut-norm convergence implies operator-norm convergence of the walk (`evolve_tendsto_of_cutNormTendsto`), with a Walsh sequence separating it from Hilbert–Schmidt convergence (`walshStepSeq_hs_evolve_lower`); transport bounds for bipartite graphons (`songTransport_le_of_isBipartite`).
- **Linear control on a graphon (`Integrations/MeanFieldGames.lean`).**
  A forced linear flow stays in a closed invariant subspace (`mem_of_hasDerivAt_of_invariant`); graphon LQR trajectories with cell-uniform data are cell-uniform, quotient trajectories lift, and the cost of a lift is the quotient cost (`IsTrajectory.mem_cellUniformSubspace`, `isTrajectory_lift`, `cost_cellUniformIsometry`); existence of equilibria on compact convex sets of cell-uniform states (`exists_isEquilibrium_cellUniform`).
- **Approximate equitability and attention (`Integrations/Eps*.lean`, `Mixing/CesaroPlateau.lean`, `Integrations/MetastableSinkAttention.lean`, `Integrations/AttentionComplexity.lean`, `Integrations/EquitableMechanism.lean`).**
  $\varepsilon$-intertwiner Duhamel and Cesàro bounds; block-constant attention acts through its quotient (`blockAttentionApply_eq_fullAttentionApply`); Lipschitz continuity of `softmaxRow`; `spherical_metastability` for residual attention on the sphere.

### 5. Combinatorial topology and categories

- **Hodge theory (`Integrations/Hodge.lean`).**
  For a finite semi-simplicial set: $d \circ d = 0$, the three-way orthogonal decomposition of cochains (`hodgeDecomp`, `hodge_components_eq_zero`) and the isomorphism of harmonic cochains with cohomology (`harmonicEquivCohomology`); the complex of a uniform hypergraph (`SemiSimplicialSet.ofHypergraph`).
- **Rotation systems (`CombinatorialMap.lean`, `Examples/*`).**
  Combinatorial maps with their genus; the Heawood embedding of `K₇` on the torus (`heawood_genus_one`, `heawood_toSimpleGraph_eq_top`).
- **Fixed points (`ForMathlib/Brouwer.lean`).**
  Kuhn–Sperner and Brouwer's theorem on cubes and simplices.
- **Categories (`Categorical.lean`).**
  Weighted graphs with strict morphisms; the quotient functor from partitioned graphs with quotient morphisms to loopy weighted graphs, which preserves filtered colimits (`Quotient.preservesFilteredColimits`).
- **Gauge fields (`Integrations/LatticeGauge.lean`, `Frontier/ChiralGraphon.lean`).**
  Wilson loops of chiral signings and their gauge invariance (`ChiralSigning.wilsonCycle_gauge_invariant`); signings of graphons that are constant on pairs of cells.

---

## Build

```sh
# Build the library and both executables
lake build Graphplay graphplay graphplay-sim

# Numerical continuous-time walk simulator (Float, scaling and squaring)
lake exe graphplay-sim

# Print a banner confirming the library links
lake exe graphplay
```

Pinned to **Lean `v4.36.0`** (`lean-toolchain`) and **Mathlib `v4.36.0`** (`lakefile.toml`). Dual-licensed under [Apache-2.0](LICENSE-APACHE) and [MIT](LICENSE-MIT).
