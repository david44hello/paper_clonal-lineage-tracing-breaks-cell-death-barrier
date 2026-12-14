<!-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -->
# Reading Guide

To audit the mathematical faithfulness and soundness of this formalization end-to-end, read the files in the following order:

1. **`RegistryChallenge.lean`** — The sole compared theorem `ClonalLineageTarget.clonal_lineage_core_engines`, stated purely in Mathlib `v4.35.0` with zero custom definitions, zero custom interface structures, and zero custom axioms (`definition_names: []` in `comparator.json`), containing one intentional comparison placeholder.
2. **`RegistrySolution.lean`** — Exact signature-matched proof of `ClonalLineageTarget.clonal_lineage_core_engines`, assembling all six pillars directly from the unconditional `ClonalLineage` library with zero open proofs and zero custom axioms.
3. **`CLAIM_MAP.tsv` & `PrintAxioms.lean`** — Complete 21-row index mapping the unified target theorem and its 20 supporting unconditional declarations to Theorems 1–7, Lemmas 4.1, 8.1–8.2, Corollary 6.1, Remark 2.1, Example 5.1, and Section 7.1 of *Clonal Lineage Tracing Breaks the Cell-Death Barrier in Single-Cell Dynamics*, together with automated `#print axioms` verification.
4. **Unconditional Proof Library (`ClonalLineage/`):**
   - `Defs/Core.lean` — Shared definitions for diffusion generators, capture-gauge transforms, iterated commutators, flat-torus differential operators, Taylor coefficients, and spectral eigenvalues.
   - `Proofs/GaugeAndInversion.lean` — Pillar 1, Pillar 2, and Pillar 5 (positive-kernel) proofs (capture-gauge conjugation, factorial-moment analytic continuation, Doob `q`-transform, carré-du-champ inversion, weighted-Poisson energy uniqueness, positive-kernel & Poisson/log limits).
   - `Proofs/KillingAndBackwardUniqueness.lean` — Pillar 3 and Pillar 5 (non-compactness & aliasing/Kronecker) proofs (Agmon–Nirenberg backward uniqueness, explicit skew-symmetric Killing basis, nonlinear `S¹` diffeomorphism, non-compactness of `L²` multiplication, and `2π/Δt` aliasing vs. Kronecker density).
   - `Proofs/OneSnapshotAndTorusBracket.lean` — Pillar 4 proofs (integrated pair Lyapunov identity, Jacobi commutator chain & finite-dimensional termination, orthogonal semigroup conjugation, torus shear commutators, and exact `B D₀ γ / 48` fourth-order flat-torus bracket).
   - `Proofs/CoercivityAndRates.lean` — Pillar 5 (loop perturbation) and Pillar 6 proofs (`H⁻¹`-coercivity averaging & exponential energy Grönwall, flat-torus spectral equivalence, Mills-ratio and singular sibling-age Gaussian integrals, exact `d ≥ 3` terminal-edge log integral, and periodic `S¹` integration by parts).
5. **`formalization.yaml` & `scripts/`** — Metadata, scope disclosure (clearly separating global infinite-dimensional PDE regularity and branching-SDE weak-convergence constructions outside this comparison), `scripts/check.sh`, `scripts/audit.py`, and `scripts/kernel_replay.sh`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
