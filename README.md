# Clonal Lineage Tracing Breaks the Cell-Death Barrier in Single-Cell Dynamics

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/THUDC.RORPR  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25568340  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25178260  
**Hexagon Math:** https://hexagonmath.org/2612.01972

## Abstract

Reconstructing non-gradient cell-state drift, anisotropic diffusivity, division, and apoptosis from destructive single-cell transcriptomics faces fundamental snapshot non-identifiability and cell-death survivorship bias. For smooth uniformly elliptic spatial branching diffusions with arbitrary state-dependent birth, death, and capture probability, we resolve exact identifiability, gauge classification, and finite-founder estimation across lineage trees, static clones, and split-aliquot barcoding. First, an exact space-time capture gauge preserves all snapshots, reconstructed trees, and cross-time clonal laws while keeping diffusivity, the curl two-form, and captured division invariant; under spatially uniform capture, drift is immune to apoptosis. Second, dated distinct pairs constructively invert gradient drift via one weighted Poisson equation, while non-gradient ambiguity collapses to finite-dimensional Riemannian Killing fields—classified globally by pairs and triples, and in one static snapshot by iterated commutators. Third, undated split-aliquot barcoding yields a positive pair kernel eliminating Killing symmetries, with an explicit Fourier–Galerkin estimator attaining sharp circle minimax contrast rates, tested on PDE verifications, branching-SDE benchmarks, and a descriptive hematopoiesis audit.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_clonal-lineage-tracing-breaks-cell-death-barrier/tree/v2.01/lean (checked with lake comparator using nanoda 0.4.32). All 1 checked statements (one unified theorem of local algebraic, finite-dimensional, and one-variable calculus implications across Theorems 1–7, Lemmas 4.1, 8.1, and 8.2, Corollary 6.1, Remark 2.1, Example 5.1, and Section 7.1) are proved from the energy differential inequality of Lemma 8.1 and 3^n-weighted absolute summability for factorial-moment continuation passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Full Theorems 1–7, Corollary 6.1, and Lemmas 4.1, 8.1, and 8.2 (including the model-specific energy differential inequality of Lemma 8.1), parabolic and pseudodifferential manifold PDE theory, branching-SDE constructions, and finite-sample risk bounds are not formalized as stated.

## Contents

- `paper/clonal_lineage_tracing_cell_death_barrier_v3.pdf`: the paper (v3, 26 pages).
- `paper/clonal_lineage_tracing_cell_death_barrier_v3.tex`: its LaTeX source.
- `paper/figures/fig1_benchmarks_s023.pdf, paper/figures/fig2_gauge_killing_s023.pdf, paper/figures/fig3_coercivity_rates_s023.pdf, paper/figures/fig4_larry_audit_s023.pdf`: the figures.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 14:36:02 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981317** (`2026-12-23 15:06:02 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
