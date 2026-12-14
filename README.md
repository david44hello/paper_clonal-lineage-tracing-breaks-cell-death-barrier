# Clonal Lineage Tracing Breaks the Cell-Death Barrier in Single-Cell Dynamics

**Author:** Dave Goel (ORCID: 0009-0008-7568-1943)  
**Version:** `v1.04` (December 14, 2026)  
**Zenodo Concept DOI:** https://doi.org/10.5281/zenodo.25178260  
**Hexagon:** https://hexagonmath.org/2612.01972

## Abstract

Reconstructing non-gradient cell-state drift, anisotropic diffusivity, division, and apoptosis from destructive single-cell transcriptomics faces fundamental snapshot non-identifiability and cell-death survivorship bias. For smooth uniformly elliptic spatial branching diffusions with arbitrary state-dependent birth, death, and capture probability, we resolve exact identifiability, gauge classification, and finite-founder estimation across lineage trees, static clones, and split-aliquot barcoding. First, an exact space-time capture gauge preserves all snapshots, reconstructed trees, and cross-time clonal laws while keeping diffusivity, the curl two-form, and captured division invariant; under spatially uniform capture, drift is immune to apoptosis. Second, dated distinct pairs constructively invert gradient drift via one weighted Poisson equation, while non-gradient ambiguity collapses to finite-dimensional Riemannian Killing fields—classified globally by pairs and triples, and in one static snapshot by iterated commutators. Third, undated split-aliquot barcoding yields a positive pair kernel eliminating Killing symmetries, with an explicit Fourier–Galerkin estimator attaining sharp circle minimax contrast rates, tested on PDE verifications, branching-SDE benchmarks, and a descriptive hematopoiesis audit.

## Files

- `cell_lineage_gauge_S023_v1.04_8de81aa8.pdf` — Preprint PDF (`26` pages, `v1.04`)
- `cell_lineage_gauge_S023_v1.04.tex` — LaTeX source (`v1.04`)
- `figures/` — Standalone vector PDF figures (`fig1_benchmarks_s023.pdf`, `fig2_gauge_killing_s023.pdf`, `fig3_coercivity_rates_s023.pdf`, `fig4_larry_audit_s023.pdf`)
- `cell-lineage-gauge-replay-v2.tar.gz` — Self-contained reproducibility archive (`16` verified files + `SHA256SUMS`)
- `cell_lineage_gauge_replay/` — Unpacked verification and simulation suite (`verify_all.py`, deterministic pillar verifiers, branching-SDE scripts, LARRY hematopoiesis audit script, summaries, and `SHA256SUMS`)

## Reproducing the Verifications

```bash
cd cell_lineage_gauge_replay
sha256sum -c SHA256SUMS
python3 -B verify_all.py
```

See `cell_lineage_gauge_replay/README.md` for full verification details and optional GPU benchmark reproduction.

## Rights

All rights reserved.
