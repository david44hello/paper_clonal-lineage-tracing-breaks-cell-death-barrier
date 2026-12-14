# Companion Verification & Replay Archive (v2): Single-Cell Lineage-Traced Branching Diffusions

This self-contained archive reproduces every deterministic PDE/spectral check, 60-digit symbolic-numeric tensor identity, raw CUDA branching-SDE benchmark (including multi-seed Theorem 7 Fourier–Galerkin convergence and independent destructive-replicate ablations), and public-dataset empirical audit reported in the accompanying manuscript.

## Contents

### 1. Deterministic Spectral & Arbitrary-Precision Verification Suite (Pillars I–VII, 70/70 Assertions)
- `spectral_core.py` — Odd-grid Fourier spectral operators on $S^1$ and $\mathbb{T}^2$, RK4 propagators, and backward nonlinear Fisher–KPP solvers.
- `verify_pillar1_gauge.py` — Pillar I: 1D ($N=49$) and 2D anisotropic ($17\times 17$) non-autonomous space-time capture-efficiency gauge $c(x,t)$ ($c(0,x)=1$), magnetic curl 2-form invariance $\Omega = d(D^{-1}\mathbf{b})$, and 60-digit `mpmath` 2D tensor gauge operator identity.
- `verify_pillar2_ventre.py` — Pillar II: Exact population-law constructive dated-pair weighted-Poisson inversion in 1D ($N=65$) and 2D ($21\times 21$) under strong spatial apoptosis $\delta(x)$, unknown uniform time-varying capture $\rho_0(t)$, and dropped empty clones ($w_t$), plus nonuniform-capture $+D\nabla\log\rho$ negative control.
- `verify_pillar3_killing.py` — Pillar III: Decisive 2D torus one-snapshot control ($13\times 13$, $V = 2\sin(y)\partial_x$, $D = 0.5 I$: $W = \partial_x$ invisible vs. $W = \partial_y$ visible via $[V,W]$), 2D OU Lie-derivative & Killing-breaking tests, and nonlinear diffeomorphism pushed-forward Killing counterexample ($N=65$, matching pairs and triples while separated by cross-time $R_{tu}$).
- `verify_pillar4_kernels_breakers.py` — Pillar IV: Non-circular positive-kernel cross-time inversion ($N=33$, independent split-time quadrature, Richardson finite-difference $\partial_u R_{tu}$, independent lag-variable $\partial_t Q_t$ Lyapunov recovery of $B_t$, rank-1 ideal-independence control), nonlinear FKPP destructive $(1-p_1)$ removal gauge breaker ($N=49$), and exact ordered-cherry terminal-state Radon–Nikodym mitotic-clock 5-field recovery plus $O(h)$ vs. $O(h^2)$ threshold-bit scaling ($N=49$).
- `verify_pillar5_obstructions.py` — Pillar V: Smooth discrete-time coordinate-loop obstruction ($N=65$, $\Phi_{t_k}=\mathrm{id}$) and 2D torus single-lag $2\pi/\Delta t$ Killing aliasing vs. breaking by a second incommensurate lag ($11\times 11$).
- `verify_pillar7_galerkin.py` — Pillar VII (Theorem 7): Undated split-aliquot Fourier–Galerkin demodulation verification in 1D ($N=65$, $H^{-1}$-coercivity $\lambda_{\min}(Q_t^{(K)}) K^2$, $O(h)$ and Richardson $O(h^2)$ drift and diffusion recovery) and 2D non-gradient curl + anisotropic $D(x,y)$ + strong spatial apoptosis ($13\times 13$).
- `verify_all.py` & `summary_metrics.json` — Master parallel runner (`70/70 PASS` in `43.9 s` on 6 workers).

### 2. Raw Stochastic CUDA Branching-SDE Benchmarks & Real Public LARRY (`GSE140802`) Audit
- `colab_gpu_sde.py` & `gpu_sde_summary.json` — Raw CUDA branching-SDE simulations (`500,000`–`600,000` founders/condition on NVIDIA L4): full-tree 2D torus $V = 2\sin(y)\partial_x$ test ($W = \partial_y$ vs. $W = \partial_x$), single-time capture-fraction invariance vs. destructive two-time $(1-p_1)$ removal breaking, and independent-destructive-replicate ablation of unregularized short-window ($h=0.05$) dated-pair differentiation.
- `colab_gpu_galerkin_thm7.py` & `gpu_galerkin_thm7_v2_summary.json` — Multi-seed (`5` independent seeds per condition) raw CUDA verification of the Theorem 7 count-ratio-calibrated (`c_hat`) undated split-aliquot Fourier–Galerkin estimator under strong spatial apoptosis and discontinuous $1.6\times$–$2\times$ capture drops (`100k–1.6M` founders in 1D winning `5/5` seeds vs. survivorship-biased baseline; `200k–2.0M` founders in 2D non-gradient curl recovering both drift and curl far below the gradient-only structural floor).
- `colab_larry_audit.py` & `larry_audit_summary.json` — Descriptive empirical audit of public Weinreb et al. (*Science* 2020) LARRY *in vitro* hematopoiesis (`GSE140802`, `130,887` cells, `49,302` barcoded cells, `5,864` clones): binary one-hot verification, empirical $\hat{Q}_t$ spectra + `500` whole-clone bootstraps + `100`-permutation clone-shuffled nulls, fate-resolved SPRING dispersion anisotropy, matched-permutation cross-time vs. same-time split-well skew-symmetry fractions, and illustrative capture-gauge sensitivity scenarios.

## How to Replay

Requirements: Python 3.10+, `numpy`, `scipy`, `mpmath` (and `torch` with CUDA for the two GPU scripts).

```bash
# 1. Verify file checksums
sha256sum -c SHA256SUMS

# 2. Run the complete 70-check deterministic verification suite (~44 s on 6 workers)
python3 verify_all.py --workers 6 --out summary_metrics_replay.json

# 3. Optional: replay raw GPU branching-SDE benchmarks (requires CUDA GPU)
python3 colab_gpu_sde.py
python3 colab_gpu_galerkin_thm7.py

# 4. Optional: replay public LARRY GSE140802 audit (~12 s, downloads public Klein Lab files)
python3 colab_larry_audit.py
```

Environment variable `REPLAY_WORKERS` may be set instead of `--workers`.
