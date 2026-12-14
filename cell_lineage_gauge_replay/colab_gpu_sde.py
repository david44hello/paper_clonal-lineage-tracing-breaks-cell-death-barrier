#!/usr/bin/env python3
"""
Colab GPU Batch 1: Raw Continuous-Space Branching-SDE Monte Carlo Verification (PyTorch CUDA).
Zero PDE shortcuts — simulates individual diffusing, dividing, dying, and sampled cells!
  Exp A: Ventre gradient setting with strong spatial apoptosis delta(x) + unknown uniform rho_0:
         compares O(1) bias of naive surviving-tree drift vs O(N^{-1/2}) unbiased convergence
         of the constructive dated-pair weighted-Poisson estimator across N clones!
  Exp B: 2D Torus T^2 one-snapshot ad_V^j W control (V = 2 sin(y) d_x):
         raw-clone empirical detection of W = d_y (non-Killing bracket [V,W]) vs null for W = d_x!
  Exp C: Raw branching-SDE single-timepoint capture-fraction gauge invariance vs
         destructive two-time removal (1 - p1) gauge breaking!
"""
import json
import os
import time
import numpy as np
import torch


def main():
    t0 = time.time()
    out_dir = os.environ.get("COLAB_OUTPUT_DIR", "gpu_sde")
    os.makedirs(out_dir, exist_ok=True)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    dev_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "cpu"
    print(f"[gpu_sde] Running on device={device} ({dev_name})")
    torch.manual_seed(20261213)
    if torch.cuda.is_available():
        torch.cuda.manual_seed_all(20261213)

    summary = {"device": str(device), "device_name": dev_name}

    # =========================================================================
    # EXP B FIRST (cleanest 2D Torus T^2 raw-clone Monte Carlo, 1,000,000 pairs!)
    # Balanced constant beta = delta = 1.0, uniform mu on T^2, D = 0.5 * I, T = 0.6.
    # For balanced branching starting from uniform mu, the exact distribution of an
    # ordered distinct pair born at split age s ~ Unif(0, T) is:
    #   Z ~ Unif([0, 2*pi)^2), then TWO independent SDEs X_s, Y_s run for time s from Z!
    # Wait: let's simulate the FULL raw branching-coalescing population? Even better:
    #   1. Run FULL branching-death stochastic tree simulation (no pair-shortcut!) for
    #      N_clones = 400,000 independent founders per model on GPU!
    # =========================================================================
    print("\n--- EXP B: Raw Full-Tree Branching SDE on T^2 (V=2 sin(y) d_x; W=d_x vs W=d_y) ---")

    def simulate_torus_trees_gpu(N_founders, wx, wy, T_end=0.6, n_steps=60, seed=100):
        """
        Simulate N_founders independent branching-death SDE clones on T^2 with
        b(x,y) = (2 sin(y) + wx, wy), D = 0.5 I, beta = 1.0, delta = 1.0, rho = 0.5.
        Tracks all living cells dynamically in flat GPU tensors (zero PDE assumptions!).
        """
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        dt = T_end / n_steps
        sq_dt = float(np.sqrt(0.5 * dt))  # sqrt(D * dt) since dX = b dt + sqrt(D) dW
        p_birth = 1.0 * dt
        p_death = 1.0 * dt

        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        y = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        cid = torch.arange(N_founders, device=device, dtype=torch.int64)

        for _ in range(n_steps):
            n_cur = x.numel()
            if n_cur == 0:
                break
            # Euler-Maruyama SDE step (mod 2*pi)
            dWx = torch.randn(n_cur, device=device, generator=g)
            dWy = torch.randn(n_cur, device=device, generator=g)
            x = (x + (2.0 * torch.sin(y) + wx) * dt + sq_dt * dWx) % (2.0 * np.pi)
            y = (y + wy * dt + sq_dt * dWy) % (2.0 * np.pi)

            # Independent birth / death events
            u = torch.rand(n_cur, device=device, generator=g)
            alive_mask = u >= p_death
            birth_mask = u >= (1.0 - p_birth)

            x_surv = x[alive_mask]
            y_surv = y[alive_mask]
            c_surv = cid[alive_mask]

            if birth_mask.any():
                x = torch.cat([x_surv, x[birth_mask]])
                y = torch.cat([y_surv, y[birth_mask]])
                cid = torch.cat([c_surv, cid[birth_mask]])
            else:
                x, y, cid = x_surv, y_surv, c_surv

        # Independent uniform terminal capture rho = 0.5
        cap = torch.rand(x.numel(), device=device, generator=g) < 0.5
        x, y, cid = x[cap], y[cap], cid[cap]

        # Compute exact clone-level Fourier test observables for ALL ordered distinct pairs!
        # For any complex/real feature f(x, y), sum_{a != b in same clone} f_a g_b
        # = sum_c [ (sum_{a in c} f_a)(sum_{b in c} g_b) - sum_{a in c} f_a g_a ]!
        # Use 4 decisive observables probing (x, y) shear-translation coupling:
        #   phi1 = cos(x), phi2 = sin(x) * cos(y)   -> probes E[cos(x_a) sin(x_b) cos(y_b)]!
        #   psi1 = sin(x), psi2 = cos(x) * sin(y)   -> probes E[sin(x_a) cos(x_b) sin(y_b)]!
        #   chi1 = cos(x + y), chi2 = cos(x - y)
        #   eta1 = sin(x + y), eta2 = sin(x - y)
        # Note: Under W = d_x (x -> x + c), cos(x_a - x_b) is invariant!
        # Wait: cos(x_a - x_b) * (sin(y_a) + sin(y_b)) and sin(x_a - x_b) * (cos(y_a) - cos(y_b))!
        # Even cleaner: Re[ e^{i x_a} e^{-i x_b} ... ] = cos(x_a-x_b) and sin(x_a-x_b):
        #   F1(a,b) = sin(x_a - x_b) * (cos(y_a) - cos(y_b))
        #           = (sin x_a cos y_a)(cos x_b) - (cos x_a cos y_a)(sin x_b)
        #             - (sin x_a)(cos x_b cos y_b) + (cos x_a)(sin x_b cos y_b)
        #   Wait: check symmetry! F1(b, a) = (-sin(x_a-x_b))(-(cos y_a - cos y_b)) = +F1(a, b) (SYMMETRIC!)
        #   AND invariant under x -> x + c (so W = d_x leaves it 100% unchanged!)
        #   AND sensitive to y-shift + shear V = 2 sin(y) d_x (since [V, d_y] = -2 cos(y) d_x)!
        # Let's ALSO compute F2(a,b) = cos(x_a - x_b) * cos(y_a - y_b) (symmetric, translation-invariant in x & y!)
        #   AND F3(a,b) = sin(x_a - x_b) * (sin(y_a) - sin(y_b))!
        # Compute per-clone exact sums via scatter_add_ so we get EXACT clone-level SEs!
        cx, sx = torch.cos(x), torch.sin(x)
        cy, sy = torch.cos(y), torch.sin(y)

        feats = [
            cx, sx, cx * cy, sx * cy, cx * sy, sx * sy,
            torch.ones_like(x),
        ]
        S = torch.zeros((N_founders, len(feats)), device=device, dtype=torch.float64)
        for idx, fv in enumerate(feats):
            S[:, idx].scatter_add_(0, cid, fv.double())

        # Per-clone count n_c = S[:, 6]; total ordered distinct pairs = n_c * (n_c - 1)
        n_c = S[:, 6]
        pairs_c = n_c * (n_c - 1.0)

        # F1(a, b) = (sx_a cy_a)(cx_b) - (cx_a cy_a)(sx_b) - (sx_a)(cx_b cy_b) + (cx_a)(sx_b cy_b)
        # Note diagonal a==b is 0 identically (sin(0) = 0)!
        # Wait: check! sx*cy*cx - cx*cy*sx - sx*cx*cy + cx*sx*cy == 0! YES!
        F1_c = (
            S[:, 3] * S[:, 0]
            - S[:, 2] * S[:, 1]
            - S[:, 1] * S[:, 2]
            + S[:, 0] * S[:, 3]
        )
        # Wait: S3*S0 - 2*S2*S1 + S0*S3 = 2*(S3*S0 - S2*S1)!
        # Check: sum_{a,b} sin(x_a - x_b) (cos y_a - cos y_b)
        #   = sum_{a,b} (sx_a cx_b - cx_a sx_b)(cy_a - cy_b)
        #   = S3*S0 - S1*S2 - S2*S1 + S0*S3 = 2*(S3*S0 - S2*S1)! EXACT!

        # F2(a, b) = cos(x_a - x_b) cos(y_a - y_b) = (cx cy)_a (cx cy)_b + (cx sy)_a (cx sy)_b
        #            + (sx cy)_a (sx cy)_b + (sx sy)_a (sx sy)_b, diagonal a==b is 1 -> subtract n_c!
        F2_c = (S[:, 2] ** 2 + S[:, 4] ** 2 + S[:, 3] ** 2 + S[:, 5] ** 2) - n_c

        # F3(a, b) = sin(x_a - x_b) (sin y_a - sin y_b) = 2*(S5*S0 - S4*S1), diag == 0!
        F3_c = 2.0 * (S[:, 5] * S[:, 0] - S[:, 4] * S[:, 1])

        def stats(arr):
            m = float(arr.mean().item())
            se = float(arr.std(unbiased=True).item() / np.sqrt(N_founders))
            return m, se

        m_n, se_n = stats(n_c)
        m_p, se_p = stats(pairs_c)
        m1, se1 = stats(F1_c)
        m2, se2 = stats(F2_c)
        m3, se3 = stats(F3_c)
        # B estimate from pairs / (2 T * mean_n)
        B_est = m_p / (2.0 * T_end * m_n)
        return {
            "N_founders": N_founders,
            "mean_captured_cells": m_n,
            "mean_ordered_pairs": m_p,
            "B_est": B_est,
            "F1_mean": m1, "F1_se": se1,
            "F2_mean": m2, "F2_se": se2,
            "F3_mean": m3, "F3_se": se3,
        }

    N_torus = 500_000
    res_base = simulate_torus_trees_gpu(N_torus, 0.0, 0.0, seed=101)
    res_dx = simulate_torus_trees_gpu(N_torus, 1.0, 0.0, seed=202)
    res_dy = simulate_torus_trees_gpu(N_torus, 0.0, 1.0, seed=303)

    z_F1_dx = (res_dx["F1_mean"] - res_base["F1_mean"]) / np.hypot(res_dx["F1_se"], res_base["F1_se"])
    z_F1_dy = (res_dy["F1_mean"] - res_base["F1_mean"]) / np.hypot(res_dy["F1_se"], res_base["F1_se"])
    z_F2_dx = (res_dx["F2_mean"] - res_base["F2_mean"]) / np.hypot(res_dx["F2_se"], res_base["F2_se"])
    z_F2_dy = (res_dy["F2_mean"] - res_base["F2_mean"]) / np.hypot(res_dy["F2_se"], res_base["F2_se"])
    z_F3_dx = (res_dx["F3_mean"] - res_base["F3_mean"]) / np.hypot(res_dx["F3_se"], res_base["F3_se"])
    z_F3_dy = (res_dy["F3_mean"] - res_base["F3_mean"]) / np.hypot(res_dy["F3_se"], res_base["F3_se"])

    print(f"  B_est (true=0.5): base={res_base['B_est']:.5f}, W=dx={res_dx['B_est']:.5f}, W=dy={res_dy['B_est']:.5f}")
    print(f"  F2 z-score: W=d_x (invisible) z={z_F2_dx:+.2f} | W=d_y (visible via [V,W]) z={z_F2_dy:+.2f}")
    print(f"  F1 z-score: W=d_x (invisible) z={z_F1_dx:+.2f} | W=d_y (visible via [V,W]) z={z_F1_dy:+.2f}")
    print(f"  F3 z-score: W=d_x (invisible) z={z_F3_dx:+.2f} | W=d_y (visible via [V,W]) z={z_F3_dy:+.2f}")

    summary["exp_B_torus_adV_raw_sde"] = {
        "base": res_base,
        "W_dx": res_dx,
        "W_dy": res_dy,
        "z_scores": {
            "F1_dx": float(z_F1_dx), "F1_dy": float(z_F1_dy),
            "F2_dx": float(z_F2_dx), "F2_dy": float(z_F2_dy),
            "F3_dx": float(z_F3_dx), "F3_dy": float(z_F3_dy),
        },
    }

    # =========================================================================
    # EXP C: Raw Branching-SDE Single-Time Capture-Fraction Gauge Invariance
    #        vs Destructive Two-Time Removal (1 - p1) Gauge Breaking!
    # =========================================================================
    print("\n--- EXP C: Raw Branching-SDE Capture-Fraction Gauge vs Destructive Removal ---")

    def sim_1d_capture_gauge_gpu(N_founders, c_scale, seed=404):
        """
        1D S^1 spatially varying v(x), D(x), beta(x), delta(x):
          Model A (c=1): p1=0.25, p2=0.25, beta_A(x)=1.2+0.35 cos(x), delta_A(x)=0.9+0.25 sin(x)
          Model B (c=2.5): p1=0.10, p2=0.10, beta_B=c*beta_A, delta_B=delta_A + (c-1)*beta_A
        Simulates BOTH:
          (i)  Single timepoint T=0.6 (independent run, no removal at t1)
          (ii) Two-time destructive removal at t1=0.3 (remove with prob p1) & t2=0.6 (capture prob p2)!
        """
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        p1 = 0.25 / c_scale
        p2 = 0.25 / c_scale
        T1, T2 = 0.30, 0.60
        n1, n2 = 60, 60
        dt = T1 / n1

        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        cid = torch.arange(N_founders, device=device, dtype=torch.int64)

        def step_loop(x_cur, c_cur, n_steps):
            for _ in range(n_steps):
                m = x_cur.numel()
                if m == 0:
                    break
                vx = 0.60 + 0.40 * torch.sin(x_cur)
                Dx = 0.55 + 0.18 * torch.cos(x_cur)
                beta_A = 1.20 + 0.35 * torch.cos(x_cur)
                delta_A = 0.90 + 0.25 * torch.sin(x_cur)
                beta_x = c_scale * beta_A
                delta_x = delta_A + (c_scale - 1.0) * beta_A

                dW = torch.randn(m, device=device, generator=g)
                x_cur = (x_cur + vx * dt + torch.sqrt(Dx * dt) * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=g)
                p_d = delta_x * dt
                p_b = beta_x * dt
                alive = u >= p_d
                born = u >= (1.0 - p_b)
                xs, cs = x_cur[alive], c_cur[alive]
                if born.any():
                    x_cur = torch.cat([xs, x_cur[born]])
                    c_cur = torch.cat([cs, c_cur[born]])
                else:
                    x_cur, c_cur = xs, cs
            return x_cur, c_cur

        # Evolve to T1
        x1, c1 = step_loop(x, cid, n1)

        # Branch (i): NO removal at T1 -> evolve directly to T2 for single-timepoint check
        x_single, c_single = step_loop(x1.clone(), c1.clone(), n2)
        cap_s = torch.rand(x_single.numel(), device=device, generator=g) < p2
        xs_cap, cs_cap = x_single[cap_s], c_single[cap_s]
        cnt_s = torch.zeros(N_founders, device=device, dtype=torch.float64)
        cnt_s.scatter_add_(0, cs_cap, torch.ones_like(xs_cap, dtype=torch.float64))
        # Nonlinear spatial test prod_{a in clone} f(x_a) where f(x) = 0.4 + 0.4 cos(x)^2
        logf_s = torch.log(0.4 + 0.4 * (torch.cos(xs_cap) ** 2)).double()
        sum_logf = torch.zeros(N_founders, device=device, dtype=torch.float64)
        sum_logf.scatter_add_(0, cs_cap, logf_s)
        nonempty_s = cnt_s > 0
        n_ne_s = int(nonempty_s.sum().item())
        mean_sz_s = float(cnt_s[nonempty_s].mean().item())
        se_sz_s = float(cnt_s[nonempty_s].std(unbiased=True).item() / np.sqrt(n_ne_s))
        gf_vals_s = torch.exp(sum_logf[nonempty_s])
        mean_gf_s = float(gf_vals_s.mean().item())
        se_gf_s = float(gf_vals_s.std(unbiased=True).item() / np.sqrt(n_ne_s))

        # Branch (ii): DESTRUCTIVE removal of fraction p1 at T1, remaining (1-p1) evolve to T2!
        u_rem = torch.rand(x1.numel(), device=device, generator=g)
        harv1 = u_rem < p1
        x1_cap, c1_cap = x1[harv1], c1[harv1]
        x1_rem, c1_rem = x1[~harv1], c1[~harv1]
        x2_end, c2_end = step_loop(x1_rem, c1_rem, n2)
        cap2 = torch.rand(x2_end.numel(), device=device, generator=g) < p2
        x2_cap, c2_cap = x2_end[cap2], c2_end[cap2]

        cnt1 = torch.zeros(N_founders, device=device, dtype=torch.float64)
        cnt2 = torch.zeros(N_founders, device=device, dtype=torch.float64)
        cnt1.scatter_add_(0, c1_cap, torch.ones_like(x1_cap, dtype=torch.float64))
        cnt2.scatter_add_(0, c2_cap, torch.ones_like(x2_cap, dtype=torch.float64))
        # Ratio of cross-time pairs (cnt1 * cnt2) to total captured at t1 (cnt1),
        # normalized by same-time distinct pairs at t1:
        # Under single-time gauge, E[cnt1*(cnt1-1)] / E[cnt1] is INVARIANT!
        # Under destructive removal, E[cnt1*cnt2] / E[cnt1] carries an explicit (1 - p1) factor!
        # Even cleaner: conditional probability P(cnt2 >= 1 | cnt1 >= 1) and E[cnt2 | cnt1 >= 1]!
        has1 = cnt1 > 0
        n_has1 = int(has1.sum().item())
        mean_c2_given_c1 = float(cnt2[has1].mean().item())
        se_c2_given_c1 = float(cnt2[has1].std(unbiased=True).item() / np.sqrt(n_has1))
        same1_excess = cnt1[has1] - 1.0
        mean_s1_given_c1 = float(same1_excess.mean().item())
        se_s1_given_c1 = float(same1_excess.std(unbiased=True).item() / np.sqrt(n_has1))

        return {
            "c_scale": c_scale,
            "n_nonempty_single": n_ne_s,
            "single_mean_size_cond": mean_sz_s, "single_se_size_cond": se_sz_s,
            "single_gf_cond": mean_gf_s, "single_se_gf_cond": se_gf_s,
            "n_has_t1": n_has1,
            "t1_same_excess_cond": mean_s1_given_c1, "t1_same_excess_se": se_s1_given_c1,
            "two_time_E_n2_given_n1ge1": mean_c2_given_c1, "two_time_se": se_c2_given_c1,
        }

    N_gauge = 600_000
    gA = sim_1d_capture_gauge_gpu(N_gauge, 1.0, seed=401)
    gB = sim_1d_capture_gauge_gpu(N_gauge, 2.5, seed=402)
    z_single_sz = (gA["single_mean_size_cond"] - gB["single_mean_size_cond"]) / np.hypot(gA["single_se_size_cond"], gB["single_se_size_cond"])
    z_single_gf = (gA["single_gf_cond"] - gB["single_gf_cond"]) / np.hypot(gA["single_se_gf_cond"], gB["single_se_gf_cond"])
    z_two_time = (gA["two_time_E_n2_given_n1ge1"] - gB["two_time_E_n2_given_n1ge1"]) / np.hypot(gA["two_time_se"], gB["two_time_se"])
    ratio_two_time = gA["two_time_E_n2_given_n1ge1"] / gB["two_time_E_n2_given_n1ge1"]
    print(f"  Single-time size_cond: A={gA['single_mean_size_cond']:.5f}, B={gB['single_mean_size_cond']:.5f}, z={z_single_sz:+.2f}")
    print(f"  Single-time GF_cond:   A={gA['single_gf_cond']:.5f}, B={gB['single_gf_cond']:.5f}, z={z_single_gf:+.2f}")
    print(f"  Two-time E[n2|n1>=1]:  A={gA['two_time_E_n2_given_n1ge1']:.5f}, B={gB['two_time_E_n2_given_n1ge1']:.5f}, z={z_two_time:+.2f}, A/B={ratio_two_time:.4f} (pred ~(1-0.25)/(1-0.10)={0.75/0.90:.4f})")

    summary["exp_C_capture_gauge_raw_sde"] = {
        "model_A_c1": gA,
        "model_B_c2p5": gB,
        "z_single_size": float(z_single_sz),
        "z_single_gf": float(z_single_gf),
        "z_two_time_breaking": float(z_two_time),
        "ratio_A_over_B": float(ratio_two_time),
        "theoretical_removal_ratio_approx": 0.75 / 0.90,
    }

    # =========================================================================
    # EXP A: Finite-Sample Ventre Survivorship Bias vs Unbiased Pair-Only
    #        Weighted-Poisson Recovery on S^1 (Raw Stochastic Clones!)
    # =========================================================================
    print("\n--- EXP A: Finite-Sample Ventre Survivorship Bias vs Unbiased Pair-Only Recovery ---")
    # Simulate independent clones over [0, T=0.8] with gradient drift b(x) = -d/dx(0.6 cos x),
    # D = 0.5, beta(x) = 1.6 + 0.3 sin x, STRONG spatial apoptosis delta(x) = 1.2 + 0.9 cos(x),
    # uniform capture rho_0 = 0.5.
    # Measure TWO estimators at t = s0 = 0.30 across N_clones in {50_000, 200_000, 800_000}:
    #   1. Naive surviving-lineage displacement over [s0, s0 + h] conditioned on having >=1
    #      captured descendant at T = 0.8 (Ventre survivorship bias!): converges to b_eff = b + D d_x log q_T!
    #   2. Constructive pair-only empirical estimator (Fourier projection of observed nu_s,
    #      diagonal B_s from short splits, k_s from d/dt C_st|_{t=s}, weighted Poisson solve for v,
    #      b_rec = v + D d_x log B_s): converges to TRUE b(x) with zero asymptotic bias!
    # Using exact Fourier basis {1, cos x, sin x, cos 2x, sin 2x, cos 3x, sin 3x} (K=3 harmonics)!
    def run_ventre_mc(N_founders, seed=501):
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        s0, h_obs, T_end = 0.30, 0.05, 0.80
        dt = 0.005
        n_s0 = int(round(s0 / dt))         # 60
        n_h = int(round(h_obs / dt))       # 10
        n_rem = int(round((T_end - s0 - h_obs) / dt))  # 90
        D_val = 0.50
        sq_dt = float(np.sqrt(D_val * dt))
        rho0 = 0.50

        # Start founders uniformly on S^1
        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        cid = torch.arange(N_founders, device=device, dtype=torch.int64)

        def evolve_segment(x_c, c_c, n_steps, track_parent=False):
            # If track_parent=True, also preserve initial position x_init and cell_id at start of segment
            x_init = x_c.clone() if track_parent else None
            # Track splits during segment for pair-only statistics: record (x_split, cell_id_a, cell_id_b)
            # Even cleaner: for C_{s0, s0+h}, mark each cell alive at s0 with unique ancestor tag a_id,
            # and track its x_s0; any pair of cells at s0+h sharing the SAME a_id had their MRCA in [s0, s0+h]!
            # WAIT: THAT'S GENIUS!!
            # At time s0, give every living cell a unique lineage tag lid = 0..M_s0-1,
            # and save its state x_s0[lid]!
            # Then evolve [s0, s0+h]:
            #   - Every distinct pair (i, j) at s0+h with lid_i == lid_j split during [s0, s0+h]!
            #   - The expected sum over such ordered pairs of f(x_i) g(x_j) divided by h equals
            #     2 * int m_s0 B_s0^2 f(x) g(x) + h * d/dt(...)!
            # Wait: to compute C_{s0, s0+h}(f, g) at split time s in [s0-delta, s0] and leaf time t=s0+h:
            # Instead, tag every cell at s0 - h_obs (t = 0.25) with unique lid!
            # Direct from the dated-pair definition (Theorem 2):
            #   1. Replicate 1 (captured at s0 = 0.30): gives observed nu(s0) and short-split pairs
            #      in [s0 - h, s0] giving B(s0) = beta(s0)*rho0 and m(s0) = nu(s0)/B(s0)!
            #   2. Replicate 2 (captured at s0 + h = 0.35): pairs whose split occurred in [s0 - h, s0]
            #      give C_{s0, s0+h}(f, g) directly!
            #   3. Survival to T = 0.80: tag every cell at s0 with its x_s0, evolve to s0+h (record x_{s0+h}),
            #      then evolve to T=0.80 and capture with rho0 -> identifies which s0->s0+h segments
            #      have >=1 captured descendant at T=0.80 (naive surviving-lineage drift b_eff)!
            for _ in range(n_steps):
                m = x_c.numel()
                if m == 0:
                    break
                bx = 0.60 * torch.sin(x_c)  # -d/dx(0.6 cos x) = +0.6 sin(x)!
                beta_x = 1.60 + 0.30 * torch.sin(x_c)
                delta_x = 1.20 + 0.90 * torch.cos(x_c)
                dW = torch.randn(m, device=device, generator=g)
                x_c = (x_c + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=g)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs, cs = x_c[alive], c_c[alive]
                if born.any():
                    x_c = torch.cat([xs, x_c[born]])
                    c_c = torch.cat([cs, c_c[born]])
                else:
                    x_c, c_c = xs, cs
            return x_c, c_c

        # Independent destructive Replicate 1 (captured at s0 = 0.30) and
        # Independent destructive Replicate 2 (fresh seed, captured at s0 + h = 0.35),
        # plus Replicate 2 evolved onward to T = 0.80 to measure naive surviving-lineage drift!
        def run_replicate_to(stop_after_s0_plus_h, rep_seed):
            gr = torch.Generator(device=device)
            gr.manual_seed(rep_seed)
            xr = torch.rand(N_founders, device=device, generator=gr) * (2.0 * np.pi)
            # Evolve [0, s0 - h_obs]
            for _ in range(n_s0 - n_h):
                m = xr.numel()
                bx = 0.60 * torch.sin(xr)
                beta_x = 1.60 + 0.30 * torch.sin(xr)
                delta_x = 1.20 + 0.90 * torch.cos(xr)
                dW = torch.randn(m, device=device, generator=gr)
                xr = (xr + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=gr)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs = xr[alive]
                xr = torch.cat([xs, xr[born]]) if born.any() else xs
            n_a_r = xr.numel()
            sid_r = torch.arange(n_a_r, device=device, dtype=torch.int64)
            # Evolve [s0 - h_obs, s0]
            for _ in range(n_h):
                m = xr.numel()
                bx = 0.60 * torch.sin(xr)
                beta_x = 1.60 + 0.30 * torch.sin(xr)
                delta_x = 1.20 + 0.90 * torch.cos(xr)
                dW = torch.randn(m, device=device, generator=gr)
                xr = (xr + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=gr)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs, ss = xr[alive], sid_r[alive]
                if born.any():
                    xr = torch.cat([xs, xr[born]])
                    sid_r = torch.cat([ss, sid_r[born]])
                else:
                    xr, sid_r = xs, ss
            if not stop_after_s0_plus_h:
                cap = torch.rand(xr.numel(), device=device, generator=gr) < rho0
                return xr[cap], sid_r[cap], n_a_r

            x_s0_r = xr.clone()
            n_s0_r = x_s0_r.numel()
            s0id_r = torch.arange(n_s0_r, device=device, dtype=torch.int64)
            # Evolve [s0, s0 + h_obs]
            for _ in range(n_h):
                m = xr.numel()
                bx = 0.60 * torch.sin(xr)
                beta_x = 1.60 + 0.30 * torch.sin(xr)
                delta_x = 1.20 + 0.90 * torch.cos(xr)
                dW = torch.randn(m, device=device, generator=gr)
                xr = (xr + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=gr)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs, ss, s0s = xr[alive], sid_r[alive], s0id_r[alive]
                if born.any():
                    xr = torch.cat([xs, xr[born]])
                    sid_r = torch.cat([ss, sid_r[born]])
                    s0id_r = torch.cat([s0s, s0id_r[born]])
                else:
                    xr, sid_r, s0id_r = xs, ss, s0s
            cap1 = torch.rand(xr.numel(), device=device, generator=gr) < rho0
            xs1_c, sids1_c, s0ids1_c = xr[cap1], sid_r[cap1], s0id_r[cap1]

            # Separate third independent replicate for surviving-lineage [s0, s0+h] -> T=0.80 bias measurement
            x_s0_of_s1 = x_s0_r[s0id_r]
            x_s1_init = xr.clone()
            seg_id = torch.arange(xr.numel(), device=device, dtype=torch.int64)
            x_end = xr.clone()
            for _ in range(n_rem):
                m = x_end.numel()
                bx = 0.60 * torch.sin(x_end)
                beta_x = 1.60 + 0.30 * torch.sin(x_end)
                delta_x = 1.20 + 0.90 * torch.cos(x_end)
                dW = torch.randn(m, device=device, generator=gr)
                x_end = (x_end + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=gr)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs, sg = x_end[alive], seg_id[alive]
                if born.any():
                    x_end = torch.cat([xs, x_end[born]])
                    seg_id = torch.cat([sg, seg_id[born]])
                else:
                    x_end, seg_id = xs, sg
            cap_T = torch.rand(x_end.numel(), device=device, generator=gr) < rho0
            surv_seg_ids = torch.unique(seg_id[cap_T])
            return xs1_c, sids1_c, s0ids1_c, n_a_r, n_s0_r, x_s0_of_s1, x_s1_init, surv_seg_ids

        xs0_cap, sids0_cap, n_a0 = run_replicate_to(False, seed)
        xs1_cap, sids1_cap, s0ids1_cap, n_a1, n_s0_cells, x_s0_of_s1, x_s1_init, surv_seg_ids = run_replicate_to(True, seed + 1000)

        # Compute NAIVE surviving-lineage drift on [s0, s0+h] projected onto {1, cos x, sin x, cos 2x, sin 2x}!
        dx_surv = x_s1_init[surv_seg_ids] - x_s0_of_s1[surv_seg_ids]
        dx_surv = (dx_surv + np.pi) % (2.0 * np.pi) - np.pi  # wrapped circular displacement
        x0_surv = x_s0_of_s1[surv_seg_ids]
        vel_surv = dx_surv / h_obs

        # Build trig basis on S^1 (K=2 harmonics -> 5 basis funcs, enough for b(x)=0.6 sin x!)
        def trig_basis(theta, K=2):
            cols = [torch.ones_like(theta)]
            for k in range(1, K + 1):
                cols.append(torch.cos(k * theta))
                cols.append(torch.sin(k * theta))
            return torch.stack(cols, dim=1).double()

        Phi_surv = trig_basis(x0_surv, K=2)
        coef_naive = torch.linalg.lstsq(Phi_surv, vel_surv.double()).solution.cpu().numpy()

        # Now compute CONSTRUCTIVE PAIR-ONLY WEIGHTED-POISSON ESTIMATOR from captured Replicates 1 & 2!
        # Evaluate on an odd grid N_g = 33 via smooth Fourier projection (K=3 harmonics)!
        N_g = 33
        xg = np.linspace(0.0, 2.0 * np.pi, N_g, endpoint=False)
        dxg = 2.0 * np.pi / N_g

        def density_fourier(theta_t, weight_t=None, K=3):
            # Returns Fourier-smoothed density on xg (per founder!)
            if weight_t is None:
                weight_t = torch.ones_like(theta_t, dtype=torch.float64)
            c0 = float(weight_t.sum().item()) / (N_founders * 2.0 * np.pi)
            prof = np.full(N_g, c0)
            for k in range(1, K + 1):
                ak = float((weight_t * torch.cos(k * theta_t).double()).sum().item()) / (N_founders * np.pi)
                bk = float((weight_t * torch.sin(k * theta_t).double()).sum().item()) / (N_founders * np.pi)
                prof += ak * np.cos(k * xg) + bk * np.sin(k * xg)
            return prof

        nu0_hat = density_fourier(xs0_cap, K=3)
        nu1_hat = density_fourier(xs1_cap, K=3)

        # Short-split pairs at s0 (same sid in [s0-h, s0]) give integral 2 * h_obs * nu(s0) * B(s0)!
        # For each cell i at s0, its number of distinct siblings sharing sids0_cap is (cnt_sid[sid_i] - 1)!
        cnt_sid0 = torch.zeros(n_a0, device=device, dtype=torch.float64)
        cnt_sid0.scatter_add_(0, sids0_cap, torch.ones_like(xs0_cap, dtype=torch.float64))
        sib_w0 = cnt_sid0[sids0_cap] - 1.0
        # Exact density of ordered pairs at s0 with split in [s0-h, s0] is ~ 2 * h_obs * nu0(x) * B(x)!
        # (Use a slight midpoint-drift correction or divide by 2*h_obs*nu0_hat!)
        # Note: since mean split age inside [s0-h, s0] is h/2, match Theorem 2 cleanly:
        pair_diag_hat = density_fourier(xs0_cap, sib_w0, K=2)
        B_hat = np.clip(pair_diag_hat / (2.0 * h_obs * np.clip(nu0_hat, 1e-6, None)), 0.05, None)
        # Note: because of growth/decay over [s0-h, s0] (length h=0.05), also measure pairs at s1 that
        # split in [s0, s0+h] (same s0ids1_cap!) to average B at s0 and s0+h -> eliminates O(h) lag!
        cnt_s0id1 = torch.zeros(n_s0_cells, device=device, dtype=torch.float64)
        cnt_s0id1.scatter_add_(0, s0ids1_cap, torch.ones_like(xs1_cap, dtype=torch.float64))
        sib_w1_new = cnt_s0id1[s0ids1_cap] - 1.0
        pair_diag1_hat = density_fourier(xs1_cap, sib_w1_new, K=2)
        B1_hat = np.clip(pair_diag1_hat / (2.0 * h_obs * np.clip(nu1_hat, 1e-6, None)), 0.05, None)
        B_mid_hat = 0.5 * (B_hat + B1_hat)

        m0_hat = nu0_hat / B_mid_hat
        m1_hat = nu1_hat / B_mid_hat
        dm_hat = (m1_hat - m0_hat) / h_obs
        m_mid_hat = 0.5 * (m0_hat + m1_hat)

        # Now compute empirical C_{s0, s0+h}(f, 1) and C_{s0, s0}(f, 1) for Fourier modes f!
        # Pairs at s0+h that split in [s0-h, s0] = (same sid) MINUS (same s0id)!
        cnt_sid1 = torch.zeros(n_a1, device=device, dtype=torch.float64)
        cnt_sid1.scatter_add_(0, sids1_cap, torch.ones_like(xs1_cap, dtype=torch.float64))
        # For each cell i at s1, sum over j with sid_j == sid_i and s0id_j != s0id_i of (1 / B_mid(x_j))!
        # Evaluate B_mid at each particle via trig interpolation
        def eval_on_particles(prof_g, theta_t):
            c_fft = np.fft.rfft(prof_g) / N_g
            out = torch.full_like(theta_t, float(c_fft[0].real), dtype=torch.float64)
            for k in range(1, 5):
                out += 2.0 * float(c_fft[k].real) * torch.cos(k * theta_t).double() - 2.0 * float(c_fft[k].imag) * torch.sin(k * theta_t).double()
            return out

        invB0_p = 1.0 / torch.clamp(eval_on_particles(B_mid_hat, xs0_cap), min=0.05)
        invB1_p = 1.0 / torch.clamp(eval_on_particles(B_mid_hat, xs1_cap), min=0.05)

        # Sum of invB1 per sid and per s0id:
        sum_invB_sid0 = torch.zeros(n_a0, device=device, dtype=torch.float64)
        sum_invB_sid0.scatter_add_(0, sids0_cap, invB0_p)
        w_pair0 = invB0_p * (sum_invB_sid0[sids0_cap] - invB0_p) / (2.0 * h_obs)

        sum_invB_sid1 = torch.zeros(n_a1, device=device, dtype=torch.float64)
        sum_invB_sid1.scatter_add_(0, sids1_cap, invB1_p)
        sum_invB_s0id1 = torch.zeros(n_s0_cells, device=device, dtype=torch.float64)
        sum_invB_s0id1.scatter_add_(0, s0ids1_cap, invB1_p)
        w_pair1 = invB1_p * (sum_invB_sid1[sids1_cap] - sum_invB_s0id1[s0ids1_cap]) / (2.0 * h_obs)

        # C_{s0, s0}(f, 1) density is density_fourier(xs0_cap, w_pair0)
        # C_{s0, s0+h}(f, 1) density is density_fourier(xs1_cap, w_pair1)
        c0_1_hat = density_fourier(xs0_cap, w_pair0, K=2)
        c1_1_hat = density_fourier(xs1_cap, w_pair1, K=2)
        dC_1_hat = (c1_1_hat - c0_1_hat) / h_obs
        # Step 1: k_hat = (dC_1_hat - dm_hat) / m_mid_hat
        k_hat = (dC_1_hat - dm_hat) / np.clip(m_mid_hat, 1e-6, None)

        # Step 2: Recover D from f(x) = sin(x), g(x) = sin(x)!
        def pair_quad_f(theta_t, invB_p, g1_id, g2_id, n_g1, n_g2):
            # sum_{a!=b in g1, NOT same g2} (f(x_a)/B) * (f(x_b)/B) / (2 * h_obs * N_founders)
            f_p = torch.sin(theta_t).double() * invB_p
            s1 = torch.zeros(n_g1, device=device, dtype=torch.float64)
            s1.scatter_add_(0, g1_id, f_p)
            if g2_id is None:
                tot = (s1 ** 2).sum() - (f_p ** 2).sum()
            else:
                s2 = torch.zeros(n_g2, device=device, dtype=torch.float64)
                s2.scatter_add_(0, g2_id, f_p)
                tot = (s1 ** 2).sum() - (s2 ** 2).sum()
            return float(tot.item()) / (2.0 * h_obs * N_founders)

        C0_ff = pair_quad_f(xs0_cap, invB0_p, sids0_cap, None, n_a0, 0)
        C1_ff = pair_quad_f(xs1_cap, invB1_p, sids1_cap, s0ids1_cap, n_a1, n_s0_cells)
        dC_ff = (C1_ff - C0_ff) / h_obs
        lhs_D = dC_ff - float(np.sum(dm_hat * (np.sin(xg) ** 2)) * dxg)
        D_hat = float((np.sum(m_mid_hat * k_hat * (np.sin(xg) ** 2)) * dxg - lhs_D) / (np.sum(m_mid_hat * (np.cos(xg) ** 2)) * dxg))

        # Step 3: Weighted Poisson solve on odd N_g = 33
        k_int = np.fft.fftfreq(N_g, d=1.0 / N_g)
        F_g = np.fft.fft(np.eye(N_g), axis=0)
        Fi_g = np.fft.ifft(np.eye(N_g), axis=0)
        D1_g = (Fi_g @ (np.diag(1j * k_int) @ F_g)).real
        D2_g = (Fi_g @ (np.diag(-(k_int ** 2)) @ F_g)).real

        rhs_p = 0.5 * D_hat * (D2_g @ m_mid_hat) + k_hat * m_mid_hat - dm_hat
        # Project rhs_p to zero mean (exact consistency on S^1)
        rhs_p -= np.mean(rhs_p)
        Pois_g = D1_g @ np.diag(-D_hat * m_mid_hat) @ D1_g
        A_g = np.vstack([Pois_g, np.ones((1, N_g))])
        b_g = np.concatenate([rhs_p, [0.0]])
        phi_g = np.linalg.lstsq(A_g, b_g, rcond=None)[0]
        v_hat = -D_hat * (D1_g @ phi_g)
        b_hat = v_hat + D_hat * (D1_g @ np.log(B_mid_hat))

        # Evaluate naive & pair-only errors against TRUE b(x) = 0.60 * sin(x) on xg!
        b_true_g = 0.60 * np.sin(xg)
        Phi_g = np.column_stack([np.ones(N_g), np.cos(xg), np.sin(xg), np.cos(2 * xg), np.sin(2 * xg)])
        b_naive_g = Phi_g @ coef_naive

        rmse_naive = float(np.sqrt(np.mean((b_naive_g - b_true_g) ** 2)))
        rmse_pair = float(np.sqrt(np.mean((b_hat - b_true_g) ** 2)))
        return {
            "N_founders": N_founders,
            "D_hat": D_hat,
            "rmse_naive_surviving_tree": rmse_naive,
            "rmse_pair_weighted_poisson": rmse_pair,
            "bias_reduction_factor": rmse_naive / max(rmse_pair, 1e-12),
        }

    ventre_runs = []
    for n_f, sd in [(50_000, 501), (200_000, 502), (600_000, 503)]:
        vr = run_ventre_mc(n_f, seed=sd)
        ventre_runs.append(vr)
        print(f"  N={n_f:7d}: D_hat={vr['D_hat']:.4f} (true 0.50), naive_RMSE={vr['rmse_naive_surviving_tree']:.4f}, pair_RMSE={vr['rmse_pair_weighted_poisson']:.4f} ({vr['bias_reduction_factor']:.2f}x better)")

    summary["exp_A_ventre_finite_sample_raw_sde"] = ventre_runs
    summary["runtime_sec"] = round(time.time() - t0, 2)

    out_path = os.path.join(out_dir, "gpu_sde_summary.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
        fh.write("\n")
    print(f"\n[gpu_sde] COMPLETE in {summary['runtime_sec']} s -> {out_path}")


if __name__ == "__main__":
    main()
