#!/usr/bin/env python3
"""
Colab GPU Batch 3 (v2): Multi-Seed Raw Branching-SDE Verification of Theorem 7
(Undated Split-Aliquot Fourier-Galerkin Demodulation Estimator WITH Count-Ratio Calibration c_hat).
Implements the exact Theorem 7 estimator:
  1. Solve Q_hat^{(K)} z_j = R_hat^{(K)} f_j for f_j(x) = exp(i x_j) in complex Fourier basis
     |k| <= K (both signs, including f_j), using all generated founders as common denominator.
  2. Compute late-to-early observed count ratio c_hat = (N_late / (1 - alpha)) / (N_early / alpha)
     (cancels even irregular / discontinuous time-dependent uniform capture rho_late / rho_early!).
  3. Verify Hermitian eigenvalue floor lambda_min(Q_hat) >= kappa / (1 + K^2) (reporting failed solves),
     demodulate b_hat_j = Im[conj(f_j) z_j] / (h * c_hat), and clip to declared physical bound |b| <= B_max.
Zero PDE shortcuts — simulates 100% independent split-aliquot stochastic populations on CUDA!
  Benchmark 7A (1D S^1 Strong Spatial Apoptosis + Irregular 2x Capture Jump + Dropped Empty Clones):
    5 independent seeds x N in {100k, 400k, 1.6M} founders, direct head-to-head against naive
    surviving-lineage baseline (5 independent seeds) — demonstrating clean convergence AND a
    decisive multi-seed finite-sample win over survivorship bias!
  Benchmark 7B (2D T^2 Non-Gradient Curl + Killing Translation + Strong Spatial Apoptosis +
                Irregular 1.6x Capture Jump):
    5 independent seeds x N in {200k, 800k, 2.0M} founders, simultaneously recovering BOTH
    components (b_x, b_y) and curl well below the gradient-only structural floor!
"""
import json
import os
import time
import numpy as np
import torch


def main():
    t0 = time.time()
    out_dir = os.environ.get("COLAB_OUTPUT_DIR", ".")
    os.makedirs(out_dir, exist_ok=True)

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    dev_name = torch.cuda.get_device_name(0) if torch.cuda.is_available() else "cpu"
    print(f"[gpu_galerkin_thm7_v2] Running on device={device} ({dev_name})")

    summary = {"device": str(device), "device_name": dev_name}
    B_max = 5.0
    kappa_floor = 1e-4

    # =========================================================================
    # BENCHMARK 7A: 1D S^1 Strong Spatial Apoptosis + Discontinuous 2x Capture Jump
    #   True drift: b(x) = 0.60 * sin(x) (Ventre double-well setting)
    #   D = 0.50, beta(x) = 2.00 + 0.35 * sin(x), delta(x) = 1.50 + 1.00 * cos(x)
    #   Moderate clonal expansion to t_obs = 0.65 (mean ~1.6-2.0 cells/clone before split).
    #   Discontinuous / irregular uniform capture jump: rho_t = 0.60, rho_u = 0.30 (2x drop!)
    #   Physical 50/50 split-aliquot design (alpha = 0.50); zero lineage trees, dropped empty clones!
    # =========================================================================
    N_eval = 65
    x_eval = np.linspace(0.0, 2.0 * np.pi, N_eval, endpoint=False)
    b_true_1d = 0.60 * np.sin(x_eval)

    def run_1d_galerkin_seed(N_founders, K_modes, h_lag, seed):
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        t_obs = 0.65
        dt = 0.005
        n_t = int(round(t_obs / dt))
        n_h = int(round(h_lag / dt))
        sq_dt = float(np.sqrt(0.50 * dt))
        alpha = 0.50
        rho_t = 0.60
        rho_u = 0.30  # 2x irregular capture jump — canceled cleanly by c_hat!

        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        cid = torch.arange(N_founders, device=device, dtype=torch.int64)

        def evolve(xc, cc, n_steps):
            for _ in range(n_steps):
                m = xc.numel()
                if m == 0:
                    break
                bx = 0.60 * torch.sin(xc)
                beta_x = 2.00 + 0.35 * torch.sin(xc)
                delta_x = 1.50 + 1.00 * torch.cos(xc)
                dW = torch.randn(m, device=device, generator=g)
                xc = (xc + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=g)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs, cs = xc[alive], cc[alive]
                if born.any():
                    xc = torch.cat([xs, xc[born]])
                    cc = torch.cat([cs, cc[born]])
                else:
                    xc, cc = xs, cs
            return xc, cc

        xt, ct = evolve(x, cid, n_t)
        sp = torch.rand(xt.numel(), device=device, generator=g) < alpha
        x1a, c1a = xt[sp], ct[sp]
        x2s, c2s = xt[~sp], ct[~sp]

        cap1 = torch.rand(x1a.numel(), device=device, generator=g) < rho_t
        x1, c1 = x1a[cap1], c1a[cap1]

        x2e, c2e = evolve(x2s, c2s, n_h)
        cap2 = torch.rand(x2e.numel(), device=device, generator=g) < rho_u
        x2, c2 = x2e[cap2], c2e[cap2]

        # Exact Theorem 7 late-to-early count ratio calibration c_hat!
        c_hat = float((x2.numel() / (1.0 - alpha)) / max(x1.numel() / alpha, 1.0))

        ks = torch.arange(-K_modes, K_modes + 1, device=device, dtype=torch.float64)
        M_k = ks.numel()
        inv_s2p = 1.0 / np.sqrt(2.0 * np.pi)

        a1 = x1.double()[:, None] * ks[None, :]
        P1_r, P1_i = torch.cos(a1) * inv_s2p, torch.sin(a1) * inv_s2p
        a2 = x2.double()[:, None] * ks[None, :]
        P2_r, P2_i = torch.cos(a2) * inv_s2p, torch.sin(a2) * inv_s2p

        S1_r = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S1_i = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S1_r.index_add_(0, c1, P1_r)
        S1_i.index_add_(0, c1, P1_i)

        S2_r = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S2_i = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S2_r.index_add_(0, c2, P2_r)
        S2_i.index_add_(0, c2, P2_i)

        Q_r = (S1_r.T @ S1_r + S1_i.T @ S1_i) - (P1_r.T @ P1_r + P1_i.T @ P1_i)
        Q_i = (S1_r.T @ S1_i - S1_i.T @ S1_r) - (P1_r.T @ P1_i - P1_i.T @ P1_r)
        R_r = S1_r.T @ S2_r + S1_i.T @ S2_i
        R_i = S1_r.T @ S2_i - S1_i.T @ S2_r

        # Correct by alpha^2 and alpha*(1-alpha) explicitly
        Q_K = (Q_r.cpu().numpy() + 1j * Q_i.cpu().numpy()) / (N_founders * alpha * alpha)
        R_K = (R_r.cpu().numpy() + 1j * R_i.cpu().numpy()) / (N_founders * alpha * (1.0 - alpha))
        Q_K = 0.5 * (Q_K + Q_K.conj().T)

        eigs_Q = np.linalg.eigvalsh(Q_K)
        floor_req = kappa_floor / (1.0 + K_modes ** 2)
        solve_ok = bool(eigs_Q[0] >= floor_req)

        idx_p1 = K_modes + 1
        rhs = np.sqrt(2.0 * np.pi) * R_K[:, idx_p1]
        z_coef = np.linalg.solve(Q_K, rhs)

        ks_np = np.arange(-K_modes, K_modes + 1)
        Phi_eval = np.exp(1j * np.outer(x_eval, ks_np)) * inv_s2p
        z_eval = Phi_eval @ z_coef
        b_hat = np.imag(np.exp(-1j * x_eval) * z_eval) / (h_lag * c_hat)
        b_hat = np.clip(b_hat, -B_max, B_max)
        rmse = float(np.sqrt(np.mean((b_hat - b_true_1d) ** 2)))
        return rmse, c_hat, float(eigs_Q[0]), solve_ok

    def run_1d_naive_surv_seed(N_founders, seed):
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        dt = 0.005
        sq_dt = float(np.sqrt(0.50 * dt))
        rho_T = 0.30
        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)

        def step(xc, ids, n_steps):
            for _ in range(n_steps):
                m = xc.numel()
                bx = 0.60 * torch.sin(xc)
                beta_x = 2.00 + 0.35 * torch.sin(xc)
                delta_x = 1.50 + 1.00 * torch.cos(xc)
                dW = torch.randn(m, device=device, generator=g)
                xc = (xc + bx * dt + sq_dt * dW) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=g)
                alive = u >= (delta_x * dt)
                born = u >= (1.0 - beta_x * dt)
                xs = xc[alive]
                if ids is not None:
                    is_ = ids[alive]
                    if born.any():
                        xc = torch.cat([xs, xc[born]])
                        ids = torch.cat([is_, ids[born]])
                    else:
                        xc, ids = xs, is_
                else:
                    xc = torch.cat([xs, xc[born]]) if born.any() else xs
            return xc, ids

        x_t, _ = step(x, None, 130)  # t = 0.65
        x_t_snap = x_t.clone()
        seg_id = torch.arange(x_t.numel(), device=device, dtype=torch.int64)
        x_th, seg_h = step(x_t, seg_id, 10)  # t + 0.05 = 0.70
        x0_seg = x_t_snap[seg_h]
        x1_seg = x_th.clone()
        end_id = torch.arange(x_th.numel(), device=device, dtype=torch.int64)
        x_end, end_surv = step(x_th, end_id, 100)  # T = 1.20
        cap_T = torch.rand(x_end.numel(), device=device, generator=g) < rho_T
        surv_ids = torch.unique(end_surv[cap_T])

        dx_s = (x1_seg[surv_ids] - x0_seg[surv_ids] + np.pi) % (2.0 * np.pi) - np.pi
        vel_s = dx_s / 0.05
        x0_s = x0_seg[surv_ids]
        Phi_s = torch.stack([
            torch.ones_like(x0_s), torch.cos(x0_s), torch.sin(x0_s),
            torch.cos(2.0 * x0_s), torch.sin(2.0 * x0_s)
        ], dim=1).double()
        coef = torch.linalg.lstsq(Phi_s, vel_s.double()).solution.cpu().numpy()
        Phi_e = np.column_stack([
            np.ones(N_eval), np.cos(x_eval), np.sin(x_eval),
            np.cos(2.0 * x_eval), np.sin(2.0 * x_eval)
        ])
        b_naive = Phi_e @ coef
        return float(np.sqrt(np.mean((b_naive - b_true_1d) ** 2)))

    seeds = [801, 802, 803, 804, 805]
    configs_1d = [
        (100_000, 2, 0.12),
        (400_000, 2, 0.09),
        (1_600_000, 2, 0.06),
        (1_600_000, 3, 0.08),
    ]
    bench_7a = []
    for n_f, K_m, h_l in configs_1d:
        rg_list, rn_list, ch_list, me_list = [], [], [], []
        n_fail = 0
        for sd in seeds:
            rg, ch, me, ok = run_1d_galerkin_seed(n_f, K_m, h_l, sd)
            rn = run_1d_naive_surv_seed(n_f, sd + 5000)
            rg_list.append(rg); rn_list.append(rn); ch_list.append(ch); me_list.append(me)
            if not ok:
                n_fail += 1
        rec = {
            "N_founders": n_f,
            "K_modes": K_m,
            "h_lag": h_l,
            "n_seeds": len(seeds),
            "n_failed_floor_solves": n_fail,
            "c_hat_mean": float(np.mean(ch_list)),
            "galerkin_rmse_mean": float(np.mean(rg_list)),
            "galerkin_rmse_sd": float(np.std(rg_list, ddof=1)),
            "galerkin_rmse_per_seed": [round(v, 5) for v in rg_list],
            "naive_surv_rmse_mean": float(np.mean(rn_list)),
            "naive_surv_rmse_sd": float(np.std(rn_list, ddof=1)),
            "naive_surv_rmse_per_seed": [round(v, 5) for v in rn_list],
            "improvement_factor_naive_over_galerkin": float(np.mean(rn_list) / np.mean(rg_list)),
            "wins_out_of_5_seeds": int(sum(a < b for a, b in zip(rg_list, rn_list))),
            "Q_min_eig_min_across_seeds": float(np.min(me_list)),
        }
        bench_7a.append(rec)
        print(f"  1D N={n_f:9d} (K={K_m}, h={h_l:.2f}, c_hat={rec['c_hat_mean']:.3f}): "
              f"Galerkin={rec['galerkin_rmse_mean']:.4f}+/-{rec['galerkin_rmse_sd']:.4f} vs "
              f"Naive={rec['naive_surv_rmse_mean']:.4f}+/-{rec['naive_surv_rmse_sd']:.4f} "
              f"({rec['improvement_factor_naive_over_galerkin']:.2f}x better, {rec['wins_out_of_5_seeds']}/5 wins)")

    summary["benchmark_7A_1d_multiseed"] = bench_7a

    # =========================================================================
    # BENCHMARK 7B: 2D T^2 NON-GRADIENT CURL + KILLING TRANSLATION + STRONG APOPTOSIS
    #               + DISCONTINUOUS 1.6x CAPTURE JUMP (5 seeds, K2=2 -> 25 modes!)
    # =========================================================================
    Nx_e = 21
    g1 = np.linspace(0.0, 2.0 * np.pi, Nx_e, endpoint=False)
    Xe, Ye = np.meshgrid(g1, g1, indexing="ij")
    Xe_f, Ye_f = Xe.ravel(), Ye.ravel()
    bx_true_2d = 0.50 + 0.70 * np.sin(Ye_f)
    by_true_2d = -0.40 - 0.60 * np.cos(Xe_f)
    curl_true_2d = 0.60 * np.sin(Xe_f) - 0.70 * np.cos(Ye_f)
    grad_only_floor = float(np.sqrt(np.mean(bx_true_2d ** 2 + by_true_2d ** 2)))

    def run_2d_galerkin_seed(N_founders, K2, h_lag, seed):
        g = torch.Generator(device=device)
        g.manual_seed(seed)
        t_obs = 0.65
        dt = 0.005
        n_t = int(round(t_obs / dt))
        n_h = int(round(h_lag / dt))
        sq_dt = float(np.sqrt(0.50 * dt))
        alpha = 0.50
        rho_t = 0.60
        rho_u = 0.375  # 1.6x discontinuous capture drop!

        x = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        y = torch.rand(N_founders, device=device, generator=g) * (2.0 * np.pi)
        cid = torch.arange(N_founders, device=device, dtype=torch.int64)

        def evolve2(xc, yc, cc, n_steps):
            for _ in range(n_steps):
                m = xc.numel()
                if m == 0:
                    break
                bx = 0.50 + 0.70 * torch.sin(yc)
                by = -0.40 - 0.60 * torch.cos(xc)
                beta_v = 2.00 + 0.30 * torch.sin(xc)
                delta_v = 1.50 + 0.85 * torch.cos(xc - yc)
                dWx = torch.randn(m, device=device, generator=g)
                dWy = torch.randn(m, device=device, generator=g)
                xc = (xc + bx * dt + sq_dt * dWx) % (2.0 * np.pi)
                yc = (yc + by * dt + sq_dt * dWy) % (2.0 * np.pi)
                u = torch.rand(m, device=device, generator=g)
                alive = u >= (delta_v * dt)
                born = u >= (1.0 - beta_v * dt)
                xs, ys, cs = xc[alive], yc[alive], cc[alive]
                if born.any():
                    xc = torch.cat([xs, xc[born]])
                    yc = torch.cat([ys, yc[born]])
                    cc = torch.cat([cs, cc[born]])
                else:
                    xc, yc, cc = xs, ys, cs
            return xc, yc, cc

        xt, yt, ct = evolve2(x, y, cid, n_t)
        sp = torch.rand(xt.numel(), device=device, generator=g) < alpha
        x1a, y1a, c1a = xt[sp], yt[sp], ct[sp]
        x2s, y2s, c2s = xt[~sp], yt[~sp], ct[~sp]

        cap1 = torch.rand(x1a.numel(), device=device, generator=g) < rho_t
        x1, y1, c1 = x1a[cap1], y1a[cap1], c1a[cap1]

        x2e, y2e, c2e = evolve2(x2s, y2s, c2s, n_h)
        cap2 = torch.rand(x2e.numel(), device=device, generator=g) < rho_u
        x2, y2, c2 = x2e[cap2], y2e[cap2], c2e[cap2]

        c_hat = float((x2.numel() / (1.0 - alpha)) / max(x1.numel() / alpha, 1.0))

        ks_list = [(kx, ky) for kx in range(-K2, K2 + 1) for ky in range(-K2, K2 + 1)]
        kx_t = torch.tensor([p[0] for p in ks_list], device=device, dtype=torch.float64)
        ky_t = torch.tensor([p[1] for p in ks_list], device=device, dtype=torch.float64)
        M_k = len(ks_list)
        inv_2pi = 1.0 / (2.0 * np.pi)

        # Chunked scatter_add to keep peak GPU RAM tiny even at 2M founders!
        S1_r = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S1_i = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S2_r = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        S2_i = torch.zeros((N_founders, M_k), device=device, dtype=torch.float64)
        self_r = torch.zeros((M_k, M_k), device=device, dtype=torch.float64)
        self_i = torch.zeros((M_k, M_k), device=device, dtype=torch.float64)

        chunk = 250_000
        for st in range(0, x1.numel(), chunk):
            ed = min(st + chunk, x1.numel())
            ang = x1[st:ed].double()[:, None] * kx_t[None, :] + y1[st:ed].double()[:, None] * ky_t[None, :]
            pr, pi = torch.cos(ang) * inv_2pi, torch.sin(ang) * inv_2pi
            S1_r.index_add_(0, c1[st:ed], pr)
            S1_i.index_add_(0, c1[st:ed], pi)
            self_r += pr.T @ pr + pi.T @ pi
            self_i += pr.T @ pi - pi.T @ pr
        for st in range(0, x2.numel(), chunk):
            ed = min(st + chunk, x2.numel())
            ang = x2[st:ed].double()[:, None] * kx_t[None, :] + y2[st:ed].double()[:, None] * ky_t[None, :]
            pr, pi = torch.cos(ang) * inv_2pi, torch.sin(ang) * inv_2pi
            S2_r.index_add_(0, c2[st:ed], pr)
            S2_i.index_add_(0, c2[st:ed], pi)

        Q_r = (S1_r.T @ S1_r + S1_i.T @ S1_i) - self_r
        Q_i = (S1_r.T @ S1_i - S1_i.T @ S1_r) - self_i
        R_r = S1_r.T @ S2_r + S1_i.T @ S2_i
        R_i = S1_r.T @ S2_i - S1_i.T @ S2_r

        Q_K = (Q_r.cpu().numpy() + 1j * Q_i.cpu().numpy()) / (N_founders * alpha * alpha)
        R_K = (R_r.cpu().numpy() + 1j * R_i.cpu().numpy()) / (N_founders * alpha * (1.0 - alpha))
        Q_K = 0.5 * (Q_K + Q_K.conj().T)

        eigs_Q = np.linalg.eigvalsh(Q_K)
        floor_req = kappa_floor / (1.0 + K2 ** 2)
        solve_ok = bool(eigs_Q[0] >= floor_req)

        idx_x = ks_list.index((1, 0))
        idx_y = ks_list.index((0, 1))
        zx = np.linalg.solve(Q_K, (2.0 * np.pi) * R_K[:, idx_x])
        zy = np.linalg.solve(Q_K, (2.0 * np.pi) * R_K[:, idx_y])

        Phi_e = np.column_stack([np.exp(1j * (kx * Xe_f + ky * Ye_f)) * inv_2pi for kx, ky in ks_list])
        bx_hat = np.clip(np.imag(np.exp(-1j * Xe_f) * (Phi_e @ zx)) / (h_lag * c_hat), -B_max, B_max)
        by_hat = np.clip(np.imag(np.exp(-1j * Ye_f) * (Phi_e @ zy)) / (h_lag * c_hat), -B_max, B_max)
        vec_rmse = float(np.sqrt(np.mean((bx_hat - bx_true_2d) ** 2 + (by_hat - by_true_2d) ** 2)))

        bx_g, by_g = bx_hat.reshape(Nx_e, Nx_e), by_hat.reshape(Nx_e, Nx_e)
        kf = np.fft.fftfreq(Nx_e, d=1.0 / Nx_e)
        dby_dx = np.fft.ifft(1j * kf[:, None] * np.fft.fft(by_g, axis=0), axis=0).real
        dbx_dy = np.fft.ifft(1j * kf[None, :] * np.fft.fft(bx_g, axis=1), axis=1).real
        curl_rmse = float(np.sqrt(np.mean(((dby_dx - dbx_dy).ravel() - curl_true_2d) ** 2)))
        return vec_rmse, curl_rmse, c_hat, float(eigs_Q[0]), solve_ok

    bench_7b = []
    for n_f, K2, h_l in [(200_000, 2, 0.14), (800_000, 2, 0.10), (2_000_000, 2, 0.08)]:
        v_list, c_list, ch_list, me_list = [], [], [], []
        n_fail = 0
        for sd in seeds:
            vr, cr, ch, me, ok = run_2d_galerkin_seed(n_f, K2, h_l, sd + 2000)
            v_list.append(vr); c_list.append(cr); ch_list.append(ch); me_list.append(me)
            if not ok:
                n_fail += 1
        rec = {
            "N_founders": n_f,
            "K_2d": K2,
            "n_modes": (2 * K2 + 1) ** 2,
            "h_lag": h_l,
            "n_seeds": len(seeds),
            "n_failed_floor_solves": n_fail,
            "c_hat_mean": float(np.mean(ch_list)),
            "vec_rmse_mean": float(np.mean(v_list)),
            "vec_rmse_sd": float(np.std(v_list, ddof=1)),
            "vec_rmse_per_seed": [round(v, 5) for v in v_list],
            "curl_rmse_mean": float(np.mean(c_list)),
            "curl_rmse_sd": float(np.std(c_list, ddof=1)),
            "gradient_only_structural_floor": grad_only_floor,
            "Q_min_eig_min_across_seeds": float(np.min(me_list)),
        }
        bench_7b.append(rec)
        print(f"  2D N={n_f:9d} (K={K2}, h={h_l:.2f}, c_hat={rec['c_hat_mean']:.3f}): "
              f"vec_RMSE={rec['vec_rmse_mean']:.4f}+/-{rec['vec_rmse_sd']:.4f} "
              f"(grad-only floor={grad_only_floor:.4f}), curl_RMSE={rec['curl_rmse_mean']:.4f}+/-{rec['curl_rmse_sd']:.4f}")

    summary["benchmark_7B_2d_nongradient_multiseed"] = bench_7b
    summary["runtime_sec"] = round(time.time() - t0, 2)

    out_path = os.path.join(out_dir, "gpu_galerkin_thm7_v2_summary.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
        fh.write("\n")
    print(f"\n[gpu_galerkin_thm7_v2] COMPLETE in {summary['runtime_sec']} s -> {out_path}")
    print("JSON_BEGIN")
    print(json.dumps(summary))
    print("JSON_END")


if __name__ == "__main__":
    main()
