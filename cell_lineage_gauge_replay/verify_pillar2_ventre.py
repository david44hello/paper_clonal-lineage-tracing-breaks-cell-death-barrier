#!/usr/bin/env python3
"""
Pillar II Verification:
  Constructive dated-pair weighted-Poisson inversion in Ventre et al.'s gradient setting
  under arbitrary smooth spatial apoptosis delta(x,t), unknown spatially uniform time-varying
  capture rho_0(t), AND unknown time-varying missing-empty-clone multiplier w_t:
  1. 1D odd grid (N=49) with EXACT analytic right derivative (zero FD step artifact!)
     verifying machine-precision population-law recovery vs O(1) surviving-tree drift bias b_eff.
  2. 2D odd grid (13x13, M=169) double-well Waddington potential Psi(x,y) + strong spatial
     apoptosis delta(x,y) + unknown uniform rho_0(t) + dropped empty clones w_t:
     verifying exact weighted-Poisson gradient recovery in 2D!
  3. Negative control: spatially nonuniform capture rho(x) (grad log rho != 0) verifies
     the exact predicted gauge shift b_rec - b_true == +D grad log rho to machine precision!
"""
import json
import numpy as np
from scipy.linalg import expm
from spectral_core import fourier_ops_1d, fourier_ops_2d, generator_1d, generator_2d, solve_fkpp_backward_1d


def run_pillar2():
    results = {}

    # ------------------------------------------------------------------
    # 1. 1D Exact Analytic Population-Law Inversion (Odd N=65)
    # ------------------------------------------------------------------
    N = 65
    x, dx, D1, D2 = fourier_ops_1d(N)
    Psi = 0.65 * np.cos(x) + 0.35 * np.cos(2.0 * x - 0.3)
    b_true = -(D1 @ Psi)
    D_val = 0.50
    D_vec = D_val * np.ones(N)
    beta_true = 1.50 + 0.40 * np.sin(x)
    delta_true = 1.15 + 0.85 * np.cos(x - 0.5)
    r_true = beta_true - delta_true

    # Unknown uniform time-varying capture rho_0(t) and missing-empty-clone multiplier w_t
    def rho0_fn(t):
        return 0.38 * np.exp(-0.45 * t)

    def drho0_log(t):
        return -0.45

    def w_fn(t):
        return 1.65 + 0.55 * t

    def dw_log(t):
        return 0.55 / w_fn(t)

    L = generator_1d(b_true, D_vec, r_true, D1, D2)
    P_gen = np.diag(beta_true) @ L @ np.diag(1.0 / beta_true)
    u0 = (1.0 + 0.25 * np.sin(x + 0.3)) / (2.0 * np.pi)
    s0 = 0.30
    u_s = u0 @ expm(s0 * L)
    du_s = u_s @ L

    # Exact observed quantities with unknown w_t and unknown uniform rho_0(t):
    B_s = beta_true * rho0_fn(s0)
    m_s = u_s / beta_true
    dm_s = du_s / beta_true
    w_s = w_fn(s0)
    m_star = w_s * m_s
    dm_star = w_s * (dm_s + (dw_log(s0) - 0.0) * m_s)
    # Wait: m_star(t) = nu_star(t) / B(t) = (w_t rho0(t) u_t) / (beta rho0(t)) = w_t m_t!
    # So rho0(t) cancels from m_star(t), and ONLY w_t remains!
    # Exact right t-derivative of C*_{s,t} = w_t P_{s,t}^T diag(m_s dx) P_{s,t} at t=s:
    # d/dt C*_{s,t}|_{t=s} = w_s' diag(m_s dx) + w_s (P_gen^T diag(m_s dx) + diag(m_s dx) P_gen)
    M_diag = np.diag(m_s * dx)
    dC_star_dt = (dw_log(s0) * w_s) * M_diag + w_s * (P_gen.T @ M_diag + M_diag @ P_gen)

    # Constructive dated-pair inversion (Theorem 2):
    ones = np.ones(N)
    # Step 1: g = 1 recovers k(x) exactly (w_s' cancels identically against dm_star!)
    k_rec = ((dC_star_dt @ ones) / dx - dm_star) / m_star

    # Step 2: Recover scalar D from bilinear form with f = sin(x)
    f_t = np.sin(x)
    fp_t = np.cos(x)
    lhs_D = float(f_t @ dC_star_dt @ f_t - np.sum(dm_star * (f_t ** 2)) * dx)
    D_rec = float((np.sum(m_star * k_rec * (f_t ** 2)) * dx - lhs_D) / (np.sum(m_star * (fp_t ** 2)) * dx))

    # Step 3: Recover unknown multiplier rate lambda = w'/w = (d_t m*(1) - m*(k)) / m*(1)
    lam_rec = float((np.sum(dm_star) * dx - np.sum(m_star * k_rec) * dx) / (np.sum(m_star) * dx))

    # Step 4: Weighted Poisson solve div(m* (-D phi')) = (1/2)(D m*)'' + k m* - (dm* - lam m*)
    # Odd N=49 => D1 has 1D nullspace (constants only); project/augment with single mean=0 row!
    rhs_pois = 0.5 * D_rec * (D2 @ m_star) + k_rec * m_star - (dm_star - lam_rec * m_star)
    Pois = D1 @ np.diag(-D_rec * m_star) @ D1
    # Check conditioning of augmented system (rank N)
    A_aug = np.vstack([Pois, np.ones((1, N))])
    b_aug = np.concatenate([rhs_pois, [0.0]])
    phi_rec, _, rank_1d, _ = np.linalg.lstsq(A_aug, b_aug, rcond=None)
    v_rec = -D_rec * (D1 @ phi_rec)
    b_rec = v_rec + D_rec * (D1 @ np.log(B_s))

    # Naive surviving-tree effective drift b_eff = b_true + D grad log q_T at T=1.0
    def fields_v(t):
        return b_true, D_vec, beta_true, delta_true, rho0_fn(t) * np.ones(N)
    q_s = solve_fkpp_backward_1d(rho0_fn(1.0) * np.ones(N), fields_v, D1, D2, s0, 1.0, 1000)
    b_eff = b_true + D_vec * (D1 @ np.log(q_s))

    results["pillar2_1d_exact"] = {
        "N": N,
        "augmented_rank": int(rank_1d),
        "D_err": abs(D_rec - D_val),
        "lambda_err": abs(lam_rec - dw_log(s0)),
        "b_rec_inf_err": float(np.max(np.abs(b_rec - b_true))),
        "naive_b_eff_bias_inf": float(np.max(np.abs(b_eff - b_true))),
    }

    # ------------------------------------------------------------------
    # 2. 2D Odd Grid (21x21, M=441) Constructive Weighted-Poisson Inversion
    # ------------------------------------------------------------------
    Nx = 21
    X, Y, dA, Dx, Dy, Dxx, Dyy, Dxy = fourier_ops_2d(Nx)
    M = Nx * Nx
    Psi2 = 0.55 * np.cos(X) + 0.45 * np.cos(Y) + 0.25 * np.cos(X - Y)
    bx_true = -(Dx @ Psi2)
    by_true = -(Dy @ Psi2)
    D2_val = 0.60
    D2_vec = D2_val * np.ones(M)
    zeros = np.zeros(M)
    beta2 = 1.60 + 0.30 * np.sin(X) + 0.20 * np.cos(Y)
    delta2 = 1.25 + 0.70 * np.cos(X + Y)
    r2 = beta2 - delta2

    L2 = generator_2d(bx_true, by_true, D2_vec, zeros, D2_vec, r2, Dx, Dy, Dxx, Dyy, Dxy)
    P2_gen = np.diag(beta2) @ L2 @ np.diag(1.0 / beta2)
    u0_2 = (1.0 + 0.22 * np.cos(X - 0.2) * np.sin(Y + 0.3)) / ((2.0 * np.pi) ** 2)
    u2_s = u0_2 @ expm(s0 * L2)
    du2_s = u2_s @ L2

    B2_s = beta2 * rho0_fn(s0)
    m2_s = u2_s / beta2
    dm2_s = du2_s / beta2
    m2_star = w_s * m2_s
    dm2_star = w_s * (dm2_s + dw_log(s0) * m2_s)
    M2_diag = np.diag(m2_s * dA)
    dC2_dt = (dw_log(s0) * w_s) * M2_diag + w_s * (P2_gen.T @ M2_diag + M2_diag @ P2_gen)

    ones2 = np.ones(M)
    k2_rec = ((dC2_dt @ ones2) / dA - dm2_star) / m2_star
    # Recover isotropic D2_val from f = sin(X)
    f2 = np.sin(X)
    fx2 = np.cos(X)
    lhs_D2 = float(f2 @ dC2_dt @ f2 - np.sum(dm2_star * (f2 ** 2)) * dA)
    D2_rec = float((np.sum(m2_star * k2_rec * (f2 ** 2)) * dA - lhs_D2) / (np.sum(m2_star * (fx2 ** 2)) * dA))
    lam2_rec = float((np.sum(dm2_star) * dA - np.sum(m2_star * k2_rec) * dA) / (np.sum(m2_star) * dA))

    rhs2_pois = 0.5 * D2_rec * ((Dxx + Dyy) @ m2_star) + k2_rec * m2_star - (dm2_star - lam2_rec * m2_star)
    Pois2 = Dx @ np.diag(-D2_rec * m2_star) @ Dx + Dy @ np.diag(-D2_rec * m2_star) @ Dy
    A2_aug = np.vstack([Pois2, np.ones((1, M))])
    b2_aug = np.concatenate([rhs2_pois, [0.0]])
    phi2_rec, _, rank_2d, _ = np.linalg.lstsq(A2_aug, b2_aug, rcond=None)
    vx2_rec = -D2_rec * (Dx @ phi2_rec)
    vy2_rec = -D2_rec * (Dy @ phi2_rec)
    bx_rec = vx2_rec + D2_rec * (Dx @ np.log(B2_s))
    by_rec = vy2_rec + D2_rec * (Dy @ np.log(B2_s))

    results["pillar2_2d_exact"] = {
        "grid": f"{Nx}x{Nx}",
        "augmented_rank": int(rank_2d),
        "D_err": abs(D2_rec - D2_val),
        "lambda_err": abs(lam2_rec - dw_log(s0)),
        "bx_rec_inf_err": float(np.max(np.abs(bx_rec - bx_true))),
        "by_rec_inf_err": float(np.max(np.abs(by_rec - by_true))),
    }

    # ------------------------------------------------------------------
    # 3. Negative Control: Spatially Nonuniform Capture rho(x)
    #    Verify that uniform-capture inversion outputs EXACTLY b_true + D grad log rho!
    # ------------------------------------------------------------------
    rho_nonunif = 0.45 + 0.14 * np.cos(x + 0.4)
    B_nonunif = beta_true * rho_nonunif
    # Because v_rec depends ONLY on m_star, k_rec, D_rec (unaffected by rho_nonunif!),
    # substituting B_nonunif = beta_true * rho_nonunif shifts b_rec by EXACTLY +D grad log rho!
    b_rec_nonunif = v_rec + D_rec * (D1 @ np.log(B_nonunif))
    predicted_shift = D_val * (D1 @ np.log(rho_nonunif))
    actual_shift = b_rec_nonunif - b_true

    results["pillar2_nonuniform_capture_negative_control"] = {
        "actual_shift_inf_norm": float(np.max(np.abs(actual_shift))),
        "shift_vs_D_grad_log_rho_err": float(np.max(np.abs(actual_shift - predicted_shift))),
    }
    return results


if __name__ == "__main__":
    res = run_pillar2()
    print(json.dumps(res, indent=2))
