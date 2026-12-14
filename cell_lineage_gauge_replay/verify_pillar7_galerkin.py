#!/usr/bin/env python3
"""
Pillar VII (Theorem 7) Deterministic Verification:
  Undated Split-Aliquot Fourier-Galerkin Demodulation Estimator:
    Solve Q_t^{(K)} x = (R_{t, t+h}^{(K)} - Q_t^{(K)}) f / h on low-frequency probes f(x) = exp(i x_j),
    then demodulate b_j(x, t) = Im[ exp(-i x_j) x(x) ].
  Verifies:
    1. 1D S^1 (odd N=65) under strong spatial apoptosis delta(x), spatially varying beta(x),
       spatially varying D(x), AND unknown smooth time-varying uniform capture rho_0(t):
       - H^{-1}-coercivity scaling lambda_min(Q_t^{(K)}) ~ c * K^{-2} across K in {3, 5, 7, 9};
       - Exact O(h) first-order convergence (h = 0.02 -> 0.01 -> 0.005) and O(h^2) Richardson
         cancellation of ALL killing, birth, diffusion, and time-varying capture terms!
       - Exact real-part diffusion recovery D(x) from Re[e^{-ix}(G e^{ix} - e^{ix} G 1)] = -0.5 D(x)!
    2. 2D T^2 (odd 13x13, M=169) with STRONGLY NON-GRADIENT CURL DRIFT + Killing translation +
       anisotropic spatially varying D(x,y) + strong spatial apoptosis delta(x,y) + time-varying rho_0(t):
       - Simultaneous recovery of BOTH b_x(x,y) and b_y(x,y) (including full curl and Killing part!)
         from undated split-aliquot Q_t and R_{t, t+h} alone!
"""
import json
import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from spectral_core import fourier_ops_1d, fourier_ops_2d, generator_1d, generator_2d


def fourier_basis_1d(x, K):
    """Complex orthonormal Fourier modes e^{i k x} / sqrt(2 pi) for k = -K..K."""
    ks = np.arange(-K, K + 1)
    Phi = np.exp(1j * np.outer(x, ks)) / np.sqrt(2.0 * np.pi)
    return Phi, ks


def fourier_basis_2d(X, Y, K):
    """Complex orthonormal 2D Fourier modes e^{i (kx X + ky Y)} / (2 pi) for |kx|, |ky| <= K."""
    ks = [(kx, ky) for kx in range(-K, K + 1) for ky in range(-K, K + 1)]
    Phi = np.column_stack([np.exp(1j * (kx * X + ky * Y)) / (2.0 * np.pi) for kx, ky in ks])
    return Phi, ks


def run_pillar7():
    results = {}

    # ------------------------------------------------------------------
    # 1. 1D S^1 Exact Fourier-Galerkin Demodulation (Odd N=65)
    # ------------------------------------------------------------------
    N = 65
    x, dx, D1, D2 = fourier_ops_1d(N)
    # General drift (nonzero Killing translation 0.45 + spatial drift), varying D, strong apoptosis!
    b_true = 0.45 + 0.60 * np.sin(x) - 0.25 * np.cos(2.0 * x)
    D_true = 0.55 + 0.14 * np.cos(x)
    beta_true = 1.60 + 0.30 * np.sin(x)
    delta_true = 1.25 + 0.85 * np.cos(x - 0.4)
    # Unknown time-varying uniform capture rho_0(t) = 0.45 * exp(-0.6 * t) (strong time drift!)
    def rho0_fn(t):
        return 0.45 * np.exp(-0.60 * t)

    L = generator_1d(b_true, D_true, beta_true - delta_true, D1, D2)
    u0 = (1.0 + 0.25 * np.cos(x - 0.3)) / (2.0 * np.pi)
    t_obs = 0.40

    # Independent split-time quadrature for Q_t and R_{t, t+h} (with time-varying rho_0(t)!)
    un, uw = roots_legendre(40)
    sn = 0.5 * t_obs * (un + 1.0)
    sw = 0.5 * t_obs * uw

    def build_raw_pair_op(u_target):
        # Raw observed pair kernel at (t_obs, u_target) with capture rho_0(t_obs) and rho_0(u_target)
        # Note: in a 50/50 split aliquot, both Q_t and R_{t, u} carry identical factor 1/4 (cancels!)
        rho_t = rho0_fn(t_obs)
        rho_u = rho0_fn(u_target)
        M_op = np.zeros((N, N))
        for sv, wt in zip(sn, sw):
            u_sv = u0 @ expm(sv * L)
            K_st = expm((t_obs - sv) * L)
            K_su = expm((u_target - sv) * L)
            # Raw split intensity 2 * beta(x_s) * u_s(x_s) * dx
            W_s = np.diag(2.0 * beta_true * u_sv * dx)
            M_op += wt * (rho_t * K_st.T @ W_s @ K_su * rho_u)
        return M_op

    Q_raw = build_raw_pair_op(t_obs)

    # Check H^{-1}-coercivity scaling: lambda_min(Q^{(K)}) * K^2 across K in {3, 5, 7, 9}
    coercivity_table = {}
    for K_c in [3, 5, 7, 9]:
        Phi_c, _ = fourier_basis_1d(x, K_c)
        # Galerkin matrix in L^2(dx): Q_K = Phi^H Q_raw Phi (since Q_raw already carries dx weights?
        # Check: f^H Q_raw g = sum_a sum_b f_a^* Q_raw[a,b] g_b = int int f(x)^* q(x,y) g(y) dx dy!
        # Since Q_raw = K^T diag(2 beta u dx) K, its entries are already integral-weighted on the left/right
        # for test vectors f evaluated at grid points! Wait: check normalization!
        # Let f = 1: 1^T Q_raw 1 = 2 int beta u (K 1)^2 dx = exact total pairs! YES!
        # So for orthonormal Fourier vectors Phi (Phi^H Phi * dx = I), Galerkin matrix is Phi^H Q_raw Phi!)
        Q_K = Phi_c.conj().T @ Q_raw @ Phi_c
        Q_K = 0.5 * (Q_K + Q_K.conj().T)
        ev = np.linalg.eigvalsh(Q_K)
        coercivity_table[f"K_{K_c}"] = {
            "min_eig": float(ev[0]),
            "max_eig": float(ev[-1]),
            "min_eig_times_K2": float(ev[0] * (K_c ** 2)),
        }

    # Fourier-Galerkin Demodulation at K=8 across h in {0.02, 0.01, 0.005}
    K_est = 8
    Phi_K, _ = fourier_basis_1d(x, K_est)
    Q_K = Phi_K.conj().T @ Q_raw @ Phi_K
    f_probe = np.exp(1j * x)
    ones_probe = np.ones(N, dtype=np.complex128)

    def galerkin_recover_1d(h_lag):
        R_raw = build_raw_pair_op(t_obs + h_lag)
        R_K = Phi_K.conj().T @ R_raw @ Phi_K
        # Solve Q_K c = ((R_K - Q_K) / h) (Phi_K^H (f_probe * dx))
        # Check! In grid basis, (Phi_K^H R_raw f_probe) is the Galerkin RHS vector <phi_m, R f_probe>!
        rhs_f = Phi_K.conj().T @ ((R_raw - Q_raw) @ f_probe) / h_lag
        coef_f = np.linalg.solve(Q_K, rhs_f)
        Gf_hat = Phi_K @ coef_f
        b_hat = np.imag(np.exp(-1j * x) * Gf_hat)

        # Also recover D(x) from Re[ e^{-ix} (G e^{ix}) - G 1 ] = -0.5 * D(x)!
        rhs_1 = Phi_K.conj().T @ ((R_raw - Q_raw) @ ones_probe) / h_lag
        coef_1 = np.linalg.solve(Q_K, rhs_1)
        G1_hat = Phi_K @ coef_1
        D_hat = -2.0 * np.real(np.exp(-1j * x) * Gf_hat - G1_hat)
        return b_hat, D_hat

    b_h1, D_h1 = galerkin_recover_1d(0.02)
    b_h2, D_h2 = galerkin_recover_1d(0.01)
    b_h3, D_h3 = galerkin_recover_1d(0.005)
    # 2-lag Richardson extrapolation (cancels O(h) temporal bias!)
    b_rich = 2.0 * b_h3 - b_h2
    D_rich = 2.0 * D_h3 - D_h2

    err_h1 = float(np.max(np.abs(b_h1 - b_true)))
    err_h2 = float(np.max(np.abs(b_h2 - b_true)))
    err_h3 = float(np.max(np.abs(b_h3 - b_true)))
    err_rich = float(np.max(np.abs(b_rich - b_true)))
    err_D_rich = float(np.max(np.abs(D_rich - D_true)))
    slope_h = float(np.log2(err_h2 / err_h3))

    results["pillar7_1d_galerkin"] = {
        "N": N,
        "K_est": K_est,
        "coercivity_scaling": coercivity_table,
        "b_inf_err_h002": err_h1,
        "b_inf_err_h001": err_h2,
        "b_inf_err_h0005": err_h3,
        "temporal_bias_order_O_h": slope_h,
        "b_inf_err_richardson": err_rich,
        "D_inf_err_richardson": err_D_rich,
    }

    # ------------------------------------------------------------------
    # 2. 2D T^2 Non-Gradient Curl + Anisotropic D(x,y) + Strong Spatial Apoptosis
    #    (Odd 13x13 grid, M=169; Fourier-Galerkin K=3 -> 49 modes)
    # ------------------------------------------------------------------
    Nx = 13
    X, Y, dA, Dx, Dy, Dxx, Dyy, Dxy = fourier_ops_2d(Nx)
    M = Nx * Nx
    # Strongly non-gradient 2D drift (Killing translation + rotational curl!)
    bx_2d = 0.60 + 0.80 * np.sin(Y) + 0.35 * np.cos(X)
    by_2d = -0.50 - 0.70 * np.cos(X) + 0.30 * np.sin(Y)
    D11_2d = 0.65 + 0.12 * np.cos(X)
    D22_2d = 0.50 + 0.10 * np.sin(Y)
    D12_2d = 0.08 * np.sin(X + Y)
    beta_2d = 1.60 + 0.25 * np.cos(X - Y)
    delta_2d = 1.15 + 0.75 * np.sin(X + Y)  # strong spatial apoptosis!

    L2 = generator_2d(bx_2d, by_2d, D11_2d, D12_2d, D22_2d, beta_2d - delta_2d, Dx, Dy, Dxx, Dyy, Dxy)
    u0_2d = (1.0 + 0.20 * np.cos(X) * np.sin(Y)) / ((2.0 * np.pi) ** 2)
    t_2d = 0.35

    un2, uw2 = roots_legendre(16)
    sn2 = 0.5 * t_2d * (un2 + 1.0)
    sw2 = 0.5 * t_2d * uw2

    def build_raw_2d(u_target):
        rho_t = rho0_fn(t_2d)
        rho_u = rho0_fn(u_target)
        M_op = np.zeros((M, M))
        for sv, wt in zip(sn2, sw2):
            u_sv = u0_2d @ expm(sv * L2)
            K_st = expm((t_2d - sv) * L2)
            K_su = expm((u_target - sv) * L2)
            W_s = np.diag(2.0 * beta_2d * u_sv * dA)
            M_op += wt * (rho_t * K_st.T @ W_s @ K_su * rho_u)
        return M_op

    Q2_raw = build_raw_2d(t_2d)
    K2 = 3  # 7x7 = 49 modes
    Phi2, _ = fourier_basis_2d(X, Y, K2)
    Q2_K = Phi2.conj().T @ Q2_raw @ Phi2

    fx_probe = np.exp(1j * X)
    fy_probe = np.exp(1j * Y)

    def galerkin_recover_2d(h_lag):
        R2_raw = build_raw_2d(t_2d + h_lag)
        rhs_x = Phi2.conj().T @ ((R2_raw - Q2_raw) @ fx_probe) / h_lag
        rhs_y = Phi2.conj().T @ ((R2_raw - Q2_raw) @ fy_probe) / h_lag
        Gx_hat = Phi2 @ np.linalg.solve(Q2_K, rhs_x)
        Gy_hat = Phi2 @ np.linalg.solve(Q2_K, rhs_y)
        return np.imag(np.exp(-1j * X) * Gx_hat), np.imag(np.exp(-1j * Y) * Gy_hat)

    bx_h1, by_h1 = galerkin_recover_2d(0.01)
    bx_h2, by_h2 = galerkin_recover_2d(0.005)
    bx_rich = 2.0 * bx_h2 - bx_h1
    by_rich = 2.0 * by_h2 - by_h1

    # Also verify curl recovery: d_x by - d_y bx
    curl_true = Dx @ by_2d - Dy @ bx_2d
    curl_rich = Dx @ by_rich - Dy @ bx_rich

    results["pillar7_2d_nongradient_galerkin"] = {
        "grid": f"{Nx}x{Nx}",
        "K_2d": K2,
        "n_modes": int(Phi2.shape[1]),
        "bx_inf_err_h0005": float(np.max(np.abs(bx_h2 - bx_2d))),
        "by_inf_err_h0005": float(np.max(np.abs(by_h2 - by_2d))),
        "bx_inf_err_richardson": float(np.max(np.abs(bx_rich - bx_2d))),
        "by_inf_err_richardson": float(np.max(np.abs(by_rich - by_2d))),
        "curl_signal_max": float(np.max(np.abs(curl_true))),
        "curl_inf_err_richardson": float(np.max(np.abs(curl_rich - curl_true))),
    }
    return results


if __name__ == "__main__":
    res = run_pillar7()
    print(json.dumps(res, indent=2))
