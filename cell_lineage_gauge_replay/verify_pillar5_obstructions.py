#!/usr/bin/env python3
"""
Pillar V Verification (Fundamental Obstructions):
  1. Discrete-Time Coordinate-Loop Obstruction (Theorem 6) on odd N=65 S^1:
     Smooth time-dependent diffeomorphism y = Phi_t(x) = x + eps * sin(2*pi*t/dt_grid) * sin(x)
     with Phi_0 = Phi_{dt} = Phi_{2*dt} = id alters between-grid drift b(y,t) and diffusion D(y,t)
     by O(1) while preserving ALL observed grid snapshots nu_{t_k}, dated grid-time pairs C_{t_a,t_b},
     and cross-time couplings R_{t_1,t_2} identically!
  2. Single-Lag 2*pi/Delta_t Killing Aliasing vs. Two Incommensurate Lags (Theorem 6) on T^2
     (odd 11x11 grid, M=121):
     Constant velocities omega_1 = (0.7, 0.3) and omega_2 = (0.7 + 2*pi/dt, 0.3) produce IDENTICAL
     Q_{t_1} and single-lag R_{t_1, t_1+dt} (<1e-13), while adding a second incommensurate lag
     dt_2 = dt / sqrt(2) breaks the alias cleanly at O(1)!
"""
import json
import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from spectral_core import fourier_ops_1d, fourier_ops_2d, generator_1d, propagate_rk4


def run_pillar5():
    results = {}

    # ------------------------------------------------------------------
    # 1. Discrete-Time Coordinate-Loop Obstruction (Odd N=65 on S^1)
    # ------------------------------------------------------------------
    N = 65
    x, dx, D1, D2 = fourier_ops_1d(N)
    dt_grid = 0.40
    t1, t2 = dt_grid, 2.0 * dt_grid
    eps = 0.28

    # Base model A (autonomous on S^1)
    b_A = 0.40 + 0.25 * np.cos(x)
    D_A = 0.55 * np.ones(N)
    beta_A = 1.40 + 0.25 * np.sin(x)
    delta_A = 0.90 + 0.20 * np.cos(x)
    rho_A = 0.45 * np.ones(N)

    def gen_A(t):
        return generator_1d(b_A, D_A, beta_A - delta_A, D1, D2)

    # Transformed model B pushed forward by Y_t = Phi_t(X_t) = X_t + eps * sin(2*pi*t/dt_grid) * sin(X_t)
    # By Ito's formula:
    #   b_B(y, t) = d_t Phi(x, t) + Phi_x(x, t) * b_A(x) + 0.5 * Phi_{xx}(x, t) * D_A(x)
    #   D_B(y, t) = (Phi_x(x, t))^2 * D_A(x)
    #   beta_B(y, t) = beta_A(x),  delta_B(y, t) = delta_A(x),  rho_B(y, t) = rho_A(x)
    # where x = Phi_t^{-1}(y)!
    def invert_phi(y_arr, t):
        s = eps * np.sin(2.0 * np.pi * t / dt_grid)
        xv = y_arr.copy()
        for _ in range(20):
            xv -= (xv + s * np.sin(xv) - y_arr) / (1.0 + s * np.cos(xv))
        return xv, s

    def fields_B(t):
        xv, s = invert_phi(x, t)
        st = eps * (2.0 * np.pi / dt_grid) * np.cos(2.0 * np.pi * t / dt_grid)
        phi_t = st * np.sin(xv)
        phi_x = 1.0 + s * np.cos(xv)
        phi_xx = -s * np.sin(xv)
        b_ax = 0.40 + 0.25 * np.cos(xv)
        D_ax = 0.55 * np.ones(N)
        beta_ax = 1.40 + 0.25 * np.sin(xv)
        delta_ax = 0.90 + 0.20 * np.cos(xv)
        b_B = phi_t + phi_x * b_ax + 0.5 * phi_xx * D_ax
        D_B = (phi_x ** 2) * D_ax
        return b_B, D_B, beta_ax, delta_ax, rho_A

    def gen_B(t):
        b_B, D_B, beta_B, delta_B, _ = fields_B(t)
        return generator_1d(b_B, D_B, beta_B - delta_B, D1, D2)

    # Check huge O(1) between-grid drift/diffusion difference at mid-interval t = dt_grid / 4 and t = 0^+
    b_B_mid, D_B_mid, *_ = fields_B(0.25 * dt_grid)
    b_B_t0, D_B_t0, *_ = fields_B(0.0)
    between_grid_drift_diff = float(np.max(np.abs(b_B_t0 - b_A)))
    between_grid_D_diff = float(np.max(np.abs(D_B_mid - D_A)))

    u0 = (1.0 + 0.28 * np.cos(x - 0.3)) / (2.0 * np.pi)
    K01_A = propagate_rk4(gen_A, N, 0.0, t1, 240)
    K12_A = propagate_rk4(gen_A, N, t1, t2, 240)
    K01_B = propagate_rk4(gen_B, N, 0.0, t1, 240)
    K12_B = propagate_rk4(gen_B, N, t1, t2, 240)

    nu1_A, nu1_B = rho_A * (u0 @ K01_A), rho_A * (u0 @ K01_B)
    nu2_A, nu2_B = rho_A * ((u0 @ K01_A) @ K12_A), rho_A * ((u0 @ K01_B) @ K12_B)
    u1_A, u1_B = u0 @ K01_A, u0 @ K01_B
    C12_A = np.diag(rho_A) @ K12_A.T @ np.diag(2.0 * beta_A * u1_A * dx) @ K12_A @ np.diag(rho_A)
    C12_B = np.diag(rho_A) @ K12_B.T @ np.diag(2.0 * beta_A * u1_B * dx) @ K12_B @ np.diag(rho_A)

    # Independent split-time quadrature for cross-time operator R_{t1, t2}
    un, uw = roots_legendre(12)
    sn = 0.5 * t1 * (un + 1.0)
    sw = 0.5 * t1 * uw
    R12_A = np.zeros((N, N))
    R12_B = np.zeros((N, N))
    for sv, wt in zip(sn, sw):
        K0s_A = propagate_rk4(gen_A, N, 0.0, sv, 60)
        Ks1_A = propagate_rk4(gen_A, N, sv, t1, 60)
        Ks2_A = Ks1_A @ K12_A
        us_A = u0 @ K0s_A
        R12_A += 2.0 * wt * (np.diag(rho_A) @ Ks1_A.T @ np.diag(beta_A * us_A * dx) @ Ks2_A @ np.diag(rho_A))

        K0s_B = propagate_rk4(gen_B, N, 0.0, sv, 60)
        Ks1_B = propagate_rk4(gen_B, N, sv, t1, 60)
        Ks2_B = Ks1_B @ K12_B
        _, _, betas_B, _, _ = fields_B(sv)
        us_B = u0 @ K0s_B
        R12_B += 2.0 * wt * (np.diag(rho_A) @ Ks1_B.T @ np.diag(betas_B * us_B * dx) @ Ks2_B @ np.diag(rho_A))

    results["pillar5_discrete_grid_loop"] = {
        "N": N,
        "between_grid_drift_diff_max": between_grid_drift_diff,
        "between_grid_D_diff_max": between_grid_D_diff,
        "grid_K01_err": float(np.max(np.abs(K01_A - K01_B))),
        "grid_nu1_err": float(np.max(np.abs(nu1_A - nu1_B))),
        "grid_nu2_err": float(np.max(np.abs(nu2_A - nu2_B))),
        "grid_C12_err": float(np.max(np.abs(C12_A - C12_B))),
        "grid_R12_indep_err": float(np.max(np.abs(R12_A - R12_B))),
    }

    # ------------------------------------------------------------------
    # 2. Single-Lag 2*pi/Delta_t Killing Aliasing vs Two Incommensurate Lags on T^2
    # ------------------------------------------------------------------
    Nx = 11
    X, Y, dA, Dx, Dy, Dxx, Dyy, _ = fourier_ops_2d(Nx)
    M = Nx * Nx
    D_val = 0.45
    S_op = 0.5 * D_val * (Dxx + Dyy)
    dt_lag1 = 0.50
    dt_lag2 = dt_lag1 / np.sqrt(2.0)  # incommensurate second lag!

    w1 = (0.70, 0.30)
    w2 = (0.70 + 2.0 * np.pi / dt_lag1, 0.30)  # exact single-lag alias!

    A1 = S_op + w1[0] * Dx + w1[1] * Dy
    A2 = S_op + w2[0] * Dx + w2[1] * Dy

    t_obs = 0.40
    un2, uw2 = roots_legendre(16)
    sn2 = 0.5 * t_obs * (un2 + 1.0)
    sw2 = 0.5 * t_obs * uw2

    def build_Q_and_R(A_op, lag):
        Q = np.zeros((M, M))
        R = np.zeros((M, M))
        for sv, wt in zip(sn2, sw2):
            Est = expm((t_obs - sv) * A_op)
            Esu = expm((t_obs + lag - sv) * A_op)
            Q += 2.0 * wt * (Est.T @ Est) * dA
            R += 2.0 * wt * (Est.T @ Esu) * dA
        return Q, R

    Q1, R1_lag1 = build_Q_and_R(A1, dt_lag1)
    Q2, R2_lag1 = build_Q_and_R(A2, dt_lag1)
    _, R1_lag2 = build_Q_and_R(A1, dt_lag2)
    _, R2_lag2 = build_Q_and_R(A2, dt_lag2)

    results["pillar5_single_lag_aliasing"] = {
        "grid": f"{Nx}x{Nx}",
        "velocity_alias_shift": 2.0 * np.pi / dt_lag1,
        "same_time_Q_diff_max": float(np.max(np.abs(Q1 - Q2))),
        "single_lag_R_diff_max": float(np.max(np.abs(R1_lag1 - R2_lag1))),
        "incommensurate_lag2_R_diff_max": float(np.max(np.abs(R1_lag2 - R2_lag2))),
    }
    return results


if __name__ == "__main__":
    res = run_pillar5()
    print(json.dumps(res, indent=2))
