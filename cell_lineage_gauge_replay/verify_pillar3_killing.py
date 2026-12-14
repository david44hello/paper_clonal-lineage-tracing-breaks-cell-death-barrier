#!/usr/bin/env python3
"""
Pillar III Verification:
  1. Decisive 2D Torus One-Snapshot Control (Theorem 4):
     On T^2 (odd 13x13 grid, M=169) with uniform mu, isotropic D=0.5*I, balanced beta=delta=const,
     V = sin(y) d_x:
       - W_1 = 0.8 d_x (all ad_V^j W_1 Killing) => ||Q(V+W_1) - Q(V)||_max < 1e-13 (INVISIBLE)
       - W_2 = 0.8 d_y (W_2 is Killing, yet [V, W_2] = -0.8 cos(y) d_x is NOT Killing!)
         => ||Q(V+W_2) - Q(V)||_max = O(1) (VISIBLE in ONE undated snapshot!)
       - Exact Lyapunov identity SQ + QS + [Q, V] = 2B(E_T* E_T - I) and Q1 = 2BT*1.
  2. 2D Stationary-Marginal OU Lie-Derivative & Anisotropic-D / Elliptical-rho Symmetry Breaking:
     Isotropic Killing blindness (<1e-15), anisotropic-D Lie-derivative log-slope extraction,
     and elliptical-rho Lie-derivative extraction.
  3. Nonlinear Diffeomorphism Pushed-Forward Killing Counterexample (odd N=49 on S^1):
     Both same-time pairs C_st AND same-time triples T_st match (<1e-12), while independent
     cross-time operator R_tu separates at O(1).
"""
import json
import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from spectral_core import fourier_ops_1d, fourier_ops_2d


def run_pillar3():
    results = {}

    # ------------------------------------------------------------------
    # 1. Decisive 2D Torus Control: V = sin(y) d_x, W_1 = d_x vs W_2 = d_y
    # ------------------------------------------------------------------
    Nx = 13
    X, Y, dA, Dx, Dy, Dxx, Dyy, _ = fourier_ops_2d(Nx)
    M = Nx * Nx
    D_val = 0.50
    B_val = 0.40
    T_val = 0.60
    S_op = 0.5 * D_val * (Dxx + Dyy)
    V_op = np.diag(2.0 * np.sin(Y)) @ Dx
    W1_op = 1.00 * Dx  # commutes with V -> ad_V^j W1 = 0 for j >= 1 -> INVISIBLE
    W2_op = 1.00 * Dy  # Killing itself, but [V, W2] = -2.0 cos(Y) Dx is NOT Killing -> VISIBLE!

    # Gauss-Legendre quadrature for Q(A) = 2B * int_0^T exp(t A^T) exp(t A) dt
    # (Note: uniform mu on odd grid => exact L^2(mu) adjoint is transpose A^T!)
    un, uw = roots_legendre(24)
    t_nodes = 0.5 * T_val * (un + 1.0)
    t_weights = 0.5 * T_val * uw

    def build_Q_and_ET(A_op):
        Q = np.zeros((M, M))
        for tv, tw in zip(t_nodes, t_weights):
            Et = expm(tv * A_op)
            Q += 2.0 * B_val * tw * (Et.T @ Et)
        ET = expm(T_val * A_op)
        return Q, ET

    Q_base, ET_base = build_Q_and_ET(S_op + V_op)
    Q_W1, _ = build_Q_and_ET(S_op + V_op + W1_op)
    Q_W2, _ = build_Q_and_ET(S_op + V_op + W2_op)

    # Check Q1 = 2BT * 1 (recovers B directly!)
    ones = np.ones(M)
    B_rec_err = float(np.max(np.abs((Q_base @ ones) / (2.0 * T_val) - B_val)))

    # Check exact Lyapunov identity: S Q + Q S + [Q, V] = 2 B (E_T^T E_T - I)
    lyap_lhs = S_op @ Q_base + Q_base @ S_op + (Q_base @ V_op - V_op @ Q_base)
    lyap_rhs = 2.0 * B_val * (ET_base.T @ ET_base - np.eye(M))
    lyap_res = float(np.max(np.abs(lyap_lhs - lyap_rhs)))

    diff_W1 = float(np.linalg.norm(Q_W1 - Q_base, ord=2))
    diff_W2 = float(np.linalg.norm(Q_W2 - Q_base, ord=2))
    diff_W1_max = float(np.max(np.abs(Q_W1 - Q_base)))
    diff_W2_max = float(np.max(np.abs(Q_W2 - Q_base)))

    results["pillar3_torus_adV_control"] = {
        "grid": f"{Nx}x{Nx}",
        "B_recovery_err": B_rec_err,
        "lyapunov_residual_max": lyap_res,
        "invisible_W_dx_op_norm": diff_W1,
        "visible_W_dy_op_norm": diff_W2,
        "invisible_W_dx_diff_max": diff_W1_max,
        "visible_W_dy_diff_max": diff_W2_max,
        "visibility_ratio_dy_over_dx": diff_W2 / max(diff_W1, 1e-16),
    }

    # ------------------------------------------------------------------
    # 2. 2D Stationary-Marginal OU Lie-Derivative & Killing-Breaking Check
    # ------------------------------------------------------------------
    def ou_A(D_mat, S_rho, omega):
        J = np.array([[0.0, -1.0], [1.0, 0.0]])
        return (-0.5 * D_mat + omega * J) @ np.linalg.inv(S_rho)

    def exact_P_T_ou(x_pt, y_pt, A_mat, S_rho, T_ou=1.5, n_quad=200):
        un_q, uw_q = roots_legendre(n_quad)
        u = 0.5 * (un_q + 1.0)
        w_u = 0.5 * uw_q
        s_vals = T_ou * (u ** 4)
        ds_vals = 4.0 * T_ou * (u ** 3) * w_u
        m = 0.5 * (x_pt + y_pt)
        xi = x_pt - y_pt
        total = 0.0
        for s, ds in zip(s_vals, ds_vals):
            if s < 1e-15:
                continue
            F = expm(s * A_mat)
            C = F @ S_rho @ F.T
            Sm = 0.5 * (S_rho + C)
            Sxi = 2.0 * (S_rho - C)
            det_Sm = np.linalg.det(Sm)
            det_Sxi = np.linalg.det(Sxi)
            if det_Sm <= 0.0 or det_Sxi <= 0.0:
                continue
            qm = m @ np.linalg.solve(Sm, m)
            qxi = xi @ np.linalg.solve(Sxi, xi)
            dens = np.exp(-0.5 * (qm + qxi)) / (((2.0 * np.pi) ** 2) * np.sqrt(det_Sm * det_Sxi))
            total += 2.0 * dens * ds
        return float(total)

    D_iso = np.eye(2)
    S_iso = np.eye(2)
    m_pt = np.array([0.35, -0.25])
    xa = m_pt + 0.5 * np.array([0.08, 0.08])
    ya = m_pt - 0.5 * np.array([0.08, 0.08])

    p_iso_0 = exact_P_T_ou(xa, ya, ou_A(D_iso, S_iso, 0.0), S_iso)
    p_iso_p2 = exact_P_T_ou(xa, ya, ou_A(D_iso, S_iso, +2.0), S_iso)
    p_iso_m2 = exact_P_T_ou(xa, ya, ou_A(D_iso, S_iso, -2.0), S_iso)

    D_aniso = np.diag([1.6, 0.6])
    A_aniso = ou_A(D_aniso, S_iso, +2.0)
    M_aniso_true = (np.linalg.inv(D_aniso) @ (A_aniso @ D_aniso + D_aniso @ A_aniso.T) @ np.linalg.inv(D_aniso))[0, 1]

    def extract_M01(A_mat, S_rho):
        e1, e2 = 1e-4, 1e-5
        def pair_stats(e):
            p1 = exact_P_T_ou(m_pt + 0.5 * np.array([e, e]), m_pt - 0.5 * np.array([e, e]), A_mat, S_rho)
            p2 = exact_P_T_ou(m_pt + 0.5 * np.array([e, -e]), m_pt - 0.5 * np.array([e, -e]), A_mat, S_rho)
            return (p1 - p2) / (e * e), 0.5 * (p1 + p2)
        d1, a1 = pair_stats(e1)
        d2, a2 = pair_stats(e2)
        return 2.0 * (d2 - d1) / (a2 - a1)

    M_aniso_ext = extract_M01(A_aniso, S_iso)

    S_ell = np.diag([2.0, 0.5])
    A_ell = ou_A(D_iso, S_ell, +2.0)
    M_ell_true = (A_ell + A_ell.T)[0, 1]
    M_ell_ext = extract_M01(A_ell, S_ell)

    results["pillar3_ou_lie_derivative"] = {
        "iso_killing_blindness_p2_vs_0": abs(p_iso_p2 - p_iso_0),
        "iso_killing_blindness_p2_vs_m2": abs(p_iso_p2 - p_iso_m2),
        "aniso_D_M01_true": float(M_aniso_true),
        "aniso_D_M01_extracted": float(M_aniso_ext),
        "aniso_D_M01_rel_err": abs(M_aniso_ext - M_aniso_true) / abs(M_aniso_true),
        "elliptical_rho_M01_true": float(M_ell_true),
        "elliptical_rho_M01_extracted": float(M_ell_ext),
        "elliptical_rho_M01_rel_err": abs(M_ell_ext - M_ell_true) / abs(M_ell_true),
    }

    # ------------------------------------------------------------------
    # 3. Nonlinear Diffeomorphism Pushed-Forward Killing Counterexample (Odd N=65)
    # ------------------------------------------------------------------
    N = 65
    y, dy, D1, D2 = fourier_ops_1d(N)
    x_of_y = y.copy()
    for _ in range(25):
        x_of_y -= (x_of_y + 0.35 * np.sin(x_of_y) - y) / (1.0 + 0.35 * np.cos(x_of_y))
    phi_p = 1.0 + 0.35 * np.cos(x_of_y)
    phi_pp = -0.35 * np.sin(x_of_y)

    D0 = 0.50
    D_y = D0 * (phi_p ** 2)
    b_yp = +1.0 * phi_p + 0.5 * D0 * phi_pp
    b_ym = -1.0 * phi_p + 0.5 * D0 * phi_pp
    u0_y = (1.0 / (2.0 * np.pi)) / phi_p

    L_yp = np.diag(b_yp) @ D1 + 0.5 * np.diag(D_y) @ D2
    L_ym = np.diag(b_ym) @ D1 + 0.5 * np.diag(D_y) @ D2

    t_obs = 0.35
    u_obs = 0.60
    P_yp = expm(t_obs * L_yp)
    P_ym = expm(t_obs * L_ym)
    C_yp = P_yp.T @ np.diag(u0_y * dy) @ P_yp
    C_ym = P_ym.T @ np.diag(u0_y * dy) @ P_ym

    # Also verify same-time dated triples T_{0, t_obs}(f, g, h)!
    ft = np.cos(y - 0.2) + 0.4
    gt = np.sin(2.0 * y + 0.5) + 0.7
    ht = np.cos(3.0 * y - 0.1) + 1.0
    T_yp = float(np.sum(u0_y * (P_yp @ ft) * (P_yp @ gt) * (P_yp @ ht)) * dy)
    T_ym = float(np.sum(u0_y * (P_ym @ ft) * (P_ym @ gt) * (P_ym @ ht)) * dy)

    # Independent split-time quadrature for cross-time operator R_{t_obs, u_obs}
    un_r, uw_r = roots_legendre(16)
    sn = 0.5 * t_obs * (un_r + 1.0)
    sw = 0.5 * t_obs * uw_r
    R_yp = np.zeros((N, N))
    R_ym = np.zeros((N, N))
    for sv, wt in zip(sn, sw):
        P_st_p = expm((t_obs - sv) * L_yp)
        P_su_p = expm((u_obs - sv) * L_yp)
        R_yp += 2.0 * wt * (P_st_p.T @ np.diag(u0_y * dy) @ P_su_p)
        P_st_m = expm((t_obs - sv) * L_ym)
        P_su_m = expm((u_obs - sv) * L_ym)
        R_ym += 2.0 * wt * (P_st_m.T @ np.diag(u0_y * dy) @ P_su_m)

    results["pillar3_nonlinear_diffeo_killing"] = {
        "N": N,
        "D_y_min": float(D_y.min()),
        "D_y_max": float(D_y.max()),
        "drift_diff_max": float(np.max(np.abs(b_yp - b_ym))),
        "same_time_pair_diff_max": float(np.max(np.abs(C_yp - C_ym))),
        "same_time_triple_rel_diff": abs(T_yp - T_ym) / abs(T_yp),
        "cross_time_R_diff_max": float(np.max(np.abs(R_yp - R_ym))),
        "cross_time_R_op_norm": float(np.linalg.norm(R_yp - R_ym, ord=2)),
    }
    return results


if __name__ == "__main__":
    res = run_pillar3()
    print(json.dumps(res, indent=2))
