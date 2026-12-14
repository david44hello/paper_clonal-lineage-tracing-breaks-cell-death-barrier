#!/usr/bin/env python3
"""
Pillar IV Verification (100% Non-Circular Independent Quadratures & Terminal-State Cherry Readout):
  1. Tree-Free Undated Cross-Time Positive-Kernel Inversion (Theorem 5) on odd N=33 S^1:
     - Constructs Q_t and R_{t,u} via INDEPENDENT split-time Gauss-Legendre quadrature (H_su computed directly).
     - Computes dR/du|_{u=t^+} via Richardson-extrapolated finite differences of separately propagated later legs
       (zero use of G_true!) to recover G = Q_t^{-1} dR/du non-circularly.
     - Computes dQ/dt INDEPENDENTLY via lag variable v = t - s:
         dQ/dt = 2 H_{0,t}^T W_0 H_{0,t} + 2 int_0^t H_v^T W'_{t-v} H_v dv,   W'_s = diag((u_s L) rho B dx)
       (zero use of boundary W_t!), then recovers B_t = diag(0.5*(dQ/dt - G_rec^T Q_t - Q_t G_rec)) / (nu_t dx)!
     - Ideal independence (zero-clonal-coupling) negative control: Q_indep = (nu_t dx) outer (nu_t dx) has rank 1!
  2. Gauge-Breaker #1: Destructive Capture-Removal Depletion (1 - p1) on nonlinear 1D spatial FKPP (odd N=49).
  3. Gauge-Breaker #2: Spatial Division-Coupled Mitotic Clock — EXACT Ordered-Cherry Terminal-State
     Radon-Nikodym Readout (Theorem 5, odd N=49):
     Computes full single-descendant backward propagators U_1(s,T), U_0(s,T), U'_0(s,T) on [T-h, T],
     forms exact terminal-state cherry density measures phi_z(h) = rho_T * ((2 beta_s u_s (U_1 1)) U_z),
     recovers a(x) = 2 beta_T(x)(1 - rho_T(x)) pointwise from TERMINAL states alone (unobserved split states!),
     and verifies exact O(h) vs O(h^2) scaling for j=1 vs j=2 threshold bits!
"""
import json
import numpy as np
from scipy.linalg import expm
from scipy.special import roots_legendre
from spectral_core import fourier_ops_1d, generator_1d, solve_fkpp_backward_1d


def run_pillar4():
    results = {}

    # ------------------------------------------------------------------
    # 1. 100% Non-Circular Positive-Kernel Inversion (Odd N=33)
    # ------------------------------------------------------------------
    N = 33
    x, dx, D1, D2 = fourier_ops_1d(N)
    b_vec = 1.30 + 0.35 * np.sin(x)
    D_vec = 0.60 + 0.12 * np.cos(x)
    beta_vec = 1.40 + 0.25 * np.cos(x - 0.3)
    delta_vec = 0.95 + 0.20 * np.sin(x + 0.4)
    rho_vec = 0.42 + 0.08 * np.cos(x + 0.2)
    B_vec = beta_vec * rho_vec

    L = generator_1d(b_vec, D_vec, beta_vec - delta_vec, D1, D2)
    G_true = np.diag(1.0 / rho_vec) @ L @ np.diag(rho_vec)
    u0 = (1.0 + 0.25 * np.cos(x - 0.5)) / (2.0 * np.pi)

    t_obs = 0.50
    u_obs = 0.65
    un, uw = roots_legendre(40)
    sn = 0.5 * t_obs * (un + 1.0)
    sw = 0.5 * t_obs * uw

    def build_R_at(u_target):
        R_mat = np.zeros((N, N))
        for sv, wt in zip(sn, sw):
            u_sv = u0 @ expm(sv * L)
            nu_sv = rho_vec * u_sv
            H_st = np.diag(1.0 / rho_vec) @ expm((t_obs - sv) * L) @ np.diag(rho_vec)
            # Independent propagation directly from sv to u_target
            H_su = np.diag(1.0 / rho_vec) @ expm((u_target - sv) * L) @ np.diag(rho_vec)
            W_s = np.diag(nu_sv * B_vec * dx)
            R_mat += 2.0 * wt * (H_st.T @ W_s @ H_su)
        return R_mat

    Q_t = build_R_at(t_obs)
    R_tu_indep = build_R_at(u_obs)

    # Non-circular dR/du|_{u=t^+} via Richardson-extrapolated forward finite difference on separately propagated legs!
    h1 = 2e-6
    h2 = 1e-6
    R_h1 = build_R_at(t_obs + h1)
    R_h2 = build_R_at(t_obs + h2)
    dR_h1 = (R_h1 - Q_t) / h1
    dR_h2 = (R_h2 - Q_t) / h2
    dR_du_rich = 2.0 * dR_h2 - dR_h1  # O(h^2) accurate, zero use of G_true!

    eigs_Q = np.linalg.eigvalsh(Q_t)
    H_tu_true = np.diag(1.0 / rho_vec) @ expm((u_obs - t_obs) * L) @ np.diag(rho_vec)
    H_tu_rec = np.linalg.solve(Q_t, R_tu_indep)
    G_rec = np.linalg.solve(Q_t, dR_du_rich)

    # Non-circular dQ/dt via lag variable v = t - s (NEVER touches boundary W_t!):
    #   Q_t = 2 int_0^t H_v^T W(t - v) H_v dv
    #   dQ/dt = 2 H_{0,t}^T W(0) H_{0,t} + 2 int_0^t H_v^T W'(t - v) H_v dv
    #   where W'(s) = diag((u_s L) * rho * B * dx)!
    H_0t = np.diag(1.0 / rho_vec) @ expm(t_obs * L) @ np.diag(rho_vec)
    W_0 = np.diag((rho_vec * u0) * B_vec * dx)
    dQ_dt_indep = 2.0 * (H_0t.T @ W_0 @ H_0t)
    vn = 0.5 * t_obs * (un + 1.0)
    vw = 0.5 * t_obs * uw
    for vv, wt in zip(vn, vw):
        sv = t_obs - vv
        du_sv = (u0 @ expm(sv * L)) @ L
        Wp_s = np.diag((rho_vec * du_sv) * B_vec * dx)
        H_v = np.diag(1.0 / rho_vec) @ expm(vv * L) @ np.diag(rho_vec)
        dQ_dt_indep += 2.0 * wt * (H_v.T @ Wp_s @ H_v)

    u_t = u0 @ expm(t_obs * L)
    nu_t = rho_vec * u_t
    W_t_rec = 0.5 * (dQ_dt_indep - G_rec.T @ Q_t - Q_t @ G_rec)
    B_rec = np.diag(W_t_rec) / (nu_t * dx)

    # Ideal independence (zero-clonal-coupling) negative control: Q_indep = (nu_t dx) outer (nu_t dx) has rank 1!
    nu_w = nu_t * dx
    Q_indep = np.outer(nu_w, nu_w)
    svals_indep = np.linalg.svd(Q_indep, compute_uv=False)
    rank_indep = int(np.sum(svals_indep > 1e-12 * svals_indep[0]))

    results["pillar4_positive_kernel"] = {
        "N": N,
        "Q_min_eig": float(eigs_Q[0]),
        "Q_max_eig": float(eigs_Q[-1]),
        "Q_cond": float(eigs_Q[-1] / eigs_Q[0]),
        "H_tu_indep_recovery_err": float(np.max(np.abs(H_tu_rec - H_tu_true))),
        "G_noncircular_richardson_err": float(np.max(np.abs(G_rec - G_true))),
        "B_noncircular_lag_lyapunov_err": float(np.max(np.abs(B_rec - B_vec))),
        "ideal_independence_control_rank": rank_indep,
        "ideal_independence_second_sv_ratio": float(svals_indep[1] / svals_indep[0]),
    }

    # ------------------------------------------------------------------
    # 2. Gauge-Breaker #1: Destructive Capture-Removal (1 - p1) on Nonlinear FKPP
    # ------------------------------------------------------------------
    N49 = 49
    x49, dx49, D1_49, D2_49 = fourier_ops_1d(N49)
    v49 = 0.70 + 0.45 * np.sin(x49)
    D49 = 0.60 + 0.22 * np.cos(x49)
    beta_A49 = 1.25 + 0.35 * np.cos(2.0 * x49)
    delta_A49 = 0.90 + 0.28 * np.sin(x49)
    c_sc = 2.50
    p_A = 0.25
    p_B = p_A / c_sc
    beta_B49 = c_sc * beta_A49
    delta_B49 = delta_A49 + (c_sc - 1.0) * beta_A49
    assert np.all(delta_B49 > 0.0)

    def fA49(t): return v49, D49, beta_A49, delta_A49, p_A * np.ones(N49)
    def fB49(t): return v49, D49, beta_B49, delta_B49, p_B * np.ones(N49)

    f_test1 = 0.40 + 0.40 * np.cos(x49 + 0.2)
    f_test2 = 0.30 + 0.50 * (np.sin(x49 - 0.4) ** 2)

    wA_f = solve_fkpp_backward_1d(p_A * (1.0 - f_test2), fA49, D1_49, D2_49, 0.0, 0.8, 1600)
    wA_0 = solve_fkpp_backward_1d(p_A * np.ones(N49), fA49, D1_49, D2_49, 0.0, 0.8, 1600)
    wB_f = solve_fkpp_backward_1d(p_B * (1.0 - f_test2), fB49, D1_49, D2_49, 0.0, 0.8, 1600)
    wB_0 = solve_fkpp_backward_1d(p_B * np.ones(N49), fB49, D1_49, D2_49, 0.0, 0.8, 1600)
    single_time_err = float(np.max(np.abs((1.0 - wA_f / wA_0) - (1.0 - wB_f / wB_0))))

    def two_time_gf(p1, p2, fn):
        w2_f = solve_fkpp_backward_1d(p2 * (1.0 - f_test2), fn, D1_49, D2_49, 0.4, 0.8, 800)
        w2_0 = solve_fkpp_backward_1d(p2 * np.ones(N49), fn, D1_49, D2_49, 0.4, 0.8, 800)
        in_f = p1 * (1.0 - f_test1) + (1.0 - p1) * w2_f
        in_0 = p1 * np.ones(N49) + (1.0 - p1) * w2_0
        wt_f = solve_fkpp_backward_1d(in_f, fn, D1_49, D2_49, 0.0, 0.4, 800)
        wt_0 = solve_fkpp_backward_1d(in_0, fn, D1_49, D2_49, 0.0, 0.4, 800)
        return 1.0 - wt_f / wt_0

    G2_A = two_time_gf(p_A, p_A, fA49)
    G2_B = two_time_gf(p_B, p_B, fB49)
    two_time_break = float(np.max(np.abs(G2_A - G2_B)))

    results["pillar4_destructive_removal_breaker"] = {
        "N": N49,
        "single_time_fkpp_invariance_err": single_time_err,
        "destructive_two_time_breaking_max": two_time_break,
    }

    # ------------------------------------------------------------------
    # 3. Gauge-Breaker #2: Ordered-Cherry Terminal-State Radon-Nikodym Readout (Theorem 5)
    #    Propagates FULL N49xN49 backward single-descendant operators U_1(s,T), U_0(s,T), U'_0(s,T)
    #    with terminal data diag(rho49), weights by ordered cherry split measure 2*beta_s*u_s*(U_1 1),
    #    and reads out TERMINAL-STATE densities phi_1(h), phi_0(h), phi'_0(h) without observing split states!
    # ------------------------------------------------------------------
    rho49 = 0.42 + 0.14 * np.cos(x49 - 0.3)
    B49 = beta_A49 * rho49
    L49 = generator_1d(v49, D49, beta_A49 - delta_A49, D1_49, D2_49)
    L49_no_r = generator_1d(v49, D49, -(beta_A49 + delta_A49), D1_49, D2_49)
    u0_49 = (1.0 + 0.25 * np.cos(x49 - 0.2)) / (2.0 * np.pi)
    T_end = 0.60

    def cherry_terminal_densities(h_len, n_steps=100):
        """
        Compute exact terminal-state ordered-cherry densities at split s = T_end - h_len:
          phi_1(x) = density of F(h; f) = 2 int beta_s u_s (U_1 1) (U_1 f) dx
          phi_0(x) = density of F_0(h; f) = 2 int beta_s u_s (U_1 1) (U_0 f) dx
          phi_p0(x) = density of F_1(h; f) = 2 int beta_s u_s (U_1 1) (U'_0 f) dx
        Notice U_z(s, T) satisfies -dU_z/dt = [L_no_r + 2 z beta (1 - q_T)] U_z, U_z(T,T) = diag(rho49)!
        """
        dt = h_len / n_steps
        q = rho49.copy()
        U1 = np.diag(rho49)
        U0 = np.diag(rho49)
        Up0 = np.zeros((N49, N49))
        for _ in range(n_steps):
            def rhs_ops(qv, u1m, u0m, up0m):
                dq = v49 * (D1_49 @ qv) + 0.5 * D49 * (D2_49 @ qv) + (beta_A49 - delta_A49) * qv - beta_A49 * (qv ** 2)
                A1 = L49_no_r + np.diag(2.0 * beta_A49 * (1.0 - qv))
                A0 = L49_no_r
                du1 = A1 @ u1m
                du0 = A0 @ u0m
                dup0 = A0 @ up0m + np.diag(2.0 * beta_A49 * (1.0 - qv)) @ u0m
                return dq, du1, du0, dup0
            k1 = rhs_ops(q, U1, U0, Up0)
            k2 = rhs_ops(q + 0.5*dt*k1[0], U1 + 0.5*dt*k1[1], U0 + 0.5*dt*k1[2], Up0 + 0.5*dt*k1[3])
            k3 = rhs_ops(q + 0.5*dt*k2[0], U1 + 0.5*dt*k2[1], U0 + 0.5*dt*k2[2], Up0 + 0.5*dt*k2[3])
            k4 = rhs_ops(q + dt*k3[0], U1 + dt*k3[1], U0 + dt*k3[2], Up0 + dt*k3[3])
            q += (dt/6.0)*(k1[0]+2*k2[0]+2*k3[0]+k4[0])
            U1 += (dt/6.0)*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
            U0 += (dt/6.0)*(k1[2]+2*k2[2]+2*k3[2]+k4[2])
            Up0 += (dt/6.0)*(k1[3]+2*k2[3]+2*k3[3]+k4[3])
        # Split-time density u_s at s = T_end - h_len
        u_s = u0_49 @ expm((T_end - h_len) * L49)
        u1_ones = U1 @ np.ones(N49)
        # Weight vector at split s: w_split(x_s) = 2 * beta_s(x_s) * u_s(x_s) * (U_1 1)(x_s)
        w_split = 2.0 * beta_A49 * u_s * u1_ones
        # Terminal-state densities (row vector w_split @ U_z gives exact terminal Radon-Nikodym density!)
        phi_1 = w_split @ U1
        phi_0 = w_split @ U0
        phi_p0 = w_split @ Up0
        return phi_1, phi_0, phi_p0

    # Pointwise terminal-state Radon-Nikodym recovery at h_probe = 1e-4
    h_small = 1e-4
    phi1_s, phi0_s, _ = cherry_terminal_densities(h_small, n_steps=40)
    # Radon-Nikodym derivative (phi_1 - phi_0) / (h * phi_1) -> a(x) = 2 * beta_T(x) * (1 - rho_T(x))!
    a_rec = (phi1_s - phi0_s) / (h_small * phi1_s)
    beta_rec_mitotic = B49 + 0.5 * a_rec
    rho_rec_mitotic = B49 / beta_rec_mitotic
    b_obs_G = v49 + D49 * (D1_49 @ np.log(rho49))
    b_rec_mitotic = b_obs_G - D49 * (D1_49 @ np.log(rho_rec_mitotic))

    # Scaling exponents for F_{>=1}(h; 1) / F(h; 1) (O(h)) vs F_{>=2}(h; 1) / F(h; 1) (O(h^2))
    p1_a_v, p0_a_v, pp0_a_v = cherry_terminal_densities(0.01, n_steps=60)
    p1_b_v, p0_b_v, pp0_b_v = cherry_terminal_densities(0.005, n_steps=60)
    j1_a = float(np.sum(p1_a_v - p0_a_v) / np.sum(p1_a_v))
    j1_b = float(np.sum(p1_b_v - p0_b_v) / np.sum(p1_b_v))
    j2_a = float(np.sum(p1_a_v - p0_a_v - pp0_a_v) / np.sum(p1_a_v))
    j2_b = float(np.sum(p1_b_v - p0_b_v - pp0_b_v) / np.sum(p1_b_v))

    results["pillar4_mitotic_clock_breaker"] = {
        "N": N49,
        "h_probe": h_small,
        "terminal_cherry_beta_max_err": float(np.max(np.abs(beta_rec_mitotic - beta_A49))),
        "terminal_cherry_rho_max_err": float(np.max(np.abs(rho_rec_mitotic - rho49))),
        "terminal_cherry_b_5field_max_err": float(np.max(np.abs(b_rec_mitotic - v49))),
        "j1_prob_h001": j1_a,
        "j1_scaling_exponent_O_h": float(np.log2(j1_a / j1_b)),
        "j2_prob_h001": j2_a,
        "j2_scaling_exponent_O_h2": float(np.log2(j2_a / j2_b)),
    }
    return results


if __name__ == "__main__":
    res = run_pillar4()
    print(json.dumps(res, indent=2))
