#!/usr/bin/env python3
"""
Pillar I Verification:
  1. 1D non-autonomous space-time capture gauge c(x,t) with c(0,x)=1 (common unit-mass founder law):
     verifies observed nu_t, B_t, dated pairs C_st, dated triples T_st, independently integrated
     cross-time operator R_tu, and nonlinear FKPP conditional generating functional G(x,T;f).
  2. 2D non-autonomous anisotropic-D(x,t) space-time capture gauge c(x,y,t) with c(0,x,y)=1:
     verifies nu_t, B_t, H_st, C_st, AND exact invariance of the magnetic curl 2-form
     Omega = d(D^{-1} b) = d_x(a_y) - d_y(a_x) (where a = D^{-1} b) to machine precision!
  3. 50-digit mpmath symbolic-numeric check of the exact 2D tensor gauge cancellation identity.
"""
import json
import numpy as np
import mpmath as mp
from scipy.special import roots_legendre
from spectral_core import (
    fourier_ops_1d, fourier_ops_2d, generator_1d, generator_2d,
    propagate_rk4, solve_fkpp_backward_1d
)


def run_pillar1():
    results = {}

    # ------------------------------------------------------------------
    # 1. 1D Non-Autonomous Space-Time Gauge with c(0, x) = 1 (Odd N=49)
    # ------------------------------------------------------------------
    N = 49
    x, dx, D1, D2 = fourier_ops_1d(N)

    def fields_1d_A(t):
        b = 0.35 * np.sin(x) + 0.20 * np.cos(x - 0.5 * t)
        D = 0.65 + 0.18 * np.cos(x)
        beta = 1.80 + 0.30 * np.sin(x + 0.4 * t)
        delta = 0.90 + 0.25 * np.cos(x - 0.3 * t)
        rho = 0.45 + 0.08 * np.sin(x + 0.2 * t)
        return b, D, beta, delta, rho

    def gauge_1d(t):
        # Strictly satisfies c(0, x) == 1 identically for common unit-mass founder law!
        s = np.sin(2.0 * t)
        s_t = 2.0 * np.cos(2.0 * t)
        phi = 0.22 * np.cos(x - 0.5 * t) + 0.08 * np.sin(2.0 * x)
        phi_t = 0.11 * np.sin(x - 0.5 * t)
        phi_x = -0.22 * np.sin(x - 0.5 * t) + 0.16 * np.cos(2.0 * x)
        phi_xx = -0.22 * np.cos(x - 0.5 * t) - 0.32 * np.sin(2.0 * x)
        c = 1.0 + s * phi
        ct = s_t * phi + s * phi_t
        cx = s * phi_x
        cxx = s * phi_xx
        return c, ct, cx, cxx

    def fields_1d_B(t):
        b, D, beta, delta, rho = fields_1d_A(t)
        c, ct, cx, cxx = gauge_1d(t)
        r = beta - delta
        b_t = b - D * (cx / c)
        beta_t = beta / c
        rho_t = c * rho
        Lc = b * cx + 0.5 * D * cxx
        r_t = r - (ct + Lc) / c + D * (cx ** 2) / (c ** 2)
        delta_t = beta_t - r_t
        assert np.all(delta_t > 0.0) and np.all(rho_t > 0.0) and np.all(rho_t <= 1.0)
        return b_t, D, beta_t, delta_t, rho_t

    u0 = (1.0 + 0.28 * np.cos(x - 0.4)) / (2.0 * np.pi)
    assert abs(np.sum(u0) * dx - 1.0) < 1e-14
    c0_err = float(np.max(np.abs(gauge_1d(0.0)[0] - 1.0)))

    def gen_A(t):
        b, D, beta, delta, _ = fields_1d_A(t)
        return generator_1d(b, D, beta - delta, D1, D2)

    def gen_B(t):
        b, D, beta, delta, _ = fields_1d_B(t)
        return generator_1d(b, D, beta - delta, D1, D2)

    t1, t2 = 0.25, 0.50
    K01_A = propagate_rk4(gen_A, N, 0.0, t1, 250)
    K12_A = propagate_rk4(gen_A, N, t1, t2, 250)
    K01_B = propagate_rk4(gen_B, N, 0.0, t1, 250)
    K12_B = propagate_rk4(gen_B, N, t1, t2, 250)

    _, _, beta1_A, _, rho1_A = fields_1d_A(t1)
    _, _, beta2_A, _, rho2_A = fields_1d_A(t2)
    _, _, beta1_B, _, rho1_B = fields_1d_B(t1)
    _, _, beta2_B, _, rho2_B = fields_1d_B(t2)

    u1_A, u1_B = u0 @ K01_A, u0 @ K01_B
    u2_A, u2_B = u1_A @ K12_A, u1_B @ K12_B
    nu1_A, nu1_B = rho1_A * u1_A, rho1_B * u1_B
    nu2_A, nu2_B = rho2_A * u2_A, rho2_B * u2_B
    B1_A, B1_B = beta1_A * rho1_A, beta1_B * rho1_B
    B2_A, B2_B = beta2_A * rho2_A, beta2_B * rho2_B

    H12_A = np.diag(1.0 / rho1_A) @ K12_A @ np.diag(rho2_A)
    H12_B = np.diag(1.0 / rho1_B) @ K12_B @ np.diag(rho2_B)

    # Dated pair kernel C_{t1, t2} in raw observed leaf units
    C12_A = np.diag(rho2_A) @ K12_A.T @ np.diag(2.0 * beta1_A * u1_A * dx) @ K12_A @ np.diag(rho2_A)
    C12_B = np.diag(rho2_B) @ K12_B.T @ np.diag(2.0 * beta1_B * u1_B * dx) @ K12_B @ np.diag(rho2_B)

    # Dated triple functional T_{t1, t2}(f, g, h) (collapsing split history) in raw leaf units:
    # 4 * int beta1^2 * u1 * (K12 (rho2 f)) * (K12 (rho2 g)) * (K12 (rho2 h)) dx
    f_t = np.cos(x - 0.2) + 0.5
    g_t = np.sin(2.0 * x + 0.3) + 0.8
    h_t = np.cos(2.0 * x - 0.7) + 1.1
    T12_A = 4.0 * float(np.sum((beta1_A ** 2) * u1_A * (K12_A @ (rho2_A * f_t)) * (K12_A @ (rho2_A * g_t)) * (K12_A @ (rho2_A * h_t))) * dx)
    T12_B = 4.0 * float(np.sum((beta1_B ** 2) * u1_B * (K12_B @ (rho2_B * f_t)) * (K12_B @ (rho2_B * g_t)) * (K12_B @ (rho2_B * h_t))) * dx)

    # Independent split-time quadrature for undated cross-time operator R_{t1, t2}
    un, uw = roots_legendre(16)
    s_nodes = 0.5 * t1 * (un + 1.0)
    s_weights = 0.5 * t1 * uw
    R12_A = np.zeros((N, N))
    R12_B = np.zeros((N, N))
    for sv, sw in zip(s_nodes, s_weights):
        K0s_A = propagate_rk4(gen_A, N, 0.0, sv, 80)
        Ks1_A = propagate_rk4(gen_A, N, sv, t1, 80)
        Ks2_A = Ks1_A @ K12_A
        _, _, betas_A, _, _ = fields_1d_A(sv)
        us_A = u0 @ K0s_A
        R12_A += 2.0 * sw * (np.diag(rho1_A) @ Ks1_A.T @ np.diag(betas_A * us_A * dx) @ Ks2_A @ np.diag(rho2_A))

        K0s_B = propagate_rk4(gen_B, N, 0.0, sv, 80)
        Ks1_B = propagate_rk4(gen_B, N, sv, t1, 80)
        Ks2_B = Ks1_B @ K12_B
        _, _, betas_B, _, _ = fields_1d_B(sv)
        us_B = u0 @ K0s_B
        R12_B += 2.0 * sw * (np.diag(rho1_B) @ Ks1_B.T @ np.diag(betas_B * us_B * dx) @ Ks2_B @ np.diag(rho2_B))

    # Nonlinear backward FKPP generating functional at t=0 for terminal T=t2
    phi_test = 0.35 + 0.45 * (np.sin(x - 0.3) ** 2)
    wA_f = solve_fkpp_backward_1d(rho2_A * (1.0 - phi_test), fields_1d_A, D1, D2, 0.0, t2, 600)
    wA_0 = solve_fkpp_backward_1d(rho2_A * np.ones(N), fields_1d_A, D1, D2, 0.0, t2, 600)
    wB_f = solve_fkpp_backward_1d(rho2_B * (1.0 - phi_test), fields_1d_B, D1, D2, 0.0, t2, 600)
    wB_0 = solve_fkpp_backward_1d(rho2_B * np.ones(N), fields_1d_B, D1, D2, 0.0, t2, 600)
    # Note: c(0, x) == 1 so even unnormalized w(0, x) agrees identically!
    fkpp_w_err = float(np.max(np.abs(wA_f - wB_f)))
    fkpp_cond_err = float(np.max(np.abs((1.0 - wA_f / wA_0) - (1.0 - wB_f / wB_0))))

    results["pillar1_1d"] = {
        "N": N,
        "c0_minus_1_max": c0_err,
        "nu1_err": float(np.max(np.abs(nu1_A - nu1_B))),
        "nu2_err": float(np.max(np.abs(nu2_A - nu2_B))),
        "B1_err": float(np.max(np.abs(B1_A - B1_B))),
        "B2_err": float(np.max(np.abs(B2_A - B2_B))),
        "H12_err": float(np.max(np.abs(H12_A - H12_B))),
        "C12_err": float(np.max(np.abs(C12_A - C12_B))),
        "T12_rel_err": abs(T12_A - T12_B) / abs(T12_A),
        "R12_indep_quad_err": float(np.max(np.abs(R12_A - R12_B))),
        "fkpp_w_err": fkpp_w_err,
        "fkpp_cond_gf_err": fkpp_cond_err,
    }

    # ------------------------------------------------------------------
    # 2. 2D Anisotropic D(x,y) Non-Autonomous Gauge + Curl 2-Form Invariance
    #    Odd 17x17 grid (M=289) on T^2
    # ------------------------------------------------------------------
    Nx = 17
    X, Y, dA, Dx, Dy, Dxx, Dyy, Dxy = fourier_ops_2d(Nx)
    M = Nx * Nx

    def fields_2d_A(t):
        # Non-gradient drift (with strong nonzero curl!) + spatially varying anisotropic SPD D(x,y)
        bx = 0.45 * np.sin(Y) + 0.25 * np.cos(X - 0.3 * t)
        by = -0.35 * np.cos(X) + 0.20 * np.sin(Y + 0.4 * t)
        D11 = 0.75 + 0.15 * np.cos(X)
        D22 = 0.55 + 0.12 * np.sin(Y)
        D12 = 0.10 * np.sin(X + Y)
        beta = 1.70 + 0.25 * np.cos(X - Y + 0.2 * t)
        delta = 0.85 + 0.20 * np.sin(X + 0.3 * t)
        rho = 0.45 + 0.08 * np.cos(Y - 0.2 * t)
        return bx, by, D11, D12, D22, beta, delta, rho

    def gauge_2d(t):
        s = np.sin(1.8 * t)
        s_t = 1.8 * np.cos(1.8 * t)
        phi = 0.18 * np.cos(X) + 0.14 * np.sin(Y - 0.3 * t)
        phi_t = -0.14 * 0.3 * np.cos(Y - 0.3 * t)
        phi_x = -0.18 * np.sin(X)
        phi_y = 0.14 * np.cos(Y - 0.3 * t)
        phi_xx = -0.18 * np.cos(X)
        phi_yy = -0.14 * np.sin(Y - 0.3 * t)
        phi_xy = np.zeros_like(X)
        c = 1.0 + s * phi
        ct = s_t * phi + s * phi_t
        cx, cy = s * phi_x, s * phi_y
        cxx, cyy, cxy = s * phi_xx, s * phi_yy, s * phi_xy
        return c, ct, cx, cy, cxx, cxy, cyy

    def fields_2d_B(t):
        bx, by, D11, D12, D22, beta, delta, rho = fields_2d_A(t)
        c, ct, cx, cy, cxx, cxy, cyy = gauge_2d(t)
        r = beta - delta
        lx, ly = cx / c, cy / c
        bx_t = bx - (D11 * lx + D12 * ly)
        by_t = by - (D12 * lx + D22 * ly)
        beta_t = beta / c
        rho_t = c * rho
        Lc = bx * cx + by * cy + 0.5 * (D11 * cxx + 2.0 * D12 * cxy + D22 * cyy)
        grad_norm_sq = D11 * lx * lx + 2.0 * D12 * lx * ly + D22 * ly * ly
        r_t = r - (ct + Lc) / c + grad_norm_sq
        delta_t = beta_t - r_t
        assert np.all(delta_t > 0.0) and np.all(rho_t <= 1.0)
        return bx_t, by_t, D11, D12, D22, beta_t, delta_t, rho_t

    def magnetic_curl_2d(fields_fn, t):
        bx, by, D11, D12, D22, _, _, _ = fields_fn(t)
        det = D11 * D22 - D12 * D12
        ax = (D22 * bx - D12 * by) / det
        ay = (-D12 * bx + D11 * by) / det
        return Dx @ ay - Dy @ ax

    t_check = 0.35
    omega_A = magnetic_curl_2d(fields_2d_A, t_check)
    omega_B = magnetic_curl_2d(fields_2d_B, t_check)
    bx_A, by_A, *_ = fields_2d_A(t_check)
    bx_B, by_B, *_ = fields_2d_B(t_check)
    drift_shift_norm = float(np.max(np.hypot(bx_A - bx_B, by_A - by_B)))
    curl_invariance_err = float(np.max(np.abs(omega_A - omega_B)))
    curl_signal_norm = float(np.max(np.abs(omega_A)))

    def gen_2d_A(t):
        bx, by, D11, D12, D22, beta, delta, _ = fields_2d_A(t)
        return generator_2d(bx, by, D11, D12, D22, beta - delta, Dx, Dy, Dxx, Dyy, Dxy)

    def gen_2d_B(t):
        bx, by, D11, D12, D22, beta, delta, _ = fields_2d_B(t)
        return generator_2d(bx, by, D11, D12, D22, beta - delta, Dx, Dy, Dxx, Dyy, Dxy)

    u0_2d = (1.0 + 0.2 * np.cos(X) * np.sin(Y)) / ((2.0 * np.pi) ** 2)
    K2_A = propagate_rk4(gen_2d_A, M, 0.0, t_check, 120)
    K2_B = propagate_rk4(gen_2d_B, M, 0.0, t_check, 120)
    _, _, _, _, _, beta2d_A, _, rho2d_A = fields_2d_A(t_check)
    _, _, _, _, _, beta2d_B, _, rho2d_B = fields_2d_B(t_check)
    nu2d_A = rho2d_A * (u0_2d @ K2_A)
    nu2d_B = rho2d_B * (u0_2d @ K2_B)
    # Check H_{0, t_check} with c(0)=1 -> rho(0) unchanged!
    _, _, _, _, _, _, _, rho2d_0A = fields_2d_A(0.0)
    _, _, _, _, _, _, _, rho2d_0B = fields_2d_B(0.0)
    H2d_A = np.diag(1.0 / rho2d_0A) @ K2_A @ np.diag(rho2d_A)
    H2d_B = np.diag(1.0 / rho2d_0B) @ K2_B @ np.diag(rho2d_B)
    f_smooth_2d = np.cos(X - 0.3) + 0.7 * np.sin(Y + 0.4)
    H2d_smooth_err = float(np.max(np.abs(H2d_A @ f_smooth_2d - H2d_B @ f_smooth_2d)))

    results["pillar1_2d_anisotropic"] = {
        "grid": f"{Nx}x{Nx}",
        "drift_gauge_shift_max": drift_shift_norm,
        "magnetic_curl_signal_max": curl_signal_norm,
        "magnetic_curl_invariance_err": curl_invariance_err,
        "nu_2d_err": float(np.max(np.abs(nu2d_A - nu2d_B))),
        "B_2d_err": float(np.max(np.abs(beta2d_A * rho2d_A - beta2d_B * rho2d_B))),
        "H_2d_raw_err": float(np.max(np.abs(H2d_A - H2d_B))),
        "H_2d_smooth_test_err": H2d_smooth_err,
    }

    # ------------------------------------------------------------------
    # 3. 50-Digit mpmath Exact Check of the Tensor Gauge Operator Identity
    #    Verify: (1/c) (L_A + r_A)(c f) - (d_t c / c) f == (L_B + r_B) f
    #    Wait: backward propagator K_B = c^{-1} K_A c =>
    #    d/dt(c_t^{-1} K_{s,t}^A c_t) vs -d/ds(c_s^{-1} K_{s,t}^A c_t):
    #    In backward coordinates: (L_B + r_B) f = c (L_A + r_A)(f / c) - (d_t c / c) f!
    #    Let's verify this EXACT differential identity at a generic 2D point to 50 digits!
    # ------------------------------------------------------------------
    mp.mp.dps = 60
    x0, y0, t0 = mp.mpf("0.73"), mp.mpf("1.41"), mp.mpf("0.37")

    def c_mp(xv, yv, tv):
        return 1 + mp.mpf("0.21") * mp.cos(xv + tv) + mp.mpf("0.13") * mp.sin(yv - 2 * tv)

    def f_mp(xv, yv):
        return mp.exp(mp.mpf("0.4") * mp.sin(xv) + mp.mpf("0.3") * mp.cos(2 * yv))

    D11_0 = mp.mpf("0.83")
    D22_0 = mp.mpf("0.61")
    D12_0 = mp.mpf("0.17")
    bx_0 = mp.mpf("0.42")
    by_0 = mp.mpf("-0.29")
    r_0 = mp.mpf("0.55")

    c0_v = c_mp(x0, y0, t0)
    ct_v = mp.diff(lambda tv: c_mp(x0, y0, tv), t0)
    cx_v = mp.diff(lambda xv: c_mp(xv, y0, t0), x0)
    cy_v = mp.diff(lambda yv: c_mp(x0, yv, t0), y0)
    cxx_v = mp.diff(lambda xv: c_mp(xv, y0, t0), x0, 2)
    cyy_v = mp.diff(lambda yv: c_mp(x0, yv, t0), y0, 2)
    cxy_v = mp.diff(lambda xv: mp.diff(lambda yv: c_mp(xv, yv, t0), y0), x0)

    def g_mp(xv, yv):
        return f_mp(xv, yv) / c_mp(xv, yv, t0)

    gx = mp.diff(lambda xv: g_mp(xv, y0), x0)
    gy = mp.diff(lambda yv: g_mp(x0, yv), y0)
    gxx = mp.diff(lambda xv: g_mp(xv, y0), x0, 2)
    gyy = mp.diff(lambda yv: g_mp(x0, yv), y0, 2)
    gxy = mp.diff(lambda xv: mp.diff(lambda yv: g_mp(xv, yv), y0), x0)

    lhs = c0_v * (bx_0 * gx + by_0 * gy + mp.mpf("0.5") * (D11_0 * gxx + 2 * D12_0 * gxy + D22_0 * gyy) + r_0 * g_mp(x0, y0)) - (ct_v / c0_v) * f_mp(x0, y0)

    fx = mp.diff(lambda xv: f_mp(xv, y0), x0)
    fy = mp.diff(lambda yv: f_mp(x0, yv), y0)
    fxx = mp.diff(lambda xv: f_mp(xv, y0), x0, 2)
    fyy = mp.diff(lambda yv: f_mp(x0, yv), y0, 2)
    fxy = mp.diff(lambda xv: mp.diff(lambda yv: f_mp(xv, yv), y0), x0)

    lx_0, ly_0 = cx_v / c0_v, cy_v / c0_v
    bx_B = bx_0 - (D11_0 * lx_0 + D12_0 * ly_0)
    by_B = by_0 - (D12_0 * lx_0 + D22_0 * ly_0)
    Lc_0 = bx_0 * cx_v + by_0 * cy_v + mp.mpf("0.5") * (D11_0 * cxx_v + 2 * D12_0 * cxy_v + D22_0 * cyy_v)
    r_B = r_0 - (ct_v + Lc_0) / c0_v + (D11_0 * lx_0 * lx_0 + 2 * D12_0 * lx_0 * ly_0 + D22_0 * ly_0 * ly_0)
    rhs = bx_B * fx + by_B * fy + mp.mpf("0.5") * (D11_0 * fxx + 2 * D12_0 * fxy + D22_0 * fyy) + r_B * f_mp(x0, y0)

    results["pillar1_mpmath_60dps_identity_err"] = float(abs(lhs - rhs))
    return results


if __name__ == "__main__":
    res = run_pillar1()
    print(json.dumps(res, indent=2))
