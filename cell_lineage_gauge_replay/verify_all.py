#!/usr/bin/env python3
"""
Master Deterministic Verification & Replay Suite for Single-Cell Lineage-Traced Branching Diffusions.
Runs Pillars I-V independently, verifies all quantitative pass/fail assertions, writes
deterministic summary_metrics.json, and exits nonzero on any failure.
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor

from verify_pillar1_gauge import run_pillar1
from verify_pillar2_ventre import run_pillar2
from verify_pillar3_killing import run_pillar3
from verify_pillar4_kernels_breakers import run_pillar4
from verify_pillar5_obstructions import run_pillar5
from verify_pillar7_galerkin import run_pillar7


def _run_named(task):
    name, fn = task
    t0 = time.time()
    out = fn()
    return name, out, time.time() - t0


def check_assertions(m):
    checks = []

    def assert_le(label, val, tol):
        ok = (val <= tol)
        checks.append((label, ok, val, f"<= {tol:.1e}"))
        return ok

    def assert_ge(label, val, tol):
        ok = (val >= tol)
        checks.append((label, ok, val, f">= {tol:.1e}"))
        return ok

    def assert_eq(label, val, target):
        ok = (val == target)
        checks.append((label, ok, val, f"== {target}"))
        return ok

    # Pillar I
    p1_1d = m["pillar1"]["pillar1_1d"]
    assert_le("P1.1D c(0,x)-1", p1_1d["c0_minus_1_max"], 1e-15)
    assert_le("P1.1D nu1 invariance", p1_1d["nu1_err"], 1e-11)
    assert_le("P1.1D nu2 invariance", p1_1d["nu2_err"], 1e-11)
    assert_le("P1.1D B1 invariance", p1_1d["B1_err"], 1e-15)
    assert_le("P1.1D H12 invariance", p1_1d["H12_err"], 1e-10)
    assert_le("P1.1D C12 invariance", p1_1d["C12_err"], 1e-11)
    assert_le("P1.1D T12 triple rel err", p1_1d["T12_rel_err"], 1e-11)
    assert_le("P1.1D R12 indep-quad err", p1_1d["R12_indep_quad_err"], 1e-11)
    assert_le("P1.1D FKPP w invariance", p1_1d["fkpp_w_err"], 1e-12)
    assert_le("P1.1D FKPP cond GF invariance", p1_1d["fkpp_cond_gf_err"], 1e-12)

    p1_2d = m["pillar1"]["pillar1_2d_anisotropic"]
    assert_ge("P1.2D drift gauge shift O(1)", p1_2d["drift_gauge_shift_max"], 0.05)
    assert_ge("P1.2D magnetic curl signal O(1)", p1_2d["magnetic_curl_signal_max"], 0.5)
    assert_le("P1.2D magnetic curl invariance", p1_2d["magnetic_curl_invariance_err"], 1e-10)
    assert_le("P1.2D nu invariance", p1_2d["nu_2d_err"], 1e-8)
    assert_le("P1.2D B invariance", p1_2d["B_2d_err"], 1e-15)
    assert_le("P1.2D H smooth-test invariance", p1_2d["H_2d_smooth_test_err"], 1e-10)
    assert_le("P1.60dps mpmath tensor gauge identity", m["pillar1"]["pillar1_mpmath_60dps_identity_err"], 1e-55)

    # Pillar II
    p2_1d = m["pillar2"]["pillar2_1d_exact"]
    assert_eq("P2.1D odd-grid augmented full rank", p2_1d["augmented_rank"], p2_1d["N"])
    assert_le("P2.1D D exact recovery", p2_1d["D_err"], 1e-13)
    assert_le("P2.1D lambda exact recovery", p2_1d["lambda_err"], 1e-13)
    assert_le("P2.1D constructive b exact recovery", p2_1d["b_rec_inf_err"], 1e-12)
    assert_ge("P2.1D naive surviving-tree bias O(1)", p2_1d["naive_b_eff_bias_inf"], 0.1)

    p2_2d = m["pillar2"]["pillar2_2d_exact"]
    assert_eq("P2.2D odd-grid augmented full rank", p2_2d["augmented_rank"], 441)
    assert_le("P2.2D D exact recovery", p2_2d["D_err"], 1e-12)
    assert_le("P2.2D bx exact recovery", p2_2d["bx_rec_inf_err"], 1e-8)
    assert_le("P2.2D by exact recovery", p2_2d["by_rec_inf_err"], 1e-8)

    p2_nc = m["pillar2"]["pillar2_nonuniform_capture_negative_control"]
    assert_ge("P2.NC nonuniform rho shift O(1)", p2_nc["actual_shift_inf_norm"], 0.1)
    assert_le("P2.NC exact +D grad log rho match", p2_nc["shift_vs_D_grad_log_rho_err"], 1e-12)

    # Pillar III
    p3_t = m["pillar3"]["pillar3_torus_adV_control"]
    assert_le("P3.T2 B=Q1/(2T) recovery", p3_t["B_recovery_err"], 1e-13)
    assert_le("P3.T2 Lyapunov residual", p3_t["lyapunov_residual_max"], 1e-13)
    assert_le("P3.T2 W=d_x invisible", p3_t["invisible_W_dx_op_norm"], 1e-12)
    assert_ge("P3.T2 W=d_y visible via [V,W]", p3_t["visible_W_dy_op_norm"], 1e-3)

    p3_ou = m["pillar3"]["pillar3_ou_lie_derivative"]
    assert_le("P3.OU iso Killing blindness (+2 vs 0)", p3_ou["iso_killing_blindness_p2_vs_0"], 1e-15)
    assert_le("P3.OU iso Killing blindness (+2 vs -2)", p3_ou["iso_killing_blindness_p2_vs_m2"], 1e-15)
    assert_le("P3.OU anisotropic D Lie-deriv rel err", p3_ou["aniso_D_M01_rel_err"], 1e-4)
    assert_le("P3.OU elliptical rho Lie-deriv rel err", p3_ou["elliptical_rho_M01_rel_err"], 1e-4)

    p3_nl = m["pillar3"]["pillar3_nonlinear_diffeo_killing"]
    assert_le("P3.NL same-time pair invariance", p3_nl["same_time_pair_diff_max"], 1e-11)
    assert_le("P3.NL same-time triple invariance", p3_nl["same_time_triple_rel_diff"], 1e-11)
    assert_ge("P3.NL cross-time separation (op norm)", p3_nl["cross_time_R_op_norm"], 5e-3)

    # Pillar IV
    p4_pk = m["pillar4"]["pillar4_positive_kernel"]
    assert_ge("P4.PK Q_t strictly PD", p4_pk["Q_min_eig"], 1e-6)
    assert_le("P4.PK indep H_tu recovery", p4_pk["H_tu_indep_recovery_err"], 1e-12)
    assert_le("P4.PK non-circ Richardson G recovery", p4_pk["G_noncircular_richardson_err"], 1e-6)
    assert_le("P4.PK non-circ lag-Lyapunov B recovery", p4_pk["B_noncircular_lag_lyapunov_err"], 1e-6)
    assert_eq("P4.PK ideal-indep neg control rank=1", p4_pk["ideal_independence_control_rank"], 1)

    p4_rem = m["pillar4"]["pillar4_destructive_removal_breaker"]
    assert_le("P4.REM single-time FKPP invariance", p4_rem["single_time_fkpp_invariance_err"], 1e-13)
    assert_ge("P4.REM destructive two-time breaking", p4_rem["destructive_two_time_breaking_max"], 1e-2)

    p4_mit = m["pillar4"]["pillar4_mitotic_clock_breaker"]
    assert_le("P4.MIT terminal-cherry beta recovery", p4_mit["terminal_cherry_beta_max_err"], 1e-3)
    assert_le("P4.MIT terminal-cherry rho recovery", p4_mit["terminal_cherry_rho_max_err"], 1e-3)
    assert_le("P4.MIT terminal-cherry 5-field b recovery", p4_mit["terminal_cherry_b_5field_max_err"], 5e-3)
    assert_le("P4.MIT j=1 scaling O(h)", abs(p4_mit["j1_scaling_exponent_O_h"] - 1.0), 0.05)
    assert_le("P4.MIT j=2 scaling O(h^2)", abs(p4_mit["j2_scaling_exponent_O_h2"] - 2.0), 0.05)

    # Pillar V
    p5_dl = m["pillar5"]["pillar5_discrete_grid_loop"]
    assert_ge("P5.DL between-grid drift change O(1)", p5_dl["between_grid_drift_diff_max"], 1.0)
    assert_ge("P5.DL between-grid D change O(1)", p5_dl["between_grid_D_diff_max"], 0.1)
    assert_le("P5.DL grid K01 invariance", p5_dl["grid_K01_err"], 1e-8)
    assert_le("P5.DL grid nu1 invariance", p5_dl["grid_nu1_err"], 1e-10)
    assert_le("P5.DL grid C12 invariance", p5_dl["grid_C12_err"], 1e-10)
    assert_le("P5.DL grid R12 indep invariance", p5_dl["grid_R12_indep_err"], 1e-10)

    p5_al = m["pillar5"]["pillar5_single_lag_aliasing"]
    assert_le("P5.AL same-time Q alias invariance", p5_al["same_time_Q_diff_max"], 1e-13)
    assert_le("P5.AL single-lag R alias invariance", p5_al["single_lag_R_diff_max"], 1e-13)
    assert_ge("P5.AL incommensurate lag2 breaking", p5_al["incommensurate_lag2_R_diff_max"], 1e-3)

    # Pillar VII (Theorem 7: Undated Split-Aliquot Fourier-Galerkin Demodulation)
    p7_1d = m["pillar7"]["pillar7_1d_galerkin"]
    c3 = p7_1d["coercivity_scaling"]["K_3"]["min_eig_times_K2"]
    c9 = p7_1d["coercivity_scaling"]["K_9"]["min_eig_times_K2"]
    assert_ge("P7.1D H^-1 coercivity K=3 lower bound", c3, 1e-4)
    assert_ge("P7.1D H^-1 coercivity K=9 lower bound", c9, 1e-4)
    assert_le("P7.1D temporal bias order O(h)", abs(p7_1d["temporal_bias_order_O_h"] - 1.0), 0.15)
    assert_le("P7.1D drift err h=0.005", p7_1d["b_inf_err_h0005"], 5e-2)
    assert_le("P7.1D drift Richardson err", p7_1d["b_inf_err_richardson"], 1e-3)
    assert_le("P7.1D diffusion Richardson err", p7_1d["D_inf_err_richardson"], 5e-3)

    p7_2d = m["pillar7"]["pillar7_2d_nongradient_galerkin"]
    assert_le("P7.2D bx Richardson err (non-grad+apop)", p7_2d["bx_inf_err_richardson"], 2e-3)
    assert_le("P7.2D by Richardson err (non-grad+apop)", p7_2d["by_inf_err_richardson"], 2e-3)
    assert_ge("P7.2D curl signal O(1)", p7_2d["curl_signal_max"], 1.0)
    assert_le("P7.2D curl Richardson err", p7_2d["curl_inf_err_richardson"], 5e-3)

    return checks


def main():
    parser = argparse.ArgumentParser(description="Verify Pillars I-V replay suite.")
    parser.add_argument("--workers", type=int, default=int(os.environ.get("REPLAY_WORKERS", "1")),
                        help="Number of parallel module workers (1..5).")
    parser.add_argument("--out", type=str, default="summary_metrics.json",
                        help="Output path for deterministic JSON summary.")
    args = parser.parse_args()

    t0 = time.time()
    tasks = [
        ("pillar1", run_pillar1),
        ("pillar2", run_pillar2),
        ("pillar3", run_pillar3),
        ("pillar4", run_pillar4),
        ("pillar5", run_pillar5),
        ("pillar7", run_pillar7),
    ]

    metrics = {}
    timings = {}
    n_workers = max(1, min(args.workers, len(tasks)))
    if n_workers == 1:
        for t in tasks:
            name, out, dt = _run_named(t)
            metrics[name] = out
            timings[name] = round(dt, 3)
    else:
        with ProcessPoolExecutor(max_workers=n_workers) as ex:
            for name, out, dt in ex.map(_run_named, tasks):
                metrics[name] = out
                timings[name] = round(dt, 3)

    checks = check_assertions(metrics)
    n_pass = sum(1 for _, ok, _, _ in checks if ok)
    n_tot = len(checks)
    for label, ok, val, req in checks:
        status = "PASS" if ok else "FAIL"
        val_s = f"{val:.3e}" if isinstance(val, float) else str(val)
        print(f"[{status}] {label:44s} : {val_s:>12s}  ({req})")

    print(f"\nSUMMARY: {n_pass}/{n_tot} checks PASSED in {time.time() - t0:.2f} s (timings: {timings})")
    with open(args.out, "w", encoding="utf-8") as fh:
        json.dump(metrics, fh, indent=2, sort_keys=True)
        fh.write("\n")

    if n_pass != n_tot:
        sys.exit(1)


if __name__ == "__main__":
    main()
