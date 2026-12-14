#!/usr/bin/env python3
"""
Colab Batch 2: Strictly Honest Empirical Symmetry-Falsification & Capture-Gauge Sensitivity Audit
on Real Public Weinreb et al. (Science 2020) LARRY Hematopoiesis Clonal scRNA-seq (GSE140802).
Downloads processed public inVitro files directly from Harvard Klein Lab repository inside Colab:
  - stateFate_inVitro_clone_matrix.mtx.gz
  - stateFate_inVitro_metadata.txt.gz
Zero overclaiming: explicitly reports discrete 3-timepoint (Days 2, 4, 6) Pillar V caveat,
effective identifiable rank/conditioning of empirical Q_t vs clone-shuffled null, anisotropic
local dispersion D_local breaking Euclidean Killing symmetry, cross-time & split-well (Well 1 vs 2)
antisymmetry / non-gradient signal, and quantitative capture-gauge drift sensitivity Delta b = -D grad log c.
"""
import gzip
import hashlib
import json
import os
import time
import urllib.request
import numpy as np
from scipy.io import mmread


BASE_URL = "https://kleintools.hms.harvard.edu/paper_websites/state_fate2020/"
FILES = [
    "stateFate_inVitro_clone_matrix.mtx.gz",
    "stateFate_inVitro_metadata.txt.gz",
]


def download_with_sha256(fname, dest_dir):
    path = os.path.join(dest_dir, fname)
    url = BASE_URL + fname
    print(f"[larry_audit] Downloading {url} ...")
    req = urllib.request.Request(url, headers={"User-Agent": "Mozilla/5.0"})
    with urllib.request.urlopen(req, timeout=120) as resp, open(path, "wb") as out:
        data = resp.read()
        out.write(data)
    digest = hashlib.sha256(data).hexdigest()
    print(f"  saved {len(data):,} bytes, sha256={digest[:16]}...")
    return path, len(data), digest


def main():
    t0 = time.time()
    out_dir = os.environ.get("COLAB_OUTPUT_DIR", "larry_audit")
    os.makedirs(out_dir, exist_ok=True)
    dl_dir = "/tmp/larry_data"
    os.makedirs(dl_dir, exist_ok=True)

    file_receipts = {}
    paths = {}
    for fn in FILES:
        p, sz, dg = download_with_sha256(fn, dl_dir)
        paths[fn] = p
        file_receipts[fn] = {"url": BASE_URL + fn, "bytes": sz, "sha256": dg}

    # Parse metadata TSV
    with gzip.open(paths["stateFate_inVitro_metadata.txt.gz"], "rt", encoding="utf-8") as fh:
        header = fh.readline().rstrip("\n").split("\t")
        print(f"[larry_audit] Metadata columns: {header}")
        col_idx = {name: i for i, name in enumerate(header)}
        days, wells, cell_types, sx, sy = [], [], [], [], []
        for line in fh:
            parts = line.rstrip("\n").split("\t")
            days.append(float(parts[col_idx["Time point"]]))
            wells.append(int(float(parts[col_idx["Well"]])))
            cell_types.append(parts[col_idx["Cell type annotation"]])
            sx.append(float(parts[col_idx["SPRING-x"]]))
            sy.append(float(parts[col_idx["SPRING-y"]]))

    days = np.array(days, dtype=np.float64)
    wells = np.array(wells, dtype=np.int32)
    cell_types = np.array(cell_types)
    coords_raw = np.column_stack([sx, sy])
    # Standardize 2D SPRING state coordinates (zero mean, unit average variance)
    coords_mean = coords_raw.mean(axis=0)
    coords_std = float(np.sqrt(np.mean(np.var(coords_raw, axis=0))))
    coords = (coords_raw - coords_mean) / coords_std

    # Load sparse binary clone matrix (cells x clones)
    with gzip.open(paths["stateFate_inVitro_clone_matrix.mtx.gz"], "rb") as fh:
        C_mat = mmread(fh).tocsr()
    n_cells, n_clones = C_mat.shape
    assert n_cells == len(days), f"Row mismatch: {n_cells} vs {len(days)}"

    # Assign each cell its clone id (-1 if unbarcoded); assert binary {0,1} and one-hot (<=1 clone/cell)
    C_coo = C_mat.tocoo()
    assert np.all((C_coo.data == 0) | (C_coo.data == 1)), "Clone matrix must be binary {0, 1}"
    nnz_per_cell = np.asarray(C_mat.sum(axis=1)).ravel()
    assert int(nnz_per_cell.max()) <= 1, f"Multi-clone cell detected: max={nnz_per_cell.max()}"
    clone_id = np.full(n_cells, -1, dtype=np.int32)
    clone_id[C_coo.row] = C_coo.col

    # ------------------------------------------------------------------
    # Audit 1: Exact Data & Clonal Coverage Census
    # ------------------------------------------------------------------
    census = {
        "n_cells_total": int(n_cells),
        "n_clones_columns": int(n_clones),
        "n_cells_barcoded": int(np.sum(clone_id >= 0)),
        "max_clones_per_cell": int(nnz_per_cell.max()),
        "days_present": sorted([float(d) for d in np.unique(days)]),
    }
    day_stats = {}
    for d in [2.0, 4.0, 6.0]:
        m_d = (days == d)
        m_db = m_d & (clone_id >= 0)
        cids_d = clone_id[m_db]
        uniq_c, cnts_c = np.unique(cids_d, return_counts=True)
        n_pairs = int(np.sum(cnts_c * (cnts_c - 1)))
        day_stats[f"day_{int(d)}"] = {
            "n_cells": int(m_d.sum()),
            "n_barcoded": int(m_db.sum()),
            "n_clones_observed": int(len(uniq_c)),
            "n_multi_cell_clones": int(np.sum(cnts_c >= 2)),
            "n_ordered_distinct_pairs": n_pairs,
            "mean_clone_size_given_ge1": float(cnts_c.mean()),
            "well_counts": {str(int(w)): int(np.sum(m_db & (wells == w))) for w in np.unique(wells[m_db])},
        }
    census["by_day"] = day_stats

    # Cross-day clonal pair counts (D2->D4, D4->D6, D2->D6) & Split-well (Well 1 vs Well 2 at D4, D6)
    def count_cross_pairs(mask1, mask2):
        c1 = clone_id[mask1]
        c2 = clone_id[mask2]
        u1, n1 = np.unique(c1[c1 >= 0], return_counts=True)
        u2, n2 = np.unique(c2[c2 >= 0], return_counts=True)
        d1 = dict(zip(u1.tolist(), n1.tolist()))
        shared = 0
        pairs = 0
        for cl, k2 in zip(u2.tolist(), n2.tolist()):
            if cl in d1:
                shared += 1
                pairs += d1[cl] * k2
        return {"n_shared_clones": int(shared), "n_cross_pairs": int(pairs)}

    census["cross_day_pairs"] = {
        "day2_to_day4": count_cross_pairs(days == 2.0, days == 4.0),
        "day4_to_day6": count_cross_pairs(days == 4.0, days == 6.0),
        "day2_to_day6": count_cross_pairs(days == 2.0, days == 6.0),
        "day4_well1_vs_well2": count_cross_pairs((days == 4.0) & (wells == 1), (days == 4.0) & (wells == 2)),
        "day6_well1_vs_well2": count_cross_pairs((days == 6.0) & (wells == 1), (days == 6.0) & (wells == 2)),
    }
    print(f"[larry_audit] Census: {n_cells} cells, {census['n_cells_barcoded']} barcoded, "
          f"D2->D4={census['cross_day_pairs']['day2_to_day4']['n_cross_pairs']:,} pairs, "
          f"D4->D6={census['cross_day_pairs']['day4_to_day6']['n_cross_pairs']:,} pairs")

    # ------------------------------------------------------------------
    # Audit 2: Empirical Positive-Kernel Q_t Conditioning & Identifiable Rank
    #          vs Clone-Label-Shuffled Negative Control (100 permutations)
    # ------------------------------------------------------------------
    # Construct smooth 2D Gaussian-RBF basis on 5x5 quantile grid covering the active manifold (K=25)
    # Orthonormalize basis with respect to empirical Day-4 distribution for clean operator conditioning!
    qx = np.quantile(coords[:, 0], np.linspace(0.08, 0.92, 5))
    qy = np.quantile(coords[:, 1], np.linspace(0.08, 0.92, 5))
    centers = np.array([[cx, cy] for cx in qx for cy in qy])  # (25, 2)
    K_basis = len(centers)
    bw = 0.55

    def eval_rbf_raw(pts):
        # pts: (N, 2) -> (N, K_basis)
        diff = pts[:, None, :] - centers[None, :, :]
        return np.exp(-0.5 * np.sum(diff ** 2, axis=2) / (bw ** 2))

    # Build empirical orthonormal basis W_orth on all barcoded cells
    m_all_b = (clone_id >= 0)
    Phi_raw_all = eval_rbf_raw(coords[m_all_b])
    G_gram = (Phi_raw_all.T @ Phi_raw_all) / Phi_raw_all.shape[0]
    ev_g, evec_g = np.linalg.eigh(G_gram)
    # Keep well-conditioned basis modes (ev > 1e-4 * max)
    keep = ev_g > 1e-4 * ev_g.max()
    W_orth = evec_g[:, keep] / np.sqrt(ev_g[keep])
    K_eff = W_orth.shape[1]

    def eval_basis(pts):
        return eval_rbf_raw(pts) @ W_orth  # (N, K_eff), orthonormal in L^2(emp)!

    def empirical_Q_matrix(mask_day, cids_override=None):
        idx = np.where(mask_day & (clone_id >= 0))[0]
        cids = clone_id[idx] if cids_override is None else cids_override
        Phi = eval_basis(coords[idx])  # (M, K_eff)
        # Group by clone: sum_{a != b in same clone} Phi_a Phi_b^T
        # = sum_c [ (sum_{a in c} Phi_a)(sum_{a in c} Phi_a)^T - sum_{a in c} Phi_a Phi_a^T ]
        uniq, inv = np.unique(cids, return_inverse=True)
        n_u = len(uniq)
        S_c = np.zeros((n_u, K_eff), dtype=np.float64)
        np.add.at(S_c, inv, Phi)
        # Also subtract self terms Phi^T Phi!
        # Normalize by total number of observed clones n_u (consistent per-observed-clone factorial moment)
        Q_mat = (S_c.T @ S_c - Phi.T @ Phi) / n_u
        return Q_mat, n_u, len(idx)

    rng = np.random.default_rng(20261213)
    kernel_audit = {"K_basis_raw": K_basis, "K_eff_orthonormal": int(K_eff)}
    for d in [2.0, 4.0, 6.0]:
        Q_d, n_cl_d, n_cell_d = empirical_Q_matrix(days == d)
        eigs_d = np.sort(np.linalg.eigvalsh(Q_d))[::-1]
        # Shuffled clone-label negative control (100 permutations)
        idx_d = np.where((days == d) & (clone_id >= 0))[0]
        cids_d = clone_id[idx_d]
        shuf_eig2 = []
        shuf_spec_norm_excl_top = []
        for _ in range(100):
            perm = rng.permutation(cids_d)
            Q_sh, _, _ = empirical_Q_matrix(days == d, cids_override=perm)
            es = np.sort(np.linalg.eigvalsh(Q_sh))[::-1]
            shuf_eig2.append(float(es[1]))
            shuf_spec_norm_excl_top.append(float(np.max(np.abs(es[1:]))))
        # True spectral condition number max(|eig|)/min(|eig|) (handles indefinite matrices cleanly!)
        abs_eigs_d = np.abs(eigs_d)
        cond_full_true = float(np.max(abs_eigs_d) / np.min(abs_eigs_d)) if np.min(abs_eigs_d) > 0 else float("inf")
        thresh_99_abs = float(np.quantile(shuf_spec_norm_excl_top, 0.99))
        thresh_99_pos = float(np.quantile(shuf_eig2, 0.99))
        n_sig_modes = int(np.sum(eigs_d > thresh_99_abs))
        # 500 whole-clone bootstrap resamples (with fixed feature basis) checking sampling uncertainty of min_eig(Q_d)
        uniq_b, inv_b = np.unique(cids_d, return_inverse=True)
        n_u_b = len(uniq_b)
        Phi_d = eval_basis(coords[idx_d])
        S_c_b = np.zeros((n_u_b, K_eff), dtype=np.float64)
        np.add.at(S_c_b, inv_b, Phi_d)
        # Per-clone self-term sum Phi_a Phi_a^T (for exact unbiased pair-sum bootstrap!)
        # Store per-clone flattened K_eff x K_eff self-products? Fast: Q_clone_c = S_c S_c^T - Self_c
        # Wait: sum_c w_c S_c S_c^T - sum_i w_{inv_b[i]} Phi_i Phi_i^T is O(n_u K^2 + M K^2) — super fast!
        boot_min_eigs = []
        n_boot = 500
        for _ in range(n_boot):
            w_cl = rng.multinomial(n_u_b, np.full(n_u_b, 1.0 / n_u_b)).astype(np.float64)
            w_cell = w_cl[inv_b]
            Q_b = ((S_c_b * w_cl[:, None]).T @ S_c_b - (Phi_d * w_cell[:, None]).T @ Phi_d) / n_u_b
            Q_b = 0.5 * (Q_b + Q_b.T)
            boot_min_eigs.append(float(np.linalg.eigvalsh(Q_b)[0]))
        boot_min_arr = np.array(boot_min_eigs)

        kernel_audit[f"day_{int(d)}"] = {
            "n_clones": int(n_cl_d),
            "n_cells": int(n_cell_d),
            "top5_eigs": [round(float(v), 6) for v in eigs_d[:5]],
            "min_eig": float(eigs_d[-1]),
            "n_negative_eigs": int(np.sum(eigs_d < 0.0)),
            "cond_top10": float(eigs_d[0] / max(eigs_d[min(9, K_eff - 1)], 1e-12)),
            "cond_full": cond_full_true,
            "shuffled_null_99pct_max_nonlead_abs_eig": thresh_99_abs,
            "shuffled_null_99pct_eig2_pos": thresh_99_pos,
            "n_modes_above_shuffled_99pct_abs": n_sig_modes,
            "eig2_real_over_null99_abs_ratio": float(eigs_d[1] / max(thresh_99_abs, 1e-12)),
            "bootstrap_500_min_eig_n_nonpositive": int(np.sum(boot_min_arr <= 0.0)),
            "bootstrap_500_min_eig_ci95": [float(np.quantile(boot_min_arr, 0.025)), float(np.quantile(boot_min_arr, 0.975))],
        }
        print(f"  [Day {int(d)} Q_t] top3 eigs={eigs_d[:3].round(4)}, min_eig={eigs_d[-1]:.4f}, "
              f"boot500_nonpos={int(np.sum(boot_min_arr <= 0.0))}/500, "
              f"modes > 99% shuffled abs null = {n_sig_modes}/{K_eff} (eig2/null99 = {eigs_d[1]/thresh_99_abs:.1f}x)")

    # ------------------------------------------------------------------
    # Audit 3: Anisotropic Within-Clone Dispersion D_local Breaking Euclidean Killing Symmetry
    # ------------------------------------------------------------------
    # For multi-cell clones at Day 4 (same well vs split well) and Day 2, compute empirical
    # within-clone pair displacement covariance E[(X_a - X_b)(X_a - X_b)^T] / 2!
    def within_clone_dispersion(mask_sel):
        idx = np.where(mask_sel & (clone_id >= 0))[0]
        cids = clone_id[idx]
        pts = coords[idx]
        uniq, inv, cnts = np.unique(cids, return_inverse=True, return_counts=True)
        # Keep multi-cell clones (cnt >= 2)
        S_x = np.zeros((len(uniq), 2))
        S_xx = np.zeros((len(uniq), 2, 2))
        np.add.at(S_x, inv, pts)
        np.add.at(S_xx, inv, pts[:, :, None] * pts[:, None, :])
        multi = cnts >= 2
        # For each clone c: sum_{a != b} (x_a - x_b)(x_a - x_b)^T = 2 n_c S_xx - 2 S_x S_x^T!
        n_m = cnts[multi][:, None, None]
        sum_sq_diff = 2.0 * n_m * S_xx[multi] - 2.0 * (S_x[multi][:, :, None] * S_x[multi][:, None, :])
        tot_pairs = float(np.sum(cnts[multi] * (cnts[multi] - 1)))
        Sigma_pair = np.sum(sum_sq_diff, axis=0) / tot_pairs
        ev, evec = np.linalg.eigh(Sigma_pair)
        return {
            "n_multi_clones": int(multi.sum()),
            "n_ordered_pairs": int(tot_pairs),
            "cov_matrix": [[round(float(v), 6) for v in row] for row in Sigma_pair],
            "eigs": [float(ev[0]), float(ev[1])],
            "anisotropy_ratio_lamMax_over_lamMin": float(ev[1] / max(ev[0], 1e-12)),
            "principal_angle_deg": float(np.degrees(np.arctan2(evec[1, 1], evec[0, 1]))),
        }

    disp_audit = {
        "day_2_all": within_clone_dispersion(days == 2.0),
        "day_4_all": within_clone_dispersion(days == 4.0),
        "day_6_all": within_clone_dispersion(days == 6.0),
    }
    # Regional dispersion across the 3 major fates at Day 4/6 to quantify spatial heterogeneity of D(x)!
    for ct in ["undiff", "Neutrophil", "Monocyte"]:
        m_ct = (days == 4.0) & (cell_types == ct)
        if np.sum(m_ct & (clone_id >= 0)) >= 100:
            disp_audit[f"day_4_{ct}"] = within_clone_dispersion(m_ct)
    print(f"  [Dispersion Anisotropy] Day2 ratio={disp_audit['day_2_all']['anisotropy_ratio_lamMax_over_lamMin']:.2f}, "
          f"Day4 ratio={disp_audit['day_4_all']['anisotropy_ratio_lamMax_over_lamMin']:.2f}, "
          f"Day6 ratio={disp_audit['day_6_all']['anisotropy_ratio_lamMax_over_lamMin']:.2f}")

    # ------------------------------------------------------------------
    # Audit 4: Cross-Time Clonal Operator R_{t1, t2} & Antisymmetry / Non-Reversible Signal
    # ------------------------------------------------------------------
    def cross_time_operator_audit(mask1, mask2, label):
        i1 = np.where(mask1 & (clone_id >= 0))[0]
        i2 = np.where(mask2 & (clone_id >= 0))[0]
        c1, c2 = clone_id[i1], clone_id[i2]
        P1, P2 = eval_basis(coords[i1]), eval_basis(coords[i2])

        # Compute empirical Q_{t1} and R_{t1, t2} on shared clone universe
        all_c = np.union1d(c1, c2)
        c_to_idx = {int(c): j for j, c in enumerate(all_c)}
        inv1 = np.array([c_to_idx[int(c)] for c in c1])
        inv2 = np.array([c_to_idx[int(c)] for c in c2])
        n_u = len(all_c)

        S1 = np.zeros((n_u, K_eff))
        S2 = np.zeros((n_u, K_eff))
        np.add.at(S1, inv1, P1)
        np.add.at(S2, inv2, P2)

        # Cross-time clonal operator R_{t1, t2} = (S1^T S2) / n_u
        R_mat = (S1.T @ S2) / n_u
        # Measure antisymmetric vs symmetric Frobenius norm of R_mat:
        # Note: in a reversible / symmetric stationary equilibrium without net drift/curl, R == R^T!
        R_sym = 0.5 * (R_mat + R_mat.T)
        R_anti = 0.5 * (R_mat - R_mat.T)
        anti_frac = float(np.linalg.norm(R_anti, "fro") / max(np.linalg.norm(R_mat, "fro"), 1e-12))

        # Mean empirical cross-time clonal displacement (E[X_{t2} - X_{t1}] across cross-time pairs)
        cnt1_u = np.bincount(inv1, minlength=n_u).astype(np.float64)
        cnt2_u = np.bincount(inv2, minlength=n_u).astype(np.float64)
        tot_cp = float(np.sum(cnt1_u * cnt2_u))
        X1_sum = np.zeros((n_u, 2))
        X2_sum = np.zeros((n_u, 2))
        np.add.at(X1_sum, inv1, coords[i1])
        np.add.at(X2_sum, inv2, coords[i2])
        # Sum_{c} (cnt1_c X2_sum_c - cnt2_c X1_sum_c) / tot_cp
        mean_disp = (np.sum(cnt1_u[:, None] * X2_sum - cnt2_u[:, None] * X1_sum, axis=0) / max(tot_cp, 1.0))
        # Empirical cross-time RMS displacement
        X1_sq = np.zeros(n_u)
        X2_sq = np.zeros(n_u)
        np.add.at(X1_sq, inv1, np.sum(coords[i1] ** 2, axis=1))
        np.add.at(X2_sq, inv2, np.sum(coords[i2] ** 2, axis=1))
        msd_cross = float(np.sum(cnt1_u * X2_sq + cnt2_u * X1_sq - 2.0 * np.sum(X1_sum * X2_sum, axis=1)) / max(tot_cp, 1.0))

        # Shuffled clone-label null (100 permutations of cell-to-clone assignment at t2 keeping cnt2_u fixed)
        null_anti = []
        R_shuf_accum = np.zeros((K_eff, K_eff))
        n_perm = 100
        for _ in range(n_perm):
            perm_inv2 = rng.permutation(inv2)
            S2_p = np.zeros((n_u, K_eff))
            np.add.at(S2_p, perm_inv2, P2)
            R_p = (S1.T @ S2_p) / n_u
            R_shuf_accum += R_p
            null_anti.append(float(np.linalg.norm(0.5 * (R_p - R_p.T), "fro")))
        R_shuf_emp_mean = R_shuf_accum / n_perm

        # Exact analytical expectation of R_p under the implemented t2 label permutation:
        #   E[S1^T S2_perm / n_u] = outer(S1^T cnt2_u, P2.mean(axis=0)) / n_u!
        R_uncoupled = np.outer(S1.T @ cnt2_u, P2.mean(axis=0)) / n_u
        shuf_mean_check_err = float(np.linalg.norm(R_shuf_emp_mean - R_uncoupled, "fro"))
        R_excess = R_mat - R_uncoupled
        excess_anti_frac = float(np.linalg.norm(0.5 * (R_excess - R_excess.T), "fro") / max(np.linalg.norm(R_excess, "fro"), 1e-12))

        res_ct = {
            "n_cross_pairs": int(tot_cp),
            "R_fro_norm": float(np.linalg.norm(R_mat, "fro")),
            "R_anti_fro_norm": float(np.linalg.norm(R_anti, "fro")),
            "R_anti_fraction": anti_frac,
            "R_excess_above_shuffle_mean_fro": float(np.linalg.norm(R_excess, "fro")),
            "R_excess_anti_fraction": excess_anti_frac,
            "R_shuffle_mean_vs_exact_fro_err": shuf_mean_check_err,
            "null_anti_fro_mean": float(np.mean(null_anti)),
            "null_anti_fro_99pct": float(np.quantile(null_anti, 0.99)),
            "mean_cross_displacement_vec": [float(mean_disp[0]), float(mean_disp[1])],
            "mean_cross_displacement_norm": float(np.linalg.norm(mean_disp)),
            "rms_cross_displacement": float(np.sqrt(max(msd_cross, 0.0))),
        }
        print(f"  [{label}] cross_pairs={int(tot_cp):,}, R_excess_anti_frac={excess_anti_frac:.3f}, "
              f"|mean_disp|={res_ct['mean_cross_displacement_norm']:.3f}, rms_disp={res_ct['rms_cross_displacement']:.3f}")
        return res_ct

    cross_audit = {
        "day2_to_day4": cross_time_operator_audit(days == 2.0, days == 4.0, "Day2->Day4"),
        "day4_to_day6": cross_time_operator_audit(days == 4.0, days == 6.0, "Day4->Day6"),
        "day4_well1_vs_well2_control": cross_time_operator_audit(
            (days == 4.0) & (wells == 1), (days == 4.0) & (wells == 2), "Day4 Well1-vs-Well2 (same-time control)"
        ),
    }

    # ------------------------------------------------------------------
    # Audit 5: Quantitative Capture-Gauge Drift Sensitivity (Pillar I: Delta b = -D grad log c)
    # ------------------------------------------------------------------
    # Estimate effective 2-day diffusivity D_eff = Sigma_pair(Day 4) / (2 * 2 days) (in standardized SPRING units / day)
    Sigma_d4 = np.array(disp_audit["day_4_all"]["cov_matrix"])
    # Note: pair separation variance E[|X_a - X_b|^2] = 2 * D * (2 * mean_age) ~ 4 * D * dt_eff (dt_eff ~ 2 days)
    D_eff_per_day = Sigma_d4 / 4.0
    D_eff_op_norm = float(np.linalg.norm(D_eff_per_day, 2))
    # Empirical Day 2->4 net displacement speed per day:
    obs_speed_2to4 = cross_audit["day2_to_day4"]["mean_cross_displacement_norm"] / 2.0
    obs_rms_speed_2to4 = cross_audit["day2_to_day4"]["rms_cross_displacement"] / 2.0

    # Under a hypothetical smooth spatial capture-efficiency variation c(x) varying by a factor
    # R_cap in {1.25, 1.5, 2.0, 3.0} across a characteristic length scale L = 2.0 standardized SPRING units
    # (|grad log c| = log(R_cap) / L), our Pillar I theorem predicts an UNOBSERVABLE phantom gradient drift
    #   |Delta b| = |D_eff grad log c|
    # while leaving EVERY observed snapshot, clonal pair, and cross-time coupling invariant!
    L_char = 2.0
    gauge_sensitivity = []
    for r_cap in [1.25, 1.5, 2.0, 3.0]:
        grad_log_c = float(np.log(r_cap) / L_char)
        phantom_drift_per_day = D_eff_op_norm * grad_log_c
        gauge_sensitivity.append({
            "capture_ratio_across_manifold": r_cap,
            "grad_log_c_mag": round(grad_log_c, 4),
            "phantom_drift_speed_per_day": round(phantom_drift_per_day, 4),
            "fraction_of_obs_mean_speed_2to4": round(phantom_drift_per_day / max(obs_speed_2to4, 1e-12), 4),
            "fraction_of_obs_rms_speed_2to4": round(phantom_drift_per_day / max(obs_rms_speed_2to4, 1e-12), 4),
        })

    summary = {
        "dataset": "Weinreb et al. (Science 2020) LARRY inVitro Hematopoiesis (GSE140802)",
        "file_receipts": file_receipts,
        "census": census,
        "positive_kernel_Q_audit": kernel_audit,
        "within_clone_dispersion_audit": disp_audit,
        "cross_time_R_audit": cross_audit,
        "capture_gauge_sensitivity": {
            "D_eff_per_day": [[round(float(v), 6) for v in row] for row in D_eff_per_day],
            "D_eff_op_norm_per_day": round(D_eff_op_norm, 6),
            "obs_mean_speed_day2_to_4_per_day": round(obs_speed_2to4, 6),
            "obs_rms_speed_day2_to_4_per_day": round(obs_rms_speed_2to4, 6),
            "scenarios": gauge_sensitivity,
        },
        "honest_scope_caveat": (
            "LARRY inVitro profiles only 3 discrete timepoints (Days 2, 4, 6) without continuous-time "
            "ancestry dates or state-calibrated capture fractions. Per Pillar V (discrete-grid coordinate-loop "
            "obstruction) and Pillar I (capture gauge c(x,t)), this audit quantifies empirical operator "
            "conditioning, Killing-symmetry breaking via anisotropic dispersion, cross-time irreversibility "
            "relative to same-time split-well controls, and gauge-induced drift sensitivity — without claiming "
            "unique nonparametric drift recovery from 3 discrete snapshots."
        ),
        "runtime_sec": round(time.time() - t0, 2),
    }

    out_path = os.path.join(out_dir, "larry_audit_summary.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(summary, fh, indent=2)
        fh.write("\n")
    print(f"\n[larry_audit] COMPLETE in {summary['runtime_sec']} s -> {out_path}")


if __name__ == "__main__":
    main()
