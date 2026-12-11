#!/usr/bin/env python3
"""Reproduce Table 1, the eps = 10^-80 sensitivity check, and Figures 2--3.

Implements the exact channel model, eight-dimensional reconciliation capacity
I_8(snr), Chernoff tail upper bounds, conservative tangent-score grid rounding,
and finite-key rate formulas of Theorem 4.1 and Appendix E.

Usage:
    python3 numerics/reproduce_numerics.py --table
    python3 numerics/reproduce_numerics.py --figures --outdir numerics/output
    python3 numerics/reproduce_numerics.py --all --outdir numerics/output

Dependencies: Python 3.9+, numpy (and matplotlib only for --figures).
"""

from __future__ import annotations

import argparse
import math
from pathlib import Path
import numpy as np

# ---------------------------------------------------------------------------
# Quadrature helpers (dependency-free composite Gauss-Legendre)
# ---------------------------------------------------------------------------

_GL_X, _GL_W = np.polynomial.legendre.leggauss(48)


def _quad_gl(func, a: float, b: float, panels: int = 16) -> float:
    edges = np.linspace(a, b, panels + 1)
    total = 0.0
    for i in range(panels):
        lo, hi = edges[i], edges[i + 1]
        mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
        vals = func(mid + half * _GL_X)
        total += half * float(np.dot(_GL_W, vals))
    return total


# ---------------------------------------------------------------------------
# Gaussian Holevo information and exact tangent gradient (Appendix A)
# ---------------------------------------------------------------------------

def thermal_entropy_bits(x: float) -> float:
    if x <= 0.0:
        return 0.0
    return (x + 1.0) * math.log2(x + 1.0) - x * math.log2(x)


def holevo_bits(s_a: float, s_b: float, zeta: float) -> float:
    d_val = math.sqrt((s_a + s_b - 1.0) ** 2 - 4.0 * zeta * zeta)
    nu_p = d_val + abs(s_a - s_b)
    nu_m = d_val - abs(s_a - s_b)
    nu_c = 2.0 * s_a - 1.0 - 2.0 * zeta * zeta / s_b
    return (
        thermal_entropy_bits((nu_p - 1.0) / 2.0)
        + thermal_entropy_bits((nu_m - 1.0) / 2.0)
        - thermal_entropy_bits((nu_c - 1.0) / 2.0)
    )


def holevo_gradient_bits(s_a: float, s_b: float, zeta: float) -> tuple[float, float, float]:
    """Return (d chi / d s_A, d chi / d s_B, d chi / d Re(zeta)) at real zeta."""
    x, y, z = s_a, s_b, zeta
    d_val = math.sqrt((x + y - 1.0) ** 2 - 4.0 * z * z)
    n1 = (d_val + x - y - 1.0) / 2.0
    n2 = (d_val - x + y - 1.0) / 2.0
    nc = (x * y - z * z) / y - 1.0
    l1 = math.log2(1.0 + 1.0 / n1)
    l2 = math.log2(1.0 + 1.0 / n2)
    lc = math.log2(1.0 + 1.0 / nc)
    s_d = (x + y - 1.0) / d_val
    w_a = 0.5 * l1 * (s_d + 1.0) + 0.5 * l2 * (s_d - 1.0) - lc
    w_b = 0.5 * l1 * (s_d - 1.0) + 0.5 * l2 * (s_d + 1.0) - lc * (z * z) / (y * y)
    w_re = 2.0 * z * (lc / y - (l1 + l2) / d_val)
    return w_a, w_b, w_re


# ---------------------------------------------------------------------------
# Eight-dimensional reconciliation capacity I_8(snr) (Appendix E.1)
# ---------------------------------------------------------------------------

def _c_bin_vec(s_arr: np.ndarray) -> np.ndarray:
    """Vectorised binary-input AWGN capacity C_bin(s) in bits."""
    # Gauss-Hermite integration over N ~ N(0, 1)
    gh_x, gh_w = np.polynomial.hermite.hermgauss(64)
    z = math.sqrt(2.0) * gh_x[None, :]          # (1, K)
    w = gh_w[None, :] / math.sqrt(math.pi)      # (1, K)
    s = np.maximum(s_arr[:, None], 0.0)         # (M, 1)
    arg = -2.0 * s - 2.0 * np.sqrt(s) * z
    # Numerically stable log2(1 + exp(arg))
    log2_term = np.where(
        arg > 40.0,
        arg / math.log(2.0),
        np.where(arg < -40.0, 0.0, np.log1p(np.exp(np.clip(arg, -40.0, 40.0))) / math.log(2.0)),
    )
    return np.where(s_arr <= 0.0, 0.0, 1.0 - np.sum(w * log2_term, axis=1))


def i8_capacity(snr: float) -> float:
    """8D reconciliation information I_8(snr) = 2 E_{W ~ chi^2_8}[C_bin(snr * W / 8)]."""
    def integrand(w: np.ndarray) -> np.ndarray:
        pdf = (w ** 3) * np.exp(-0.5 * w) / 96.0
        return pdf * _c_bin_vec(snr * w / 8.0)

    return 2.0 * _quad_gl(integrand, 0.0, 60.0, panels=24)


# ---------------------------------------------------------------------------
# Operating-point evaluation (Theorem 4.1 & Appendix E.2)
# ---------------------------------------------------------------------------

def evaluate_point(
    distance_km: float,
    n: int,
    xi: float,
    v_a: float = 2.0,
    beta_net: float = 0.90,
    target_eps: float = 1e-10,
    delta_r: float = 2.0 ** -18,
    j_dir: int = 2 ** 22,
    r_max: float = float(2 ** 16),
    h_grid: float = 1e-12,
    v_score: float = 14.0,
    v_energy: float = 49.0,
) -> dict[str, float]:
    """Evaluate all finite-key budget terms and security error at one distance."""
    eta_ch = 10.0 ** (-0.02 * distance_km)
    s_a0 = 1.0 + v_a / 2.0
    s_b0 = 1.0 + eta_ch * (v_a + xi) / 2.0
    zeta0 = 0.5 * math.sqrt(eta_ch * v_a * (v_a + 2.0))
    snr = eta_ch * v_a / (2.0 + eta_ch * xi)

    i8 = i8_capacity(snr)
    m = math.ceil(n * (2.0 - beta_net * i8))
    chi0 = holevo_bits(s_a0, s_b0, zeta0)
    r_inf = max(0.0, beta_net * i8 - chi0)

    kp_en = 1.0 + math.sqrt(2.0 * v_energy / n) + v_energy / n
    kp_sc = 1.0 + math.sqrt(2.0 * v_score / n) + v_score / n
    a_plus = s_a0 * kp_en
    b_plus = s_b0 * kp_en
    if r_max < math.sqrt(n * b_plus):
        raise ValueError(f"r_max={r_max} < sqrt(n B_+)={math.sqrt(n * b_plus):.2f}")

    k_cut = math.ceil(n * (a_plus + b_plus - 2.0 + 0.01))
    o_param = k_cut / n + 0.1
    eta = o_param / (1.0 + o_param)

    eps_r = target_eps / 2.0
    eps_pa = target_eps / 2.0
    r_tag = math.ceil(math.log2(4.0 / target_eps)) if target_eps != 1e-10 else 36

    r_cap = n * (a_plus + b_plus)
    s_gam = 2 * n + k_cut + 1
    n_bin = n + k_cut - 3
    p_bin = k_cut / n_bin
    d_kl = p_bin * math.log(p_bin / eta) + (1.0 - p_bin) * math.log((1.0 - p_bin) / (1.0 - eta))
    log_qbar = s_gam - r_cap + s_gam * math.log(r_cap / s_gam)
    qbar = math.exp(log_qbar) if log_qbar > -700.0 else 0.0

    log_bnk = (
        math.log(k_cut + 1)
        + 2.0 * math.log(n + k_cut - 1)
        + 2.0 * math.log(n + k_cut - 2)
        - math.log(n - 1)
        - math.log(n - 3)
    )
    log_eps_df = log_bnk - n_bin * d_kl
    eps_df_bar = math.exp(log_eps_df) if log_eps_df > -700.0 else 0.0
    log_m_eta = (
        math.log(n - 1)
        + 2.0 * math.log(n - 2)
        + math.log(n - 3)
        - math.log(12.0)
        + 4.0 * math.log(eta / (1.0 - eta))
    )
    log_c = log_m_eta - math.log1p(-eps_df_bar)
    log2_c = log_c / math.log(2.0)

    t = math.ceil(log_c + math.log(8.0) - 2.0 * math.log(eps_r))
    u = math.ceil(log_c + math.log(48.0) - 2.0 * math.log(eps_r))
    if not (0 < u < n / 2):
        raise ValueError(f"Admissibility failed: u={u} not in (0, n/2)")

    # Reference point and conservative grid rounding (Appendices A.3 & E.2)
    s_a_ref, s_b_ref = (s_a0, s_b0) if xi > 0.0 else (s_a0 + n ** -0.5, s_b0 + n ** -0.5)
    w_a, w_b, w_re = holevo_gradient_bits(s_a_ref, s_b_ref, zeta0)
    c_star = holevo_bits(s_a_ref, s_b_ref, zeta0) - (w_a * s_a_ref + w_b * s_b_ref + w_re * zeta0)

    c_rnd = math.ceil(c_star / h_grid) * h_grid
    w_a_rnd = (math.ceil(w_a / h_grid) + 1) * h_grid
    w_b_rnd = (math.ceil(w_b / h_grid) + 1) * h_grid
    w_re_rnd = round(w_re / h_grid) * h_grid

    kappa_h = w_b_rnd
    a_coef = -(w_re_rnd / 2.0) / kappa_h
    mu0 = (w_a_rnd * s_a0 + w_b_rnd * s_b0 + w_re_rnd * zeta0) / kappa_h
    b_rec = (
        delta_r * math.sqrt(b_plus)
        + 0.25 * (delta_r ** 2)
        + 4.0 * abs(a_coef) * math.sqrt(a_plus) * (0.5 * delta_r + math.sqrt(8.0 * b_plus) / j_dir)
    )
    tau = mu0 * kp_sc + b_rec
    km_u = 1.0 - math.sqrt(2.0 * u / n)
    chi_bar = c_rnd + kappa_h * (tau / km_u)

    delta_th = ((2.0 + math.sqrt(2.0)) * math.sqrt(n * t) + t) / math.log(2.0)
    pa_bits = 2.0 * math.log2(1.0 / eps_pa)

    rate_fin = 2.0 - m / n - chi_bar - (r_tag + delta_th + log2_c + pa_bits) / n
    err_comp = 2.0 * math.exp(0.5 * (log_c + max(math.log(2.0) - t, -u)))
    sec_err = 2.0 * math.sqrt(qbar) + err_comp + (2.0 ** -r_tag) + 0.5 * eps_pa

    return {
        "distance_km": distance_km,
        "n": n,
        "xi": xi,
        "target_eps": target_eps,
        "syndrome_per_sig": m / n,
        "chi0": chi0,
        "chi_bar": chi_bar,
        "holevo_inflation": chi_bar - chi0,
        "smoothing_per_sig": delta_th / n,
        "df_per_sig": log2_c / n,
        "ver_tag_per_sig": r_tag / n,
        "pa_per_sig": pa_bits / n,
        "r_inf": r_inf,
        "rate_fin": max(0.0, rate_fin),
        "rate_fin_signed": rate_fin,
        "sec_err": sec_err,
        "honest_rej": math.exp(-v_score) + 2.0 * math.exp(-v_energy),
        "t": t,
        "u": u,
        "r_tag": r_tag,
    }


def print_table1() -> None:
    res10 = evaluate_point(distance_km=10.0, n=10**8, xi=0.01, target_eps=1e-10)
    res80 = evaluate_point(distance_km=10.0, n=10**8, xi=0.01, target_eps=1e-80)

    print("=== Table 1: Key-rate budget at 10 km (n = 10^8, V_A = 2, xi = 0.01, beta_net = 0.90) ===")
    print(f"{'Contribution':44s} {'Asymptotic':>12s} {'eps=1e-10':>12s} {'eps=1e-80':>12s}")
    print("-" * 84)
    print(f"{'Raw-key target':44s} {2.0:12.3f} {2.0:12.3f} {2.0:12.3f}")
    print(f"{'Syndrome leakage':44s} {-res10['syndrome_per_sig']:12.4f} {-res10['syndrome_per_sig']:12.4f} {-res80['syndrome_per_sig']:12.4f}")
    print(f"{'Holevo information at design, chi(g_0)':44s} {-res10['chi0']:12.4f} {-res10['chi0']:12.4f} {-res80['chi0']:12.4f}")
    print(f"{'Inflation of Holevo bound, chi_bar - chi(g0)':44s} {'---':>12s} {-res10['holevo_inflation']:12.5f} {-res80['holevo_inflation']:12.5f}")
    print(f"{'Gaussian smoothing':44s} {'---':>12s} {-res10['smoothing_per_sig']:12.3e} {-res80['smoothing_per_sig']:12.3e}")
    print(f"{'de Finetti reduction':44s} {'---':>12s} {-res10['df_per_sig']:12.3e} {-res80['df_per_sig']:12.3e}")
    print(f"{'Verification tag':44s} {'---':>12s} {-res10['ver_tag_per_sig']:12.3e} {-res80['ver_tag_per_sig']:12.3e}")
    print(f"{'Privacy amplification':44s} {'---':>12s} {-res10['pa_per_sig']:12.3e} {-res80['pa_per_sig']:12.3e}")
    print("-" * 84)
    print(f"{'Secret-key rate (bits/signal)':44s} {res10['r_inf']:12.4f} {res10['rate_fin']:12.4f} {res80['rate_fin']:12.4f}")
    print(f"\nRetention at eps=1e-10: {100.0 * res10['rate_fin'] / res10['r_inf']:.2f}%")
    print(f"Security error (1e-10): {res10['sec_err']:.3e} (t={res10['t']}, u={res10['u']}, r={res10['r_tag']})")
    print(f"Security error (1e-80): {res80['sec_err']:.3e} (t={res80['t']}, u={res80['u']}, r={res80['r_tag']})")
    print(f"Honest statistical rejection bound: < {res10['honest_rej']:.3e}")


def plot_figures(outdir: Path) -> None:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    outdir.mkdir(parents=True, exist_ok=True)
    plt.rcParams.update({
        "font.family": "serif",
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.22,
    })

    # Figure 2: Block-length dependence (xi = 0.01)
    dists_fig2 = np.linspace(0.0, 115.0, 231)
    fig, ax = plt.subplots(figsize=(5.4, 3.6))
    palette_fig2 = [(10**7, "#4059A0", r"$n = 10^7$"), (10**8, "#1F8A8C", r"$n = 10^8$"), (10**9, "#B56630", r"$n = 10^9$")]
    for n_val, col, lbl in palette_fig2:
        ys = [evaluate_point(float(d), n_val, 0.01)["rate_fin_signed"] for d in dists_fig2]
        mask = np.array(ys) >= 1e-3
        ax.semilogy(dists_fig2[mask], np.array(ys)[mask], color=col, lw=1.7, label=lbl)
    ys_inf = [evaluate_point(float(d), 10**8, 0.01)["r_inf"] for d in dists_fig2]
    mask_inf = np.array(ys_inf) >= 1e-3
    ax.semilogy(dists_fig2[mask_inf], np.array(ys_inf)[mask_inf], color="#8E3B63", lw=1.6, ls="--", label=r"$n \to \infty$")
    ax.set_xlim(0, 120)
    ax.set_ylim(1e-3, 1.0)
    ax.set_xlabel("Distance (km)")
    ax.set_ylabel(r"Key rate $\ell/n$ (bits per signal)")
    ax.legend(frameon=False)
    fig.tight_layout()
    fig.savefig(outdir / "block-length-rates.pdf")
    plt.close(fig)

    # Figure 3: Excess-noise dependence (n = 10^8)
    dists_fig3 = np.linspace(0.0, 50.0, 201)
    fig, ax = plt.subplots(figsize=(5.4, 3.6))
    palette_fig3 = [(0.0, "#4059A0", r"$\xi = 0$"), (0.005, "#1F8A8C", r"$\xi = 0.005$"), (0.01, "#B56630", r"$\xi = 0.01$"), (0.02, "#8E3B63", r"$\xi = 0.02$")]
    for xi_val, col, lbl in palette_fig3:
        ys = [evaluate_point(float(d), 10**8, xi_val)["rate_fin_signed"] for d in dists_fig3]
        mask = np.array(ys) >= 1e-3
        ax.semilogy(dists_fig3[mask], np.array(ys)[mask], color=col, lw=1.7, label=lbl)
    ax.set_xlim(0, 50)
    ax.set_ylim(1e-3, 1.0)
    ax.set_xlabel("Distance (km)")
    ax.set_ylabel(r"Key rate $\ell/n$ (bits per signal)")
    ax.legend(frameon=False)
    fig.tight_layout()
    fig.savefig(outdir / "excess-noise-rates.pdf")
    plt.close(fig)
    print(f"Saved figures to {outdir}/block-length-rates.pdf and {outdir}/excess-noise-rates.pdf")


def main() -> None:
    parser = argparse.ArgumentParser(description="Reproduce CVQKD Table 1 and Figures 2--3.")
    parser.add_argument("--table", action="store_true", help="Print Table 1 and eps=1e-80 check")
    parser.add_argument("--figures", action="store_true", help="Regenerate Figures 2--3 PDFs")
    parser.add_argument("--all", action="store_true", help="Run both --table and --figures")
    parser.add_argument("--outdir", type=Path, default=Path("numerics/output"), help="Output directory for figures")
    args = parser.parse_args()

    if not (args.table or args.figures or args.all):
        args.table = True
    if args.table or args.all:
        print_table1()
    if args.figures or args.all:
        plot_figures(args.outdir)


if __name__ == "__main__":
    main()
