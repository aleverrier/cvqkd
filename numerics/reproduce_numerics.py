#!/usr/bin/env python3
"""Reproduce Table 1, the eps = 10^-80 sensitivity check, and Figures 2--3.

Implements the exact channel model, eight-dimensional reconciliation capacity
I_8(snr), Chernoff tail upper bounds, conservative tangent-score grid rounding,
and finite-key rate formulas of Theorem 4.1 and Appendix E.

All Holevo values, gradients, conservative grid roundings, thresholds, and
Holevo caps are evaluated in 60-digit decimal arithmetic (Python stdlib
`decimal`) so that cancellation near the pure-loss boundary (xi = 0) never
breaks positive-semidefinite domination M_H - M_{H,*} > 0. Every operating
point checks strict PSD domination and upward rounding of c, A_+, B_+, tau,
and chi_bar explicitly. (For strict interval-arithmetic enclosures rather than
60-digit floating decimal arithmetic, use Arb/FLINT.)

Usage:
    python3 numerics/reproduce_numerics.py --table
    python3 numerics/reproduce_numerics.py --figures --outdir numerics/output
    python3 numerics/reproduce_numerics.py --all --outdir numerics/output

Dependencies: Python 3.9+, numpy (and matplotlib only for --figures).
"""

from __future__ import annotations

import argparse
from decimal import Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN, localcontext
import math
from pathlib import Path
import numpy as np

_PREC = 60
_EMIN = -999_999_999
_EMAX = 999_999_999

# ---------------------------------------------------------------------------
# High-precision decimal math helpers (stdlib only, 60-digit precision)
# ---------------------------------------------------------------------------

def _d_ln2() -> Decimal:
    with localcontext() as ctx:
        ctx.prec = _PREC + 10
        return Decimal(2).ln()


_LN2 = _d_ln2()


def _d_log2(x: Decimal) -> Decimal:
    return x.ln() / _LN2


def _d_ceil_grid(val: Decimal, step: Decimal) -> Decimal:
    q = (val / step).to_integral_value(rounding=ROUND_CEILING)
    return q * step


def _d_round_grid(val: Decimal, step: Decimal) -> Decimal:
    q = (val / step).to_integral_value(rounding=ROUND_HALF_EVEN)
    return q * step


# ---------------------------------------------------------------------------
# Gaussian Holevo information and exact tangent gradient (Appendix A)
# ---------------------------------------------------------------------------

def thermal_entropy_bits_dec(x: Decimal) -> Decimal:
    if x <= 0:
        return Decimal(0)
    return (x + 1) * _d_log2(x + 1) - x * _d_log2(x)


def holevo_bits_dec(s_a: Decimal, s_b: Decimal, zeta: Decimal) -> Decimal:
    with localcontext() as ctx:
        ctx.prec = _PREC
        d_val = ((s_a + s_b - 1) ** 2 - Decimal(4) * zeta * zeta).sqrt()
        nu_p = d_val + abs(s_a - s_b)
        nu_m = d_val - abs(s_a - s_b)
        nu_c = Decimal(2) * s_a - 1 - Decimal(2) * zeta * zeta / s_b
        return (
            thermal_entropy_bits_dec((nu_p - 1) / 2)
            + thermal_entropy_bits_dec((nu_m - 1) / 2)
            - thermal_entropy_bits_dec((nu_c - 1) / 2)
        )


def holevo_gradient_bits_dec(
    s_a: Decimal, s_b: Decimal, zeta: Decimal
) -> tuple[Decimal, Decimal, Decimal]:
    """Return exact (w_A, w_B, w_re) in 60-digit Decimal arithmetic at real zeta."""
    with localcontext() as ctx:
        ctx.prec = _PREC
        x, y, z = s_a, s_b, zeta
        d_val = ((x + y - 1) ** 2 - Decimal(4) * z * z).sqrt()
        n1 = (d_val + x - y - 1) / 2
        n2 = (d_val - x + y - 1) / 2
        nc = (x * y - z * z) / y - 1
        l1 = _d_log2(1 + Decimal(1) / n1)
        l2 = _d_log2(1 + Decimal(1) / n2)
        lc = _d_log2(1 + Decimal(1) / nc)
        s_d = (x + y - 1) / d_val
        w_a = (l1 * (s_d + 1) + l2 * (s_d - 1)) / 2 - lc
        w_b = (l1 * (s_d - 1) + l2 * (s_d + 1)) / 2 - lc * (z * z) / (y * y)
        w_re = Decimal(2) * z * (lc / y - (l1 + l2) / d_val)
        return +w_a, +w_b, +w_re


# ---------------------------------------------------------------------------
# Eight-dimensional reconciliation capacity I_8(snr) (Appendix E.1)
# ---------------------------------------------------------------------------

_GL_X, _GL_W = np.polynomial.legendre.leggauss(48)
_GH_X, _GH_W = np.polynomial.hermite.hermgauss(128)


def _quad_gl(func, a: float, b: float, panels: int = 24) -> float:
    edges = np.linspace(a, b, panels + 1)
    total = 0.0
    for i in range(panels):
        lo, hi = edges[i], edges[i + 1]
        mid, half = 0.5 * (lo + hi), 0.5 * (hi - lo)
        vals = func(mid + half * _GL_X)
        total += half * float(np.dot(_GL_W, vals))
    return total


def _c_bin_vec(s_arr: np.ndarray) -> np.ndarray:
    """Vectorised binary-input AWGN capacity C_bin(s) in bits."""
    z = math.sqrt(2.0) * _GH_X[None, :]
    w = _GH_W[None, :] / math.sqrt(math.pi)
    s = np.maximum(s_arr[:, None], 0.0)
    arg = -2.0 * s - 2.0 * np.sqrt(s) * z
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

    return 2.0 * _quad_gl(integrand, 0.0, 120.0, panels=48)


# ---------------------------------------------------------------------------
# Operating-point evaluation (Theorem 4.1 & Appendix E.2)
# ---------------------------------------------------------------------------

def evaluate_point(
    distance_km: float | str,
    n: int,
    xi: float | str,
    v_a: str = "2",
    beta_net: str = "0.90",
    target_eps: str = "1e-10",
    delta_r: Decimal = Decimal(2) ** -18,
    j_dir: int = 2 ** 22,
    r_max: Decimal = Decimal(2 ** 16),
    h_grid: Decimal = Decimal("1e-12"),
    v_score: int = 14,
    v_energy: int = 49,
) -> dict[str, object]:
    """Evaluate all finite-key budget terms, PSD-rounded witness, and error."""
    with localcontext() as ctx:
        ctx.prec = _PREC
        ctx.Emin = _EMIN
        ctx.Emax = _EMAX
        d_dec = Decimal(str(distance_km))
        n_dec = Decimal(n)
        xi_dec = Decimal(str(xi))
        va_dec = Decimal(v_a)
        beta_dec = Decimal(beta_net)
        eps_dec = Decimal(target_eps)

        eta_ch = Decimal(10) ** (Decimal("-0.02") * d_dec)
        s_a0 = Decimal(1) + va_dec / 2
        s_b0 = Decimal(1) + eta_ch * (va_dec + xi_dec) / 2
        zeta0 = (eta_ch * va_dec * (va_dec + 2)).sqrt() / 2
        snr = eta_ch * va_dec / (Decimal(2) + eta_ch * xi_dec)

        i8 = i8_capacity(float(snr))
        m = math.ceil(n * (2.0 - float(beta_dec) * i8))
        chi0 = holevo_bits_dec(s_a0, s_b0, zeta0)
        r_inf = max(0.0, float(beta_dec) * i8 - float(chi0))

        kp_en = Decimal(1) + (Decimal(2 * v_energy) / n_dec).sqrt() + Decimal(v_energy) / n_dec
        kp_sc = Decimal(1) + (Decimal(2 * v_score) / n_dec).sqrt() + Decimal(v_score) / n_dec
        a_plus = _d_ceil_grid(s_a0 * kp_en, h_grid)
        b_plus = _d_ceil_grid(s_b0 * kp_en, h_grid)
        if r_max < (n_dec * b_plus).sqrt():
            raise ValueError(f"r_max={r_max} < sqrt(n B_+)={(n_dec * b_plus).sqrt()}")

        k_cut = int((n_dec * (a_plus + b_plus - Decimal(2) + Decimal("0.01"))).to_integral_value(rounding=ROUND_CEILING))
        k_dec = Decimal(k_cut)
        o_param = k_dec / n_dec + Decimal("0.1")
        eta = o_param / (Decimal(1) + o_param)

        eps_r = eps_dec / 2
        eps_pa = eps_dec / 2
        r_tag = (
            36
            if eps_dec == Decimal("1e-10")
            else int(_d_log2(Decimal(4) / eps_dec).to_integral_value(rounding=ROUND_CEILING))
        )

        r_cap = n_dec * (a_plus + b_plus)
        s_gam = Decimal(2 * n + k_cut + 1)
        n_bin = Decimal(n + k_cut - 3)
        p_bin = k_dec / n_bin
        d_kl = p_bin * (p_bin / eta).ln() + (Decimal(1) - p_bin) * ((Decimal(1) - p_bin) / (Decimal(1) - eta)).ln()
        log_qbar = s_gam - r_cap + s_gam * (r_cap / s_gam).ln()
        # Keep exact positive exponential bounds in extended-exponent Decimal;
        # add a generous 1e-45 pad in log space to cover 60-digit log cancellation.
        log_pad = Decimal("1e-45")
        qbar_half_upper = ((log_qbar + log_pad) / 2).exp()

        log_bnk = (
            Decimal(k_cut + 1).ln()
            + Decimal(2) * Decimal(n + k_cut - 1).ln()
            + Decimal(2) * Decimal(n + k_cut - 2).ln()
            - Decimal(n - 1).ln()
            - Decimal(n - 3).ln()
        )
        log_eps_df = log_bnk - n_bin * d_kl
        eps_df_upper = (log_eps_df + log_pad).exp()
        if eps_df_upper >= 1:
            raise ValueError(f"Frame tail bound >= 1: {eps_df_upper}")
        log_m_eta = (
            Decimal(n - 1).ln()
            + Decimal(2) * Decimal(n - 2).ln()
            + Decimal(n - 3).ln()
            - Decimal(12).ln()
            + Decimal(4) * (eta / (Decimal(1) - eta)).ln()
        )
        # Round (1 - eps_df_upper) downward and pad log_c upward so log_c never
        # underestimates ln(m_{n,eta} / (1 - eps_df)) due to 60-digit rounding.
        with localcontext() as floor_ctx:
            floor_ctx.prec = _PREC
            floor_ctx.Emin = _EMIN
            floor_ctx.Emax = _EMAX
            floor_ctx.rounding = ROUND_FLOOR
            one_minus_eps = Decimal(1) - eps_df_upper
        log_c = log_m_eta - one_minus_eps.ln() + log_pad
        log2_c = log_c / _LN2

        t = int((log_c + Decimal(8).ln() - Decimal(2) * eps_r.ln()).to_integral_value(rounding=ROUND_CEILING))
        u = int((log_c + Decimal(48).ln() - Decimal(2) * eps_r.ln()).to_integral_value(rounding=ROUND_CEILING))
        if not (0 < u < n / 2):
            raise ValueError(f"Admissibility failed: u={u} not in (0, n/2)")

        # Reference point and conservative grid rounding (Appendices A.3 & E.2)
        if xi_dec > 0:
            s_a_ref, s_b_ref = s_a0, s_b0
        else:
            shift = Decimal(1) / n_dec.sqrt()
            s_a_ref, s_b_ref = s_a0 + shift, s_b0 + shift

        w_a, w_b, w_re = holevo_gradient_bits_dec(s_a_ref, s_b_ref, zeta0)
        c_star = holevo_bits_dec(s_a_ref, s_b_ref, zeta0) - (w_a * s_a_ref + w_b * s_b_ref + w_re * zeta0)

        c_rnd = _d_ceil_grid(c_star, h_grid)
        w_a_rnd = _d_ceil_grid(w_a, h_grid) + h_grid
        w_b_rnd = _d_ceil_grid(w_b, h_grid) + h_grid
        w_re_rnd = _d_round_grid(w_re, h_grid)

        # Verify strict PSD domination M_H - M_{H,*} > 0 and c >= c_*
        da = w_a_rnd - w_a
        db = w_b_rnd - w_b
        d_off = (w_re_rnd - w_re) / 2
        if not (c_rnd >= c_star and da >= h_grid and db >= h_grid and da * db - d_off * d_off > 0):
            raise AssertionError(f"Conservative rounding failed at d={distance_km}, n={n}, xi={xi}")

        kappa_h = w_b_rnd
        # Round the weighted score threshold first, then normalise by kappa_h,
        # matching the archived outward-rounded design convention.
        mu0_h = w_a_rnd * s_a0 + w_b_rnd * s_b0 + w_re_rnd * zeta0
        b_rec_h = (
            kappa_h * (delta_r * b_plus.sqrt() + delta_r * delta_r / 4)
            + Decimal(2) * abs(w_re_rnd) * a_plus.sqrt()
            * (delta_r / 2 + (Decimal(8) * b_plus).sqrt() / Decimal(j_dir))
        )
        tau_h = _d_ceil_grid(mu0_h * kp_sc + b_rec_h, h_grid)
        km_u = Decimal(1) - (Decimal(2 * u) / n_dec).sqrt()
        chi_bar = _d_ceil_grid(c_rnd + tau_h / km_u, h_grid)

        delta_th = ((Decimal(2) + Decimal(2).sqrt()) * (n_dec * Decimal(t)).sqrt() + Decimal(t)) / _LN2
        pa_bits = Decimal(2) * _d_log2(Decimal(1) / eps_pa)

        ell_real = Decimal(2) * n_dec - n_dec * chi_bar - Decimal(m) - Decimal(r_tag) - delta_th - log2_c - pa_bits
        rate_fin_signed = float(ell_real / n_dec)
        err_comp = Decimal(2) * ((log_c + max(_LN2 - Decimal(t), -Decimal(u))) / 2).exp()
        sec_err = Decimal(2) * qbar_half_upper + err_comp + (Decimal(2) ** -r_tag) + eps_pa / 2
        if sec_err >= eps_dec:
            raise AssertionError(f"Security error {sec_err} >= {eps_dec} at d={distance_km}")

        ell_floor = max(0, int(ell_real.to_integral_value(rounding=ROUND_FLOOR)))
        return {
            "distance_km": float(d_dec),
            "n": n,
            "xi": float(xi_dec),
            "target_eps": float(eps_dec),
            "w_b_exact": str(w_b),
            "w_b_rounded": str(w_b_rnd),
            "c_rounded": str(c_rnd),
            "chi_bar_rounded": str(chi_bar),
            "syndrome_per_sig": m / n,
            "chi0": float(chi0),
            "chi_bar": float(chi_bar),
            "holevo_inflation": float(chi_bar - chi0),
            "smoothing_per_sig": float(delta_th / n_dec),
            "df_per_sig": float(log2_c / n_dec),
            "ver_tag_per_sig": r_tag / n,
            "pa_per_sig": float(pa_bits / n_dec),
            "r_inf": r_inf,
            "rate_fin": ell_floor / n,
            "rate_fin_signed": rate_fin_signed,
            "ell_floor": ell_floor,
            "sec_err": float(sec_err),
            "honest_rej": math.exp(-v_score) + 2.0 * math.exp(-v_energy),
            "t": t,
            "u": u,
            "r_tag": r_tag,
        }


def print_table1() -> None:
    res10 = evaluate_point("10.0", n=10**8, xi="0.01", target_eps="1e-10")
    res80 = evaluate_point("10.0", n=10**8, xi="0.01", target_eps="1e-80")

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
    print(f"Honest statistical rejection bound: {res10['honest_rej']:.4e} (< 8.32e-07)")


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

    # Common distance grid matching the archived figures (1 km + 0.1 km near crossings)
    fine_windows = [(18, 19), (26, 27), (35, 36), (39, 41), (42, 44), (46, 48), (62, 63), (67, 68)]
    common_tenths = {d * 10 for d in range(0, 121)}
    for lo, hi in fine_windows:
        common_tenths.update(range(lo * 10, hi * 10 + 1))
    fig2_grid = [f"{k // 10}.{k % 10}" for k in sorted(common_tenths)]
    fig3_grid = [f"{k // 10}.{k % 10}" for k in sorted(common_tenths) if k <= 500]

    # Figure 2: Block-length dependence (xi = 0.01, common Table 2 grid up to 120 km)
    fig, ax = plt.subplots(figsize=(5.4, 3.6))
    palette_fig2 = [
        (10**7, "#4059A0", r"$n = 10^7$"),
        (10**8, "#1F8A8C", r"$n = 10^8$"),
        (10**9, "#B56630", r"$n = 10^9$"),
    ]
    xs2 = np.array([float(d) for d in fig2_grid])
    for n_val, col, lbl in palette_fig2:
        ys = np.array([float(evaluate_point(d, n_val, "0.01")["rate_fin"]) for d in fig2_grid])
        ys_plot = np.where(ys > 0.0, ys, np.nan)
        ax.semilogy(xs2, ys_plot, color=col, lw=1.7, label=lbl)
    ys_inf = np.array([float(evaluate_point(d, 10**8, "0.01")["r_inf"]) for d in fig2_grid])
    ax.semilogy(xs2, np.where(ys_inf > 0.0, ys_inf, np.nan), color="#8E3B63", lw=1.6, ls="--", label=r"$n \to \infty$")
    ax.set_xlim(0, 120)
    ax.set_ylim(1e-3, 1.0)
    ax.set_xlabel("Distance (km)")
    ax.set_ylabel(r"Key rate $\ell/n$ (bits per signal)")
    ax.legend(frameon=False)
    fig.tight_layout()
    fig.savefig(outdir / "block-length-rates.pdf")
    plt.close(fig)

    # Figure 3: Excess-noise dependence (n = 10^8, common Table 2 grid up to 50 km)
    fig, ax = plt.subplots(figsize=(5.4, 3.6))
    palette_fig3 = [
        ("0", "#4059A0", r"$\xi = 0$"),
        ("0.005", "#1F8A8C", r"$\xi = 0.005$"),
        ("0.01", "#B56630", r"$\xi = 0.01$"),
        ("0.02", "#8E3B63", r"$\xi = 0.02$"),
    ]
    xs3 = np.array([float(d) for d in fig3_grid])
    for xi_str, col, lbl in palette_fig3:
        ys = np.array([float(evaluate_point(d, 10**8, xi_str)["rate_fin"]) for d in fig3_grid])
        ys_plot = np.where(ys > 0.0, ys, np.nan)
        ax.semilogy(xs3, ys_plot, color=col, lw=1.7, label=lbl)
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
