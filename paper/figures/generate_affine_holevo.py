"""Generate publication-quality Figure 1 (affine Holevo tangent bound) for v0.36.

Deterministic plot of the exact Appendix A Holevo formula with Computer Modern
typography and palette matching Figures 2--3.
"""

from pathlib import Path
import os

os.environ.setdefault("MPLCONFIGDIR", "/tmp/cvqkd-v036-matplotlib")
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

OUT = Path(__file__).resolve().parent
BASE = OUT / "affine-holevo-plot"


def thermal_entropy(occupation):
    occupation = np.asarray(occupation, dtype=float)
    if np.any(occupation < -1e-12):
        raise ValueError("Negative thermal occupation")
    occupation = np.maximum(occupation, 0.0)
    result = (occupation + 1.0) * np.log2(occupation + 1.0)
    positive = occupation > 0.0
    return result - np.where(
        positive, occupation * np.log2(np.where(positive, occupation, 1.0)), 0.0
    )


def holevo(x, y, z):
    determinant = x * y - np.abs(z) ** 2
    discriminant = np.sqrt((x + y - 1.0) ** 2 - 4.0 * np.abs(z) ** 2)
    n1 = (discriminant + x - y - 1.0) / 2.0
    n2 = (discriminant - x + y - 1.0) / 2.0
    nc = determinant / y - 1.0
    return thermal_entropy(n1) + thermal_entropy(n2) - thermal_entropy(nc)


def gradient(x, y, z):
    discriminant = np.sqrt((x + y - 1.0) ** 2 - 4.0 * abs(z) ** 2)
    n1 = (discriminant + x - y - 1.0) / 2.0
    n2 = (discriminant - x + y - 1.0) / 2.0
    nc = (x * y - abs(z) ** 2) / y - 1.0
    l1, l2, lc = np.log2(1.0 + 1.0 / np.array([n1, n2, nc]))
    ratio = (x + y - 1.0) / discriminant
    wa = l1 * (ratio + 1.0) / 2.0 + l2 * (ratio - 1.0) / 2.0 - lc
    wb = l1 * (ratio - 1.0) / 2.0 + l2 * (ratio + 1.0) / 2.0 - lc * abs(z) ** 2 / y ** 2
    wr = -2.0 * np.real(z) * (l1 + l2) / discriminant + 2.0 * np.real(z) * lc / y
    wi = -2.0 * np.imag(z) * (l1 + l2) / discriminant + 2.0 * np.imag(z) * lc / y
    return np.array([wa, wb, wr, wi])


x, y_star, z = 2.0, 2.0, 1.0
g_star = np.array([x, y_star, z, 0.0])
chi_star = float(holevo(x, y_star, z))
grad = gradient(x, y_star, z)
kappa = grad[1]
a = -(grad[2] + 1j * grad[3]) / (2.0 * kappa)
delta = grad[0] / kappa - abs(a) ** 2
c = chi_star - float(grad @ g_star)
y_min = max(1.0 + abs(z) ** 2 / x, abs(z) ** 2 / (x - 1.0))
y = np.sort(np.r_[np.linspace(y_min, 4.0, 1001), y_star])
chi = holevo(x, y, z)
mu = y + (abs(a) ** 2 + delta) * x - 2.0 * np.real(np.conj(a) * z)
tangent = c + kappa * mu

# Exact mathematical consistency checks
assert kappa > 0.0 and delta >= 0.0
assert np.all(x * y - abs(z) ** 2 >= np.maximum(x, y) - 1e-12)
assert float(np.min(tangent - chi)) >= -1e-11
at_star = int(np.where(y == y_star)[0][0])
assert abs(float(tangent[at_star]) - chi_star) < 1e-12
step = 1e-5
fd = float((holevo(x, y_star + step, z) - holevo(x, y_star - step, z)) / (2.0 * step))
assert abs(fd - kappa) < 1e-8
assert np.max(np.abs(tangent - (chi_star + kappa * (y - y_star)))) < 1e-12

# Match paper's Computer Modern / Latin Modern serif typography and Figs. 2-3 palette
plt.rcParams.update({
    "text.usetex": True,
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman"],
    "text.latex.preamble": r"\usepackage{amsmath,amssymb}",
    "font.size": 10.5,
    "axes.labelsize": 11.0,
    "axes.titlesize": 11.0,
    "axes.linewidth": 0.7,
    "xtick.labelsize": 9.8,
    "ytick.labelsize": 9.8,
    "savefig.facecolor": "white",
})

blue = "#4059A0"     # matches curve0 in Figs. 2-3
sienna = "#B56630"   # matches curve2 in Figs. 2-3
ink = "#222222"
gray = "#666666"
grid_col = "#D8DCE3"

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.6, 3.65))
fig.subplots_adjust(left=0.075, right=0.985, bottom=0.16, top=0.87, wspace=0.30)

# Panel (a): Physical domain slice
real_z = np.linspace(0.0, 1.95, 1001)
boundary = np.maximum(1.0 + real_z ** 2 / x, real_z ** 2 / (x - 1.0))
ax1.grid(True, linestyle="-", linewidth=0.45, color=grid_col, alpha=0.8, zorder=0)
ax1.fill_between(real_z, boundary, 4.15, color=blue, alpha=0.11, linewidth=0, zorder=1)
ax1.plot(real_z, boundary, color=blue, linewidth=1.7, zorder=2)
ax1.plot([z, z], [y_min, 4.0], color=gray, linestyle=(0, (4, 3)), linewidth=1.25, zorder=3)
ax1.scatter([z], [y_star], color=ink, s=34, zorder=5)
ax1.annotate(r"$g_*$", (z, y_star), xytext=(8, 6), textcoords="offset points", fontsize=12, color=ink)
ax1.text(0.36, 3.22, r"$\mathcal{G}$", fontsize=20, color=ink)
ax1.text(0.16, 0.94, r"unphysical", fontsize=9.8, color=gray, va="top")
ax1.text(1.045, 3.82, r"$\operatorname{Re}\zeta=1$", fontsize=10.0, color=gray)
ax1.set(
    xlim=(0.0, 1.95),
    ylim=(0.65, 4.15),
    xlabel=r"$\operatorname{Re}\zeta$",
    ylabel=r"$s_B$",
)
ax1.set_xticks([0.0, 0.5, 1.0, 1.5])
ax1.set_yticks([1.0, 2.0, 3.0, 4.0])
ax1.set_title(r"\textbf{(a)} Location of the reference point", loc="left", pad=10)

# Panel (b): Holevo curve and affine tangent
ax2.grid(True, linestyle="-", linewidth=0.45, color=grid_col, alpha=0.8, zorder=0)
ax2.fill_between(y, chi, tangent, color=sienna, alpha=0.09, linewidth=0, zorder=1)
ax2.plot(y, chi, color=blue, linewidth=2.0, label=r"Holevo function $\chi(g)$", zorder=3)
ax2.plot(
    y, tangent, color=sienna, linewidth=1.7, linestyle=(0, (5, 2.5)),
    label=r"Tangent bound $c+\kappa_{\mathrm{H}}\mu_g$", zorder=3,
)
ax2.plot([y_star, y_star], [0.0, chi_star], color=gray, linestyle=(0, (2, 2.5)), linewidth=0.85, zorder=2)
ax2.plot([1.45, y_star], [chi_star, chi_star], color=gray, linestyle=(0, (2, 2.5)), linewidth=0.85, zorder=2)
ax2.scatter([y_star], [chi_star], facecolor="white", edgecolor=ink, linewidth=1.25, s=42, zorder=5)
ax2.annotate(
    r"Same value and slope\\" + r"at $g_*$ ($s_B=2$)",
    xy=(y_star, chi_star),
    xytext=(2.98, 0.95),
    ha="center",
    va="center",
    fontsize=9.8,
    color=ink,
    bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.9, "pad": 2.5},
    arrowprops={"arrowstyle": "->,head_width=0.22,head_length=0.32", "linewidth": 0.95, "color": "#333333", "shrinkB": 5},
)
ax2.set(
    xlim=(1.45, 4.03),
    ylim=(0.0, 5.0),
    xlabel=r"$s_B$ along the line $\operatorname{Re}\zeta=1$",
    ylabel=r"Information (bits per signal)",
)
ax2.set_xticks([1.5, 2.0, 2.5, 3.0, 3.5, 4.0])
ax2.set_yticks([0, 1, 2, 3, 4, 5])
ax2.set_title(r"\textbf{(b)} Tangency to the Holevo curve", loc="left", pad=10)
ax2.legend(loc="upper left", frameon=False, fontsize=9.8, handlelength=2.3, borderaxespad=0.4)

for ax in (ax1, ax2):
    ax.spines[["top", "right"]].set_visible(False)
    ax.spines["left"].set_color("#444444")
    ax.spines["bottom"].set_color("#444444")
    ax.tick_params(direction="out", length=3.2, width=0.7, color="#555555", colors=ink)

fig.savefig(BASE.with_suffix(".pdf"))
plt.close(fig)
print("Generated", BASE.with_suffix(".pdf"))
