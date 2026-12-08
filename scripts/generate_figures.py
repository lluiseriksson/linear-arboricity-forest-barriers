from pathlib import Path
import json
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    cert_dir = root.joinpath("certificates")
    fig_dir = root.joinpath("figures")
    fig_dir.mkdir(parents=True, exist_ok=True)

    c04 = json.loads(cert_dir.joinpath("C04_complete_graphs_k3_to_k10.json").read_text(encoding="utf-8"))
    c05 = json.loads(cert_dir.joinpath("C05_complete_bipartite_k_dd.json").read_text(encoding="utf-8"))
    c07 = json.loads(cert_dir.joinpath("C07_k6_deg4_anti_adjacency_obstruction.json").read_text(encoding="utf-8"))
    c10 = json.loads(cert_dir.joinpath("C10_la_vs_euler_cycle_cover_contrast.json").read_text(encoding="utf-8"))
    c12 = json.loads(cert_dir.joinpath("C12_star_parity_separation.json").read_text(encoding="utf-8"))
    c14 = json.loads(cert_dir.joinpath("C14_even_complete_zero_slack_saturation.json").read_text(encoding="utf-8"))
    c15 = json.loads(cert_dir.joinpath("C15_odd_complete_exact_slack_t.json").read_text(encoding="utf-8"))

    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 10,
        "axes.titlesize": 11,
        "axes.labelsize": 10,
        "xtick.labelsize": 9,
        "ytick.labelsize": 9,
        "legend.fontsize": 8.5,
    })

    # Figure 1: Exact Tightness on K_n (K3..K10), K_{d,d} (d=1..8), and Star Parity Gap
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 4.1), dpi=300)
    ns = [r["V"] for r in c04["rows"]]
    ds_kn = [r["Delta"] for r in c04["rows"]]
    ks_kn = [r["k"] for r in c04["rows"]]
    ds_bip = [r["Delta"] for r in c05["rows"]]
    ks_bip = [r["k"] for r in c05["rows"]]
    d_grid = np.arange(1, 10)
    lac_ceil = (d_grid + 2) // 2

    ax1.step(d_grid, lac_ceil, where="mid", color="#1a202c", linestyle="-", linewidth=1.8, label="LAC Ceiling $\\lceil(\\Delta+1)/2\\rceil$")
    ax1.plot(ds_kn, ks_kn, "o", color="#c53030", markersize=7, label="$K_n$ Exact ($n=3..10$, Tight)")
    ax1.plot(ds_bip, ks_bip, "s", color="#2b6cb0", markersize=5.5, alpha=0.85, label="$K_{d,d}$ Exact ($d=1..8$, Tight)")
    ax1.set_xlabel("Maximum Degree $\\Delta$")
    ax1.set_ylabel("Linear Arboricity $\\mathrm{la}(G)$")
    ax1.set_xticks(d_grid)
    ax1.set_yticks(range(1, 7))
    ax1.set_title("(a) Regular Tightness on $K_n$ and $K_{d,d}$")
    ax1.legend(loc="upper left", frameon=True, fontsize=8)
    ax1.grid(alpha=0.25)

    star_d = [r["Delta"] for r in c12["rows"]]
    star_la = [r["la_star"] for r in c12["rows"]]
    star_lac = [r["lac_ceiling"] for r in c12["rows"]]
    ax2.plot(star_d, star_lac, "o--", color="#c53030", linewidth=1.5, markersize=5, label="LAC Bound $\\lceil(\\Delta+1)/2\\rceil$")
    ax2.plot(star_d, star_la, "s-", color="#2f855a", linewidth=1.8, markersize=5.5, label="Star $\\mathrm{la}(K_{1,\\Delta}) = \\lceil\\Delta/2\\rceil$")
    ax2.axhline(1, color="#6b46c1", linestyle=":", linewidth=1.5, label="Arboricity $a(K_{1,\\Delta}) = 1$")
    for xd, y1, y2 in zip(star_d, star_la, star_lac):
        if xd % 2 == 0:
            ax2.vlines(xd, y1, y2, colors="#d97706", linestyles=":", linewidth=1.5)
    ax2.set_xlabel("Star Degree $\\Delta$")
    ax2.set_ylabel("Forest Count")
    ax2.set_xticks(star_d)
    ax2.set_ylim(0.5, 6.6)
    ax2.set_title("(b) Star Parity Sawtooth & Arboricity Separation")
    ax2.legend(loc="upper left", frameon=True, fontsize=7.8)
    ax2.grid(alpha=0.25)

    fig.tight_layout()
    fig.savefig(fig_dir.joinpath("fig1_tightness_star_separation.png"), dpi=300)
    plt.close(fig)

    # Figure 2: R1.H2.R1.H2.R1.H1 K6 Exhaustive Deg-4 Histogram & Complete-Graph Zero vs t Slack
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 4.1), dpi=300)
    hist = c07["deg4_vertex_count_histogram"]
    xs_h = sorted(int(k) for k in hist.keys())
    ys_h = [hist[str(k)] for k in xs_h]
    bars = ax1.bar(xs_h, ys_h, color=["#c53030" if x == 2 else "#3182ce" for x in xs_h], edgecolor="#1a202c", linewidth=0.7, width=0.65)
    for b, yv in zip(bars, ys_h):
        ax1.text(b.get_x() + b.get_width() / 2, yv + 60, f"{yv}", ha="center", va="bottom", fontsize=8)
    ax1.set_xticks(xs_h)
    ax1.set_ylim(0, max(ys_h) * 1.16)
    ax1.set_xlabel("Residual Degree-4 Vertices $|S_4|$ in $K_6 \\setminus F$")
    ax1.set_ylabel("Exhaustive Linear Forests Count")
    ntot_k6 = c07["k6_linear_forests_exhaustive"]
    ax1.set_title(f"(a) Exhaustive $K_6$ Linear Forests ($N_{{\\mathrm{{tot}}}}={ntot_k6:,}$)")
    ax1.grid(axis="y", alpha=0.25)

    ts_ev = [r["t"] for r in c14["rows"]]
    sl_ev = [r["slack"] for r in c14["rows"]]
    ts_od = [r["t"] for r in c15["rows"]]
    sl_od = [r["slack"] for r in c15["rows"]]
    ax2.plot(ts_ev, sl_ev, "o-", color="#2b6cb0", linewidth=2.0, markersize=6.5, label="Even $K_{2t}$ ($\\mathrm{slack}=0$)")
    ax2.plot(ts_od, sl_od, "s--", color="#d97706", linewidth=2.0, markersize=6.5, label="Odd $K_{2t+1}$ ($\\mathrm{slack}=t$)")
    for xi, yi in zip(ts_od, sl_od):
        ax2.text(xi, yi + 0.22, f"+{yi}", ha="center", color="#d97706", fontsize=8.5, fontweight="bold")
    ax2.set_xticks(range(1, 6))
    ax2.set_xlabel("Parameter $t$")
    ax2.set_ylabel("Capacity Slack $k(n-1) - |E|$")
    ax2.set_ylim(-0.4, 4.8)
    ax2.set_title("(b) Zero-Slack $K_{2t}$ vs. Linear Slack $K_{2t+1}$")
    ax2.legend(loc="upper left", frameon=True)
    ax2.grid(alpha=0.25)

    fig.tight_layout()
    fig.savefig(fig_dir.joinpath("fig2_k6_peeling_and_slack.png"), dpi=300)
    plt.close(fig)

    # Figure 3: Acyclic Linear Forests (la=2) vs Eulerian Cycle Covers (#31) on Cubic Graphs & Snarks
    fig, ax = plt.subplots(figsize=(8.2, 4.2), dpi=300)
    rows10 = c10["rows"]
    glabels = [r["graph"] for r in rows10]
    la_vals = [r["la"] for r in rows10]
    scc_vals = [r["scc_min_layers"] for r in rows10]
    gx = np.arange(len(glabels))
    w = 0.35
    b_la = ax.bar(gx - w / 2, la_vals, width=w, color="#2f855a", edgecolor="#1a202c", linewidth=0.7, label="Acyclic Linear Forests $\\mathrm{la}(G)$ (0 excess)")
    b_sc = ax.bar(gx + w / 2, scc_vals, width=w, color=["#3182ce" if r["3col"] else "#c53030" for r in rows10], edgecolor="#1a202c", linewidth=0.7, label="Min Eulerian Cycle-Cover Layers (#31)")
    for b, yv in zip(b_la, la_vals):
        ax.text(b.get_x() + b.get_width() / 2, yv + 0.1, f"{yv}", ha="center", fontsize=8.5, fontweight="bold")
    for b, yv in zip(b_sc, scc_vals):
        ax.text(b.get_x() + b.get_width() / 2, yv + 0.1, f"{yv}", ha="center", fontsize=8.5, fontweight="bold")
    ax.set_xticks(gx)
    ax.set_xticklabels(glabels)
    ax.set_ylim(0, 4.8)
    ax.set_yticks([0, 1, 2, 3, 4])
    ax.set_ylabel("Minimum Number of Subgraph Layers")
    ax.set_title("Acyclic Linear Forests ($\\mathrm{la}=2$) vs. Eulerian Cover Layers Across Class-1 & Snarks")
    ax.legend(loc="upper left", frameon=True)
    ax.grid(axis="y", alpha=0.25)
    fig.tight_layout()
    fig.savefig(fig_dir.joinpath("fig3_acyclic_vs_euler_snarks.png"), dpi=300)
    plt.close(fig)
    print("GENERATED 3 PNG figures cleanly.")


if __name__ == "__main__":
    main()
