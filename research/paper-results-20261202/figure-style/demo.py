"""Demo of vekto-lipics.mplstyle. ALL DATA BELOW IS SYNTHETIC (random), NOT RESULTS."""
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

here = os.path.dirname(os.path.abspath(__file__))
plt.style.use(os.path.join(here, "vekto-lipics.mplstyle"))
rng = np.random.default_rng(0)
K = [f"k{i:02d}" for i in range(1, 13)]
x = np.arange(len(K))
NOTE = "SYNTHETIC DATA - layout demo only"

# ---- F2-style grouped bars: speedup over baseline, log y, baseline = 1 ----
series = ["baseline", "optimized (NEON)", "RVV admitted", "RVV fixed"]
colors = ["#C8C8C8", "#1B2F5B", "#E69F00", "#009E73"]
hatches = ["", "", "//", "xx"]
vals = np.vstack([np.ones(len(K)), rng.uniform(2, 8, len(K)),
                  rng.uniform(1.5, 6, len(K)), rng.uniform(1.5, 6, len(K))])
fig, ax = plt.subplots(figsize=(5.5, 2.0))
w = 0.2
for i, (s, c, h) in enumerate(zip(series, colors, hatches)):
    ax.bar(x + (i - 1.5) * w, vals[i], w, label=s, color=c, hatch=h, edgecolor="black")
ax.axhline(1, color="black", lw=0.6)
ax.set_yscale("log"); ax.set_ylim(0.8, 12)
ax.set_yticks([1, 2, 4, 8]); ax.set_yticklabels(["1x", "2x", "4x", "8x"])
ax.set_xticks(x); ax.set_xticklabels(K, rotation=45, ha="right")
ax.set_ylabel("Speedup over baseline")
ax.legend(ncol=4, loc="lower center", bbox_to_anchor=(0.5, 1.0))
ax.text(0.99, 0.97, NOTE, transform=ax.transAxes, ha="right", va="top", fontsize=6, color="#B00020")
for ext in ("pdf", "png"):
    fig.savefig(os.path.join(here, f"demo-grouped.{ext}"))
plt.close(fig)

# ---- F3-style stacked cost bars: per-kernel time split, sorted ----
parts = ["LLM generation", "annotation repair", "verifier (QCP+Coq)"]
pc = ["#56B4E9", "#E69F00", "#1B2F5B"]
ph = ["", "//", ".."]
data = rng.uniform(2, 30, (3, len(K)))
order = np.argsort(data.sum(0))
fig, ax = plt.subplots(figsize=(5.5, 2.0))
bottom = np.zeros(len(K))
for i, (p, c, h) in enumerate(zip(parts, pc, ph)):
    ax.bar(x, data[i][order], 0.7, bottom=bottom, label=p, color=c, hatch=h, edgecolor="black")
    bottom += data[i][order]
for xi, t in zip(x, bottom):
    ax.text(xi, t + 0.8, f"{t:.0f}", ha="center", va="bottom", fontsize=6)
ax.set_xticks(x); ax.set_xticklabels([K[j] for j in order], rotation=45, ha="right")
ax.set_ylabel("Wall-clock time (min)")
ax.legend(ncol=3, loc="lower center", bbox_to_anchor=(0.5, 1.0))
ax.text(0.01, 0.97, NOTE, transform=ax.transAxes, ha="left", va="top", fontsize=6, color="#B00020")
for ext in ("pdf", "png"):
    fig.savefig(os.path.join(here, f"demo-stacked.{ext}"))
plt.close(fig)
print("wrote demo-grouped/demo-stacked .pdf/.png")
