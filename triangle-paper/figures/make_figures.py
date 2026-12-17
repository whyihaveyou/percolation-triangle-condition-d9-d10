# 生成论文图 1：窗口判据示意与临界三角图上界的逐步改进
# 所有数值取自正文表 1、表 6 及第 7 节，均为精确有理数的十进制截断
from fractions import Fraction as Fr
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Times New Roman", "STIXGeneral", "DejaVu Serif"],
    "mathtext.fontset": "stix",
    "font.size": 12,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "xtick.top": True,
    "ytick.right": True,
})

# ---------- 窗口判据数据（表 1） ----------
rows = {
    9: dict(n=18, pI=Fr(1, 17), P=Fr("0.060000"), b=Fr("70.90959"), u=Fr("0.36520")),
    10: dict(n=20, pI=Fr(1, 19), P=Fr("0.053978375397"), b=Fr("95.63"), u=Fr("0.285")),
}
for d, r in rows.items():
    # A 为 -dR/dp 的下界，Q 为上包络线的零点
    r["A"] = r["n"] * (1 - r["u"]) / (1 - r["pI"])
    r["Q"] = r["pI"] + (1 - r["pI"]) / (r["n"] * r["b"] * (1 - r["u"]))
    r["s"] = (r["Q"] - r["pI"]) / (r["P"] - r["pI"])  # Q 在窗口中的相对位置

# ---------- 三角图上界（定理 2.1、第 7 节第 3 步） ----------
bounds = {
    9: [6.2084, 1.428313, 1.4191, 1.39525],
    10: [5.415, 1.326184, 1.31983, 1.30364],
}
labels = [
    r"$u/p_{\mathrm{I}}$ (Thm 1.1)",
    r"first edge, $U_p$ only",
    r"first edge, $q=np$",
    r"first edge, $q=np/[1+(n-1)p^2]$",
]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.0, 4.0),
                               gridspec_kw=dict(width_ratios=[1.0, 1.15], wspace=0.32))

# ---------- (a) 归一化窗口 ----------
colors = {9: "#184869", 10: "#c0504d"}
for d, r in rows.items():
    s = float(r["s"])
    ax1.plot([0, s], [1, 0], color=colors[d], lw=2.0, label=fr"$d={d}$")
    ax1.fill_between([0, s], [1, 0], 0, color=colors[d], alpha=0.10, lw=0)
    ax1.plot([s], [0], "o", color=colors[d], ms=6, zorder=5)
    # 九维的 Q 紧贴窗口右端，标签放在左上方避免压住虚线
    dx, ha = (-0.03, "right") if d == 9 else (0.015, "left")
    ax1.annotate(fr"$Q_{{{d}}}$", xy=(s, 0), xytext=(s + dx, 0.07),
                 ha=ha, color=colors[d], fontsize=12)
ax1.axvline(1.0, color="0.3", ls="--", lw=1.2)
ax1.text(0.985, 0.62, r"$P$", ha="right", color="0.3", fontsize=12)
ax1.plot([0], [1], "ks", ms=5)
ax1.text(0.03, 1.04, r"$b/\chi(p_{\mathrm{I}})\leq 1$", fontsize=11)
ax1.set_xlim(-0.03, 1.08)
ax1.set_ylim(-0.04, 1.32)
ax1.set_yticks([0, 0.5, 1.0])
ax1.set_xticks([0, 0.25, 0.5, 0.75, 1.0])
ax1.set_xlabel(r"$(p-p_{\mathrm{I}})/(P-p_{\mathrm{I}})$")
ax1.set_ylabel(r"$b/\chi(p)$, upper envelope")
ax1.legend(loc="upper right", frameon=False, fontsize=11)
ax1.text(0.04, 0.92, "(a)", transform=ax1.transAxes, fontsize=13)

# ---------- (b) 三角图上界 ----------
import numpy as np
x = np.arange(len(labels))
w = 0.36
for k, d in enumerate((9, 10)):
    vals = bounds[d]
    bars = ax2.bar(x + (k - 0.5) * w, [v - 1 for v in vals], w, bottom=1,
                   color=colors[d], alpha=0.85, label=fr"$d={d}$")
    for xi, v in zip(x + (k - 0.5) * w, vals):
        # 标注与正文完全一致的上界数值，不做舍入
        ax2.text(xi, v * 1.03, repr(v), ha="center", va="bottom", fontsize=9, rotation=90)
ax2.set_yscale("log")
ax2.set_ylim(1, 16)
ax2.set_yticks([1, 1.5, 2, 3, 5, 7])
ax2.get_yaxis().set_major_formatter(matplotlib.ticker.FormatStrFormatter("%g"))
ax2.yaxis.set_minor_formatter(matplotlib.ticker.NullFormatter())
ax2.set_xticks(x)
ax2.set_xticklabels(["(i)", "(ii)", "(iii)", "(iv)"])
ax2.set_ylabel(r"upper bound on $\nabla_{p_{\mathrm{c}}}$")
ax2.legend(loc="upper right", frameon=False, fontsize=11)
ax2.text(0.04, 0.92, "(b)", transform=ax2.transAxes, fontsize=13)

out = Path(__file__).with_name("window.pdf")
fig.savefig(out, bbox_inches="tight")
fig.savefig(out.with_suffix(".png"), bbox_inches="tight", dpi=200)
for d, r in rows.items():
    print(d, "Q =", float(r["Q"]), "relative position =", float(r["s"]))
