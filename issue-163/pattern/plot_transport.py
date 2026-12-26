"""Optional illustration. Run in the paper directory with NumPy and Matplotlib."""
import gzip
import json
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt

with gzip.open("supplement/pole160.json.gz") as file:
    data = json.load(file)
r = np.asarray(data["r"])/data["B"]
with gzip.open("supplement/directions.bin.gz") as file:
    v = np.frombuffer(file.read(), "<u2").reshape(144, 512).astype(float)
u = np.linspace(0, np.pi/2, 513)
phi = 2*np.arctan(v/65535)
P = np.cos(phi)@np.diff(np.sin(u))
Q = -np.sin(phi)@np.diff(np.cos(u))
starts = r[:-1]/Q
cut = np.minimum.accumulate(starts[::-1])[::-1]
def discrepancies(p):
    c = p[:, None]*Q

    def area(x):
        angle = np.arccos(np.minimum(1, c/np.maximum(x, 1e-50)))
        return np.sqrt(np.maximum(0, x*x-c*c))-c*angle

    cells = (area(r[1:])-area(r[:-1]))/P
    target = np.pi/2*np.maximum(0, 1-p)
    return target-cells.sum(axis=1), target-(cells*(p[:, None] < np.r_[cut[1:], np.inf])).sum(axis=1)


mpl.rcParams.update({"font.size": 9, "pdf.fonttype": 42, "font.family": "DejaVu Sans",
                     "axes.spines.top": False, "axes.spines.right": False,
                     "axes.spines.left": False, "axes.spines.bottom": False,
                     "ytick.major.size": 0, "xtick.major.size": 0})
navy, red, grey = "#144a63", "#b44326", "#566b77"
fig, axes = plt.subplots(1, 2, figsize=(7.65, 2.87), layout="constrained")
for i, ax in enumerate(axes):
    lo, hi = ((0., 1.025), (.791, .825))[i]
    p = np.sort(np.r_[np.linspace(lo, hi, 4000), cut, cut-1e-10])
    p = p[(p >= lo) & (p <= hi)]
    d, t = discrepancies(p)
    ax.grid(axis="y", color="#dfe6eb", lw=.65)
    ax.set_axisbelow(True)
    ax.tick_params(colors=grey)
    ax.set_xlim(lo, hi)
    ax.set_xlabel("Momentum  $p$", color=grey)
    ax.set_title(("Full integral  $D(p)$", "Outer integral near the maximum")[i],
                 loc="left", fontsize=10, fontweight="bold", color=navy)
    if i:
        ax.plot(p, d, color=navy, lw=1.25, ls="--", label="Full")
        ax.plot(p, t, color=red, lw=1.45, label="Outer")
        ax.set_ylim(.04307, .04386)
        ax.set_yticks([.0431, .0433, .0435, .0437])
        ax.set_xticks([.795, .805, .815, .825])
        ax.legend(frameon=False, loc="lower center", ncol=2, fontsize=8)
        a = starts[61]
        b = discrepancies(np.array([a]))[1][0]
        ax.scatter(a, b, color=red, s=19, zorder=6)
        ax.annotate("Knot 61", (a, b), (a-.007, b+.000065), color=red, fontsize=8,
                    arrowprops={"arrowstyle": "-", "color": red, "lw": .7})
    else:
        ax.axhline(0, color=grey, lw=.7)
        ax.axvspan(.791, .825, color=red, alpha=.11)
        ax.fill_between(p, 0, d, where=d >= 0, color="#d4e7ef")
        ax.plot(p, d, color=navy, lw=1.45)
        ax.set_ylim(-.010, .049)
fig.savefig("momentum.pdf", metadata={"CreationDate": None})
