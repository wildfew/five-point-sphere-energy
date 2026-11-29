"""Reproduce the five-point witness and the critical two-scale energy plot.

Run with Python, NumPy, SciPy and Matplotlib. Output is written beside this file.
All energies count unordered pairs and the hard scale has weight one.
"""
from functools import lru_cache
from math import exp, log, sinh, sqrt
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Circle
from matplotlib.ticker import FuncFormatter
import numpy as np
from scipy.optimize import brentq


def unequal_depths(x):
    """a*b=(x/sinh x)^2 and a*exp(-a)=b*exp(-b)."""
    if x == 0:
        return 1.0, 1.0
    b = 2*x / (-np.expm1(-2*x))
    return b*exp(-2*x), b


def square_energy(c):
    # The stationarity equation has exactly one positive root.
    def slope(s):
        return log(2*c*s) + c*s*s + s

    s = brentq(slope, 1e-12, 100)
    return 4 + 4*exp(-s) + 4*exp(c*s*s)


def limiting_energy(c):
    # The endpoints include the noncompact branch a -> infinity, b -> 0.
    candidates = [10.0, square_energy(c)]

    def log_slope(x):
        a, b = unequal_depths(x)
        return log(2*c) + c*a*b + a + log(b)

    xs = np.linspace(0, 36, 217)
    slope = [log_slope(x) for x in xs]
    for lo, hi, left, right in zip(xs, xs[1:], slope, slope[1:]):
        if left * right < 0:
            a, b = unequal_depths(brentq(log_slope, lo, hi))
            candidates.append(4 + 2*exp(-a) + 2*exp(-b) + 4*exp(c*a*b))
    return min(candidates)


@lru_cache(maxsize=250000)
def fixed_product_minimum(u):
    """Minimum of exp(-a)+exp(-b) for a*b=u, including the escape infimum."""
    if u == 0:
        return 1.0
    if u >= 1:
        return 2*exp(-sqrt(u))
    x = brentq(lambda z: z/sinh(z) - sqrt(u), 1e-13, 100)
    a, b = unequal_depths(x)
    return exp(-a) + exp(-b)


def check_global_value(c, value, tolerance):
    """Independent enclosure by monotonicity on intervals in u=a*b.

    Q(u) decreases, whereas exp(c*u) increases. Endpoint bounds converge
    on every compact interval. Outside the initial interval the hard term
    alone already gives total energy at least 10.
    """
    todo = [(0.0, log(1.5)/c)]
    while todo:
        lo, hi = todo.pop()
        lower = 4 + 2*fixed_product_minimum(hi) + 4*exp(c*lo)
        if lower >= value-tolerance:
            continue
        mid = (lo+hi)/2
        sample = 4 + 2*fixed_product_minimum(mid) + 4*exp(c*mid)
        if sample < value-tolerance or hi-lo < 1e-13:
            raise ArithmeticError((c, value, lower, sample))
        todo += [(lo, mid), (mid, hi)]


def draw_witness(ax):
    # Parallel projection. The vertical coordinate on the page is tilted
    # slightly toward the observer so that all four azimuths are visible.
    az, elev = np.deg2rad((39., 17.))
    horizontal = np.array([-np.sin(az), np.cos(az), 0.])
    vertical = np.array([-np.sin(elev)*np.cos(az), -np.sin(elev)*np.sin(az), np.cos(elev)])
    view = np.cross(horizontal, vertical)

    def project(points):
        return np.asarray(points) @ np.column_stack((horizontal, vertical))

    def circle_path(points, color, width, pattern="-"):
        depth = points @ view
        for front in (False, True):
            xy = project(points)
            xy[(depth >= 0) != front] = np.nan
            ax.plot(*xy.T, color=color, lw=width, ls=pattern,
                    alpha=1.0 if front else .44, zorder=2)

    ax.add_patch(Circle((0,0), 1, fc="#f3f6f6", ec="#87939c", lw=1.0))
    theta = np.linspace(0, 2*np.pi, 721)
    ct, st = np.cos(theta), np.sin(theta)
    for azimuth in (0, np.pi/2):
        circle_path(np.column_stack((ct*np.cos(azimuth), ct*np.sin(azimuth), st)),
                    "#aab7be", .7)
    circle_path(np.column_stack((ct, st, ct*0)), "#7c8991", .9, "--")
    colors = ("#167c82", "#b05227")
    for depth, angle, color, marker in zip((.02, .20), (0, np.pi/2), colors, ("o","D")):
        radius = sqrt(1-depth*depth)
        circle_path(np.column_stack((radius*ct, radius*st, ct*0-depth)),
                    color, 1.0)
        points = np.array([[sgn*radius*np.cos(angle), sgn*radius*np.sin(angle), -depth]
                           for sgn in (-1,1)])
        for point in points:
            ax.scatter(*project(point), marker=marker, s=78, color=color,
                       edgecolors="white", linewidth=1.1, zorder=4)
        label = "$z=-1/50$" if depth == .02 else "$z=-1/5$"
        ax.scatter([], [], marker=marker, s=48, color=color, label=label)
    pole = project([0,0,1])
    ax.scatter(*pole, marker="o", s=81, color="#253647", edgecolors="white",
               linewidth=1, zorder=4)
    ax.annotate("North pole", xy=pole, xytext=(.32,1.12), fontsize=9, ha="left",
                arrowprops={"arrowstyle":"-", "color":"#536573", "lw":.8})
    ax.set(xlim=(-1.10,1.13), ylim=(-1.10,1.21), aspect="equal")
    ax.legend(loc="lower center", bbox_to_anchor=(.5,-.14), ncol=2,
              frameon=False, handletextpad=.25, columnspacing=1.35)
    ax.set_axis_off()


def main():
    plt.rcParams.update({"font.family":"DejaVu Sans", "font.size":10,
                         "pdf.fonttype":42, "axes.spines.top":False,
                         "axes.spines.right":False, "axes.edgecolor":"#83909a",
                         "text.color":"#243541", "axes.labelcolor":"#243541",
                         "xtick.color":"#475965", "ytick.color":"#475965"})
    cs = np.geomspace(.004, 3, 240)
    unrestricted = np.array([limiting_energy(c) for c in cs])
    squares = np.array([square_energy(c) for c in cs])
    for c, e in zip(cs, unrestricted):
        check_global_value(c, e, 3e-4)
    for c in (.004, .04, .09, .11, .2, .5, 1, 3):
        value = limiting_energy(c)
        check_global_value(c, value, 2e-6)
        print(f"c={c:.3f}    all={value:.9f}    square={square_energy(c):.9f}")
    assert np.max(unrestricted-squares) < 1e-12
    assert np.allclose(unrestricted[cs >= .5], 10, atol=1e-10)
    # The two-variable computation also agrees with the exact equal-weight
    # branch theorem. Compute its threshold independently from stationarity.
    assert np.allclose(unrestricted, np.minimum(squares, 10), rtol=0, atol=1e-9)
    q = brentq(lambda q: 2*(1.5-q)*log(1.5-q) + q*log(q), 1e-12, .5)
    critical = q/(-2*log(q)*(1.5-q))
    assert abs(square_energy(critical)-10) < 1e-9

    fig, (sphere, energy) = plt.subplots(1,2,figsize=(9.15,3.8),
                                        gridspec_kw={"width_ratios":[1,1.66]})
    fig.subplots_adjust(left=.04, right=.98, bottom=.19, top=.94, wspace=.28)
    draw_witness(sphere)
    for ax, letter in ((sphere,"a"),(energy,"b")):
        ax.text(-.045,1.025,letter,transform=ax.transAxes,fontsize=12,weight="bold")
    energy.set_xscale("log")
    energy.axhline(12, color="#657987", lw=1.4, linestyle=(0,(2,2.7)),
                   label="Triangular bipyramid")
    energy.plot(cs,squares,color="#b05227",lw=2.8,label="Best square pyramid (numerical)")
    energy.plot(cs,unrestricted,color="#167c82",lw=1.9,ls=(0,(5,2.3)),
                label="All configurations (numerical)")
    energy.plot(critical,10,"o",ms=3.9,color="#167c82",zorder=5)
    energy.annotate(r"$c_*$", (critical,10), xytext=(-10,7),
                    textcoords="offset points", fontsize=9, color="#475965")
    energy.set(xlim=(cs[0],cs[-1]),ylim=(8.0,12.18),
               xlabel=r"Scale ratio $c=K/p^2$",ylabel=r"Limiting pair energy  ($w=1$)")
    energy.set_xticks([.005,.01,.03,.1,.3,1,3])
    energy.xaxis.set_major_formatter(FuncFormatter(lambda value,_:f"{value:g}"))
    energy.set_yticks([8,9,10,11,12])
    energy.grid(axis="y",color="#dbe2e5",lw=.7)
    handles,labels = energy.get_legend_handles_labels()
    energy.legend(handles[::-1], labels[::-1], loc="lower right", frameon=False,
                  fontsize=8.8, handlelength=2.6)
    base = Path(__file__).resolve().parent/"five_point_crossover"
    fig.savefig(base.with_suffix(".png"), dpi=260, facecolor="white")
    fig.savefig(base.with_suffix(".pdf"), facecolor="white")
    plt.close(fig)


if __name__=="__main__":
    main()
