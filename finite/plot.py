"""Draw orthographic and north-pole views of the minimizing unit vectors."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Circle
import numpy as np

a, b = 0.017736359884418484, 0.20153980794536047
red, blue, navy = "#bd5724", "#036c85", "#1a2f43"
pts = np.array([[0, 0, 1], [np.sqrt(1-a*a), 0, -a], [-np.sqrt(1-a*a), 0, -a],
                [0, np.sqrt(1-b*b), -b], [0, -np.sqrt(1-b*b), -b]])
labels = ["N", "A+", "A−", "B+", "B−"]
colors = [navy, red, red, blue, blue]
az, el = np.deg2rad([32, 19])
view = np.array([np.cos(el)*np.cos(az), np.cos(el)*np.sin(az), np.sin(el)])
side = np.array([-np.sin(az), np.cos(az), 0.])
up = np.cross(view, side)
fig, (oblique, top) = plt.subplots(1, 2, figsize=(8.5, 4.85))
fig.subplots_adjust(left=.045, right=.955, top=.86, bottom=.16, wspace=.24)
for ax, title in zip((oblique, top), ("View of the sphere", "View from the north pole")):
    ax.set(xlim=(-1.18, 1.18), ylim=(-1.18, 1.18), aspect="equal")
    ax.axis("off")
    ax.set_title(title, color=navy, fontsize=13, pad=13)
    ax.add_patch(Circle((0, 0), 1, facecolor="#f5f9fb", edgecolor="#adbfc7", lw=1))
theta = np.linspace(0, 2*np.pi, 501)

def latitude(z, color, lw):
    r = np.sqrt(1-z*z)
    xyz = np.stack((r*np.cos(theta), r*np.sin(theta), np.full_like(theta, z)), axis=1)
    xy = np.column_stack((xyz @ side, xyz @ up))
    segments = np.stack((xy[:-1], xy[1:]), axis=1)
    front = (xyz[:-1] @ view) >= 0
    for select, ls, alpha in ((front, "solid", .85), (~front, "dotted", .55)):
        oblique.add_collection(LineCollection(segments[select], colors=color,
                                              linewidths=lw, linestyles=ls, alpha=alpha))

latitude(0., "#9fadb3", .7)
latitude(-a, red, 1.2)
latitude(-b, blue, 1.2)
for k in range(5):
    x, y = pts[k] @ side, pts[k] @ up
    oblique.scatter(x, y, color=colors[k], edgecolor="white", s=73, zorder=4)
    dx = -9 if x < -.08 else 9
    oblique.annotate(labels[k], (x, y), xytext=(dx, 8), textcoords="offset points",
                     ha="right" if dx<0 else "left", fontsize=10, color=colors[k])
for k, color in ((1, red), (3, blue)):
    pair = pts[[k, k+1], :2]
    top.plot(*pair.T, color=color, lw=1.2)
for k, (x, y, _) in enumerate(pts):
    top.scatter(x, y, color=colors[k], edgecolor="white", s=73, zorder=4)
    dx, dy = [(8, 6), (0, 10), (0, 10), (12, -2), (12, -2)][k]
    top.annotate(labels[k], (x,y), xytext=(dx,dy), textcoords="offset points",
                 ha="center", color=colors[k], fontsize=10)
for x, txt, color in ((.19, "N    z = 1", navy),
                       (.48, "A±    z = −0.01773636", red),
                       (.79, "B±    z = −0.20153981", blue)):
    fig.text(x, .09, txt, color=color, ha="center", fontsize=11)
fig.savefig(Path(__file__).with_name("ground-state.png"), dpi=180, facecolor="white")
