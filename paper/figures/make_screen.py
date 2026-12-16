"""The holographic quasicrystal screen figure: shown A4 holons on V_(5,1) and the decagon window W on V_(5,2).

Run from the repository root:   .venv/bin/python paper/figures/make_screen.py
Writes paper/figures/screen_data.json, paper/figures/screen.svg, and paper/figures/screen.pdf (via rsvg-convert).
Caption-free by design: captions live in paper/*.tex and paper/site-words.tex.
"""
from __future__ import annotations

import itertools
import json
import math
import pathlib
import subprocess

import numpy as np

from physics.math import alphabet, e8
from physics.math.e8 import bracket
from physics.modem.screen import quasicrystal as holons
from physics.modem import screen

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent.parent
FONT = "Helvetica, Arial, sans-serif"

RADIUS = 9.0


def _inside(p: np.ndarray, poly: np.ndarray) -> bool:
    n = len(poly)
    cross = [
        (poly[(i + 1) % n, 0] - poly[i, 0]) * (p[1] - poly[i, 1])
        - (poly[(i + 1) % n, 1] - poly[i, 1]) * (p[0] - poly[i, 0])
        for i in range(n)
    ]
    return all(c >= -1e-12 for c in cross) or all(c <= 1e-12 for c in cross)


def compute_screen_data(radius: float = RADIUS) -> dict:
    basis = np.array(screen.a4_basis(), dtype=np.int64)
    gram = basis @ e8.CARTAN @ basis.T
    coeffs = np.array(bracket.lattice_vectors_up_to(radius ** 2 + 2.5, gram), dtype=np.int64)
    pts = coeffs @ basis
    xy_all = np.array([screen.project_screen(p) for p in pts], dtype=float)
    hid_all = np.array([holons.hidden(p) for p in pts], dtype=float)

    win = np.array(holons.window(), dtype=float)
    in_win = np.array([_inside(h, win) for h in hid_all])
    in_disc = np.linalg.norm(xy_all, axis=1) <= radius + 1e-9
    xy = xy_all[in_win & in_disc]

    # Sort deterministically for clean diffs
    order = sorted(range(len(xy)), key=lambda i: (round(float(xy[i, 0]), 8), round(float(xy[i, 1]), 8)))
    xy = xy[order]

    # Edge length: most common nearest-neighbour distance among inner points (as in e8.bracket.screen_patterns)
    dmat = np.linalg.norm(xy[:, None, :] - xy[None, :, :], axis=2)
    np.fill_diagonal(dmat, np.inf)
    r_xy = np.linalg.norm(xy, axis=1)
    inner_nearest = np.round(dmat[r_xy < radius * 0.5].min(axis=1), 6)
    vals, counts = np.unique(inner_nearest, return_counts=True)
    d_edge = float(vals[np.argmax(counts)])
    phi = alphabet.phi()
    lengths = (d_edge / phi, d_edge, d_edge * phi)

    edges: list[list[int]] = []
    n = len(xy)
    for i in range(n):
        for j in range(i + 1, n):
            d = float(dmat[i, j])
            for kind, target in enumerate(lengths):
                if abs(d - target) < 1e-5:
                    edges.append([i, j, kind])
                    break

    five = screen.five_chi()
    corners = []
    for k in range(1, 5):
        for comb in itertools.combinations(five, k):
            hx, hy = holons.hidden([sum(c) for c in zip(*comb)])
            corners.append([round(float(hx), 10), round(float(hy), 10)])

    rho = holons.area(holons.window()) / math.sqrt(5.0)
    expected = rho * alphabet.half_turn() * (radius ** 2)

    return {
        "radius": float(radius),
        "density": float(rho),
        "expected_count": float(expected),
        "count": int(len(xy)),
        "edge_length": float(d_edge),
        "edge_lengths": [float(v) for v in lengths],
        "points": [[round(float(x), 10), round(float(y), 10)] for x, y in xy],
        "edges": edges,
        "window_vertices": [[round(float(x), 10), round(float(y), 10)] for x, y in win],
        "window_corners": corners,
    }


def build_svg(data: dict) -> str:
    W, H = 476.0, 268.0
    radius = float(data["radius"])
    pts = data["points"]
    edges = data["edges"]
    win_v = data["window_vertices"]
    corners = data["window_corners"]

    # Left panel: disc centered at (142, 134), radius 112 px
    lcx, lcy, lr = 142.0, 134.0, 112.0
    lscale = lr / radius

    def lx(x: float) -> float:
        return lcx + x * lscale

    def ly(y: float) -> float:
        return lcy - y * lscale

    # Right panel: decagon window centered at (368, 120)
    rcx, rcy, rr = 368.0, 120.0, 74.0
    win_r = max(math.hypot(x, y) for x, y in win_v)
    rscale = rr / win_r

    def rx(x: float) -> float:
        return rcx + x * rscale

    def ry(y: float) -> float:
        return rcy - y * rscale

    edge_style = {
        2: ("#94a3b8", "0.38", "0.32"),
        1: ("#1d4ed8", "0.85", "0.72"),
        0: ("#c2410c", "0.95", "0.85"),
    }

    hull_set = {(round(x, 6), round(y, 6)) for x, y in win_v}

    o: list[str] = [
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W:.0f} {H:.0f}" width="{W:.0f}" height="{H:.0f}">',
        f'<rect x="0" y="0" width="{W:.0f}" height="{H:.0f}" rx="4" fill="#fbfaf7" stroke="#dcd8cf" stroke-width="0.8"/>',
        # Left panel disc guide and axes
        f'<circle cx="{lcx:.1f}" cy="{lcy:.1f}" r="{lr:.1f}" fill="#ffffff" stroke="#d4cfc4" stroke-width="0.9"/>',
        f'<line x1="{lcx - lr - 4:.1f}" y1="{lcy:.1f}" x2="{lcx + lr + 4:.1f}" y2="{lcy:.1f}" stroke="#ece8de" stroke-width="0.7"/>',
        f'<line x1="{lcx:.1f}" y1="{lcy - lr - 4:.1f}" x2="{lcx:.1f}" y2="{lcy + lr + 4:.1f}" stroke="#ece8de" stroke-width="0.7"/>',
        # Short coordinate panel tags (<= 4 words, caption-free)
        f'<text x="16" y="22" font-family="{FONT}" font-size="10" font-weight="600" fill="#1c1b19">V&#8325;,&#8321;</text>',
        f'<text x="16" y="34" font-family="{FONT}" font-size="8" fill="#5c5952">R = {radius:.0f}, N = {len(pts)}</text>',
    ]

    # Edges drawn long -> edge -> short
    for kind in (2, 1, 0):
        col, sw_px, op = edge_style[kind]
        o.append(f'<g stroke="{col}" stroke-width="{sw_px}" stroke-opacity="{op}" stroke-linecap="round">')
        for i, j, ek in edges:
            if ek != kind:
                continue
            x1, y1 = pts[i]
            x2, y2 = pts[j]
            o.append(f'<line x1="{lx(x1):.2f}" y1="{ly(y1):.2f}" x2="{lx(x2):.2f}" y2="{ly(y2):.2f}"/>')
        o.append("</g>")

    # Holon dots
    o.append('<g fill="#1c1b19">')
    for x, y in pts:
        o.append(f'<circle cx="{lx(x):.2f}" cy="{ly(y):.2f}" r="1.75"/>')
    o.append("</g>")

    # Divider
    o.append('<line x1="274" y1="16" x2="274" y2="252" stroke="#e4e0d6" stroke-width="0.8"/>')

    # Right panel: decagon window W and its 30 corners
    poly_pts = " ".join(f"{rx(x):.2f},{ry(y):.2f}" for x, y in win_v)
    o.extend([
        f'<text x="290" y="22" font-family="{FONT}" font-size="10" font-weight="600" fill="#1c1b19">W &#8834; V&#8325;,&#8322;</text>',
        f'<text x="290" y="34" font-family="{FONT}" font-size="8" fill="#5c5952">10 edges, 30 corners</text>',
        f'<line x1="{rcx - rr - 10:.1f}" y1="{rcy:.1f}" x2="{rcx + rr + 10:.1f}" y2="{rcy:.1f}" stroke="#ece8de" stroke-width="0.7"/>',
        f'<line x1="{rcx:.1f}" y1="{rcy - rr - 10:.1f}" x2="{rcx:.1f}" y2="{rcy + rr + 10:.1f}" stroke="#ece8de" stroke-width="0.7"/>',
        f'<polygon data-role="window-hull" points="{poly_pts}" fill="#dbeafe" fill-opacity="0.55" stroke="#1d4ed8" stroke-width="1.35"/>',
    ])

    for x, y in corners:
        on_hull = (round(x, 6), round(y, 6)) in hull_set
        fill = "#1d4ed8" if on_hull else "#c2410c"
        r_dot = "2.7" if on_hull else "2.2"
        o.append(
            f'<circle data-role="window-corner" cx="{rx(x):.2f}" cy="{ry(y):.2f}" r="{r_dot}" '
            f'fill="{fill}" stroke="#fbfaf7" stroke-width="0.6"/>'
        )

    # Compact length key at bottom right (non-prose symbols only)
    d0, d1, d2 = data["edge_lengths"]
    key_rows = [
        ("#c2410c", f"d/&#966; = {d0:.4f}"),
        ("#1d4ed8", f"d = {d1:.4f}"),
        ("#94a3b8", f"&#966;d = {d2:.4f}"),
    ]
    for idx, (col, lbl) in enumerate(key_rows):
        ky = 218 + idx * 14
        o.append(f'<line x1="294" y1="{ky}" x2="314" y2="{ky}" stroke="{col}" stroke-width="1.6"/>')
        o.append(f'<text x="320" y="{ky + 3}" font-family="{FONT}" font-size="8.2" fill="#3a3832">{lbl}</text>')

    o.append("</svg>")
    return "\n".join(o)


def main() -> int:
    data = compute_screen_data(RADIUS)
    data_path = HERE / "screen_data.json"
    svg_path = HERE / "screen.svg"
    pdf_path = HERE / "screen.pdf"
    data_path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    svg_path.write_text(build_svg(data), encoding="utf-8")
    subprocess.run(["rsvg-convert", "-f", "pdf", "-o", str(pdf_path), str(svg_path)], check=True)
    rel = abs(data["count"] - data["expected_count"]) / data["expected_count"]
    print(
        f"wrote {data_path.relative_to(ROOT)}, {svg_path.relative_to(ROOT)}, {pdf_path.relative_to(ROOT)}: "
        f"R={data['radius']:.0f}, N={data['count']}, density*pi*R^2={data['expected_count']:.2f}, "
        f"rel={rel:.4f}, d={data['edge_length']:.4f}, edges={len(data['edges'])}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
