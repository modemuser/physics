"""Targets for the holographic quasicrystal screen figure (paper/figures/make_screen.py)."""
from __future__ import annotations

import itertools
import json
import math
import pathlib
import xml.etree.ElementTree as ET

import numpy as np

from physics.math import alphabet, e8
from physics.math.counts import RANK
from physics.math.e8 import bracket
from physics.modem.screen import quasicrystal as holons
from physics.machine import tick
from physics.modem import screen
from physics.tests.targets import run_module

ROOT = pathlib.Path(__file__).resolve().parents[4]
FIG_DIR = ROOT / "paper" / "figures"
DATA_PATH = FIG_DIR / "screen_data.json"
SVG_PATH = FIG_DIR / "screen.svg"
PDF_PATH = FIG_DIR / "screen.pdf"


def _inside(p: np.ndarray, poly: np.ndarray) -> bool:
    n = len(poly)
    cross = [
        (poly[(i + 1) % n, 0] - poly[i, 0]) * (p[1] - poly[i, 1])
        - (poly[(i + 1) % n, 1] - poly[i, 1]) * (p[0] - poly[i, 0])
        for i in range(n)
    ]
    return all(c >= -1e-12 for c in cross) or all(c <= 1e-12 for c in cross)


def _expected_shown_in_disc(radius: float) -> np.ndarray:
    basis = np.array(screen.a4_basis(), dtype=np.int64)
    gram = basis @ e8.CARTAN @ basis.T
    coeffs = np.array(bracket.lattice_vectors_up_to(radius ** 2 + 2.5, gram), dtype=np.int64)
    pts = coeffs @ basis
    xy = np.array([screen.project_screen(p) for p in pts], dtype=float)
    hid = np.array([holons.hidden(p) for p in pts], dtype=float)
    win = np.array(holons.window(), dtype=float)
    in_win = np.array([_inside(h, win) for h in hid])
    in_disc = np.linalg.norm(xy, axis=1) <= radius + 1e-9
    return xy[in_win & in_disc]


def test_screen_data_holds_exact_shown_holons_in_disc() -> None:
    """(a) screen_data.json holds exact shown A4 holons inside disc R from physics.modem.screen.quasicrystal and modem.screen.
    tolerance: make_screen.py serializes coordinates rounded to 10 decimals; sorted 8-decimal tuples match within atol=1e-7 and edge lengths within 1e-6."""
    assert DATA_PATH.is_file(), f"missing {DATA_PATH}"
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    radius = float(data["radius"])
    assert radius >= 6.0, radius
    got = np.asarray(data["points"], dtype=float)
    exp = _expected_shown_in_disc(radius)
    assert got.shape == exp.shape, (got.shape, exp.shape)
    got_s = np.array(sorted((round(float(x), 8), round(float(y), 8)) for x, y in got))
    exp_s = np.array(sorted((round(float(x), 8), round(float(y), 8)) for x, y in exp))
    assert np.allclose(got_s, exp_s, atol=1e-7)

    edges = data["edges"]
    assert len(edges) > len(got), len(edges)
    phi = alphabet.phi()
    d_edge = float(data["edge_length"])
    allowed = (d_edge / phi, d_edge, d_edge * phi)
    for i, j, kind in edges:
        d = float(np.linalg.norm(got[int(i)] - got[int(j)]))
        assert abs(d - allowed[int(kind)]) < 1e-6, (i, j, kind, d, allowed)


def test_screen_points_kept_by_fifth_turn() -> None:
    """(b) Shown holons inside disc R are kept by the screen's own fifth of a turn w restricted to V_(5,1)."""
    assert DATA_PATH.is_file(), f"missing {DATA_PATH}"
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    radius = float(data["radius"])
    pts = np.asarray(data["points"], dtype=float)
    P = np.array([screen.project_screen(e) for e in np.eye(RANK, dtype=float)], dtype=float).T
    M = (P @ tick.tick_matrix().astype(float)) @ np.linalg.pinv(P)
    assert np.allclose(np.linalg.matrix_power(M, 5), np.eye(2), atol=1e-9)
    turned = pts @ M.T
    inside = turned[np.linalg.norm(turned, axis=1) <= radius - 1e-9]
    assert len(inside) == len(pts), "rotation preserves radius so all turned points remain in disc"
    dists = np.linalg.norm(inside[:, None, :] - pts[None, :, :], axis=2).min(axis=1)
    assert dists.max() < 1e-8, float(dists.max())


def test_screen_count_matches_run2727_density() -> None:
    """(c) Shown count in disc R agrees with (area(W) / sqrt(5)) * pi * R^2 within the run 2727 remainder bound."""
    assert DATA_PATH.is_file(), f"missing {DATA_PATH}"
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    radius = float(data["radius"])
    rho = holons.area(holons.window()) / math.sqrt(5.0)
    expected = rho * alphabet.half_turn() * (radius ** 2)
    n = len(data["points"])
    rel = abs(n - expected) / expected
    # tolerance: finite-disc boundary remainder O(1/R) (< 0.035 at R=12 in machine/test_bracket.py; actual ~0.0022 at R=9)
    assert rel < 0.035, f"count={n}, density*area={expected:.2f}, rel={rel:.4f}"


def test_screen_inset_decagon_and_30_corners_drawn() -> None:
    """(d) Inset decagon matches holons.window() and all 30 corner points (sums of 1..4 of five_chi) are drawn."""
    assert DATA_PATH.is_file() and SVG_PATH.is_file(), "missing screen data or svg"
    data = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    exp_win = np.array(holons.window(), dtype=float)
    got_win = np.array(data["window_vertices"], dtype=float)
    assert got_win.shape == exp_win.shape == (10, 2)
    assert np.allclose(got_win, exp_win, atol=1e-8)

    five = screen.five_chi()
    corners = []
    for k in range(1, 5):
        for comb in itertools.combinations(five, k):
            corners.append(holons.hidden([sum(c) for c in zip(*comb)]))
    assert len(corners) == 30
    got_c = np.array(data["window_corners"], dtype=float)
    assert got_c.shape == (30, 2)
    d = np.linalg.norm(got_c[:, None, :] - np.array(corners)[None, :, :], axis=2).min(axis=1)
    assert d.max() < 1e-8, float(d.max())

    root = ET.fromstring(SVG_PATH.read_text(encoding="utf-8"))
    win_circles = [el for el in root.iter() if el.tag.endswith("circle") and el.attrib.get("data-role") == "window-corner"]
    assert len(win_circles) == 30, len(win_circles)
    win_poly = [el for el in root.iter() if el.tag.endswith("polygon") and el.attrib.get("data-role") == "window-hull"]
    assert len(win_poly) == 1, len(win_poly)


def test_screen_svg_caption_free_and_pdf_nonempty() -> None:
    """(e) screen.svg is valid caption-free SVG and screen.pdf is a non-empty PDF."""
    assert SVG_PATH.is_file() and PDF_PATH.is_file(), "missing screen.svg or screen.pdf"
    svg_txt = SVG_PATH.read_text(encoding="utf-8")
    root = ET.fromstring(svg_txt)
    assert root.tag.endswith("svg")
    for el in root.iter():
        if el.tag.endswith("text") and el.text:
            alpha_words = [w for w in el.text.strip().split() if any(ch.isalpha() for ch in w) and len(w) >= 2]
            assert len(alpha_words) <= 4, f"prose caption not allowed inside figure SVG: {el.text!r}"
            assert "Figure" not in el.text and "figcaption" not in el.tag
    pdf_bytes = PDF_PATH.read_bytes()
    assert pdf_bytes.startswith(b"%PDF") and len(pdf_bytes) > 1000


if __name__ == "__main__":
    raise SystemExit(run_module(globals()))
