"""Measured tables against what the package computes, one page each, in the manner of the nuclear chart.

    python3 tools/measured_charts.py          writes sheets/nist.html (and sheets/pdg.html when the PDG table is there)

NIST: every element in the periodic table's shape; per element the measured first ionization energy (NIST), the
package's configuration and multiplicity (atoms.valence) against NIST's, and for Z <= 18 the Hartree-Fock ionization
energy (atoms.field; Coulomb and alpha put in). Colour: measured minus ours, relative; hatched grey where the package
has no number. Hover a cell for the numbers. Nothing here computes physics: it calls the package and reads the tables.
"""
from __future__ import annotations

import html
import json
import math
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src" / "python"))

from physics.observer.atoms.atom import Atom          # noqa: E402

OUT = ROOT / "sheets"
HF_MAX = 18
SYMBOLS = ("H He Li Be B C N O F Ne Na Mg Al Si P S Cl Ar K Ca Sc Ti V Cr Mn Fe Co Ni Cu Zn Ga Ge As Se Br Kr Rb Sr Y Zr "
           "Nb Mo Tc Ru Rh Pd Ag Cd In Sn Sb Te I Xe Cs Ba La Ce Pr Nd Pm Sm Eu Gd Tb Dy Ho Er Tm Yb Lu Hf Ta W Re Os Ir Pt "
           "Au Hg Tl Pb Bi Po At Rn Fr Ra Ac Th Pa U Np Pu Am Cm Bk Cf Es Fm Md No Lr Rf Db Sg Bh Hs Mt Ds Rg Cn Nh Fl Mc "
           "Lv Ts Og").split()

# periodic table position (row, column) for Z = 1..118, lanthanides and actinides in two rows below
def position(z: int) -> tuple[int, int]:
    if z == 1: return 1, 1
    if z == 2: return 1, 18
    for start, row in ((3, 2), (11, 3)):
        if start <= z < start + 8:
            i = z - start
            return row, (i + 1 if i < 2 else i + 11)
    for start, row in ((19, 4), (37, 5)):
        if start <= z < start + 18:
            return row, z - start + 1
    for start, row, lan in ((55, 6, 57), (87, 7, 89)):
        if start <= z < start + 32:
            if z < lan:
                return row, z - start + 1
            if z < lan + 15:
                return row + 3, z - lan + 3
            return row, z - start - 14 + 1
    raise ValueError(z)


def nist_rows() -> list[dict]:
    rows = []
    for z in range(1, 119):
        a = Atom(z)
        try:
            sym = a.symbol
        except KeyError:                       # beyond NIST's table: no symbol there either
            sym = SYMBOLS[z - 1]
        r = {"z": z, "sym": sym, "pos": position(z)}
        try:
            v = a.ionization_measured(charge=0)
            r["ie"], r["ie_measured"] = v.x, bool(v.measured)
        except Exception:
            r["ie"] = None
        try:
            ours, theirs = a.configuration(), a.configuration_measured()
            r["conf"], r["conf_nist"] = ours, theirs
            r["conf_ok"] = (ours == theirs) if theirs else None     # NIST gives none beyond its table
        except Exception:
            r["conf_ok"] = None
        try:
            r["mult"] = a.multiplicity()
        except Exception:
            r["mult"] = None
        r["hf"] = a.hartree_fock() if z <= HF_MAX and r["ie"] else None
        rows.append(r)
    return rows


def colour(rel: float | None) -> str:
    """diverging: ours too low (blue) .. exact (light grey) .. ours too high (orange); |rel| saturates at 1."""
    if rel is None:
        return "url(#hatch)"
    t = max(-1.0, min(1.0, rel))
    a, b = ((0xf0, 0xef, 0xec), (0x2a, 0x6f, 0xdb)) if t < 0 else ((0xf0, 0xef, 0xec), (0xd9, 0x5f, 0x0e))
    s = abs(t) ** 0.5
    return "#%02x%02x%02x" % tuple(round(a[i] + (b[i] - a[i]) * s) for i in range(3))


def fmt_conf(c: dict | None) -> str:
    return " ".join(f"{k}{v}" for k, v in (c or {}).items())


def nist_page(rows: list[dict]) -> str:
    W, H = 56, 52
    cells = []
    for r in rows:
        row, col = r["pos"]
        x, y = 40 + (col - 1) * W, 30 + (row - 1) * H + (14 if row > 7 else 0)
        rel = None if r["hf"] is None else (r["hf"] - r["ie"]) / r["ie"]
        tip = [f'{r["sym"]} (Z {r["z"]})',
               f'ionization, NIST: {r["ie"]:.4f} eV' + ("" if r.get("ie_measured", True) else " (NIST: derived)") if r["ie"] else "ionization: not in NIST's table",
               f'Hartree-Fock: {r["hf"]:.3f} eV, {100 * rel:+.1f}%' if r["hf"] is not None else "Hartree-Fock: not run (Z > 18)",
               f'configuration, ours: {fmt_conf(r.get("conf"))}', f'configuration, NIST: {fmt_conf(r.get("conf_nist"))}',
               f'2S+1 ours: {r["mult"]}']
        ring = "" if r["conf_ok"] is not False else f'<rect x="{x+3}" y="{y+3}" width="{W-8}" height="{H-8}" rx="4" fill="none" stroke="#b3261e" stroke-width="2"/>'
        ie_txt = "" if r["ie"] is None else f'{r["ie"]:.2f}'
        cells.append(
            f'<g class="c"><title>{html.escape(chr(10).join(tip))}</title>'
            f'<rect x="{x}" y="{y}" width="{W-2}" height="{H-2}" rx="4" fill="{colour(rel)}" stroke="#fff" stroke-width="2"/>{ring}'
            f'<text x="{x+5}" y="{y+13}" class="z">{r["z"]}</text>'
            f'<text x="{x+W/2-1}" y="{y+31}" class="s">{r["sym"]}</text>'
            f'<text x="{x+W/2-1}" y="{y+44}" class="v">{ie_txt}</text></g>')
    n_conf = sum(1 for r in rows if r["conf_ok"])
    n_bad = [r["sym"] for r in rows if r["conf_ok"] is False]
    hf = [r for r in rows if r["hf"] is not None]
    within5 = sum(1 for r in hf if abs(r["hf"] - r["ie"]) / r["ie"] < 0.05)
    svg_w, svg_h = 40 + 18 * W + 10, 30 + 10 * H + 30
    return f"""<!doctype html><meta charset="utf-8"><title>Atoms: NIST against the package</title>
<style>
body{{font:15px/1.5 system-ui,sans-serif;margin:24px auto;max-width:1120px;padding:0 16px;color:#1b1b1b;background:#fbfbf8}}
h1{{font-size:22px;margin:0 0 4px}} p{{max-width:860px}} .z{{font-size:9px;fill:#555}} .s{{font-size:15px;font-weight:600;text-anchor:middle;fill:#1b1b1b}}
.v{{font-size:9px;text-anchor:middle;fill:#333}} .c:hover rect{{stroke:#1b1b1b}} .key span{{display:inline-block;width:26px;height:12px;vertical-align:middle;margin:0 2px}}
</style>
<p style="font-size:13px"><a href="pdg.html">particles (PDG)</a> · <a href="cheatsheet.pdf">the cheat sheets</a> · builder: <code>tools/measured_charts.py</code></p>
<h1>Atoms: NIST against the package</h1>
<p>Every element, in the periodic table's shape. Under the symbol: NIST's first ionization energy (eV). Colour: the package's
Hartree&ndash;Fock ionization energy against NIST's, for Z&nbsp;&le;&nbsp;18 (the Coulomb law and &alpha; put in); hatched where
the package has no number. A red ring: the package's filling order (<code>atoms.valence</code>) gives a ground configuration
other than NIST's. Hover a cell for every number.</p>
<p><b>{n_conf} of {sum(1 for r in rows if r["conf_ok"] is not None)}</b> ground configurations as NIST gives them; differing:
{", ".join(n_bad) or "none"}. Hartree&ndash;Fock within 5% of NIST: <b>{within5} of {len(hf)}</b>.</p>
<p class="key"><span style="background:{colour(-1)}"></span>ours 100% low <span style="background:{colour(-.1)}"></span>
<span style="background:{colour(0)}"></span>equal <span style="background:{colour(.1)}"></span><span style="background:{colour(1)}"></span>
ours 100% high &nbsp; <svg width="26" height="12"><rect width="26" height="12" fill="url(#hatch)"/></svg> no number from the package</p>
<svg width="{svg_w}" height="{svg_h}" viewBox="0 0 {svg_w} {svg_h}">
<defs><pattern id="hatch" width="6" height="6" patternUnits="userSpaceOnUse" patternTransform="rotate(45)">
<rect width="6" height="6" fill="#ecebe6"/><line x1="0" y1="0" x2="0" y2="6" stroke="#d6d4cc" stroke-width="2"/></pattern></defs>
{"".join(cells)}
</svg>
<p style="font-size:12px;color:#555">Data: NIST Atomic Spectra Database (<code>registry/data/nist_ionization_energies.csv</code>).
A value NIST marks as derived is said so in the hover. Computed: <code>physics.observer.atoms.atom.Atom</code>.</p>
"""


def main() -> int:
    OUT.mkdir(exist_ok=True)
    rows = nist_rows()
    (OUT / "nist.html").write_text(nist_page(rows))
    print(OUT / "nist.html")
    (OUT / "nist.json").write_text(json.dumps([{k: v for k, v in r.items() if k != "pos"} for r in rows], indent=0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
