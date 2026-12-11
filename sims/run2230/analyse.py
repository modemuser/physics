"""Run 2230: gather the atom's levels (res/*.json), name them by sector and order, take the continuum limit.

Names per sector (the three mirrors, CRY-1706), lowest first:
  eee: 1s, 2s, 3s, 3d(Eg) x2, 4s, 4d(Eg) x2       eeo: 2p, 3p, 4p, 4f, 4f'
  ooe: 3d(T2g), 4d(T2g)                            ooo: 4f(A2u)
For each name the largest box is used; the box change to the next smaller box is printed as the box error.
Continuum limit: E/E1c = r_inf + c2/a^2 (+ c3/a^3), fitted on the largest Bohr radii available; the spread between the
two fits (and between dropping the smallest a_B) is the quoted error.
"""
import os, json, glob, math, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
NAMES = {"eee": ["1s", "2s", "3s", "3dEg", "3dEg'", "4s", "4dEg", "4dEg'"], "eeo": ["2p", "3p", "4p", "4fT", "4fT'"],
         "ooe": ["3dT2g", "4dT2g"], "ooo": ["4fA2u"]}
HYD = {"1s": 1, "2s": .25, "2p": .25, "3s": 1 / 9, "3p": 1 / 9, "3dEg": 1 / 9, "3dEg'": 1 / 9, "3dT2g": 1 / 9,
       "4s": 1 / 16, "4p": 1 / 16, "4dEg": 1 / 16, "4dEg'": 1 / 16, "4dT2g": 1 / 16, "4fT": 1 / 16, "4fT'": 1 / 16, "4fA2u": 1 / 16}
# a level is trusted only where its weight beyond 0.8 of the half-box is below this
EDGE_OK = 5e-3   # at a_B = 4 an edge weight of 3.4e-3 moved the 2p by 1.4e-4 of itself (L = 128 against 256)

data = {}   # (name, aB) -> list of (L, ratio, edge)
for f in glob.glob(os.path.join(HERE, "res", "a*_L*_*.json")):
    d = json.load(open(f))
    for nm, lv in zip(NAMES[d["par"]], d["levels"]):
        data.setdefault((nm, d["aB"]), []).append((d["L"], lv["ratio"], lv["edge"]))

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

best = {}
say("Levels E/E1c (continuum E1c = -1/(2 M a_B^2)), largest box; [box change from the next smaller box]; edge weight")
for nm in HYD:
    row = []
    for aB in sorted({k[1] for k in data if k[0] == nm}):
        lst = sorted(data[(nm, aB)])
        L, r, e = lst[-1]
        dbox = r - lst[-2][1] if len(lst) > 1 else float('nan')
        ok = e < EDGE_OK
        if ok:
            best[(nm, aB)] = (r, abs(dbox) if not math.isnan(dbox) else 0.0)
        row.append(f"a{aB:g}:{r:.5f}[{dbox:+.1e}]{'' if ok else '(box)'}")
    say(f"  {nm:6s} (hyd {HYD[nm]:.5f}): " + "  ".join(row))

AMIN = {"1s": 10, "2s": 4, "3s": 3}   # s states: pre-asymptotic below these (graininess of order one)
def extrap(nm, amin=None, use=None):
    if amin is None: amin = AMIN.get(nm, 0)
    pts = sorted((a, v[0]) for (n, a), v in best.items() if n == nm and a >= amin)
    if use: pts = pts[-use:]
    if len(pts) < 2: return None
    a = np.array([p[0] for p in pts]); y = np.array([p[1] for p in pts])
    res = {}
    A = np.stack([np.ones_like(a), a ** -2.], 1); c, *_ = np.linalg.lstsq(A, y, rcond=None); res["c2"] = c
    if len(pts) >= 3:
        A = np.stack([np.ones_like(a), a ** -2., a ** -3.], 1); c, *_ = np.linalg.lstsq(A, y, rcond=None); res["c23"] = c
        A = np.stack([np.ones_like(a), a ** -2., np.log(a) * a ** -2.], 1); c, *_ = np.linalg.lstsq(A, y, rcond=None); res["c2log"] = c
    return pts, res

say("")
say("Continuum limit per state: fits y = r + c/a^2 (last 2 and last 3 points), r + c/a^2 + d/a^3, r + (c + d ln a)/a^2")
lim = {}
for nm in HYD:
    e = extrap(nm)
    if not e: continue
    pts, res = e
    cands = []
    for use in (2, 3):
        e2 = extrap(nm, use=use)
        if e2: cands.append(("1/a^2 last%d" % use, e2[1]["c2"][0]))
    for k in ("c23", "c2log"):
        if k in res: cands.append((k, res[k][0]))
    vals = np.array([c[1] for c in cands])
    central = cands[1][1] if len(cands) > 1 else cands[0][1]
    err = float(np.max(np.abs(vals - central))) if len(vals) > 1 else float('nan')
    lim[nm] = (central, err)
    say(f"  {nm:6s}: a_B {[p[0] for p in pts]} -> limit {central:.5f} +- {err:.5f} (hyd {HYD[nm]:.5f}; "
        f"rel. dev {(central / HYD[nm] - 1) * 100:+.3f}%)   fits: " + ", ".join(f"{k} {v:.5f}" for k, v in cands))
    # effective exponent of the graininess from the last three points
    if len(pts) >= 3:
        (a1, y1), (a2, y2), (a3, y3) = pts[-3:]
        d1, d2 = y2 - HYD[nm], y3 - HYD[nm]
        if d1 * d2 > 0:
            say(f"          deviation from hydrogen at a_B {a2:g}, {a3:g}: {d1:+.2e}, {d2:+.2e}: falls as a_B^-{math.log(d1 / d2) / math.log(a3 / a2):.2f}")

say("")
say("Lines at each Bohr radius (from the levels on the largest trusted box) and in the limit")
def line_row(aB):
    g = lambda n: best.get((n, aB), (None,))[0]
    E1, E2, E3 = g("1s"), g("2p"), g("3dEg")
    s = f"  a_B={aB:g}:"
    if E1 and E2: s += f"  Lya/Ly-limit = 1 - E2p/E1s = {1 - E2 / E1:.5f} (3/4)"
    if E2 and E3: s += f"  Ha/Balmer-limit = 1 - E3d/E2p = {1 - E3 / E2:.5f} (5/9 = 0.55556)"
    if E2 and E3: s += f"  E3d/E2p = {E3 / E2:.5f} (4/9)"
    return s
for aB in sorted({k[1] for k in best}):
    say(line_row(aB))
if all(k in lim for k in ("1s", "2p", "3dEg")):
    E1, E2, E3 = lim["1s"][0], lim["2p"][0], lim["3dEg"][0]
    say(f"  limit: Lya/limit = {1 - E2 / E1:.5f} (0.75), Ha/limit = {1 - E3 / E2:.5f} (0.55556); E2p/E1s = {E2 / E1:.5f}, "
        f"E3d/E1s = {E3 / E1:.5f}, E4f/E1s = {lim.get('4fT', (float('nan'),))[0] / E1:.5f}")
json.dump(dict(best={f"{k[0]}@{k[1]:g}": v for k, v in best.items()}, limits=lim), open(os.path.join(HERE, "levels.json"), "w"), indent=1)
open(os.path.join(HERE, "out_levels.txt"), "w").write("\n".join(out) + "\n")

say("")
say("Graininess coefficient: (E/E1c)/hyd - 1 = c/a^2 + d/a^3 with the limit held at hydrogen's; c against first order")
FIRST = {"1s": 2 + 2 * 0.6067, "2s": 1.3 + 0.6067, "2p": 7 / 30, "3p": 2 / 9, "3dEg": 0.08, "3dT2g": 0.08}
for nm in ("1s", "2s", "2p", "3p", "3dEg", "3dT2g"):
    pts = sorted((a, v[0]) for (n, a), v in best.items() if n == nm and a >= AMIN.get(nm, 0))
    if len(pts) < 2: continue
    a = np.array([p[0] for p in pts]); y = np.array([p[1] for p in pts]) / HYD[nm] - 1
    A = np.stack([a ** -2., a ** -3.], 1); (c, d), *_ = np.linalg.lstsq(A, y, rcond=None)
    say(f"  {nm:6s}: a_B {list(a)}: delta*a^2 = {[round(v, 4) for v in y * a ** 2]};  fit c = {c:.3f}, d = {d:.2f};  first order: {FIRST[nm]:.3f}")
open(os.path.join(HERE, "out_levels.txt"), "w").write("\n".join(out) + "\n")
