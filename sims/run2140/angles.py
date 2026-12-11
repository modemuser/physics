"""run2140: Mercator angle of each E8 root against its frame-map vector (exact where it can be).

For each of the 240 roots a:
  (E, Q) = physics.tick.counts(a)           day counts, E + Q = 30
  u = (Q - E)/30, theta = arcsin u, phi = artanh u   (the modem's map, CRY-1281/1584)
  f = physics.tick.day_sum(a)               signed day sum
  fr = physics.frame.frame(a) = (f(C4^i a))_i,  v = sum_i fr_i n_i  (CRY-1512)
  T = sum fr_i (own time), s = sum_i fr_i t_i (space part; t_i the tetrahedron, t_i.t_j = -1/4, |t_i|^2 = 3/4)
  |s|^2 = sum fr_i^2 - T^2/4,  <v,v> = |s|^2 - (3/4) T^2,  speed^2 = |s|^2 / ((3/4) T^2)  (null link = 1)
Asks: classes of angle; is theta (or phi, u) of a root a function of / related to the frame's speed or direction?
Nothing here is a kernel; it is a table. Output: out.txt, results.json.
"""
from __future__ import annotations

import json
import math
import os
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..")))
from physics.e8 import ROOTS  # noqa: E402
from physics.frame import frame, on_links, interval, LINKS  # noqa: E402
from physics.spacetime import form  # noqa: E402
from physics.tick import counts, day_sum, generations  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
out_lines = []


def P(*a):
    s = " ".join(str(x) for x in a)
    print(s)
    out_lines.append(s)


# tetrahedron: forward four of the body-centred net, (1/2)(+-1,+-1,+-1) with an even number of minus signs (CRY-532)
TET = [(Fr(1, 2), Fr(1, 2), Fr(1, 2)), (Fr(1, 2), Fr(-1, 2), Fr(-1, 2)),
       (Fr(-1, 2), Fr(1, 2), Fr(-1, 2)), (Fr(-1, 2), Fr(-1, 2), Fr(1, 2))]
for i in range(4):
    for j in range(4):
        d = sum(TET[i][k] * TET[j][k] for k in range(3))
        assert d == (Fr(3, 4) if i == j else Fr(-1, 4))
# check the links' Gram and that every root has zero product with every link (run 2133's statement)
for i in range(4):
    for j in range(4):
        assert form(12, LINKS[i], LINKS[j]) == (0 if i == j else -1)
zero_on_links = all(form(12, tuple(r) + (0, 0, 0, 0), LINKS[i]) == 0 for r in ROOTS for i in range(4))
P("every E8 root has product 0 with each of the four null links:", zero_on_links)

rows = []
for a in ROOTS:
    E, Q = counts(a)
    u = Fr(Q - E, 30)
    f = day_sum(a)
    fr = tuple(int(x) for x in frame(a))
    T = sum(fr)
    s = tuple(sum(fr[i] * TET[i][k] for i in range(4)) for k in range(3))
    s2 = sum(x * x for x in s)
    assert s2 == sum(x * x for x in fr) - Fr(T * T, 4)
    vv = interval(fr)
    assert vv == s2 - Fr(3 * T * T, 4)
    speed2 = (s2 / (Fr(3, 4) * T * T)) if T else None
    # per-rendering counts of the four copies
    uc = tuple(Fr(counts(x)[1] - counts(x)[0], 30) for x in generations(a))
    rows.append(dict(root=a, E=E, Q=Q, u=u, f=f, fr=fr, T=T, s=s, s2=s2, vv=vv, speed2=speed2, uc=uc))

# ---- 1. classes of the Mercator angle -----------------------------------------------------------
P("\n== 1. Classes of counts and Mercator angle (240 roots) ==")
P("(E,Q)    roots  u      theta=arcsin u [rad]  theta [deg]  phi=artanh u   N=E/Q   4 alpha omega  day sums f in the class")
cls = defaultdict(list)
for r in rows:
    cls[(r["E"], r["Q"])].append(r)
table1 = []
for (E, Q) in sorted(cls, key=lambda k: -k[1]):
    rs = cls[(E, Q)]
    u = Fr(Q - E, 30)
    th = math.asin(u)
    ph = math.atanh(u) if abs(u) < 1 else float("inf")
    N = Fr(E, Q)
    fs = Counter(r["f"] for r in rs)
    P(f"({E:2d},{Q:2d})  {len(rs):4d}   {str(u):>5}  {th:+.6f}             {math.degrees(th):+8.3f}    {ph:+.6f}    {str(N):>5}   {str(1 - u * u):>7}      {dict(sorted(fs.items()))}")
    table1.append(dict(E=E, Q=Q, roots=len(rs), u=str(u), theta=th, phi=(None if math.isinf(ph) else ph), N=str(N),
                       four_alpha_omega=str(1 - u * u), f=dict(sorted(fs.items()))))
P("sum of u over the 240 roots:", sum(r["u"] for r in rows), "  roots with u>0, u=0, u<0:",
  sum(r["u"] > 0 for r in rows), sum(r["u"] == 0 for r in rows), sum(r["u"] < 0 for r in rows))

# ---- 2. is (E,Q) a function of f, of |f|? is u(-a) related to u(a)? -----------------------------
P("\n== 2. Counts against the signed day sum ==")
byf = defaultdict(Counter)
for r in rows:
    byf[r["f"]][(r["E"], r["Q"])] += 1
for f in sorted(byf):
    P(f"f = {f:+d}: {dict(byf[f])}")
fn_of_absf = all(len({k for ff in (f, -f) for k in byf[ff]}) == 1 for f in byf)
fn_nonzero = all(len({k for ff in (f, -f) for k in byf[ff]}) == 1 for f in byf if f != 0)
P("(E,Q) is a function of |f|:", fn_of_absf, "; for f != 0:", fn_nonzero, "; at f = 0 there are", len(byf[0]), "classes")
idx = {r["root"]: r for r in rows}
P("u(-a) = u(a) for all roots:", all(idx[tuple(-x for x in r["root"])]["u"] == r["u"] for r in rows))
# omega = v^2 + ripple, v = f/30 (CRY-1652): report omega - (f/30)^2 by class
P("omega - (f/30)^2 by (|f|,(E,Q)):", {(abs(f), k): str(Fr(k[1], 30) - Fr(f * f, 900)) for f in sorted(byf) if f >= 0 for k in byf[f]})

# ---- 3. the frame: T, |s|^2, speed against the class -------------------------------------------
P("\n== 3. Frame vector v = sum f_i n_i against the root's own class ==")
kinds = Counter(("time-like" if r["vv"] < 0 else "null" if r["vv"] == 0 else "space-like") if any(r["fr"]) else "zero" for r in rows)
P("frame kinds:", dict(kinds))
dirs = Counter()
for r in rows:
    if r["s2"] == 0:
        dirs["zero"] += 1
    else:
        dirs[tuple(r["s"])] += 1
P("distinct non-zero space parts s:", len(dirs) - ("zero" in dirs), "  roots with s = 0:", dirs["zero"])
P("\n(E,Q)   u       #   distinct T                         distinct |s|^2          distinct speed^2 (|s|^2/(3T^2/4))")
table3 = []
for (E, Q) in sorted(cls, key=lambda k: -k[1]):
    rs = cls[(E, Q)]
    Ts = Counter(r["T"] for r in rs)
    s2s = Counter(str(r["s2"]) for r in rs)
    sp = Counter(str(r["speed2"]) for r in rs)
    P(f"({E:2d},{Q:2d}) {str(Fr(Q - E, 30)):>5} {len(rs):4d}   T: {dict(sorted(Ts.items()))}   |s|^2: {dict(s2s)}   speed^2: {dict(sp)}")
    table3.append(dict(E=E, Q=Q, T=dict(sorted(Ts.items())), s2=dict(s2s), speed2=dict(sp)))

# functional relations, both ways
def is_function(xkey, ykey):
    m = defaultdict(set)
    for r in rows:
        m[str(xkey(r))].add(str(ykey(r)))
    return all(len(v) == 1 for v in m.values()), max(len(v) for v in m.values())

tests = {
    "u -> speed^2": (lambda r: r["u"], lambda r: r["speed2"]),
    "speed^2 -> u": (lambda r: r["speed2"], lambda r: r["u"]),
    "u -> |T|": (lambda r: r["u"], lambda r: abs(r["T"])),
    "|T| -> u": (lambda r: abs(r["T"]), lambda r: r["u"]),
    "u -> |s|^2": (lambda r: r["u"], lambda r: r["s2"]),
    "|s|^2 -> u": (lambda r: r["s2"], lambda r: r["u"]),
    "(|T|,|s|^2) -> u": (lambda r: (abs(r["T"]), r["s2"]), lambda r: r["u"]),
    "sorted frame -> u": (lambda r: tuple(sorted(r["fr"])), lambda r: r["u"]),
    "frame (ordered) -> u": (lambda r: r["fr"], lambda r: r["u"]),
    "|f| -> u": (lambda r: abs(r["f"]), lambda r: r["u"]),
    "u -> |f|": (lambda r: r["u"], lambda r: abs(r["f"])),
    "space part s -> u": (lambda r: r["s"], lambda r: r["u"]),
}
P("\nIs y a function of x over the 240 roots? (yes/no, largest number of y for one x)")
rel = {}
for name, (xk, yk) in tests.items():
    ok, mx = is_function(xk, yk)
    rel[name] = [ok, mx]
    P(f"  {name:22s}: {'yes' if ok else 'no'} ({mx})")

# Mercator-type identities tried between the root's u and the frame's speed
P("\nIdentities tried on roots with T != 0 and |u| < 1 (count holding exactly / tried):")
tried = [r for r in rows if r["T"] != 0 and abs(r["u"]) < 1]
ident = {
    "speed^2 = u^2": lambda r: r["speed2"] == r["u"] ** 2,
    "speed^2 = 1 - u^2 (= 4 alpha omega)": lambda r: r["speed2"] == 1 - r["u"] ** 2,
    "speed^2 = N = E/Q": lambda r: r["speed2"] == Fr(r["E"], r["Q"]),
    "speed^2 = N^2": lambda r: r["speed2"] == Fr(r["E"], r["Q"]) ** 2,
    "speed^2 = omega = Q/30": lambda r: r["speed2"] == Fr(r["Q"], 30),
    "speed^2 = alpha = E/30": lambda r: r["speed2"] == Fr(r["E"], 30),
    "T/4 = f (own time a day = the root's day sum)": lambda r: Fr(r["T"], 4) == r["f"],
    "T/120 = u (frame's mean level rate = u)": lambda r: Fr(r["T"], 120) == r["u"],
    "|T|/120 = |u|": lambda r: Fr(abs(r["T"]), 120) == abs(r["u"]),
}
idres = {}
for name, fn in ident.items():
    n = sum(1 for r in tried if fn(r))
    idres[name] = [n, len(tried)]
    P(f"  {name:48s}: {n} / {len(tried)}")

# direction: angle between s and the four link directions t_i and the axes, against theta
P("\nDirection of the space part against theta: for each class, the set of cos(angle(s, t_1)) (first link, the level's)")
table_dir = []
for (E, Q) in sorted(cls, key=lambda k: -k[1]):
    rs = [r for r in cls[(E, Q)] if r["s2"] != 0]
    cs = Counter()
    for r in rs:
        d = sum(r["s"][k] * TET[0][k] for k in range(3))
        c = float(d) / math.sqrt(float(r["s2"]) * 0.75)
        cs[round(c, 4)] += 1
    P(f"({E:2d},{Q:2d}) theta = {math.degrees(math.asin(Fr(Q - E, 30))):+7.2f} deg: {len(rs)} with s != 0; cos values: {dict(sorted(cs.items()))}")
    table_dir.append(dict(E=E, Q=Q, cos_to_link1=dict(sorted(cs.items()))))
# correlation of u with cos to link 1, cos to z-axis, speed
def corr(xs, ys):
    n = len(xs)
    mx, my = sum(xs) / n, sum(ys) / n
    sx = math.sqrt(sum((x - mx) ** 2 for x in xs))
    sy = math.sqrt(sum((y - my) ** 2 for y in ys))
    return sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / (sx * sy) if sx and sy else float("nan")

nz = [r for r in rows if r["s2"] != 0 and r["T"] != 0]
cors = {}
for i in range(4):
    cors[f"u vs cos(s, t_{i+1})"] = corr([float(r["u"]) for r in nz],
                                          [float(sum(r["s"][k] * TET[i][k] for k in range(3))) / math.sqrt(float(r["s2"]) * 0.75) for r in nz])
for k, nm in enumerate("xyz"):
    cors[f"u vs cos(s, {nm})"] = corr([float(r["u"]) for r in nz], [float(r["s"][k]) / math.sqrt(float(r["s2"])) for r in nz])
cors["u vs |cos(s, t_1)|"] = corr([float(r["u"]) for r in nz],
                                   [abs(float(sum(r["s"][k] * TET[0][k] for k in range(3)))) / math.sqrt(float(r["s2"]) * 0.75) for r in nz])
P("s(-a) = -s(a) and T(-a) = -T(a) for all roots:", all(idx[tuple(-x for x in r["root"])]["s"] == tuple(-x for x in r["s"]) and idx[tuple(-x for x in r["root"])]["T"] == -r["T"] for r in rows))
cors["u vs speed"] = corr([float(r["u"]) for r in nz], [math.sqrt(float(r["speed2"])) for r in nz])
cors["|u| vs speed"] = corr([abs(float(r["u"])) for r in nz], [math.sqrt(float(r["speed2"])) for r in nz])
cors["u vs |T|"] = corr([float(r["u"]) for r in nz], [abs(r["T"]) for r in nz])
cors["u vs |f|"] = corr([float(r["u"]) for r in rows], [abs(r["f"]) for r in rows])
P("\nPearson correlations (digits; a guide, not a result):")
for k, v in cors.items():
    P(f"  {k:22s}: {v:+.4f}")

# ---- 4. the four renderings read through the modem: a 'vector of angles' --------------------------
P("\n== 4. The four copies' own counts: u_i = u(C4^i a) ==")
same = sum(1 for r in rows if len(set(r["uc"])) == 1)
P("roots whose four copies have one u:", same, "of 240;  distinct (u_0..u_3) tuples:", len({r["uc"] for r in rows}))
# is the copies' u-tuple parallel to the frame (f_i)? is u_i a function of f_i ?
m = defaultdict(set)
for r in rows:
    for ui, fi in zip(r["uc"], r["fr"]):
        m[abs(fi)].add(ui)
P("u_i as a function of |f_i| over all 960 (root, copy) pairs:", {k: sorted(str(x) for x in v) for k, v in sorted(m.items())})
# space part of the vector of u's
par = 0
for r in rows:
    su = tuple(sum(r["uc"][i] * TET[i][k] for i in range(4)) for k in range(3))
    cr = (su[1] * r["s"][2] - su[2] * r["s"][1], su[2] * r["s"][0] - su[0] * r["s"][2], su[0] * r["s"][1] - su[1] * r["s"][0])
    if cr == (0, 0, 0):
        par += 1
P("roots where sum_i u_i t_i is parallel to (or zero with) the frame's space part s:", par, "of 240")

json.dump(dict(zero_on_links=zero_on_links, classes=table1, frame_by_class=table3, relations=rel, identities=idres,
               direction=table_dir, correlations=cors, frame_kinds=dict(kinds),
               distinct_space_parts=len(dirs) - ("zero" in dirs), zero_space_parts=dirs["zero"]),
          open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
open(os.path.join(HERE, "out.txt"), "w").write("\n".join(out_lines) + "\n")
