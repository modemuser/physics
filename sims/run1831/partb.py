"""Items 4 and 5: T_H's charge h by kind; the orbit of the old electron under H0 (and under all 16 H)."""
import sys
sys.path.insert(0, "<local-path>")
from lib1829 import *
import part1
from part1 import H0, H16
import part2
from part2 import T3, Yold, BLold
RB = {}
def cls(v): return lh.classify_root(tuple(int(t) for t in v))
def kind(v):
    c = cls(v)
    if c.startswith("matter("):
        nm, cp = c[7:-1].split("[")
        return ("matter-" + nm.lstrip("-") + ("(anti)" if nm.startswith("-") else ""), int(cp.rstrip("]")))
    return (c, None)
h = lambda v: int(v[3])
# ---- item 4: h by kind
rows = defaultdict(list)
for r in R:
    k = kind(r)
    rows[k[0] if k[0].startswith("matter") is False else k[0]].append(dict(root=tuple(int(t) for t in r), copy=k[1], h=h(r), BL=BLold(r), Y=Yold(r), v6=int(r[5])))
tab = {}
for k, L in rows.items():
    hs = Counter(x["h"] for x in L)
    tab[k] = dict(n=len(L), h_hist=dict(sorted(hs.items())), n_h0=hs.get(0, 0),
                  BL_when_h0=dict(Counter(str(x["BL"]) for x in L if x["h"] == 0)), copies=dict(Counter(x["copy"] for x in L)))
RB["h_by_kind"] = {k: tab[k] for k in sorted(tab)}
RB["n_roots_h0"] = sum(1 for r in R if h(r) == 0)
RB["roots_h0_by_kind"] = dict(Counter((kind(r)[0] if not kind(r)[0].startswith("matter") else "matter") for r in R if h(r) == 0))
# identity h = (3/2)(v6 - BL) (run 1829), and BL values of h = 0 roots
RB["h0_roots_BL_hist"] = dict(Counter(str(BLold(r)) for r in R if h(r) == 0))
RB["h0_roots_Y_hist"] = dict(Counter(str(Yold(r)) for r in R if h(r) == 0))
# leptoquark twelve: h, BL, Y
lq = [r for r in R if cls(r) == "leptoquark_3_2"]
RB["leptoquark_count"] = len(lq)
RB["leptoquark_h_hist"] = dict(Counter(h(r) for r in lq)); RB["leptoquark_BL_hist"] = dict(Counter(str(BLold(r)) for r in lq))
RB["leptoquark_hBL"] = dict(Counter((h(r), str(BLold(r)), str(Yold(r)), int(r[5])) for r in lq))
# carriers between copies (both directions) and their h
car = {}
for (i, j), c in lh.CARRIER_BETWEEN_COPIES.items():
    car[f"{i}->{j}"] = dict(h=h(c), BL=str(BLold(c)), Y=str(Yold(c)), cls=cls(c))
RB["carrier_between_copies"] = car
RB["carriers_h_by_pair"] = {k: v["h"] for k, v in car.items()}
# the 12 neutral Higgs-shaped roots (batch 7): h
RB["neutral_higgs12_h"] = dict(Counter(h(np.array(r)) for r in lh.HIGGS_NEUTRAL_ROOTS))
RB["neutral_higgs12_BL"] = dict(Counter(str(BLold(np.array(r))) for r in lh.HIGGS_NEUTRAL_ROOTS))
RB["neutral_higgs12_h_with_pairs"] = sorted((h(np.array(r)), str(BLold(np.array(r)))) for r in lh.HIGGS_NEUTRAL_ROOTS)
# the SO(10) gauge bosons (the 45) and the 12 X,Y: h of the weak boson, gluons, room carriers, W_boson
RB["gauge_like_h"] = {k: dict(Counter(h(r) for r in R if cls(r) == k)) for k in ("gluon", "W_boson", "room_carrier", "Higgs_10_6", "leptoquark_3_2", "other_triplet_or_10_6")}
# processes by (Delta B-L, Delta h) of a single root joining two matter roots: for each root a, B-L(a), h(a), and whether it joins matter to matter
NM = lh.NAME_MAP
def isM(v): return tuple(int(t) for t in v) in NM
proc = Counter()
for a in R:
    # does a connect two matter roots b, b+a (b, b+a both matter, any sign)?
    t = tuple(int(x) for x in a)
    n = 0
    for b in R:
        if isM(b):
            c = tuple(int(x) + int(y) for x, y in zip(a, b))
            if c in NM: n += 1
    if n:
        proc[(cls(a) if not cls(a).startswith("matter") else "matter", h(a), str(BLold(a)))] += 1
RB["roots_joining_matter_to_matter_by_(kind,h,BL)"] = {str(k): v for k, v in sorted(proc.items(), key=str)}
# among the sixteen: a table of which kinds could do Delta B = 1, Delta L = 1, Delta(B-L) = 0 across: those carry B-L 0 and 'h' =? : leptoquarks (BL = +-2/3 as a charge of the root)
# --- item 5: the orbit of the old electron(s)
def orbit(M, v, n=30):
    out = []; cur = np.array(v)
    for t in range(n):
        out.append(tuple(int(x) for x in cur)); cur = M @ cur
    return out
def comps(v):
    v = np.asarray(v)
    # components along clocks: V2 = node 2 roots span, V3 = nodes 1,3 span, V5 = nodes 5..8 span, line omega4 (use the Cartan pairing: projection onto each root-subspace)
    out = {}
    for nm, ks in (("A1", [2]), ("A2", [1, 3]), ("A4", [5, 6, 7, 8])):
        Gm = sp.Matrix([[int(C8[i - 1][j - 1]) for j in ks] for i in ks])
        rhs = sp.Matrix([ip8(v, I8[i - 1]) for i in ks])
        c = Gm.LUsolve(rhs)
        vec = [0] * 8
        for kk, i in enumerate(ks): vec[i - 1] = c[kk]
        nrm = sum(c[a] * Gm[a, b] * c[b] for a in range(len(ks)) for b in range(len(ks)))
        out[nm] = str(nrm)
    out["line"] = str(Fr(ip8(v, omega4), 30) ** 2 * 30)
    return out
elec = {c: lh.copy_member("e", c) for c in (1, 2, 3, 4)}
RB["old_electron_roots"] = {c: [int(t) for t in e] for c, e in elec.items()}
RB["electron_components_|.|^2 (A1, A2, A4, line)"] = {c: comps(e) for c, e in elec.items()}
res = {}
for c in (1, 2, 3):
    orb = orbit(H0, elec[c])
    seq = [cls(v) for v in orb]
    res[c] = dict(orbit_length=len({tuple(v) for v in orb}), kinds=seq, h=[h(v) for v in orb],
                  kinds_distinct=dict(Counter(s for s in seq)), colour=[(ip8(v, I8[0]), ip8(v, I8[2])) for v in orb], weak=[ip8(v, I8[1]) for v in orb],
                  Y=[str(Yold(v)) for v in orb])
RB["electron_orbit_H0"] = res
# the five-step orbit under H0^6 (5-clock only: the A4 part moves), and H0^10 (colour), H0^15 (weak)
for pw, nm in ((6, "H6_5clock"), (10, "H10_colour3clock"), (15, "H15_weak2clock")):
    M = np.linalg.matrix_power(H0, pw)
    RB["electron_orbit_" + nm] = {c: [cls(v) for v in orbit(M, elec[c], 6 if pw == 6 else 4)] for c in (1, 2, 3)}
# all 16 H: set of kinds visited by the orbit of the electron of copy c
over16 = {}
for c in (1, 2, 3):
    sets = []
    for M in H16:
        orb = orbit(M, elec[c])
        kk = Counter(("e" if cls(v) in ("matter(e[1])", "matter(e[2])", "matter(e[3])") else "x") for v in orb)
        names = Counter(kind(v)[0] for v in orb)
        sets.append((len({tuple(v) for v in orb}), kk["e"], tuple(sorted(names.items()))))
    over16[c] = dict(Counter(sets).most_common(5)) if False else {str(k): v for k, v in Counter(sets).items()}
RB["electron_orbit_over_all_16_H_(orbit_len, number_of_steps_on_an_e_of_copy_1_to_3, kind counts)"] = over16
# ring objects E_a readings on the electron orbit: how E_-1..E_3 pairings change along the orbit
tau8 = NS["tau8"]
def FV(t): return tuple(Fr(v) for v in t)
al = lambda k: tuple(Fr(int(i == k - 1)) for i in range(8))
sub = lambda u, v: tuple(a - b for a, b in zip(u, v))
E = {1: FV(tau8[1]), 2: FV(tau8[2]), 3: FV(tau8[3])}
E[0] = sub(E[1], al(6)); E[-1] = sub(E[0], al(5))
RB["electron_copy1_E_readings_along_H0_orbit_first_12"] = [[str(fip(E[a], v)) for a in (-1, 0, 1, 2, 3)] for v in orbit(H0, elec[1], 12)]
RB["electron_copy1_orbit_roots_first_12"] = [list(v) for v in orbit(H0, elec[1], 12)]
if __name__ == "__main__":
    for k, v in RB.items():
        print(k, "=", v)
