"""Run 1349: the tower page, E0 to E10 (28 Nov); extended 28 Nov with all of E8 as the standard model sees it (tower/standard_model.py). Writes sims/run1349/results.json and the local page tower.html.

Rebuilds the page of run 1345 (same contents) and adds E0 and E1, the stack (E9) and the web (E10).
Exact numbers come from tower/stack.py and are asserted in tower/checks_stack.py against Lean's statements and
run 1346. The flat picture of the roof is numpy, for drawing only (as in run 1345). Nothing here is derived
from bits and ticks; the days are put in. Run: nice -n 15 python run.py
"""
import json
import os
import subprocess
import sys
from collections import defaultdict
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)

import numpy as np  # noqa: E402
from tower import e8, wires, sixteen, days, checks, checks_stack, stack, standard_model  # noqa: E402


def js(o):
    if isinstance(o, F):
        return int(o) if o.denominator == 1 else "%d/%d" % (o.numerator, o.denominator)
    if isinstance(o, dict):
        return {str(k): js(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [js(x) for x in o]
    if isinstance(o, (set, frozenset)):
        return sorted(js(x) for x in o)
    return o


# ---------------------------------------------------------------------------------------------------
# The day and the order of the mirrors (28 Nov, after the day's hostile read). The setup (solve, the two fives'
# wires, read_forces, read_room) and the day's code (reflect, topo, c_step, translation) are COPIED from
# sims/run1387/run.py after reading it; run 1387 itself is untouched, so the code now lives twice.
# Sign: the page's day vector beta is Lean's (Turn.beta): a root moves by +<alpha, beta> frames, and the points move
# by minus beta. Run 1387 lists the displacement T = minus beta, so its readings and means are the negatives of the
# ones here; the noughts and the orders of arrival are the same.
# ---------------------------------------------------------------------------------------------------
P_ = e8.pair
C_ = e8.CARTAN


def solve(M_, y):
    n = len(M_)
    A = [[F(x) for x in M_[i]] + [F(y[i])] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[p] = A[p], A[c]
        piv = A[c][c]
        A[c] = [x / piv for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return tuple(A[i][n] for i in range(n))


def day_setup():
    M_ = standard_model.build()
    FL, RL, COPY = M_["FL"], M_["RL"], M_["COPY"]
    N_F = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]     # chain 1,3,4,2
    FW = standard_model._traceless_wires(N_F)

    def labvalue(lab, k):
        kr, (kind, t) = lab
        if kind == "set":
            return F(1 if k in t else 0) - F(kr, 5)
        if kind == "pair":
            return F(1) if k == t[0] else (F(-1) if k == t[1] else F(0))
        return F(0)
    RV = [solve(C_, [labvalue(RL[e8.node(j)], k) for j in range(8)]) for k in range(5)]
    for r in e8.ROOTS:
        assert all(P_(r, RV[k]) == labvalue(RL[r], k) for k in range(5))
        assert all(P_(r, FW[k]) == labvalue(FL[r], k) for k in range(5))

    def read_forces(d):
        dif = [P_(d, n) for n in N_F]
        a0 = F(4 * dif[0] + 3 * dif[1] + 2 * dif[2] + dif[3], 5)
        a = [a0]
        for i in range(4):
            a.append(a[-1] - dif[i])
        assert sum(a) == 0
        return tuple(a)

    def read_room(d):
        return tuple(P_(d, w) for w in RV)
    return COPY, read_forces, read_room


EDGES9 = e8.EDGES + [(0, 8)]       # node 0 = the closing node, hung on node 8


def reflect(j, v):
    return e8.mirror_node(j - 1, v) if j >= 1 else tuple(e8.add(e8.mirror_root(e8.THETA, v), e8.THETA))


def topo(orient):
    nodes = list(range(9))
    succ = defaultdict(list)
    indeg = {n: 0 for n in nodes}
    for (a, b), o in zip(EDGES9, orient):
        u, w = (a, b) if o else (b, a)
        succ[u].append(w)
        indeg[w] += 1
    order = []
    ready = sorted(n for n in nodes if indeg[n] == 0)
    while ready:
        n = ready.pop(0)
        order.append(n)
        for w in succ[n]:
            indeg[w] -= 1
            if indeg[w] == 0:
                ready.append(w)
    assert len(order) == 9
    return order


def c_step(order, v):
    for j in order:
        v = reflect(j, v)
    return v


def translation(order):
    v = (0,) * 8
    for _ in range(30):
        v = c_step(order, v)
    w = (3, -1, 2, 5, -2, 1, 0, 4)
    x = w
    for _ in range(30):
        x = c_step(order, x)
    assert tuple(a - b for a, b in zip(x, w)) == tuple(v)
    return tuple(v)


def bits_of(order):
    pos = {n: i for i, n in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDGES9)


def fr(x):
    x = F(x)
    return int(x) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)


def days_data():
    COPY, read_forces, read_room = day_setup()
    adj = defaultdict(list)
    for a, b in EDGES9:
        adj[a].append(b)
        adj[b].append(a)
    dist = {4: 0}
    q_ = [4]
    for n in q_:
        for m in adj[n]:
            if m not in dist:
                dist[m] = dist[n] + 1
                q_.append(m)
    out_bits = tuple(1 if dist[a] < dist[b] else 0 for a, b in EDGES9)
    assert "".join(map(str, out_bits)) == "00111110"
    in_bits = tuple(1 - b for b in out_bits)
    orders = [
        ("out", "out from the hub", topo(out_bits),
         "at every join of the diagram the node nearer the hub (node 4) comes first. The diagram itself names this order, with no numbering. It gives the put-in electric charge and reads the copies in order of arrival."),
        ("in", "in to the hub", topo(in_bits),
         "the reverse of the one above: at every join the node farther from the hub comes first. It is the same day with the opposite sign."),
        ("tower", "the tower's numbering, 1 to 8 then the closing node", [1, 2, 3, 4, 5, 6, 7, 8, 0],
         "the nodes in the tower's own numbering. The Lean file Turn and the runs of 28 Nov use it. It puts the day's nought on the other weak slot."),
        ("classes", "the two classes, the hub's first", [1, 4, 6, 8, 2, 3, 5, 7, 0],
         "the nodes of the hub's class (1, 4, 6, 8), then the other class (2, 3, 5, 7), then the closing node. It is the order of tower/days.py, the roof's turn; this page used it before, without saying so."),
    ]
    copies = [("(1,0,0)", (1, 0, 0), 1), ("(1,1,0)", (1, 1, 0), 2), ("(1,1,1)", (1, 1, 1), 3), ("(-3,-2,-1)", (-3, -2, -1), 4)]
    roots_of = {t: [r for r in e8.ROOTS if COPY.get(r) == t] for _, t, _ in copies}
    assert all(len(v) == 16 for v in roots_of.values())
    charge = (-1, -1, -1, 3, 0)            # the put-in charge on the forces' slots; blind to slot 4
    res = []
    for key, name, order, text in orders:
        T = translation(order)
        assert tuple(sorted(order)) == tuple(range(9))
        beta = tuple(-x for x in T)
        assert P_(beta, beta) == 30
        f, r = read_forces(beta), read_room(beta)
        nought = [k for k in (3, 4) if f[k] == 0]
        assert len(nought) == 1 and all(f[k] != 0 for k in range(3))
        assert sorted(f) == [-3, -1, 0, 1, 3] and sorted(r) == [-2, -1, 0, 1, 2]
        means = [F(sum(P_(x, beta) for x in roots_of[t]), 16) for _, t, _ in copies]
        res.append({"key": key, "name": name, "text": text, "order": order, "bits": "".join(map(str, bits_of(order))),
                    "beta": list(beta), "sq": int(P_(beta, beta)), "forces": [fr(x) for x in f], "room": [fr(x) for x in r],
                    "nought_slot": nought[0], "means": [fr(x) for x in means],
                    "copies": [{"label": lab, "place": pl} for lab, _, pl in copies],
                    "put_in_charge_blind": nought[0] == 4})
    by = {d["key"]: d for d in res}
    assert charge[4] == 0 and all(charge[k] != 0 for k in range(4))
    assert all(d["sq"] == 30 for d in res)
    assert by["out"]["nought_slot"] == 4 and by["out"]["put_in_charge_blind"]       # reads nought where the put-in charge is blind
    assert by["tower"]["nought_slot"] == 3 and not by["tower"]["put_in_charge_blind"]   # the tower's numbering: the other weak slot
    assert by["in"]["nought_slot"] == 4 and by["classes"]["nought_slot"] == 4
    assert by["in"]["beta"] == [-x for x in by["out"]["beta"]]
    assert by["out"]["beta"] == [-3, -6, -8, -15, -10, -6, -3, -1] and by["tower"]["beta"] == [-7, -9, -12, -15, -10, -6, -3, -1]
    assert by["classes"]["beta"] == [-1, 0, 0, -3, 0, -2, 0, -1]
    assert by["tower"]["forces"] == [-3, -1, 1, 0, 3] and by["classes"]["forces"] == [-1, 1, -3, 3, 0]
    # out from the hub: the five room places in order of arrival (a whole ladder, monotone), copies' means an even ladder in order
    assert by["out"]["room"] == [-2, -1, 0, 1, 2] and by["out"]["means"] == ["-3/2", "-1/2", "1/2", "3/2"]
    # the page's old day (days.nine on the roof's class order) is the same day as 'classes' (30 nine-turns from the origin)
    v = (0,) * 8
    for _ in range(30):
        v = days.nine(v)
    assert tuple(-x for x in v) == tuple(by["classes"]["beta"])
    return {"default": "out", "orders": res, "put_in_charge": list(charge)}


def main():
    a1 = checks.run_all()
    a2 = checks_stack.run_all()
    print(len(a1), "asserts (tower/checks.py),", len(a2), "asserts (tower/checks_stack.py)")
    r46 = json.load(open(os.path.join(ROOT, "sims/run1346/results.json")))
    el = sixteen.ELECTRON
    e1 = e8.node(0)

    # the flat picture of the roof (numerical, for drawing only; as run 1345)
    C = np.array(e8.mat_of(days.turn), dtype=float)
    G = np.array(e8.CARTAN, dtype=float)
    vals, vecs = np.linalg.eig(C)
    zeta = np.exp(2j * np.pi / 30)
    k = int(np.argmin(abs(vals - zeta)))
    assert abs(vals[k] - zeta) < 1e-9
    g = G @ np.conj(vecs[:, k])
    pts = np.array([np.dot(np.array(v, dtype=float), g) for v in e8.ROOTS])
    g = g / np.max(abs(pts))
    pts = pts / np.max(abs(pts))
    assert all(abs(np.dot(np.array(days.turn(v), dtype=float), g) - zeta * np.dot(np.array(v, dtype=float), g)) < 1e-9 for v in e8.ROOTS)
    radii = sorted({round(abs(p), 6) for p in pts})
    ring_of = [radii.index(round(abs(p), 6)) for p in pts]
    assert len(radii) == 8 and all(ring_of.count(r) == 30 for r in range(8))

    # the web's numbers from stack.py (asserted equal to run 1346's cells in checks_stack)
    table = [[stack.roots_at(l, a) for a in range(-2, 3)] for l in range(4)]
    balls = r46["balls"]["from_frame0"]
    web = {"table": table, "balls": {"E8": balls["E8"], "E9": balls["E9"], "E10": balls["E10"]},
           "growth_note": ("E8: 240 at every k. E9: from k = 60 on, 16 to 18 new roots a step (the last five steps of k = 100: 16, 16, 18, 16, 18): a line. "
                           "E10: the ratio of consecutive sizes is 1.1335 at k = 86 and still rising by about 0.0002 a step; the textbook's limit, about 1.176, "
                           "is not confirmed here. Source: run 1346 (computed, not Lean); the first eight steps of E9 and E10 are recomputed in checks_stack.py.")}
    assert table == [[240] * 5, [0, 1, 240, 2160, 6720], [0, 0, 240, 6720, 30240], [0, 0, 240, 17520, 82560]]
    top_counts = stack.move_counts(e8.THETA)

    # the standard model's labelling of all 248 states (tower/standard_model.py, copied from runs 1369 and 1371)
    sm = standard_model.page_data()
    rows = sm["rows"]
    assert sm["counts"] == {"states": 248, "roots": 240, "wires": 8, "multiplets": 99}
    n_mult = (len(sm["carriers"]) + 8 * 6 + sum(c["n"] for o in sm["others"] for c in o["chips"]))
    n_roots = (sum(len(c["roots"]) for c in sm["carriers"]) + sum(len(c["all"]) + len(c["mirror_all"]) for c in sm["copies"])
               + sum(len(c["roots"]) for o in sm["others"] for c in o["chips"]))
    n_wires = sum(c["wires"] for c in sm["carriers"]) + sum(c["wires"] for o in sm["others"] for c in o["chips"])
    assert (n_mult, n_roots, n_wires) == (99, 240, 8) and n_roots + n_wires == 248
    assert len(sm["copies"]) == 4 and all(len(c["all"]) == 16 and len(c["mirror_all"]) == 16 for c in sm["copies"])
    for c in sm["copies"]:
        assert sorted(sm["members"]) == sorted(c["members"]) and all(len(v) in (1, 3) for v in c["members"].values())
        assert sum(len(v) for v in c["members"].values()) == 16 and sum(len(v) for v in c["mirror_members"].values()) == 16
    assert sorted(r["i"] for r in rows) == list(range(240))
    assert all(r["name"] for r in rows) and len({r["name"] for r in rows}) > 20          # one name each
    assert len({(r["fl"], r["rl"]) for r in rows}) == 240 and all(r["cell"] for r in rows)   # one address each
    assert [len(g["cols"]) * len(g["rows"]) for g in sm["grids"]] == [50, 50, 50, 50, 25, 25]
    assert sorted(x for g in sm["grids"] for r_ in g["cells"] for x in r_ if x is not None) == list(range(240))   # every root in exactly one square
    print("standard model: 248 = 240 + 8 in 99 multiplets; 4 copies x 16 named; 240 names and 240 addresses, one each")

    # the grids' titles: slots on the forces' side, places on the room's (standard_model.py itself is untouched)
    new_title = {"(10,5)": "forces' pair of slots across, room's place down",
                 "(5bar,10)": "forces' four slots across, room's pair of places down",
                 "(10bar,5bar)": "forces' three slots across, room's four places down",
                 "(5,10bar)": "forces' slot across, room's three places down"}
    for g_ in sm["grids"]:
        if g_["name"] in new_title:
            g_["title"] = new_title[g_["name"]]
    dd = days_data()
    print("days: four orders, all of square 30; out from the hub reads nought on slot", dd["orders"][0]["nought_slot"],
          "; the tower's numbering on slot", dd["orders"][2]["nought_slot"])

    page = {
        "days": dd,
        "roots": e8.ROOTS, "B": wires.B, "cartan": e8.CARTAN,
        "g": [[float(x.real), float(x.imag)] for x in g], "ring": ring_of,
        "up": {str(e8.INDEX[v]): {"name": sixteen.name_of(sixteen.plus_set(v)), "plus": sorted(sixteen.plus_set(v))} for v in sixteen.UP},
        "down": {str(e8.INDEX[v]): sixteen.name_of(sixteen.plus_set(e8.neg(v))) for v in sixteen.DOWN},
        "long": sixteen.LONG,
        "steps": [{"id": k_, "label": t_, "M": days.affine(f_)[0], "t": list(days.affine(f_)[1])} for k_, f_, t_ in days.CANDIDATES],
        "storeys": [len(e8.storey(n)) for n in range(9)], "slabs": [0] + [len(e8.slab(n)) for n in range(1, 9)],
        "theta": e8.THETA, "rho": e8.RHO, "uP": wires.UP,
        "electron": e8.INDEX[el], "e1": e8.INDEX[e1], "e1neg": e8.INDEX[e8.neg(e1)],
        "asserts": len(a1), "asserts2": len(a2), "web": web, "sm": sm,
    }
    tpl = open(os.path.join(HERE, "page_template.html")).read()
    html = tpl.replace("/*DATA*/null", json.dumps(js(page), separators=(",", ":")))
    assert "/*DATA*/" not in html
    with open(os.path.join(ROOT, "tower.html"), "w") as fh:
        fh.write(html)
    print("tower.html written,", len(html), "bytes")

    out = {"run": 1349, "status": "a page to look with; numbers are Lean's or run 1346's; the day is put in",
           "asserts_checks_stack": a2, "asserts_checks_old": len(a1),
           "top_root_move_counts": top_counts, "web_table_levels_0_to_3_frames_minus2_to_2": table,
           "page_bytes": len(html), "top_root_index": e8.INDEX[e8.THETA],
           "standard_model": {"states": 248, "roots": 240, "wires": 8, "multiplets": 99, "copies": 4, "members_per_copy": 16,
                              "grids_cells": [len(g["cols"]) * len(g["rows"]) for g in sm["grids"]], "room_sign": sm["room_sign"]}}
    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump(js(out), fh, indent=1)
    r = subprocess.run(["node", os.path.join(HERE, "verify_page.js")], capture_output=True, text=True)
    print(r.stdout, r.stderr)
    assert r.returncode == 0, "node verification failed"
    out["node_verification"] = json.loads(r.stdout.strip().splitlines()[-1])
    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump(js(out), fh, indent=1)


if __name__ == "__main__":
    main()
