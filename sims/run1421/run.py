"""Run 1421: what a mark sees of a signed count at the ports of the two-slit net (BOT-317).
All gates are NORs; every case (source, nothing, shutters) is evaluated at once: a wire is a whole
number with one binary place a case. No random numbers."""
import itertools, json, time
from fractions import Fraction as Fr
from collections import defaultdict
from math import comb
import numpy as np

R = {}
t0 = time.time()


def build(n):
    cases = [(S, W, cfg) for cfg in range(4) for S in itertools.product((0, 1), repeat=n)
             for W in itertools.product((0, 1), repeat=n // 2)]
    E = len(cases); MASK = (1 << E) - 1
    gates = [0]

    def nor(a, b):
        gates[0] += 1
        return ~(a | b) & MASK

    NOT = lambda a: nor(a, a)

    def xnor(a, b):
        n1 = nor(a, b); n2 = nor(a, n1); n3 = nor(b, n1); out = nor(n2, n3)
        return out, (n1, n2, n3, out)

    def inp(f):
        v = 0
        for e, c in enumerate(cases):
            if f(c): v |= 1 << e
        return v

    S = [inp(lambda c, i=i: c[0][i]) for i in range(n)]
    W = [inp(lambda c, i=i: c[1][i]) for i in range(n // 2)]
    shut1 = inp(lambda c: c[2] in (1, 3)); shut2 = inp(lambda c: c[2] in (2, 3))
    V = W + [NOT(w) for w in W]
    P1o = S + V; P2o = S + [NOT(v) for v in V]
    Z = S + [NOT(s) for s in S]                      # a shut path: S ++ NOT S (run 1400)
    sel = lambda shut, a, b: (a & ~shut & MASK) | (b & shut)   # which bundle is there: the setting, not a gate
    P1 = [sel(shut1, a, z) for a, z in zip(P1o, Z)]
    P2 = [sel(shut2, a, z) for a, z in zip(P2o, Z)]
    bright = P1 + P2
    dark = P1 + [NOT(p) for p in P2]
    return cases, E, MASK, nor, NOT, xnor, gates, P1, P2, bright, dark


def bits(v, E):
    return np.array([(v >> e) & 1 for e in range(E)], dtype=np.int64)


def ones_per_case(wires, E):
    tot = np.zeros(E, dtype=np.int64)
    for w in wires:
        tot += bits(w, E)
    return tot


def sort_net(wires, nor):
    """compare-exchange network (bubble): ones first. 5 NORs a compare-exchange."""
    w = list(wires); M = len(w)
    for i in range(M):
        for j in range(M - 1 - i):
            a, b = w[j], w[j + 1]
            n1 = nor(a, b); hi = nor(n1, n1)                 # OR
            lo = nor(nor(a, a), nor(b, b))                   # AND
            w[j], w[j + 1] = hi, lo
    return w


def fastbits(v, E):
    b = np.frombuffer(v.to_bytes((E + 7) // 8, "little"), dtype=np.uint8)
    return np.unpackbits(b, bitorder="little")[:E].astype(np.int64)


def opc(wires, E):
    tot = np.zeros(E, dtype=np.int64)
    for w in wires:
        tot += fastbits(w, E)
    return tot


for n in (2, 4, 6):
    cases, E, MASK, nor, NOT, xnor, gates, P1, P2, bright, dark = build(n)
    m = 4 * n
    cfg = np.array([c[2] for c in cases]); T = np.array([sum(1 - 2 * b for b in c[0]) for c in cases])
    out = {"cases": E, "wires_a_port": m}
    ports = {"bright": bright, "dark": dark}
    cnt = {k: m - 2 * opc(v, E) for k, v in ports.items()}
    expect = {"bright": np.select([cfg == 0, cfg == 3], [2 * T, 0 * T], T), "dark": np.select([cfg == 0, cfg == 3, cfg == 1], [0 * T, 0 * T, -T], T)}   # slip fixed after the first run: with path 1 shut the dark port counts -T
    out["port_counts_are_2T_0__T_pmT__0_0"] = bool(all((cnt[k] == expect[k]).all() for k in ports))

    # ---- 1. comparator: sorted port; fires when noughts > ones, i.e. ones < m/2
    g0 = gates[0]
    fire = {}
    for k, v in ports.items():
        s = sort_net(v, nor)
        therm_ok = all((fastbits(s[j], E) == (opc(v, E) >= j + 1)).all() for j in range(m))
        fire[k] = 1 - fastbits(s[m // 2 - 1], E)       # NOT of "ones >= m/2"
        out.setdefault("sorted_port_is_a_thermometer", True)
        out["sorted_port_is_a_thermometer"] &= bool(therm_ok)
    out["nor_gates_in_one_port_comparator"] = (gates[0] - g0) // 2
    comp = {}
    for c_, name in ((0, "both open"), (1, "path 1 shut"), (2, "path 2 shut"), (3, "both shut")):
        sel = cfg == c_; N = int(sel.sum())
        b, d = fire["bright"][sel], fire["dark"][sel]
        comp[name] = {"bright fires": str(Fr(int(b.sum()), N)), "dark fires": str(Fr(int(d.sum()), N)),
                      "bright and not dark": str(Fr(int((b * (1 - d)).sum()), N)),
                      "exactly one of the two": str(Fr(int((b != d).sum()), N)),
                      "both": str(Fr(int((b * d).sum()), N))}
    out["comparator_at_balance_shares_of_starts"] = comp
    out["predicted_P(T>0)"] = str(Fr(2 ** n - comb(n, n // 2), 2 ** (n + 1)))
    # every threshold, one start: all or nothing (a share over wires of the sorted bundle is the count again)
    # ---- 2. one wire
    w_ok = True
    for k in ports:
        w_ok &= bool((2 * (m - opc(ports[k], E)) == m + cnt[k]).all())
    out["one_wire_noughts_times_2_is_m_plus_c"] = w_ok
    out["one_wire_nought_share_over_all_starts"] = {name: {k: str(Fr(int((m - opc(ports[k], E))[cfg == c_].sum()), int((cfg == c_).sum()) * m)) for k in ports}
                                                    for c_, name in ((0, "both open"), (1, "path 1 shut"), (2, "path 2 shut"), (3, "both shut"))}
    # ---- 3. one meeting: the grid of all ordered pairs, self-pairs in
    grids = {}; heat = {}
    g0 = gates[0]
    for k, v in ports.items():
        outs = []; h = np.zeros(E, dtype=np.int64); cross = []; own = []
        for i in range(m):
            for j in range(m):
                o, four = xnor(v[i], v[j])
                outs.append(o)
                (cross if (i < 2 * n) != (j < 2 * n) else own).append(o)
                for f in four:
                    h += 1 - fastbits(f, E)
        grids[k] = (outs, cross, own); heat[k] = h
    out["nor_gates_in_one_port_grid"] = (gates[0] - g0) // 2
    agree = {k: opc(grids[k][0], E) for k in ports}
    out["agreements_times_2_is_m2_plus_c2"] = bool(all((2 * agree[k] == m * m + cnt[k] ** 2).all() for k in ports))
    # distinct unordered pairs
    dist_ok = True
    for k, v in ports.items():
        a = np.zeros(E, dtype=np.int64); idx = 0
        for i in range(m):
            for j in range(m):
                if i < j: a += fastbits(grids[k][0][idx], E)
                idx += 1
        npairs = m * (m - 1) // 2
        dist_ok &= bool((2 * (2 * a - npairs) == cnt[k] ** 2 - m).all())
    out["distinct_pairs_agree_minus_differ_is_(c2-m)/2"] = dist_ok
    sh = {}
    for c_, name in ((0, "both open"), (1, "path 1 shut"), (2, "path 2 shut"), (3, "both shut")):
        sel = cfg == c_; N = int(sel.sum())
        sh[name] = {k: str(Fr(int(agree[k][sel].sum()), N * m * m)) for k in ports}
    out["one_meeting_agreement_share_over_all_starts"] = sh
    out["predicted_shares"] = {"bright both open": str(Fr(1, 2) + Fr(1, 8 * n)), "one open, each": str(Fr(1, 2) + Fr(1, 32 * n)), "dark both open": "1/2"}
    # by source count T, both open and one open: excess over a half in units of 1/(2 m^2)
    byT = {}
    for Tv in sorted(set(T.tolist())):
        row = {}
        for c_, name in ((0, "both open"), (2, "path 2 shut")):
            sel = (cfg == c_) & (T == Tv)
            row[name] = {k: sorted(set((2 * agree[k][sel] - m * m).tolist())) for k in ports}
        byT[str(Tv)] = row
    out["agreements_minus_differences_by_source_count"] = byT
    # ---- 4. the same address at both ports
    cb = opc(grids["bright"][1], E); cd = opc(grids["dark"][1], E)
    ncross = len(grids["bright"][1])
    excl = all((fastbits(a, E) + fastbits(b, E) == 1).all() for a, b in zip(grids["bright"][1], grids["dark"][1]))
    same = all((fastbits(a, E) == fastbits(b, E)).all() for a, b in zip(grids["bright"][2], grids["dark"][2]))
    out["cross_pairs"] = ncross
    out["every_cross_pair_marks_exactly_one_port"] = bool(excl)
    out["every_own_path_pair_marks_both_ports_or_neither"] = bool(same)
    # cross only: bright agreements = (ncross + 2 T1 T2)/2 with T1,T2 the path counts
    T1 = 2 * n - 2 * opc(P1, E); T2 = 2 * n - 2 * opc(P2, E)
    out["cross_bright_agreements_times_2_is_cross_plus_2T1T2"] = bool((2 * cb == ncross + 2 * T1 * T2).all())
    out["cross_only_bright_share_over_all_starts"] = {name: str(Fr(int(cb[cfg == c_].sum()), int((cfg == c_).sum()) * ncross))
                                                      for c_, name in ((0, "both open"), (1, "path 1 shut"), (2, "path 2 shut"), (3, "both shut"))}
    full = (cfg == 0) & (T == n)
    out["cross_only_bright_share_full_source_both_open"] = str(Fr(int(cb[full].sum()), int(full.sum()) * ncross))
    # ---- 5. net agreements: sort the grid, fold, x AND NOT mirror
    if n <= 6:
        g0 = gates[0]
        net = {}
        ok5 = True; therm5 = True
        for k in ports:
            s = sort_net(grids[k][0], nor)
            M = len(s)
            # slip fixed after the first run: the fold "x AND NOT mirror" lights (M - c^2)/2 places (the
            # differences), not c^2. The agreements above balance are simply the lower half of the sorted
            # grid: place M/2 + q is lit exactly when q < c^2/2 (each lit place stands for two agreements
            # that no difference takes back).
            nb = [s[M // 2 + q] for q in range(M // 2)]
            first_fold = [nor(NOT(s[q]), s[M - 1 - q]) for q in range(M // 2)]
            out["first_run_fold_lights_(M-c2)/2_places"] = bool((2 * opc(first_fold, E) == M - cnt[k] ** 2).all())
            tot = opc(nb, E)
            ok5 &= bool((2 * tot == cnt[k] ** 2).all())
            for q in (0, 1, 3, 4, M // 8, M // 4, M // 2 - 1):
                therm5 &= bool((fastbits(nb[q], E) == (cnt[k] ** 2 > 2 * q)).all())
            net[k] = nb
        out["net_agreement_places_are_c2_over_2_for_every_start"] = ok5
        out["net_agreements_fill_the_first_c2_over_2_places_(places checked: 0,1,3,4,M/8,M/4,M/2-1)"] = therm5
        out["nor_gates_in_one_port_net_agreement_stage"] = (gates[0] - g0) // 2
        dk = opc(net["dark"], E); br = opc(net["bright"], E)
        out["dark_net_agreements_both_open_all_nought"] = bool((dk[cfg == 0] == 0).all())
        one = (cfg == 1) | (cfg == 2)
        out["one_open_ports_equal_and_a_quarter_of_both_open_bright"] = bool((dk[one] == br[one]).all() and (2 * br[one] == T[one] ** 2).all() and (br[cfg == 0] == 2 * T[cfg == 0] ** 2).all())
        same_addr = all((fastbits(a, E)[one] == fastbits(b, E)[one]).all() for a, b in zip(net["bright"], net["dark"]))
        out["one_open_same_address_lights_both_ports_or_neither"] = bool(same_addr)
    # ---- 6. heat of the grid
    z = {k: (m + cnt[k]) // 2 for k in ports}
    out["heat_is_3m2_minus_z2"] = bool(all((heat[k] == 3 * m * m - z[k] ** 2).all() for k in ports))
    out["total_nor_gates_built"] = gates[0]
    out["seconds"] = round(time.time() - t0, 1)
    R[f"n={n}"] = out
    print(n, json.dumps(out, indent=1), flush=True)

json.dump(R, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
