"""A2 SignsOfTheBracket: exact E8 structure constants, exhaustive Jacobi check,
wire-exchange pairings, like-vs-unlike signs, and root exchanges."""
import json
import os
import sys
from collections import Counter
from fractions import Fraction as F

sys.path.insert(0, "<local-path>")
import lib_hinge as lh

OUT_DIR = os.path.dirname(os.path.abspath(__file__))
e8 = lh.e8
ROOTS = lh.ROOTS
ROOT_SET = lh.ROOT_SET
N = lh.bracket_N
ip = lh.ip


def check_jacobi_exhaustive():
    # 1. Verify antisymmetry of N(a, b) and [E_a, E_-a] = +H_a via Jacobi on (a, -a, b)
    antisym_ok = True
    for a in ROOTS:
        for b in ROOTS:
            s = e8.add(a, b)
            if s in ROOT_SET:
                if N(a, b) != -N(b, a) or abs(N(a, b)) != 1:
                    antisym_ok = False
            else:
                if N(a, b) != 0:
                    antisym_ok = False

    # 2. Check all (H_i, E_a, E_b) where a + b in Phi U {0}
    cartan_root_checks = 0
    cartan_root_fails = 0
    for i in range(8):
        hi = e8.node(i)
        for a in ROOTS:
            for b in ROOTS:
                s = e8.add(a, b)
                if s in ROOT_SET:
                    cartan_root_checks += 1
                    # [H_i, [E_a, E_b]] = <a+b, h_i> N(a,b) E_{a+b}
                    # [[H_i, E_a], E_b] + [E_a, [H_i, E_b]] = (<a,h_i> + <b,h_i>) N(a,b) E_{a+b}
                    lhs = ip(s, hi) * N(a, b)
                    rhs = (ip(a, hi) + ip(b, hi)) * N(a, b)
                    if lhs != rhs:
                        cartan_root_fails += 1
                elif s == (0,) * 8:
                    cartan_root_checks += 1
                    # [H_i, H_a] = 0; [[H_i, E_a], E_{-a}] + [E_a, [H_i, E_{-a}]] = (<a,h_i> + <-a,h_i>) H_a = 0
                    if ip(a, hi) + ip(b, hi) != 0:
                        cartan_root_fails += 1

    # 3. Exhaustive check of ALL non-trivial root triples (a, b, c):
    # Any triple with at least one nonzero nested bracket has weight a+b+c in Phi U {0}
    # and at least one pair summing to a root or 0. By cyclic symmetry of Jacobi,
    # checking all (a, b, c) with (a+b in Phi U {0}) and (a+b+c in Phi U {0}) covers all
    # cyclic orbits of non-trivial root triples!
    # Also explicitly check ALL triples (a, b, c) in the electron+muon family (16 roots).
    by_sum = {}
    for a in ROOTS:
        for b in ROOTS:
            s = e8.add(a, b)
            if s in ROOT_SET or s == (0,) * 8:
                by_sum.setdefault(s, []).append((a, b))

    def bracket_2(a, b):
        """Return representation of [E_a, E_b] as ('root', coeff, root) or ('cartan', coeff, root_a) or ('zero',)."""
        s = e8.add(a, b)
        if s == (0,) * 8:
            return ("cartan", 1, a)
        if s in ROOT_SET:
            return ("root", N(a, b), s)
        return ("zero",)

    def bracket_with_root(x, c):
        """Return dict {basis_key: coeff} for [x, E_c]."""
        kind = x[0]
        if kind == "zero":
            return {}
        if kind == "cartan":
            _, coef, a = x
            val = coef * ip(c, a)
            return {("root", c): val} if val != 0 else {}
        _, coef, s = x
        t = e8.add(s, c)
        if t == (0,) * 8:
            # coef * H_s; decompose H_s in node basis H_i = sum s[i] H_i
            return {("cartan_node", i): coef * s[i] for i in range(8) if s[i] != 0}
        if t in ROOT_SET:
            val = coef * N(s, c)
            return {("root", t): val}
        return {}

    root_triple_checks = 0
    root_triple_fails = 0
    for s, ab_list in by_sum.items():
        # Candidates for c such that s + c in Phi U {0} (or s == 0 -> any c in ROOTS)
        if s == (0,) * 8:
            c_list = ROOTS
        else:
            c_list = [c for c in ROOTS if e8.add(s, c) in ROOT_SET or e8.add(s, c) == (0,) * 8]
        for a, b in ab_list:
            for c in c_list:
                root_triple_checks += 1
                acc = Counter()
                for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                    d = bracket_with_root(bracket_2(x, y), z)
                    for k, v in d.items():
                        acc[k] += v
                if any(v != 0 for v in acc.values()):
                    root_triple_fails += 1

    # 4. Also check ALL triples within electron + muon families + W + photon/Z/room
    # (16 roots of electron/muon across copies 1,2 + W +-n2 + 12 neutral Higgs + 12 room)
    eL1 = lh.copy_member("e", 1)
    eC1 = lh.copy_member("e^c", 1)
    nuL1 = lh.copy_member("nu", 1)
    eL2 = lh.copy_member("e", 2)
    eC2 = lh.copy_member("e^c", 2)
    nuL2 = lh.copy_member("nu", 2)
    special = list({
        eL1, e8.neg(eL1), eC1, e8.neg(eC1), nuL1, e8.neg(nuL1),
        eL2, e8.neg(eL2), eC2, e8.neg(eC2), nuL2, e8.neg(nuL2),
        lh.N2, e8.neg(lh.N2),
        *lh.HIGGS_NEUTRAL_ROOTS,
        *lh.ROOM_ROOTS[:6],
    })
    fam_checks = 0
    fam_fails = 0
    for a in special:
        for b in special:
            for c in special:
                fam_checks += 1
                acc = Counter()
                for x, y, z in ((a, b, c), (b, c, a), (c, a, b)):
                    d = bracket_with_root(bracket_2(x, y), z)
                    for k, v in d.items():
                        acc[k] += v
                if any(v != 0 for v in acc.values()):
                    fam_fails += 1

    # 5. Killing invariance: <[E_a, E_b], E_{-a-b}> + <E_b, [E_a, E_{-a-b}]> == 0
    # with <E_x, E_{-x}> = +1
    killing_checks = 0
    killing_fails = 0
    for a in ROOTS:
        for b in ROOTS:
            s = e8.add(a, b)
            if s in ROOT_SET:
                killing_checks += 1
                c = e8.neg(s)
                # <[E_a, E_b], E_c> = N(a, b) * 1
                # <E_b, [E_a, E_c]> = N(a, c) * 1 (since a + c = -b)
                if N(a, b) + N(a, c) != 0:
                    killing_fails += 1

    return {
        "antisym_ok": antisym_ok,
        "cartan_root_checks": cartan_root_checks,
        "cartan_root_fails": cartan_root_fails,
        "nonzero_root_triple_checks": root_triple_checks,
        "nonzero_root_triple_fails": root_triple_fails,
        "family_subset_size": len(special),
        "family_triple_checks": fam_checks,
        "family_triple_fails": fam_fails,
        "killing_invariance_checks": killing_checks,
        "killing_invariance_fails": killing_fails,
    }


def wire_exchange_table():
    probes = [
        ("e_L[1]", lh.copy_member("e", 1)),
        ("e^c[1]", lh.copy_member("e^c", 1)),
        ("-e^c[1]", lh.copy_member("e^c", 1, neg=True)),
    ]
    tables = {}
    for pname, alpha in probes:
        rows = []
        for cp in (1, 2, 3, 4):
            for v in lh.COPIES[cp]:
                nm = lh.NAME_MAP[v][0]
                col = (ip(v, lh.N1), ip(v, lh.N3))
                sp = lh.wire_pairing_split(alpha, v)
                rows.append({
                    "beta_name": f"{nm}[{cp}]",
                    "colour": list(col),
                    "Q_beta": str(lh.charges.electric(v)),
                    "photon": str(sp["photon"]),
                    "Z": str(sp["Z"]),
                    "colour_part": str(sp["colour"]),
                    "room": str(sp["room"]),
                    "total": str(sp["total"]),
                })
        # Also include representative -M_+ (mirrors) for lepton family
        mirror_rows = []
        for cp in (1, 2, 3, 4):
            for nm in ("e", "e^c", "nu", "nu^c"):
                v = lh.copy_member(nm, cp, neg=True)
                sp = lh.wire_pairing_split(alpha, v)
                mirror_rows.append({
                    "beta_name": f"-{nm}[{cp}]",
                    "Q_beta": str(lh.charges.electric(v)),
                    "photon": str(sp["photon"]),
                    "Z": str(sp["Z"]),
                    "colour_part": str(sp["colour"]),
                    "room": str(sp["room"]),
                    "total": str(sp["total"]),
                })
        tables[pname] = {"M_plus_all64": rows, "M_minus_leptons": mirror_rows}

    # Part (b): e^- e^- vs e^- e^+ exchange amplitude
    eL1 = lh.copy_member("e", 1)
    meL1 = lh.e8.neg(eL1)
    mec1 = lh.copy_member("e^c", 1, neg=True)  # e_R[1]
    eC1 = lh.copy_member("e^c", 1)             # L-positron in copy 1
    eL2 = lh.copy_member("e", 2)

    pairs_b = {
        "e_L[1] + e_L[1] (like, same copy)": lh.wire_pairing_split(eL1, eL1),
        "e_L[1] + e_L[2] (like, copy 1+2)": lh.wire_pairing_split(eL1, eL2),
        "e_L[1] + -e^c[1] (e_L + e_R, same copy)": lh.wire_pairing_split(eL1, mec1),
        "e_L[1] + -e_L[1] (e_L + R-pos, same copy)": lh.wire_pairing_split(eL1, meL1),
        "e_L[1] + e^c[1] (e_L + L-pos, same copy)": lh.wire_pairing_split(eL1, eC1),
        "e_L[1] + nu_L[1]": lh.wire_pairing_split(eL1, lh.copy_member("nu", 1)),
    }
    pairs_b_str = {k: {p: str(val) for p, val in v.items()} for k, v in pairs_b.items()}
    return {"tables": tables, "part_b_exchange": pairs_b_str}


def root_exchange_table():
    # Part (c): Check which pairs of matter roots can exchange a gauge/room/Higgs carrier gamma
    # Channel: alpha + beta -> alpha' + beta' via alpha' = alpha + gamma, beta' = beta - gamma
    # Amplitude factor: N(alpha, gamma) * N(beta, -gamma)
    eL1 = lh.copy_member("e", 1)
    nuL1 = lh.copy_member("nu", 1)
    eC1 = lh.copy_member("e^c", 1)
    nuC1 = lh.copy_member("nu^c", 1)
    eL2 = lh.copy_member("e", 2)
    eC2 = lh.copy_member("e^c", 2)
    nuL2 = lh.copy_member("nu", 2)
    uL1 = lh.copy_member("u", 1)
    dL1 = lh.copy_member("d", 1)

    channels = [
        ("W: e_L[1] + nu_L[1] -> nu_L[1] + e_L[1]", eL1, nuL1, lh.N2),
        ("W: u_L[1] + d_L[1] -> d_L[1] + u_L[1] (same col)", uL1[0], dL1[0], e8.neg(lh.N2)),
        ("W: e^c[1] + nu^c[1] (inert)", eC1, nuC1, lh.N2),
        ("Room c_12: e_L[1] + mu_L[2] -> mu_L[2] + e_L[1]", eL1, eL2, lh.CARRIER_BETWEEN_COPIES[(1, 2)]),
        ("Room c_12: e_L[1] + nu_L[2] -> e_L[2] + nu_L[1]", eL1, nuL2, lh.CARRIER_BETWEEN_COPIES[(1, 2)]),
    ]
    # Also find gluon exchange between u_L[1] colour 0 and u_L[1] colour 1, and neutral Higgs exchange e_L[1] + e^c[2]
    gluons = [v for v in ROOTS if lh.classify_root(v) == "gluon"]
    for g in gluons:
        if e8.add(uL1[0], g) == uL1[1]:
            channels.append(("Gluon: u_L(c0) + u_L(c1) -> u_L(c1) + u_L(c0)", uL1[0], uL1[1], g))
            break
    for h in lh.HIGGS_NEUTRAL_ROOTS:
        if e8.add(eL1, h) in lh.M_MINUS_SET and e8.add(eC2, e8.neg(h)) in lh.M_MINUS_SET:
            channels.append(("Higgs neutral: e_L[1] + e^c[2] -> (-e^c[2]) + (-e_L[1])", eL1, eC2, h))
            break

    out_channels = []
    for label, a, b, gam in channels:
        n1 = N(a, gam)
        n2 = N(b, e8.neg(gam))
        ap = e8.add(a, gam)
        bp = e8.add(b, e8.neg(gam))
        out_channels.append({
            "channel": label,
            "gamma_kind": lh.classify_root(gam),
            "N(alpha, gamma)": n1,
            "N(beta, -gamma)": n2,
            "product": n1 * n2,
            "alpha_prime": lh.NAME_MAP.get(ap, ap),
            "beta_prime": lh.NAME_MAP.get(bp, bp),
        })

    # Verify gauge invariance under arbitrary root phases eta_r (eta_{-r} = 1/eta_r) for elastic swap channels:
    # (alpha, beta) -> (beta, alpha) via gamma = beta - alpha
    # Factor transforms by (eta_a * eta_g / eta_b) * (eta_b * eta_{-g} / eta_a) = 1 identically.
    # Also check ALL 64 x 64 pairs (M_+ x M_+) for which carrier types (gluon, W, room, Higgs, LQ, other) can be exchanged
    carrier_counts = Counter()
    for a in lh.M_PLUS:
        for b in lh.M_PLUS:
            for gam in ROOTS:
                if gam in lh.M_PLUS_SET or gam in lh.M_MINUS_SET:
                    continue
                if e8.add(a, gam) in ROOT_SET and e8.add(b, e8.neg(gam)) in ROOT_SET:
                    carrier_counts[lh.classify_root(gam)] += 1

    return {"sample_channels": out_channels, "all_Mplus_pair_exchange_counts": dict(carrier_counts)}


def main():
    res = {
        "jacobi": check_jacobi_exhaustive(),
        "wires": wire_exchange_table(),
        "root_exchanges": root_exchange_table(),
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(res, f, indent=2)
    print("=== JACOBI ===")
    print(json.dumps(res["jacobi"], indent=2))
    print("=== PART (b) WIRE EXCHANGE ===")
    print(json.dumps(res["wires"]["part_b_exchange"], indent=2))
    print("=== PART (c) ROOT EXCHANGES ===")
    print(json.dumps(res["root_exchanges"], indent=2))


if __name__ == "__main__":
    main()
