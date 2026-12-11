#!/usr/bin/env python3
"""
Helper for J6: tabulate all 23 W-rings (`seeds23`), their temperature class
(12 cold, 6 equator, 4 hot, 1 limit alpha=0), plain and mean-square T_c,
and the particle kinds present on each ring in BOTH label readings:
  - Reading B (old / tower labels, tower/standard_model.py)
  - Reading A (tick's frame, CRY-975 / CRY-978 / sims/run1830)
"""
import json
import re
from collections import Counter
from pathlib import Path
import numpy as np
import tower.e8 as e8
import tower.standard_model as sm

OUT_DIR = Path(__file__).resolve().parent


def parse_mat8(txt, name):
    m = re.search(rf"def {name}\s*:\s*(?:Mat8|Matrix.*?)\s*:=\s*!!\[(.*?)\]", txt, re.S)
    rows = m.group(1).strip().split(";")
    return [[int(x.strip()) for x in r.split(",")] for r in rows]


def parse_vec8(txt, name):
    m = re.search(rf"def {name}\s*:.*?=\s*!\[(.*?)\]", txt, re.S)
    return tuple(int(x.strip()) for x in m.group(1).split(","))


def parse_seeds23(txt17):
    m = re.search(r"def seeds23\s*:.*?=\s*\[(.*?)\]\s*\n", txt17, re.S)
    pairs = re.findall(r"\(!\[([^\]]+)\],\s*(\d+)\)", m.group(1))
    return [(tuple(int(x.strip()) for x in v.split(",")), int(L)) for v, L in pairs]


def reading_a_clock_decomp(W_mat, roots):
    """Exact Reading A (tick's frame, CRY-973 / CRY-975) from W^15, W^10, W^6 and day vector b."""
    W = np.array(W_mat, dtype=int)
    W2 = np.linalg.matrix_power(W, 15)
    W3 = np.linalg.matrix_power(W, 10)
    W5 = np.linalg.matrix_power(W, 6)
    W15 = np.linalg.matrix_power(W, 15)
    # Day vector b: unique W-fixed direction up to scale; find f = W_step_b(a) by projecting or cycle lengths!
    # Also determine the SU(5) x SU(5) splitting from V_5 (W5*a != a) vs V_still (W5*a == a)!
    E8 = np.array(e8.CARTAN, dtype=int)
    # Outward order day vector: sum of orbits? Wait: check which roots sit in V_2 (W2*a == -a, W3=I, W5=I),
    # V_3 (W3*a != a, W2=I, W5=I), and V_5 (W5*a != a, W2=I, W3=I)!
    v2_roots = [r for r in roots if tuple(W2 @ r) != r and tuple(W3 @ r) == r and tuple(W5 @ r) == r]
    # f for outward W: fixed vector b satisfies W^T * b = b or W * b_dual = b_dual!
    # Wait: compute left fixed eigenvector of W (`b_vec @ W = b_vec`) in Q^8!
    evals, lvecs = np.linalg.eig(W.T.astype(float))
    idx1 = int(np.argmin(np.abs(evals - 1.0)))
    b_raw = np.real(lvecs[:, idx1])
    b_raw /= np.max(np.abs(b_raw))
    # Compute cycle-sum <a, b> proportional to integer sum around orbit! Notice sum_{t=0}^29 W^t * a IS a scalar multiple of b_col;
    # and the day step f = <a, Tvec> has |f| = 30 / ring_period_multiplier... Wait: check exact CRY-975 clocks felt!
    labels = {}
    for r in roots:
        ra = np.array(r, dtype=int)
        c2 = not np.array_equal(W2 @ ra, ra)
        c3 = not np.array_equal(W3 @ ra, ra)
        c5 = not np.array_equal(W5 @ ra, ra)
        if not c5:
            if c2 and not c3:
                lbl = "A:W_weak(2)"
            elif c3 and not c2:
                lbl = "A:gluon(3)"
            else:
                assert c2 and c3
                lbl = "A:X_leptoquark(2,3)"
        else:
            # 200 roots feeling 5-clock: split by clocks felt into SU(5) multiplet structure!
            # From CRY-975: 20 feel (5) only [singlet/nu^c!], 40 feel (2,5), 90 feel (3,5), 60 feel (2,3,5) [WAIT: sum = 20+40+90+60?Wait 30+40+90+60=220? Wait CRY-973 says (2):2, (3):6, (5):30, (2,3):12, (2,5):40, (3,5):90, (2,3,5):60 = 240!]
            # Wait: let's tag explicitly by the clocks felt in the tick's own frame + whether in (5):
            clocks = tuple(p for p, fl in [(2, c2), (3, c3), (5, c5)] if fl)
            if clocks == (5,):
                orb_sum = sum(np.linalg.matrix_power(W, t) @ ra for t in range(5))
                lbl = "A:nu^c/singlet(5)" if np.all(orb_sum == 0) else "A:e^c/ebar(5)"
            elif clocks == (2, 5):
                lbl = "A:L_doublet(2,5)"
            elif clocks == (3, 5):
                lbl = "A:u^c/d^c(3,5)"
            else:
                lbl = "A:Q_doublet(2,3,5)"
        labels[r] = lbl
    return labels


def main():
    txt17 = Path("<local-path>").read_text()
    txt9 = Path("<local-path>").read_text()
    W = np.array(parse_mat8(txt9, "W"), dtype=int)
    theta = np.array(parse_vec8(txt9, "theta"), dtype=int)
    E8 = np.array(e8.CARTAN, dtype=int)
    seeds = parse_seeds23(txt17)

    # Map E8 simple-root tuples to Reading B (`tower/standard_model.py`)
    sm_data = sm._self_check()
    # Build vector -> sm row lookup using e8.ROOTS!
    # Wait: let's check if sm row['v'] or e8.ROOTS order matches E8 basis in EmptyTicksOfARing!
    # Let's match sm_data["rows"] via integer tuple e8.ROOTS[row["i"]]
    vec_to_sm = {}
    for row in sm_data["rows"]:
        v_e8 = tuple(int(x) for x in e8.ROOTS[row["i"]])
        vec_to_sm[v_e8] = row
    assert len(vec_to_sm) == 240
    # Check whether seeds23 vectors are in set(e8.ROOTS)
    in_e8 = all(s in vec_to_sm for s, _ in seeds)
    print("seeds23 vectors match tower.e8.ROOTS coordinate basis:", in_e8)

    all_roots = list(vec_to_sm.keys())
    rad_a = reading_a_clock_decomp(W, all_roots)

    out_lines = ["=== J6: All 23 W-Rings in Both Label Readings + Crowd Temperature ==="]
    out_lines.append("idx | L  | empt | mk | regime  | Tc_plain | Reading A (tick's frame)         | Reading B (old / tower labels)")
    table = []
    counts = Counter()
    for idx, (s, L) in enumerate(seeds):
        ring = []
        v = np.array(s, dtype=int)
        for _ in range(L):
            ring.append(tuple(int(x) for x in v))
            v = W @ v
        gs = [int((W @ np.array(a, dtype=int)) @ E8 @ theta) for a in ring]
        empt = sum(1 for g in gs if g == 0)
        marks = L - empt
        alpha, omega = empt / L, marks / L
        if alpha == 0:
            reg = "limit"
            tc = "-0.000"
        elif marks * 2 < L:
            reg = "cold"
            tc = f"{1.0 / np.log(alpha / omega):+.4f}"
        elif marks * 2 == L:
            reg = "equator"
            tc = "inf"
        else:
            reg = "hot"
            tc = f"{1.0 / np.log(alpha / omega):+.4f}"
        counts[reg] += 1

        # Tally Reading A and Reading B summaries on this ring
        a_cnt = Counter(rad_a[r] for r in ring)
        b_cnt = Counter(vec_to_sm[r]["mp"] for r in ring)
        b_kind_cnt = Counter(vec_to_sm[r]["kind"] for r in ring)
        a_str = ", ".join(f"{k}:{n}" for k, n in sorted(a_cnt.items()))
        b_str = ", ".join(f"{k}:{n}" for k, n in sorted(b_kind_cnt.items()))
        b_mp = ", ".join(f"{k}:{n}" for k, n in sorted(b_cnt.items()))

        table.append({
            "idx": idx, "L": L, "empty": empt, "marks": marks,
            "regime": reg, "Tc_plain": tc,
            "reading_A": dict(a_cnt), "reading_B_kind": dict(b_kind_cnt), "reading_B_mult": dict(b_cnt),
        })
        l = f"{idx:2d}  | {L:2d} | {empt:4d} | {marks:2d} | {reg:7s} | {tc:8s} | {a_str:32s} | {b_str} [{b_mp}]"
        out_lines.append(l)

    assert counts == Counter({"cold": 12, "equator": 6, "hot": 4, "limit": 1}), counts
    out_lines.append(f"\nCounts: {dict(counts)}")
    (OUT_DIR / "out.txt").write_text("\n".join(out_lines) + "\n")
    (OUT_DIR / "results.json").write_text(json.dumps({"counts": dict(counts), "rings": table}, indent=2))
    print("\n".join(out_lines))


if __name__ == "__main__":
    main()
