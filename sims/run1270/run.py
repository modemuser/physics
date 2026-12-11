"""Run 1270: the horizon as a twist (BOT-217), counted exhaustively. numpy only, no chance.

Parts:
  A  rings of one-wire gates, every flip pattern, N = 1..8: one lap, still states.
  G5 the map's lossless gate machine (TopDown/Floor/GateOfThree) with g in NOR, AND, NAND, OR, rings N = 1..6:
     cycle types; relabelling search N = 1..3.
  L  NOR rings of N = 3..9 NOT gates, bare and with one chord into gate 0: where bits are lost.
"""
import json
from collections import Counter
import numpy as np

out = {}

# ---------------------------------------------------------------- Part A
partA = {}
for N in range(1, 9):
    S = 1 << N
    xs = np.arange(S)
    bits = (xs[:, None] >> np.arange(N)) & 1          # bits[x, i]
    ok_lap, still_counts = True, Counter()
    for f in range(1 << N):
        fb = (f >> np.arange(N)) & 1
        par = int(fb.sum() % 2)
        y = bits.copy()
        for _ in range(N):
            y = np.roll(y, 1, axis=1) ^ fb             # gate i reads gate i-1, flips if f_i
        expect = bits ^ par
        ok_lap &= bool((y == expect).all())
        one = np.roll(bits, 1, axis=1) ^ fb
        nstill = int((one == bits).all(axis=1).sum())
        still_counts[(par, nstill)] += 1
    partA[N] = {"one_lap_adds_parity_all_patterns": ok_lap,
                "still_states_by_parity": {f"parity{p}_still{n}": c for (p, n), c in sorted(still_counts.items())}}
out["A_one_wire_rings"] = partA

# ---------------------------------------------------------------- G5
GATES = {
    "NOR":  lambda p, q: 1 - (p | q),
    "AND":  lambda p, q: p & q,
    "NAND": lambda p, q: 1 - (p & q),
    "OR":   lambda p, q: p | q,
}
PI = [1, 2, 0]          # finRotate 3: new slot j takes old slot PI[j]  (p <- q, q <- r, r <- p)
SH = [-1, 1, -1]        # the wire in slot j moves SH[j] places: read at place i from place i - SH[j]


def machine(N, g):
    S = 1 << (3 * N)
    xs = np.arange(S, dtype=np.int64)
    b = ((xs[:, None] >> np.arange(3 * N)) & 1).reshape(S, N, 3)
    gw = b.copy()
    gw[:, :, 2] = b[:, :, 2] ^ g(b[:, :, 0], b[:, :, 1])
    y = np.empty_like(b)
    for j in range(3):
        src = (np.arange(N) - SH[j]) % N
        y[:, :, j] = gw[:, src, PI[j]]
    yflat = y.reshape(S, 3 * N)
    return (yflat << np.arange(3 * N)).sum(axis=1)


def cycle_type(F):
    S = len(F)
    seen = np.zeros(S, bool)
    ct = Counter()
    for s in range(S):
        if seen[s]:
            continue
        L, t = 0, s
        while not seen[t]:
            seen[t] = True
            t = F[t]
            L += 1
        ct[L] += 1   # F is one-to-one here, so every walk from an unseen start is a whole new cycle
    return dict(sorted(ct.items()))


g5 = {}
maps = {}
for N in range(1, 7):
    row = {}
    for name, g in GATES.items():
        F = machine(N, g)
        assert len(np.unique(F)) == len(F), "gate machine should be one-to-one"
        maps[(N, name)] = F
        row[name] = cycle_type(F)
    row["NOR_eq_AND"] = row["NOR"] == row["AND"]
    row["NAND_eq_OR"] = row["NAND"] == row["OR"]
    row["NOR_eq_NAND"] = row["NOR"] == row["NAND"]
    g5[N] = row

search = {}
for N in range(1, 4):
    S = 1 << (3 * N)
    xs = np.arange(S)
    res = {}
    for a, bname in [("NOR", "AND"), ("NOR", "NAND"), ("NOR", "OR"), ("NOR", "NOR")]:
        Fa, Fb = maps[(N, a)], maps[(N, bname)]
        found = [s for s in range(S) if (Fa[xs ^ s] ^ s == Fb).all()]
        res[f"{a}_to_{bname}"] = {"patterns": len(found), "examples": found[:4]}
    search[N] = res
out["G5_gate_of_three"] = {"cycle_types": g5, "relabelling_search": search}

# ---------------------------------------------------------------- loss on one-loop NOR nets
loss = {}
for N in range(3, 10):
    S = 1 << N
    xs = np.arange(S)
    bits = (xs[:, None] >> np.arange(N)) & 1
    rows = {}
    for chord in [None] + list(range(0, N - 1)):
        nxt = 1 - np.roll(bits, 1, axis=1)          # gate i = NOT gate i-1
        if chord is not None:
            nxt[:, 0] = 1 - (bits[:, N - 1] | bits[:, chord])
        F = (nxt << np.arange(N)).sum(axis=1)
        image = np.zeros(S, bool); image[F] = True
        # states on cycles: the image of F^S
        cur = np.arange(S)
        for _ in range(N + 2):
            cur = F[cur]
        oncyc = np.zeros(S, bool)
        t = np.unique(cur)
        # close up under F
        for _ in range(S):
            new = np.unique(F[t])
            if len(np.union1d(t, new)) == len(t):
                break
            t = np.union1d(t, new)
        oncyc[t] = True
        # lead-in lengths
        lead = np.zeros(S, int)
        cur = np.arange(S)
        for k in range(S + 1):
            done = oncyc[cur]
            lead[(lead == 0) & ~done & (k >= 0)] += 0
            if done.all():
                break
            lead[~done] += 1
            cur = np.where(done, cur, F[cur])
        # merged pairs: where they differ
        diffs = Counter()
        pre = {}
        for x in range(S):
            pre.setdefault(int(F[x]), []).append(x)
        for v, lst in pre.items():
            for i in range(len(lst)):
                for j in range(i + 1, len(lst)):
                    d = lst[i] ^ lst[j]
                    diffs[tuple(k for k in range(N) if (d >> k) & 1)] += 1
        # cycle type on the cycles
        ct = Counter()
        seen = np.zeros(S, bool)
        for s in np.flatnonzero(oncyc):
            if seen[s]:
                continue
            L, u = 0, s
            while not seen[u]:
                seen[u] = True; u = F[u]; L += 1
            ct[L] += 1
        rows["bare" if chord is None else f"chord_from_{chord}"] = {
            "on_cycles": int(oncyc.sum()),
            "no_forerunner": int((~image).sum()),
            "longest_lead_in": int(lead.max()),
            "cycle_type": dict(sorted(ct.items())),
            "merged_pairs_differ_at": {str(list(k)): c for k, c in sorted(diffs.items())},
        }
    loss[N] = rows
out["loss_one_loop_nets"] = loss

with open(__file__.replace("run.py", "results.json"), "w") as fh:
    json.dump(out, fh, indent=1, default=str)

# short print
for N in range(1, 9):
    print("A", N, partA[N])
for N in range(1, 7):
    r = g5[N]
    print("G5", N, "NOR=AND", r["NOR_eq_AND"], "NAND=OR", r["NAND_eq_OR"], "NOR=NAND", r["NOR_eq_NAND"])
    print("    NOR ", r["NOR"]); print("    NAND", r["NAND"])
for N in search:
    print("search", N, {k: v["patterns"] for k, v in search[N].items()}, search[N]["NOR_to_AND"]["examples"])
for N in loss:
    for k, v in loss[N].items():
        print("L", N, k, v["on_cycles"], v["no_forerunner"], v["longest_lead_in"], v["cycle_type"], list(v["merged_pairs_differ_at"].keys()))
