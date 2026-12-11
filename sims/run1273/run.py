"""Run 1273 box 1: BOT-221 larger rings, relabelling searches, and the lead-in counts redone. numpy only, no chance."""
import json, sys, time
from collections import Counter
import numpy as np

PI = [1, 2, 0]
SH = [-1, 1, -1]
GATES = {
    "NOR":  lambda p, q: 1 - (p | q),
    "AND":  lambda p, q: p & q,
    "NAND": lambda p, q: 1 - (p & q),
    "OR":   lambda p, q: p | q,
}

def machine(N, g):
    """state bit 3i+j = place i, slot j. Returns F as int64 array."""
    S = 1 << (3 * N)
    xs = np.arange(S, dtype=np.uint32)
    b = [[((xs >> np.uint32(3 * i + j)) & np.uint32(1)).astype(np.uint8) for j in range(3)] for i in range(N)]
    gw = [[b[i][0], b[i][1], b[i][2] ^ g(b[i][0], b[i][1])] for i in range(N)]
    out = np.zeros(S, dtype=np.uint32)
    for i in range(N):
        for j in range(3):
            src = (i - SH[j]) % N
            out |= gw[src][PI[j]].astype(np.uint32) << np.uint32(3 * i + j)
    return out.astype(np.int64)

def cycle_labels(F):
    """label each state of a permutation by the least state on its cycle (doubling)."""
    m = np.arange(len(F), dtype=np.int64)
    p = F.copy()
    while True:
        m2 = np.minimum(m, m[p])
        if (m2 == m).all():
            break
        m = m2
        p = p[p]
    return m

def cycle_type_perm(F):
    m = cycle_labels(F)
    cnt = np.bincount(m, minlength=len(F))
    lens = cnt[cnt > 0]
    c = Counter(lens.tolist())
    return dict(sorted(c.items()))

out = {}
t0 = time.time()
# ---- cycle types
ct = {}
maps = {}
for N in range(1, 9):
    row = {}
    for name, g in GATES.items():
        F = machine(N, g)
        assert len(np.unique(F)) == len(F)
        if N <= 4:
            maps[(N, name)] = F
        row[name] = cycle_type_perm(F)
        del F
    row["NOR_eq_AND"] = row["NOR"] == row["AND"]
    row["NAND_eq_OR"] = row["NAND"] == row["OR"]
    row["NOR_eq_NAND"] = row["NOR"] == row["NAND"]
    ct[N] = row
    print("cycle types N", N, row["NOR_eq_AND"], row["NAND_eq_OR"], row["NOR_eq_NAND"], "t=%.0fs" % (time.time() - t0), flush=True)
out["cycle_types"] = {str(N): r for N, r in ct.items()}

# ---- fixed relabelling search, filter on x = 0, then full verify
def fixed_search(N, a, b):
    S = 1 << (3 * N)
    Fa, Fb = machine(N, GATES[a]), machine(N, GATES[b])
    s = np.arange(S, dtype=np.int64)
    cand = s[(Fa[s] ^ s) == Fb[0]]            # x = 0
    found = []
    xs = np.arange(S, dtype=np.int64)
    for sv in cand:
        if (Fa[xs ^ sv] ^ sv == Fb).all():
            found.append(int(sv))
    return found

fixed = {}
for N in range(1, 7):
    res = {}
    for a, b in [("NOR", "AND"), ("NOR", "NAND"), ("NOR", "OR"), ("NOR", "NOR"), ("NAND", "OR"), ("NAND", "AND")]:
        f = fixed_search(N, a, b)
        res[f"{a}_to_{b}"] = {"patterns": len(f), "examples": f[:3]}
    fixed[str(N)] = res
    print("fixed", N, {k: v["patterns"] for k, v in res.items()}, "t=%.0fs" % (time.time() - t0), flush=True)
out["fixed_relabelling"] = fixed

# ---- changing in time: from s_t, s_(t+1) must be Fa(y ^ s_t) ^ Fb(y) for every y: constant
def next_pattern(Fa, Fb, s, ys):
    v = Fa[ys ^ s] ^ Fb[ys]
    return int(v[0]) if (v == v[0]).all() else None

def time_search(N, a, b):
    S = 1 << (3 * N)
    Fa, Fb = machine(N, GATES[a]), machine(N, GATES[b])
    ys = np.arange(S, dtype=np.int64)
    # first filter by two y values over all s0
    s0 = np.arange(S, dtype=np.int64)
    v0 = Fa[0 ^ s0] ^ Fb[0]
    v1 = Fa[1 ^ s0] ^ Fb[1]
    cand = s0[v0 == v1]
    first = {}
    for sv in cand:
        n1 = next_pattern(Fa, Fb, int(sv), ys)
        if n1 is not None:
            first[int(sv)] = n1
    # follow chains: a chain of length L means the pattern exists for L ticks
    best = 0
    periodic = []
    alive = 0
    for sv in first:
        seq = [sv]
        s = sv
        steps = 0
        seen = {sv: 0}
        ok_forever = True
        while True:
            n1 = first[s] if s in first else next_pattern(Fa, Fb, s, ys)
            if n1 is None:
                ok_forever = False
                break
            steps += 1
            if n1 in seen:
                periodic.append((sv, steps - seen[n1]))
                break
            seen[n1] = steps
            s = n1
        if ok_forever:
            alive += 1
    return {"first_tick_patterns": len(first), "patterns_that_continue_forever": alive,
            "example_cycle_periods_of_the_pattern_chain": sorted(set(p for _, p in periodic))[:5],
            "examples_start": [sv for sv, _ in periodic[:3]]}

tdep = {}
for N in range(1, 6):
    res = {}
    for a, b in [("NOR", "AND"), ("NOR", "NAND"), ("NOR", "OR")]:
        res[f"{a}_to_{b}"] = time_search(N, a, b)
    tdep[str(N)] = res
    print("time-dependent", N, {k: (v["first_tick_patterns"], v["patterns_that_continue_forever"]) for k, v in res.items()}, "t=%.0fs" % (time.time() - t0), flush=True)
out["time_relabelling"] = tdep

# ---- lead-in counts, correctly
def loss_net(N, chord):
    S = 1 << N
    xs = np.arange(S, dtype=np.int64)
    bits = (xs[:, None] >> np.arange(N)) & 1
    nxt = 1 - np.roll(bits, 1, axis=1)
    if chord is not None:
        nxt[:, 0] = 1 - (bits[:, N - 1] | bits[:, chord])
    F = (nxt << np.arange(N)).sum(axis=1).astype(np.int64)
    # true set on cycles: image of F^(2^k), 2^k >= S
    P = F.copy()
    k = 0
    while (1 << k) < S:
        P = P[P]
        k += 1
    oncyc = np.zeros(S, bool); oncyc[P] = True
    image = np.zeros(S, bool); image[F] = True
    lead = np.zeros(S, dtype=np.int64)
    cur = xs.copy()
    while not oncyc[cur].all():
        und = ~oncyc[cur]
        lead[und] += 1
        cur = np.where(und, F[cur], cur)
    Fc = F[oncyc]
    # cycle type on cycles: restrict to cycle states with a relabelled permutation
    idx = -np.ones(S, dtype=np.int64); idx[np.flatnonzero(oncyc)] = np.arange(oncyc.sum())
    G = idx[Fc]
    assert (G >= 0).all()
    return {"on_cycles": int(oncyc.sum()), "no_forerunner": int((~image).sum()),
            "longest_lead_in": int(lead.max()), "cycle_type": cycle_type_perm(G)}

def loss_slow(N, a):
    S = 1 << N
    def Fn(x):
        b = [(x >> k) & 1 for k in range(N)]
        y = [1 - b[(i - 1) % N] for i in range(N)]
        if a is not None:
            y[0] = 1 - (b[N - 1] | b[a])
        return sum(v << k for k, v in enumerate(y))
    cyc = set(range(S))
    for _ in range(S):
        cyc = {Fn(x) for x in cyc}
    m = 0
    for x in range(S):
        t = x; k = 0
        while t not in cyc:
            t = Fn(t); k += 1
        m = max(m, k)
    ct = Counter(); seen = set()
    for s in cyc:
        if s in seen: continue
        L = 0; t = s
        while t not in seen:
            seen.add(t); t = Fn(t); L += 1
        ct[L] += 1
    return len(cyc), m, dict(sorted(ct.items()))

loss = {}
mism = 0; checked = 0
for N in range(3, 10):
    rows = {}
    for chord in [None] + list(range(N - 1)):
        r = loss_net(N, chord)
        rows["bare" if chord is None else f"chord_from_{chord}"] = r
        if N <= 7:
            oc, ml, ctp = loss_slow(N, chord)
            checked += 1
            if (oc, ml, ctp) != (r["on_cycles"], r["longest_lead_in"], r["cycle_type"]):
                mism += 1
                print("MISMATCH", N, chord, (oc, ml, ctp), r)
        if chord is not None:
            assert r["no_forerunner"] == 1 << (N - 2)
    loss[str(N)] = rows
out["loss_one_loop_nets"] = loss
out["loss_crosscheck"] = {"cases_checked_against_slow_script_N3_to_7": checked, "mismatches": mism}
print("loss cross-check", checked, "mismatches", mism)
# compare with run 1270's wrong results
old = json.load(open("../run1270/results.json"))["loss_one_loop_nets"]
diff = []
for N in loss:
    for k, v in loss[N].items():
        o = old[N][k]
        if (o["on_cycles"], o["longest_lead_in"], o["cycle_type"]) != (v["on_cycles"], v["longest_lead_in"], {str(a): b for a, b in v["cycle_type"].items()} if False else v["cycle_type"]):
            oc = {int(a): b for a, b in o["cycle_type"].items()}
            if (o["on_cycles"], o["longest_lead_in"], oc) != (v["on_cycles"], v["longest_lead_in"], v["cycle_type"]):
                diff.append((int(N), k, o["on_cycles"], v["on_cycles"], o["longest_lead_in"], v["longest_lead_in"]))
out["loss_differs_from_run1270"] = {"count": len(diff), "cases": diff}
print("differs from run 1270:", len(diff), "of", sum(len(v) for v in loss.values()))
with open("results.json", "w") as fh:
    json.dump(out, fh, indent=1)
print("done t=%.0fs" % (time.time() - t0))
