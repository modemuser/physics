"""Run 1250: gathering (the carry rule) in place of chance, two places reading one pair (Bell).

No random draws anywhere. Spreads of starting remainders or of a pair's direction are explicit
even grids (or the golden-ratio sequence, a fixed even spread), averaged: an average over what is
not known, not a chance in the model.
"""
import itertools, json, math
import numpy as np

A0, A1, B0, B1 = 0.0, math.pi / 4, math.pi / 8, 3 * math.pi / 8
GOLD = (math.sqrt(5) - 1) / 2


def carry_stream(feed, c0=0.0):
    """OnesAndZeros.carry: counter gains feed[n]; a one when counter + feed >= 1."""
    c, out = c0, []
    for f in feed:
        if c + f >= 1.0 - 1e-12:
            out.append(1); c = c + f - 1.0
        else:
            out.append(0); c = c + f
    return np.array(out)


def pm(bits):
    return 2 * np.asarray(bits) - 1


def chsh(E):
    return E(A0, B0) - E(A0, B1) + E(A1, B0) + E(A1, B1)


res = {}
N = 1000
deltas = [k * (math.pi / 2) / 12 for k in range(13)]

# ---------- (i-a): each place fed the grid summed over the other side: 1/2 for every setting
def Ei_a(a, b, cA, cB, n=N):
    A = pm(carry_stream([0.5] * n, cA)); B = pm(carry_stream([0.5] * n, cB))
    return float(np.mean(A * B))

starts = [j / 16 for j in range(16)]
ia = {}
for name, (cA, cB) in {"like starts": (0.0, 0.0), "half apart": (0.0, 0.5)}.items():
    ia[name] = {"curve": [Ei_a(0, d, cA, cB) for d in deltas],
                "S": chsh(lambda a, b: Ei_a(a, b, cA, cB))}
grid_avg = np.mean([[Ei_a(0, 0, cA, cB) for cB in starts] for cA in starts])
ia["even grid of starts (16x16), averaged"] = {"curve": [float(grid_avg)] * 13, "S": 2 * float(grid_avg)}
res["i_a"] = ia

# ---------- (i-b): fed cos^2(own setting - lambda_n), lambda fixed at sending (golden sequence)
lam = np.array([math.pi * ((n * GOLD) % 1.0) for n in range(N)])
def Ei_b(a, b):
    A = pm(carry_stream(np.cos(a - lam) ** 2)); B = pm(carry_stream(np.cos(b - lam) ** 2))
    return float(np.mean(A * B))
res["i_b"] = {"curve": [Ei_b(0, d) for d in deltas], "S": chsh(Ei_b)}

# ---------- (i-c): standard best local rule, sign cos 2(x - lambda_n)
def Ei_c(a, b):
    A = np.sign(np.cos(2 * (a - lam))); B = np.sign(np.cos(2 * (b - lam)))
    return float(np.mean(A * B))
res["i_c"] = {"curve": [Ei_c(0, d) for d in deltas],
              "straight_line": [1 - 4 * d / math.pi for d in deltas], "S": chsh(Ei_c)}

# ---------- (ii): one 'same' counter at the sender, fed cos^2(b - a); needs a and b together
def Eii(a, b, n):
    A = pm(carry_stream([0.5] * n)); same = pm(carry_stream([math.cos(b - a) ** 2] * n))
    return float(np.mean(A * (A * same)))
ii = {}
for n in [4, 8, 10, 16, 100, 1000]:
    S = chsh(lambda a, b: Eii(a, b, n))
    ii[n] = {"S": S, "lower 2sqrt2-6/N": 2 * math.sqrt(2) - 6 / n, "upper 2sqrt2+2/N": 2 * math.sqrt(2) + 2 / n,
             "max |E_N - cos2d|": max(abs(Eii(0, d, n) - math.cos(2 * d)) for d in deltas), "2/N": 2 / n}
res["ii"] = {"by_N": ii, "curve_N1000": [Eii(0, d, 1000) for d in deltas],
             "cos2d": [math.cos(2 * d) for d in deltas]}

# ---------- (ii'): four counters, one per cell, the fullest takes the pair
def Eii4(a, b, n):
    c2 = math.cos(b - a) ** 2 / 2; s2 = math.sin(b - a) ** 2 / 2
    shares = np.array([c2, s2, s2, c2]); signs = np.array([1, -1, -1, 1])  # ++, +-, -+, --
    cnt = np.zeros(4); tot = 0.0
    for _ in range(n):
        cnt += shares; k = int(np.argmax(cnt)); cnt[k] -= 1.0; tot += signs[k]
    return tot / n
ii4 = {n: chsh(lambda a, b: Eii4(a, b, n)) for n in [4, 8, 16, 100, 1000]}
res["ii_four_cells"] = {"S_by_N": ii4, "curve_N1000": [Eii4(0, d, 1000) for d in deltas]}

# ---------- (iii): one wall, settings chosen anew each pair, B's latest known a is a_{n-k}
SETA, SETB = [A0, A1], [B0, B1]
def iii(k, n=8):
    num = np.zeros((2, 2)); den = np.zeros((2, 2))
    Abits = pm(carry_stream([0.5] * n))            # A's own counter: blind to settings
    for xs in itertools.product([0, 1], repeat=n):
        for ys in itertools.product([0, 1], repeat=n):
            c = 0.0
            for m in range(n):
                known_a = SETA[xs[m - k]] if m - k >= 0 else SETA[0]
                f = math.cos(SETB[ys[m]] - known_a) ** 2
                if c + f >= 1 - 1e-12: s = 1; c += f - 1
                else: s = -1; c += f
                Bm = Abits[m] * s
                num[xs[m], ys[m]] += Abits[m] * Bm; den[xs[m], ys[m]] += 1
    E = num / den
    return {"E": E.tolist(), "S": float(E[0, 0] - E[0, 1] + E[1, 0] + E[1, 1])}
res["iii"] = {f"lag {k}": iii(k) for k in [0, 1, 2]}

# ---------- scatter: carry count against N p, and the chance scale sqrt(N p (1-p))
p = math.cos(math.pi / 8) ** 2
sc = []
for n in [10, 100, 1000, 10000]:
    ones = int(carry_stream([p] * n).sum())
    sc.append({"N": n, "carry ones - Np": ones - n * p, "chance scale sqrt(Np(1-p))": math.sqrt(n * p * (1 - p))})
res["scatter"] = sc

json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=float)
print(json.dumps(res, indent=1, default=lambda x: round(float(x), 4)))

# ---------- added after the first pass (see slips): does one place's own mark stream depend on the
# other side's setting under the pair's counter? (a signal if it does)
def streams_ii4(a, b, n=64):
    c2 = math.cos(b - a) ** 2 / 2; s2 = math.sin(b - a) ** 2 / 2
    shares = np.array([c2, s2, s2, c2]); Amark = [1, 1, -1, -1]; Bmark = [1, -1, 1, -1]
    cnt = np.zeros(4); As, Bs = [], []
    for _ in range(n):
        cnt += shares; k = int(np.argmax(cnt)); cnt[k] -= 1.0; As.append(Amark[k]); Bs.append(Bmark[k])
    return np.array(As), np.array(Bs)
sig = {}
for a in [A0, A1]:
    sA = [streams_ii4(a, b)[0] for b in [B0, B1]]
    sig[f"ii4: A's stream (a={a:.3f}) differs with b at pairs"] = int((sA[0] != sA[1]).sum())
Aii = pm(carry_stream([0.5] * 64))
for b in [B0, B1]:
    sB = [Aii * pm(carry_stream([math.cos(b - a) ** 2] * 64)) for a in [A0, A1]]
    sig[f"ii: B's stream (b={b:.3f}) differs with a at pairs"] = int((sB[0] != sB[1]).sum())
print(sig)
res["signal_check"] = sig
json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=float)
