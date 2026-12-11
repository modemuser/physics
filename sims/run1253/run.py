"""Run 1253: the record as the amount itself, turned at the reading place; the meeting as the event of two.

No random numbers stand in for chance. One fixed-seed draw (seed 1253) makes 200 orthogonal maps at
M in (3b): these stand for any arrangement of events of two and turns, not for chance.
"""
import json, math
import numpy as np

R2 = math.sqrt(2)
res = {}


def event(u, v):
    """The event of two: sum and difference over root two."""
    return (u + v) / R2, (u - v) / R2


# ---------------------------------------------------------------- (1) a net, one link a tick
def run_net(a, b, LA, LB, stream=False, w=0.0, T=None, back=False):
    """S -> (LA links, A at link 1 end) -> M ; S -> (LB links) -> M.  A sits one link from S, B one
    link from S; the rest of each arm runs on to M.  Each link holds one complex amount; each tick
    every amount moves one link.  At A the amount passing is multiplied by e^{ia} (a turn on one
    wire); nothing is kept at A.  At M one event of two on what arrives that tick.
    back: M's two outputs are sent back to A along LA-1 links (A's incoming record of M)."""
    T = T or (max(LA, LB) + 2 * max(LA, LB) + 6)
    armA = [0j] * LA; armB = [0j] * LB          # armA[k]: amount on k-th link of arm A
    backA = [0j] * (LA - 1)                    # link chain M -> A carrying M's first output
    log = []
    for t in range(T):
        # arrivals at M this tick
        uA, uB = armA[-1], armB[-1]
        o1, o2 = event(uA, uB)
        atA_back = backA[-1] if back else 0j
        # move
        armA = [0j] + armA[:-1]; armB = [0j] + armB[:-1]
        if back: backA = [o1] + backA[:-1]
        # source sends
        if t == 0 or stream:
            ph = np.exp(1j * w * t)
            s1, s2 = event(ph, 0j)              # one amount split by an event of two
            armA[0] = s1; armB[0] = s2
        # the turn at A (end of link 0) and at B: applied as the amount crosses the place
        if LA > 1: armA[1] = armA[1] * np.exp(1j * a)
        if LB > 1: armB[1] = armB[1] * np.exp(1j * b)
        heldA = abs(armA[1]) ** 2 if LA > 1 else 0.0
        log.append({"t": t, "o1": abs(o1) ** 2, "o2": abs(o2) ** 2, "A_square": heldA,
                    "A_amount": complex(armA[1]), "A_back": complex(atA_back),
                    "total": sum(abs(x) ** 2 for x in armA + armB) + abs(o1) ** 2 + abs(o2) ** 2})
    return log


grid = [k * 2 * math.pi / 24 for k in range(24)]
v1 = {}
for name, (LA, LB, stream, w) in {"equal 3,3 pulse": (3, 3, False, 0.0), "unequal 3,5 pulse": (3, 5, False, 0.0),
                                  "unequal 3,5 stream w=0": (3, 5, True, 0.0),
                                  "unequal 3,5 stream w=0.3": (3, 5, True, 0.3),
                                  "equal 3,3 stream w=0.3": (3, 3, True, 0.3)}.items():
    errs_half, errs_full, tot_o1, shifts = [], [], [], []
    for a in grid:
        for b in grid:
            log = run_net(a, b, LA, LB, stream, w)
            if stream:
                o1 = log[-1]["o1"]; o2 = log[-1]["o2"]; s = o1 / (o1 + o2)
            else:
                o1 = sum(r["o1"] for r in log); o2 = sum(r["o2"] for r in log); s = o1
            errs_half.append(abs(s - math.cos((b - a) / 2) ** 2))
            errs_full.append(abs(s - math.cos(b - a) ** 2))
            shifts.append(abs(s - math.cos((b - a + w * (LB - LA)) / 2) ** 2))
            tot_o1.append(o1 + o2)
    # which ticks have output, for the pulse
    log = run_net(0.3, 1.1, LA, LB, stream, w)
    v1[name] = {"max |share - cos^2((b-a)/2)|": max(errs_half), "max |share - cos^2(b-a)|": max(errs_full),
                "max |share - cos^2((b-a + w(LB-LA))/2)|": max(shifts),
                "total of the two outputs (min,max)": [min(tot_o1), max(tot_o1)],
                "ticks with output at M (a=.3,b=1.1)": [(r["t"], round(r["o1"], 4), round(r["o2"], 4))
                                                       for r in log if r["o1"] + r["o2"] > 1e-12][:6]}
res["1_net"] = v1

# same with two real wires per arm turned by a rotation; M pairs wire 0 with 0 and 1 with 1
def real_two_wires(a, b):
    e = np.array([1.0, 0.0]) / R2
    rot = lambda th: np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
    uA, uB = rot(a) @ e, rot(b) @ e
    s0, d0 = event(uA[0], uB[0]); s1, d1 = event(uA[1], uB[1])
    return s0 ** 2 + s1 ** 2, d0 ** 2 + d1 ** 2, (s0 ** 2, s1 ** 2, d0 ** 2, d1 ** 2)
res["1_real_two_wires"] = {
    "max |sum-wires - cos^2((b-a)/2)|": max(abs(real_two_wires(a, b)[0] - math.cos((b - a) / 2) ** 2)
                                           for a in grid for b in grid),
    "single wires at a=0.3,b=1.1 (depend on a,b apart)": real_two_wires(0.3, 1.1)[2],
    "single wires at a=0.8,b=1.6 (same b-a)": real_two_wires(0.8, 1.6)[2]}

# single places in (1)
singles = {}
for LA, LB in [(3, 3), (3, 5)]:
    ref = run_net(0.4, 0.0, LA, LB, back=True)
    first_change, maxdiff_sq = None, 0.0
    for b in grid[1:]:
        lg = run_net(0.4, b, LA, LB, back=True)
        for r0, r in zip(ref, lg):
            maxdiff_sq = max(maxdiff_sq, abs(r0["A_square"] - r["A_square"]))
            if abs(r0["A_back"] - r["A_back"]) > 1e-12 or abs(r0["A_amount"] - r["A_amount"]) > 1e-12:
                first_change = r["t"] if first_change is None else min(first_change, r["t"])
    lg = run_net(0.4, 1.0, LA, LB)
    singles[f"arms {LA},{LB}"] = {
        "A's square on its link, max change with b": maxdiff_sq,
        "A's square each tick (a=.4,b=1)": [round(r["A_square"], 4) for r in lg[:5]],
        "first tick anything arriving at A changes with b (M's output sent back to A)": first_change,
        "links B->M->A": (LB - 1) + (LA - 1),
        "total of squares each tick (min,max)": [min(r["total"] for r in lg), max(r["total"] for r in lg)]}
res["1_single_places"] = singles

# ---------------------------------------------------------------- (2) the meeting of two chi
def qmul(p, q):
    a1, b1, c1, d1 = p; a2, b2, c2, d2 = q
    return np.array([a1*a2 - b1*b2 - c1*c2 - d1*d2, a1*b2 + b1*a2 + c1*d2 - d1*c2,
                     a1*c2 - b1*d2 + c1*a2 + d1*b2, a1*d2 + b1*c2 - c1*b2 + d1*a2])
conj = lambda q: q * np.array([1, -1, -1, -1])
I_ = np.array([0, 1.0, 0, 0]); J_ = np.array([0, 0, 1.0, 0])
def rotz(x, th):  # turn the space part (x,y,z) about z by th
    return np.array([x[0], math.cos(th)*x[1] - math.sin(th)*x[2], math.sin(th)*x[1] + math.cos(th)*x[2], x[3]])

v2 = {}
fits = {"sin^2((b-a)/2)": lambda d: math.sin(d/2)**2, "cos^2((b-a)/2)": lambda d: math.cos(d/2)**2,
        "cos(b-a)": math.cos, "cos^2(b-a)": lambda d: math.cos(d)**2, "sin^2(b-a)": lambda d: math.sin(d)**2,
        "cos(a+b)": None}
def best_fit(f):
    out = {}
    for k, g in fits.items():
        if g is None:
            out[k] = max(abs(f(a, b) - math.cos(a + b)) for a in grid for b in grid)
        else:
            out[k] = max(abs(f(a, b) - g(b - a)) for a in grid for b in grid)
    k = min(out, key=out.get); return k, out[k]
chi0 = np.array([1.0, 1.0, 0, 0])                       # light-like (1; e_x)
v2["2a same way: Re(qa qb)/2"] = best_fit(lambda a, b: qmul(rotz(chi0, a), rotz(chi0, b))[0] / 2)
chiB = np.array([1.0, -1.0, 0, 0])
v2["2a opposite ways: Re(qa qb)/2"] = best_fit(lambda a, b: qmul(rotz(chi0, a), rotz(chiB, b))[0] / 2)
v2["2a Re(qa qa_bar-of-b)/2 + Re(qa qb)/2 (min,max)"] = [
    min(qmul(rotz(chi0, a), conj(rotz(chi0, b)))[0]/2 + qmul(rotz(chi0, a), rotz(chi0, b))[0]/2 for a in grid for b in grid),
    max(qmul(rotz(chi0, a), conj(rotz(chi0, b)))[0]/2 + qmul(rotz(chi0, a), rotz(chi0, b))[0]/2 for a in grid for b in grid)]
u = lambda th: np.array([math.cos(th), 0, math.sin(th), 0])  # cos th + j sin th
q0 = np.array([1.0, 0, 0, 0])
qa = lambda a: qmul(u(a), q0)
v2["2b amounts Re(qa qb)"] = best_fit(lambda a, b: qmul(qa(a), qa(b))[0])
v2["2b amounts Re(qa qb_bar)"] = best_fit(lambda a, b: qmul(qa(a), conj(qa(b)))[0])
v2["2b amounts Re(qa qb_bar)^2"] = best_fit(lambda a, b: qmul(qa(a), conj(qa(b)))[0] ** 2)
sq = lambda q: np.concatenate([[q @ q], qmul(qmul(q, I_), conj(q))[1:]])   # (|q|^2; q i qbar)
v2["2b squares: Re(Qa Qb)/2"] = best_fit(lambda a, b: qmul(sq(qa(a)), sq(qa(b)))[0] / 2)
v2["2b squares: Re(Qa Qb_bar)/2"] = best_fit(lambda a, b: qmul(sq(qa(a)), conj(sq(qa(b))))[0] / 2)
# event of two on the amounts' four real wires (no square formed at A or B)
def ev4(a, b):
    x, y = qa(a) / R2, qa(b) / R2
    return float(sum(((x + y) / R2) ** 2))
v2["2b event of two on the amounts' four wires, sum-wires"] = best_fit(ev4)
# event of two on the SQUARES' four numbers (each normalized to total 1/2 square)
def ev4sq(a, b):
    X, Y = sq(qa(a)) / 2, sq(qa(b)) / 2
    return float(sum(((X + Y) / R2) ** 2))
v2["2b event of two on the squares' four numbers, sum-wires"] = best_fit(ev4sq)
res["2_chi"] = v2

# ---------------------------------------------------------------- (3) the grid
rot = lambda th: np.array([[math.cos(th), -math.sin(th)], [math.sin(th), math.cos(th)]])
Psi = np.eye(2) / R2
def grid_on_four_wires(a, b):
    w = Psi.reshape(4).copy()            # wires (0,0),(0,1),(1,0),(1,1)
    # at A: for each j, wires (0,j),(1,j) turned together
    for j in range(2):
        w[[j, 2 + j]] = rot(a) @ w[[j, 2 + j]]
    # then at B: for each i, wires (i,0),(i,1)
    for i in range(2):
        w[[2*i, 2*i + 1]] = rot(b) @ w[[2*i, 2*i + 1]]
    return w ** 2
cells = lambda a, b: np.array([math.cos(b-a)**2, math.sin(b-a)**2, math.sin(b-a)**2, math.cos(b-a)**2]) / 2
res["3a_four_wires_through_A_then_B"] = {
    "max |squares - cells|": max(float(np.max(np.abs(grid_on_four_wires(a, b) - cells(a, b)))) for a in grid for b in grid),
    "A's own (rows summed), min/max": [min(float(grid_on_four_wires(a, b)[:2].sum()) for a in grid for b in grid),
                                      max(float(grid_on_four_wires(a, b)[:2].sum()) for a in grid for b in grid)]}

rng = np.random.default_rng(1253)
G = 32; ang = np.arange(G) * 2 * math.pi / G
def coeff22(F):  # F[a,b]; magnitude of Fourier part at (2,-2)
    return abs(np.fft.fft2(F)[2, G - 2]) / G ** 2
worst = 0.0; worst11 = 0.0
for _ in range(200):
    Q, _r = np.linalg.qr(rng.standard_normal((4, 4)))
    for k in range(4):
        F = np.zeros((G, G))
        for ia, a in enumerate(ang):
            for ib, b in enumerate(ang):
                x = np.concatenate([rot(a) @ np.array([1, 0]) / R2, rot(b) @ np.array([1, 0]) / R2])
                F[ia, ib] = (Q @ x)[k] ** 2
        worst = max(worst, coeff22(F)); worst11 = max(worst11, abs(np.fft.fft2(F)[1, G - 1]) / G ** 2)
Fc = np.array([[math.cos(b - a) ** 2 / 2 for b in ang] for a in ang])
res["3b_two_arms_any_orthogonal_map_at_M"] = {
    "largest part at (2,-2) over 200 maps x 4 outputs": worst, "largest part at (1,-1)": worst11,
    "the cell 1/2 cos^2(b-a): its part at (2,-2)": coeff22(Fc)}

# ---------------------------------------------------------------- Bell with a kept counter at M
def carry_stream(feed, c0=0.0):
    c, out = c0, []
    for f in feed:
        if c + f >= 1.0 - 1e-12: out.append(1); c += f - 1.0
        else: out.append(0); c += f
    return np.array(out)
def chsh(E, A0, A1, B0, B1):
    return E(A0, B0) - E(A0, B1) + E(A1, B0) + E(A1, B1)
def best_settings(E, n=48):
    th = np.arange(n) * 2 * math.pi / n; best = (-9, None)
    Em = np.array([[E(x, y) for y in th] for x in th])
    for i0 in range(n):
        for i1 in range(n):
            for j0 in range(n):
                S = Em[i0, j0] - Em[i0, :] + Em[i1, j0] + Em[i1, :]
                j1 = int(np.argmax(S))
                if S[j1] > best[0]: best = (float(S[j1]), (th[i0], th[i1], th[j0], th[j1]))
    return best
bell = {}
for name, share in {"event of two (1): cos^2((b-a)/2)": lambda a, b: math.cos((b - a) / 2) ** 2,
                    "turn doubled / grid (3a): cos^2(b-a)": lambda a, b: math.cos(b - a) ** 2}.items():
    Ean = lambda a, b: 2 * share(a, b) - 1
    S, sets = best_settings(Ean)
    byN = {}
    for N in [8, 16, 100, 1000]:
        EN = lambda a, b: float(np.mean(2 * carry_stream([share(a, b)] * N) - 1))
        byN[N] = chsh(EN, *sets)
    bell[name] = {"best S (analytic, 48-step search)": S, "best settings a,a',b,b' (in units of pi)":
                  [round(s / math.pi, 4) for s in sets], "S with the kept counter at those settings, by N": byN}
res["bell"] = bell

json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=lambda x: x if not isinstance(x, complex) else str(x))
print(json.dumps(res, indent=1, default=str))
