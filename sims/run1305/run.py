import json, itertools
from fractions import Fraction as F
from math import gcd

def make_ring(L, n, phase, kind, direction):
    """state of a ring of L gates. kind 'shift': gate i copies its neighbour.
    kind 'not': gate i is NOT of its neighbour (BOT-190); read with the flip removed (xor t)."""
    s = [1 if (i - phase) % n == 0 else 0 for i in range(L)]
    return s
def step(s, kind, direction):
    L = len(s)
    if direction == 'R':   # right-mover: gate i takes gate i-1
        src = [s[(i-1) % L] for i in range(L)]
    else:
        src = [s[(i+1) % L] for i in range(L)]
    return src if kind == 'shift' else [1-x for x in src]

def observer_counts(L, n, p, q, kind, phR, phL, periods=1, x0=0):
    """Direct count on the gate nets. Observer: r right steps, l left steps in q ticks, spread by Bresenham.
    Returns meetings with R and L over T = q*L*n*periods ticks (a multiple of n*L: exact)."""
    r = (q+p)//2; l = (q-p)//2
    assert (q+p) % 2 == 0 and r+l == q
    sR = make_ring(L, n, phR, kind, 'R'); sL = make_ring(L, n, phL, kind, 'L')
    x = x0; T = q*L*n*periods; mR = mL = 0
    for t in range(T):
        # step choice: Bresenham: right step when floor((t+1)*r/q) > floor(t*r/q)
        right = ((t+1)*r)//q > (t*r)//q
        gauge = (t % 2) if kind == 'not' else 0
        rd = lambda s, y: s[y % L] ^ gauge
        if right:
            mL += rd(sL, x) + rd(sL, x+1)    # L pulse at x or x+1 crossed
            x += 1
        else:
            mR += rd(sR, x) + rd(sR, x-1)    # R pulse at x or x-1 crossed
            x -= 1
        sR = step(sR, kind, 'R'); sL = step(sL, kind, 'L')
    return mR, mL, T

res = {"A_counts": [], "means": [], "stream_stream": [], "walker": [], "selffed": []}
bad = 0; ncase = 0
for L in (12, 30, 60, 120, 240, 300):
    for n in range(2, 9):
        if L % n: continue          # pattern fits the ring (nets with wrap-round mismatch not run)
        for (p, q) in ((0, 2), (1, 3), (2, 4), (1, 5), (3, 5), (2, 6), (5, 7), (3, 9), (7, 9), (4, 10)):
            for kind in ('shift', 'not'):
                for (phR, phL, x0) in ((0, 0, 0), (1 % n, 2 % n, 3), (n-1, 0, 5)):
                    mR, mL, T = observer_counts(L, n, p, q, kind, phR, phL, 1, x0)
                    rho = F(1, n); v = F(p, q)
                    a = F(mR, T); b = F(mL, T)
                    ncase += 1
                    ok = (a == rho*(1-v)) and (b == rho*(1+v))
                    if not ok:
                        bad += 1
                        res["A_counts"].append(dict(L=L, n=n, p=p, q=q, kind=kind, ph=(phR, phL, x0), a=str(a), b=str(b), expect=(str(rho*(1-v)), str(rho*(1+v)))))
print("A: cases", ncase, "misses", bad)
res["A_summary"] = dict(cases=ncase, misses=bad, L_values=[12,30,60,120,240,300], n_values="2..8 dividing L", pq=[(0,2),(1,3),(2,4),(1,5),(3,5),(2,6),(5,7),(3,9),(7,9),(4,10)], kinds=["shift","not (flip read away)"])

# the three means, exact, for a = rho(1-v), b = rho(1+v)
import sympy as sp
rho, v = sp.symbols('rho v', positive=True)
a_, b_ = rho*(1-v), rho*(1+v)
A = (a_+b_)/2; H = 2*a_*b_/(a_+b_); G2 = a_*b_
res["means"] = dict(arith=str(sp.simplify(A)), harm=str(sp.simplify(H)), geo_squared=str(sp.simplify(G2)),
    AH_eq_G2=bool(sp.simplify(A*H-G2)==0), harm_over_geo_squared=str(sp.simplify(H**2/G2)), harm_over_arith=str(sp.simplify(H/A)),
    shares=("alpha=(1-v)/2, omega=(1+v)/2; 4 alpha omega = " + str(sp.simplify(4*(1-v)/2*(1+v)/2))))
print(res["means"])

# stream-stream meetings per tick on the ring: count directly
def ss(L, n, phR, phL, T):
    sR = make_ring(L, n, phR, 'shift', 'R'); sL = make_ring(L, n, phL, 'shift', 'L'); m = 0
    for t in range(T):
        # R at y, L at y' meet if same site, or swap over a link (R at y, L at y+1)
        for y in range(L):
            if sR[y]:
                m += sL[y] + sL[(y+1) % L]
        sR = step(sR, 'shift', 'R'); sL = step(sL, 'shift', 'L')
    return m
for (L, nR, nL) in ((60, 2, 2), (60, 3, 3), (60, 4, 4), (60, 5, 5), (60, 2, 3), (60, 3, 4), (60, 4, 6)):
    # different densities: build separately
    T = L*nR*nL
    sR = make_ring(L, nR, 0, 'shift', 'R'); sL = make_ring(L, nL, 1, 'shift', 'L'); m = 0
    for t in range(T):
        for y in range(L):
            if sR[y]: m += sL[y] + sL[(y+1) % L]
        sR = step(sR, 'shift', 'R'); sL = step(sL, 'shift', 'L')
    per_place_tick = F(m, T*L)
    res["stream_stream"].append(dict(L=L, nR=nR, nL=nL, per_place_tick=str(per_place_tick), two_rhoR_rhoL=str(2*F(1, nR)*F(1, nL))))
    print("SS", L, nR, nL, per_place_tick, 2*F(1, nR)*F(1, nL))

# the real zigzag walker with leg counts N_R (right leg, counts L-stream) and N_L (left leg, counts R-stream)
def walker(L, nR, nL, NR, NL, T, x0=0):
    sR = make_ring(L, nR, 0, 'shift', 'R'); sL = make_ring(L, nL, 1, 'shift', 'L')
    x = x0; direction = +1; cnt = 0; turns = 0; start = x0
    for t in range(T):
        if direction == +1:
            c = sL[x % L] + sL[(x+1) % L]; x += 1
            cnt += c
            if cnt >= NR: direction = -1; cnt = 0; turns += 1
        else:
            c = sR[x % L] + sR[(x-1) % L]; x -= 1
            cnt += c
            if cnt >= NL: direction = +1; cnt = 0; turns += 1
        sR = step(sR, 'shift', 'R'); sL = step(sL, 'shift', 'L')
    return F(x - x0, T), F(turns, T)
T = 60000
for (n, NR, NL) in ((2, 6, 6), (2, 4, 8), (2, 3, 12), (4, 6, 6), (4, 3, 12), (4, 2, 18), (3, 8, 8), (3, 4, 16)):
    L = 12*5*7
    d, c = walker(L, n, n, NR, NL, T)
    rho = F(1, n)
    c_rest = 2*rho/(NR*NL)**F(1, 2) if False else None
    res["walker"].append(dict(n=n, NR=NR, NL=NL, drift=float(d), drift_formula=float(F(NR-NL, NR+NL)), turns_per_tick=float(c), formula_4rho_over_sum=float(4*rho/(NR+NL)),
        ratio_to_rest_walker_N_sqrt_NRNL=float(c/(2*rho/ ((NR*NL)**0.5))), sqrt_1_minus_v2=float((1-F(NR-NL, NR+NL)**2)**0.5 if True else 0)))
    print("W", res["walker"][-1])
# walker with fixed N in streams of different density (the 1298 setup, now with gate-made streams)
res["walker_unequal_streams"] = []
for (nR, nL) in ((2, 2), (2, 3), (2, 4), (2, 6), (3, 6), (4, 12)):
    N = 6; L = 12*5*7
    d, c = walker(L, nR, nL, N, N, T)
    rR, rL = 1/nR, 1/nL
    res["walker_unequal_streams"].append(dict(nR=nR, nL=nL, drift=float(d), drift_formula=(rR-rL)/(rR+rL) if True else 0, turns=float(c), turns_formula=4*rR*rL/(N*(rR+rL)), sum_of_densities=rR+rL, product_of_densities=rR*rL))
    print("U", res["walker_unequal_streams"][-1])

# self-fed NOR rings: does any pattern travel (state_{t+1} = shift of state_t, or flipped)?
def nor_ring_step(s, mode):
    L = len(s)
    if mode == 'self+prev':     # gate = NOR(itself, left neighbour)
        return [1 - (s[i] | s[(i-1) % L]) for i in range(L)]
    if mode == 'self+prev+next':
        return [1 - (s[i] | s[(i-1) % L] | s[(i+1) % L]) for i in range(L)]
    if mode == 'prev2':     # NOR(prev,prev)=NOT prev
        return [1 - s[(i-1) % L] for i in range(L)]
for mode in ('self+prev', 'self+prev+next'):
    for L in (6, 8, 9, 10, 12):
        travel = 0; total = 0; densities = set()
        for st in range(2**L):
            s = [(st >> i) & 1 for i in range(L)]
            # run to attractor
            seen = {}; t = 0; cur = s
            while tuple(cur) not in seen:
                seen[tuple(cur)] = t; cur = nor_ring_step(cur, mode); t += 1
            cyc = t - seen[tuple(cur)]
            # on the cycle: is there a k (shift) with state_{t+1} = shift_k(state_t)?
            c0 = cur; c1 = nor_ring_step(c0, mode)
            for k in (1, -1):
                for flip in (0, 1):
                    sh = [c0[(i-k) % L] ^ flip for i in range(L)]
                    if sh == c1 and any(c0) and not all(c0) and c0 != c1:
                        travel += 1
            total += 1
        res["selffed"].append(dict(mode=mode, L=L, starts=total, starts_on_cycle_that_travel_one_place_a_tick=travel))
        print("N", res["selffed"][-1])
json.dump(res, open('<local-path>', 'w'), indent=1, default=str)

# addendum: streams from self-fed NOR rings (gate = NOR(self, neighbour)), one in three, direction set by the wiring side
def nor_obs(L, p, q, x0=0, ph=(0, 1)):
    r = (q+p)//2
    sR = [1 if (i-ph[0]) % 3 == 0 else 0 for i in range(L)]   # right-mover: NOR(self, right neighbour)
    sL = [1 if (i-ph[1]) % 3 == 0 else 0 for i in range(L)]   # left-mover:  NOR(self, left neighbour)
    x = x0; T = q*L*3; mR = mL = 0
    for t in range(T):
        right = ((t+1)*r)//q > (t*r)//q
        if right:
            mL += sL[x % L] + sL[(x+1) % L]; x += 1
        else:
            mR += sR[x % L] + sR[(x-1) % L]; x -= 1
        sR = [1-(sR[i] | sR[(i+1) % L]) for i in range(L)]
        sL = [1-(sL[i] | sL[(i-1) % L]) for i in range(L)]
    return F(mR, T), F(mL, T)
nb = 0; nc = 0
for L in (12, 30, 60, 120):
    for (p, q) in ((0, 2), (1, 3), (2, 4), (1, 5), (3, 5), (5, 7), (7, 9)):
        a, b = nor_obs(L, p, q); nc += 1
        if (a, b) != (F(1, 3)*(1-F(p, q)), F(1, 3)*(1+F(p, q))): nb += 1
print("NOR-made streams: cases", nc, "misses", nb)
res["nor_streams"] = dict(cases=nc, misses=nb)
json.dump(res, open('<local-path>', 'w'), indent=1, default=str)
