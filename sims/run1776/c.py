# Run 1776 c: the meeting's labels (B/C), charges by assembly (D), massPair against the (10,6) pairing (E).
import sys, io, contextlib, json, itertools
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import lib2 as L2
from lib import nullspace, ph, Astar, Arev, Rev, S8, blk
from t1 import AR
from tower import charges as CH
OUT = {}
rng = np.random.default_rng(17761)
def VLx(k, x): k = np.asarray(k, float); return Rev @ blk(Astar(k), Arev(k)) @ ph(-x) @ S8
def VRx(k, x): k = np.asarray(k, float); return Rev @ blk(AR(k), AR(-k).conj().T) @ ph(-x) @ S8
V = {'L': VLx, 'R': VRx}
T1 = L2.T1
ks = [rng.uniform(-2.5, 2.5, 3) for _ in range(6)]; x = 0.57
# ---- 1. meetings: k-independent unitary Y with Y V_h(k,x) Y^-1 = V_h'(k, x')^-1
meet = []
for h1 in 'LR':
    for h2 in 'LR':
        for xs in (1, -1):
            N, s = nullspace([V[h1](k, x) for k in ks], [np.linalg.inv(V[h2](k, xs*x)) for k in ks])
            meet.append({'from': f'{h1}(k,x)', 'to': f'{h2}(k,{"+" if xs > 0 else "-"}x)^-1', 'dim': len(N)})
OUT['meeting_intertwiners'] = meet
OUT['T1_VL_T1inv_vs_VR_inv_same_x'] = float(max(np.abs(T1 @ VLx(k, x) @ T1.T - np.linalg.inv(VRx(k, x))).max() for k in ks))
OUT['T1_VL_T1inv_vs_VR_inv_minus_x'] = float(max(np.abs(T1 @ VLx(k, x) @ T1.T - np.linalg.inv(VRx(k, -x))).max() for k in ks))
# mass shell: U = e^{-i m X}(V_L(x_L) + V_R(x_R)), cos w = cos m cos phi ?
def shell_err(xL, xR, m=0.7):
    err = 0
    for k in ks[:3]:
        U0 = np.block([[VLx(k, xL), np.zeros((8, 8))], [np.zeros((8, 8)), VRx(k, xR)]])
        X = np.block([[np.zeros((8, 8)), T1.T], [T1, np.zeros((8, 8))]])
        U = (np.cos(m)*np.eye(16) - 1j*np.sin(m)*X) @ U0
        cw = np.sort(np.cos(np.angle(np.linalg.eigvals(U))))
        cp = np.cos(np.angle(np.linalg.eigvals(VLx(k, xL))))
        target = np.sort(np.concatenate([np.cos(m)*cp, np.cos(m)*cp]))
        err = max(err, np.abs(cw - target).max())
    return float(err)
OUT['mass_shell_err_equal_x'] = shell_err(x, x); OUT['mass_shell_err_opposite_x'] = shell_err(x, -x)
# ---- 2. charges by assembly (D). E8 roots as run 1668
EDGES = [(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
G = 2*np.eye(8, dtype=int)
for a, b in EDGES: G[a-1, b-1] = G[b-1, a-1] = -1
simple = [tuple(int(i == j) for j in range(8)) for i in range(8)]
ip = lambda u, v: int(np.array(u) @ G @ np.array(v))
def refl(a, v): kk = ip(a, v); return tuple(v[i] - kk*a[i] for i in range(8))
roots = set(simple); fr = list(simple)
while fr:
    nx = []
    for r in fr:
        for a in simple:
            y = refl(a, r)
            if y not in roots: roots.add(y); nx.append(y)
    fr = nx
roots = sorted(roots)
neg = lambda r: tuple(-t for t in r)
TR = [(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
Mp = sorted(r for r in roots if (r[5], r[6], r[7]) in TR); Mm = [neg(r) for r in Mp]
copy_of = {r: TR.index((r[5], r[6], r[7])) + 1 for r in Mp}
cvec = lambda r: (CH.weak(r), CH.hyper_A(r)) + tuple(CH.colour(r))
assert all(cvec(neg(r)) == tuple(-t for t in cvec(r)) for r in roots)
def species(assembly):
    """assembly: list of (hand, root) walkers. Each gives particle (hand, c) and, by the computed LOCAL conjugation
    (L,e) <-> (R,-e), an antiparticle equal in all charges to a particle of (other hand, -e)."""
    other = {'L': 'R', 'R': 'L'}
    out = Counter()
    for h, r in assembly:
        out[(h, cvec(r))] += 1
        out[(other[h], cvec(neg(r)))] += 1
    return out
def verdict(sp_):
    cs = set(c for _, c in sp_)
    unequal = [c for c in cs if sp_[('L', c)] != sp_[('R', c)]]
    return len(unequal)
eL = None
for r in Mp:
    if copy_of[r] == 1 and CH.electric(r) == -1 and CH.weak(r) == Fr(-1, 2): eL = r
eR_conj = None
for r in Mp:
    if copy_of[r] == 1 and CH.electric(r) == 1 and CH.weak(r) == 0 and all(c == 0 for c in CH.colour(r)): eR_conj = r
asm = {'one hand (L) on all 128': [('L', r) for r in Mp + Mm],
       'L on M+, R on M-': [('L', r) for r in Mp] + [('R', r) for r in Mm],
       'L on M+, R on M-, identified by the local conjugation': [('L', r) for r in Mp],
       'both hands on all 128': [(h, r) for r in Mp + Mm for h in 'LR'],
       'both hands on all 128, identified': [('L', r) for r in Mp + Mm],
       'L on M+ only (64)': [('L', r) for r in Mp]}
tabD = {}
for name, a in asm.items():
    s = species(a)
    tabD[name] = {'walkers': len(a), 'charge vectors with N_L != N_R': verdict(s),
                  'e_L (T3=-1/2,Y=-1/2) [N_L,N_R]': [s[('L', cvec(eL))], s[('R', cvec(eL))]],
                  'e_R (T3=0,Y=-1) [N_L,N_R]': [s[('L', cvec(neg(eR_conj)))], s[('R', cvec(neg(eR_conj)))]]}
OUT['D_counts'] = tabD
# T3 pattern of left particles in the chiral assembly: left particles with T3 = +-1/2, right with T3 = 0
s = species(asm['L on M+, R on M-, identified by the local conjugation'])
OUT['D_chiral_T3_of_L_particles'] = dict(Counter(str(c[0]) for (h, c), n in s.items() for _ in range(n) if h == 'L'))
OUT['D_chiral_T3_of_R_particles'] = dict(Counter(str(c[0]) for (h, c), n in s.items() for _ in range(n) if h == 'R'))
# w0 = -1 of E8 is a symmetry of the light roots fixing the links: a w0-invariant label set is closed under negation
OUT['D_w0_invariant_Sigma_is_vectorlike'] = verdict(species([('L', r) for r in Mp + Mm])) == 0
# ---- 3. E: massPair against the (10,6) pairing
def sg(v): return (2*v[0]-v[5], -2*v[0]+2*v[2]-v[5], -2*v[2]+2*v[3]-v[5], 2*v[1]-2*v[3]+2*v[4]-v[5], -2*v[1]+2*v[4]-v[5])
# orbits for (10,6)
a0 = neg((2,3,4,6,5,4,3,2)); Bn = {i+1: simple[i] for i in range(8)}
gens = [Bn[i] for i in range(1, 6)] + [a0, Bn[8], Bn[7]]
seen = {}; orbits = []
for r in roots:
    if r in seen: continue
    orb = {r}; f = [r]
    while f:
        nx = []
        for y0 in f:
            for a in gens:
                y = refl(a, y0)
                if y not in orb: orb.add(y); nx.append(y)
        f = nx
    for y in orb: seen[y] = len(orbits)
    orbits.append(orb)
H106 = set().union(*[o for o in orbits if len(o) == 60])
rootset = set(roots)
add = lambda u, v: tuple(a+b for a, b in zip(u, v))
sixteen_signs = lambda r: tuple(sg(r))
# member identity across copies: the five signs (D5 weight). check that within each copy the 16 sign vectors are distinct
OUT['E_signs_distinct_in_each_copy'] = all(len(set(sixteen_signs(r) for r in Mp if copy_of[r] == c)) == 16 for c in range(1, 5))
def massPair_signs(s): return (-s[0], -s[1], -s[2], -s[3], s[4])
def neutral_colourless(h): return CH.electric(h) == 0 and all(c == 0 for c in CH.colour(h))
checks = Counter(); bad = []
for v in Mp:
    a = copy_of[v]
    # massPair inside copy a
    mp = [u for u in Mp if copy_of[u] == a and sixteen_signs(u) == massPair_signs(sixteen_signs(v))]
    assert len(mp) == 1; mp = mp[0]
    checks['v+massPair(v) is a root'] += add(v, mp) in rootset
    checks['v+massPair(v) is zero'] += all(t == 0 for t in add(v, mp))
    for b in range(1, 5):
        if b == a: continue
        partners = [u for u in Mp if copy_of[u] == b and add(v, u) in H106 and neutral_colourless(add(v, u))]
        checks['neutral (10,6) partners in copy b == 1'] += len(partners) == 1
        if len(partners) != 1: bad.append((v, b, len(partners))); continue
        e2 = partners[0]
        same_member = sixteen_signs(e2) == massPair_signs(sixteen_signs(v))
        checks['e2 has the five signs of massPair(v)'] += same_member
        # D5 part of v+e2 equals that of v+massPair(v): compare the five signs of the sums
        checks['D5 part of v+e2 == D5 part of v+massPair(v)'] += sg(add(v, e2)) == sg(add(v, mp))
        # -e2 carries the charges of v's right-handed partner: Q, colour equal to v's, T3 = 0
        f = neg(e2)
        doublet = CH.weak(v) != 0
        checks['doublet v: lines'] += doublet
        checks['doublet v: -e2 has Q and colour of v, T3 = 0 (the right partner)'] += doublet and (CH.electric(f) == CH.electric(v) and tuple(CH.colour(f)) == tuple(CH.colour(v)) and CH.weak(f) == 0)
        checks['singlet-conjugate v: -e2 has Q and colour of v, T3 = +-1/2'] += (not doublet) and (CH.electric(f) == CH.electric(v) and tuple(CH.colour(f)) == tuple(CH.colour(v)) and abs(CH.weak(f)) == Fr(1, 2))
        checks['total lines'] += 1
OUT['E_checks'] = dict(checks); OUT['E_bad'] = [str(b) for b in bad]
# the joining weight inside one copy: v + massPair(v): its five signs (2 s4 on slot 5) and its A3 part (twice the copy weight)
v = Mp[0]; a = copy_of[v]
mp = [u for u in Mp if copy_of[u] == a and sixteen_signs(u) == massPair_signs(sixteen_signs(v))][0]
w = add(v, mp); OUT['E_example_v_plus_massPair'] = {'v': v, 'massPair': mp, 'sum': w, 'norm': ip(w, w), 'signs': sg(w)}
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
for k_, v_ in OUT.items(): print(k_, ':', v_)
