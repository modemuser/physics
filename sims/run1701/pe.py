import sys, json, math, itertools
sys.path.insert(0,'<local-path>')
import numpy as np
from fractions import Fraction as Fr
sys.path.insert(0, '<local-path>')
from tower import e8
R = {}
w3 = np.exp(2j*np.pi/3)
P = np.roll(np.eye(3), 1, axis=0)
def Mfam(delta):
    u = np.exp(1j*delta)
    return np.eye(3) + (u*P + np.conj(u)*P.T)/np.sqrt(2)
def sv(K, delta):
    M = Mfam(delta)
    s = np.linalg.svd(M@K@M, compute_uv=False)
    return sorted(s)
def rat(s): return (s[2]/s[1], s[1]/s[0])
guide = (206.768, 16.818)
out = {}
a, b, c = 41/104, 51/104, 99/104
cases = {
 'K=1': np.diag([1, 1, 1.]),
 'K=diag(a,a,b) mean proj (41,41,51)/104': np.diag([a, a, b]),
 'K=diag(a,b,a)': np.diag([a, b, a]),
 'K=diag(b,a,a)': np.diag([b, a, a]),
 'K=diag sqrt(a,a,b)': np.diag(np.sqrt([a, a, b])),
 'K=diag(a,a,c)  (copy 4 in place of 3)': np.diag([a, a, c]),
 'K=diag(a,b,c) all three distinct values (copies 1,3,4)': np.diag([a, b, c]),
 'K=diag(a,c,b)': np.diag([a, c, b]),
 'K=diag(b,a,c)': np.diag([b, a, c]),
}
deltas = {'delta=2/9': 2/9, 'delta=0': 0.0, 'delta=pi/18': math.pi/18, 'delta=pi/6': math.pi/6, 'delta=5pi/18': 5*math.pi/18, 'delta=pi/3': math.pi/3}
for name, K in cases.items():
    for dn, d in deltas.items():
        s = sv(K, d)
        r = rat(s) if s[0] > 1e-12 else (s[2]/s[1], float('inf'))
        out[name+' | '+dn] = dict(sv=[float(x) for x in s], ratios=[float(x) for x in r])
        print('%-58s %-12s sv %s  ratios %.4g %.4g' % (name, dn, np.array2string(np.array(s), precision=5), r[0], r[1]))
R['family_weights'] = out
# member-dependent K: use the member means of copies 1,2,3 (copy1=copy2)
mem = {
 'u': (6/13, 6/13, 14/39), 'd': (6/13, 6/13, 20/39), 'u^c': (4/13, 4/13, 16/39), 'd^c': (4/13, 4/13, 25/39),
 'nu': (6/13, 6/13, 11/13), 'e': (6/13, 6/13, 1.0), 'e^c': (5/13, 5/13, 3/13), 'nu^c': (5/13, 5/13, 0.0)}
mm = {}
for m, w in mem.items():
    for dn, d in [('2/9', 2/9), ('0', 0.0)]:
        s = sv(np.diag(w), d)
        mm['%s | delta=%s' % (m, dn)] = dict(w=[float(x) for x in w], sv=[float(x) for x in s], ratios=[float(x) for x in rat(s)] if s[0] > 1e-12 else None)
        print(m, dn, np.array(w).round(3), np.array(s).round(5), (rat(s) if s[0] > 1e-12 else 'zero sv'))
R['member_weights'] = mm
# flux table: the only angles T has on V are pi/6 and 5pi/6 (planes); each of the three sides one of them
angs = {'pi/6': math.pi/6, '5pi/6': 5*math.pi/6}
flux = {}
for combo in itertools.combinations_with_replacement(['pi/6', '5pi/6'], 3):
    f = sum(angs[x] for x in combo) % (2*math.pi)
    d = (f/3) % (2*math.pi/3)       # delta = flux/3 mod 2pi/3
    d = min(d, 2*math.pi/3-d)      # fold by delta -> -delta
    s = sv(np.eye(3), d)
    flux['+'.join(combo)] = dict(flux=f, flux_deg=math.degrees(f), delta_folded=d, delta_deg=math.degrees(d), ratios=list(rat(s)))
    print(combo, 'flux %.4f rad (%.1f deg) delta folded %.4f rad (%.2f deg) ratios %.4g %.4g' % (f, math.degrees(f), d, math.degrees(d), *rat(s)))
R['flux_table'] = flux
# the guide delta in units: 2/9 rad = ? twelfths of a turn; kappa = 2/3
R['guide_in_twelfths'] = dict(delta_rad=2/9, delta_deg=math.degrees(2/9), per_twelfth_of_turn=(2/9)/(2*math.pi/12), kappa_rad=2/3, kappa_twelfths=(2/3)/(2*math.pi/12))
print(R['guide_in_twelfths'])
# delta whose Koide ratio is the guide (for the record): solve
from scipy.optimize import brentq
f = lambda d: rat(sv(np.eye(3), d))[1]-guide[0]
d0 = brentq(f, 0.1, 0.25); R['delta_for_206.77'] = d0; print('delta giving 206.77 at K=1:', d0, rat(sv(np.eye(3), d0)))
# ladder: commutant of E_m in E8 at each rung
lad = []
for m, j in [(4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]:
    nodes = list(range(0, j-1))
    com = [r for r in e8.ROOTS if all(e8.pair(r, e8.node(k)) == 0 for k in nodes)]
    h = {4: 5, 5: 8, 6: 12, 7: 18, 8: 30}[m]
    Nn = h+m
    lad.append(dict(rung_N=Nn, deleted_node=j, E_m=m, h=h, N_equals_h_plus_m=(Nn == h+m), commutant_roots=len(com), commutant_type={20: 'A4', 12: 'A3', 6: 'A2', 2: 'A1', 0: 'none'}[len(com)], link_chain_nodes=list(range(j+1, 10))))
    print(lad[-1])
R['ladder'] = lad
# 45 pair counts under S10: dimension of irreps by hook length; 3+6 split counts
def hook_dim(shape):
    n = sum(shape); cols = [sum(1 for r in shape if r > c) for c in range(shape[0])]
    prod = 1
    for i, r in enumerate(shape):
        for c in range(r):
            prod *= (r-c-1)+(cols[c]-i-1)+1
    return math.factorial(n)//prod
R['S10_dims'] = {'(10)': hook_dim([10]), '(9,1)': hook_dim([9, 1]), '(8,2)': hook_dim([8, 2])}
print(R['S10_dims'], 1+9+35, math.comb(10, 2))
R['KK_counts'] = dict(sym3=6, mixed=3*6, sym6=21, total=6+18+21, pair_counts=math.comb(10, 2), sym2_of_9=45)
json.dump(R, open('<local-path>', 'w'), indent=1, default=str)
