import os, json, math
from collections import Counter, defaultdict
from lib import *
out = open(os.path.join(HERE, 'out.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n')
roots = e8_roots()
# ---- set-up checks
G = [[C[i][j] for j in range(10)] for i in range(10)]
import sympy as sp
Gm = sp.Matrix(G); P('E10 Gram det', Gm.det())
ev = [float(z) for z in Gm.eigenvals(multiple=True)] if False else None
import numpy as np
w = np.linalg.eigvalsh(np.array(G, dtype=float)); P('signature: negative eigs', int((w<0).sum()), 'positive', int((w>0).sum()))
P('<delta,delta>', ip(DELTA,DELTA), '<delta,delta\'>', ip(DELTA,DELTAP), '<delta\',delta\'>', ip(DELTAP,DELTAP))
P('<delta, alpha_i>', [ip(DELTA, [1 if j==i else 0 for j in range(10)]) for i in range(10)])
P('<delta\', alpha_i>', [ip(DELTAP, [1 if j==i else 0 for j in range(10)]) for i in range(10)])
a9 = [0]*9+[1]; P('alpha_9 = delta\' - delta :', [DELTAP[i]-DELTA[i] for i in range(10)] == a9)
a8 = [0]*8+[1,0]; P('alpha_8 = delta - theta (k=1, a=-theta, m=0):', dec(a8) == (tuple(-t for t in THETA), 1, 0))
# norm formula <v,v> = <a,a> - 2 k m
import random
random.seed(1); okn = True
for _ in range(200):
    v = [random.randint(-9,9) for _ in range(10)]
    a,k,m = dec(v); okn &= (ip(v,v) == pair8(a,a) - 2*k*m)
    okn &= (lift(a,k,m) == v)
P('norm formula <v,v> = <a,a> - 2km and decomposition round-trip:', okn)
# reflections on (a,k,m): s_9 swap ; s_0..s_7 fix k,m ; s_8 fixes m
sw = True; fixm = True; fixkm = True
for _ in range(300):
    v = [random.randint(-9,9) for _ in range(10)]
    a,k,m = dec(v)
    a2,k2,m2 = dec(refl(v,9)); sw &= (a2==a and k2==m and m2==k)
    for i in range(9):
        a3,k3,m3 = dec(refl(v,i)); fixm &= (m3==m)
        if i < 8: fixkm &= (k3==k and m3==m)
    c = -pair8(a, THETA)-m
    a4,k4,m4 = dec(refl(v,8)); fixm &= (a4==tuple(a[i]+c*THETA[i] for i in range(8)) and k4==k-c)
P('s_9 swaps (k,m) and fixes a:', sw, '| s_0..s_8 fix m:', fixm, '| E8 reflections fix k and m:', fixkm,
  '| s_8: a -> a + c theta, k -> k - c, c = -<a,theta> - m (verified)')
# ---- Task 1: E9 tick on (a,k) = reproduce run 1917
P('\n== 1. E9 tick W9 = s_0..s_8 (tick order 3,1,2,4,0,5,6,7,8), lift (a,0,0)')
rec = {}
for a in roots:
    v = lift(a,0,0); g = []; 
    for t in range(30):
        v2 = apply(v, TICK9); g.append(-(dec(v2)[1]-dec(v)[1])); v = v2
        assert dec(v)[2] == 0
    assert dec(v)[0] == a
    f = pair8(TVEC, a)
    # bit = <W^{t+1} alpha, theta>
    W = a; bits_th = []
    for t in range(30):
        W = dec(apply(lift(W,0,0), TICK9))[0]; bits_th.append(pair8(W, THETA))
    assert g == [-x for x in bits_th] or g == bits_th, 'sign'
    E = g.count(0); Q = 30-E
    rec[a] = dict(g=g, E=E, Q=Q, f=sum(g), sq=sum(x*x for x in g), bth=bits_th)
P('level change per tick = -(bit) with bit = <W^(t+1) a, theta>:', all(rec[a]['g'] == rec[a]['bth'] for a in roots) , '(g := -level change; compare to bth)')
neg = all(rec[a]['g'] == [-x for x in rec[a]['bth']] for a in roots)
P('  or g = -bth :', neg)
P('day sum of bits == <Tvec,a> (f):', all(rec[a]['f'] == pair8(TVEC,a) or rec[a]['f'] == -pair8(TVEC,a) for a in roots), ' sign +:', sum(rec[a]['f']==pair8(TVEC,a) for a in roots), ' sign -:', sum(rec[a]['f']==-pair8(TVEC,a) for a in roots))
cls = Counter((rec[a]['E'], rec[a]['Q'], abs(rec[a]['f']), rec[a]['sq']) for a in roots)
for k in sorted(cls): P('  (E,Q,|f|,sq):', k, cls[k])
EQ = Counter((rec[a]['E'], rec[a]['Q']) for a in roots); P('classes (E,Q):', sorted(EQ.items()))
P('(Delta m, Delta k) a day in (i): Delta m = 0; Delta k = -f for m=0 lifts.')
# (i) with m != 0
P('\n== 2(i). W9 on E10 vectors with m != 0: does m move? how do a, k move over a day?')
for m0 in (1, 2, -1):
    ok_m = True; drift = Counter(); kshift = Counter(); kinc_vs = Counter()
    for a in roots:
        v = lift(a,0,m0); ks=[]
        for t in range(30):
            v2 = apply(v, TICK9); ok_m &= (dec(v2)[2]==m0); ks.append(dec(v2)[1]-dec(v)[1]); v = v2
        a1,k1,mm = dec(v)
        diff = tuple(a1[i]-a[i] for i in range(8))
        drift[diff == tuple(-m0*x for x in TVEC)] += 1
        kshift[(k1 + rec[a]['f'] - 15*m0 == 0, k1 + rec[a]['f'] == 0)] += 1
        # per-tick: level change vs -bit of the m=0 root
        kinc_vs[sum(1 for t in range(30) if ks[t] == -rec[a]['g'][t])] += 1
    P(f' m0={m0}: m conserved {ok_m}; day drift of a == -m0*Tvec for {drift[True]}/240; (k1 = -f + 15 m0, k1=-f): {dict(kshift)}; ticks (of 30) where dk == -g(m=0 root) histogram: {dict(sorted(kinc_vs.items()))}')
# fix: g is -level change in the m=0 case, so level change = -g? print sign convention
P('  (note rec g := -(level change) at m=0, so dk(m=0) = -g)')
