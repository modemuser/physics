import os, json, math
from collections import Counter, defaultdict
from fractions import Fraction
from lib import *
out = open(os.path.join(HERE, 'out2.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n')
roots = e8_roots()
# E9 bits per root
rec = {}
for a in roots:
    v = lift(a,0,0); g=[]
    for t in range(30):
        v2 = apply(v, TICK9); g.append(-(dec(v2)[1]-dec(v)[1])); v = v2
    E_ = g.count(0); rec[a] = dict(g=g, E=E_, Q=30-E_, f=sum(g))
ORD = {'V1 W9 then s9': TICK9+[9], 'V2 s9 then W9': [9]+TICK9, 'V3 Lean T10 (0..9)': list(range(10))}
def track(a, k0, m0, order, T):
    v = lift(a,k0,m0); path=[(dec(v)[1], dec(v)[2])]
    for t in range(T):
        v = apply(v, order); d = dec(v); path.append((d[1], d[2]))
    return path
for name, order in ORD.items():
    P('\n====', name)
    # tick 1 from (a,0,0)
    c1 = Counter(); 
    for a in roots:
        p = track(a,0,0,order,1)
        c1[(p[1][0] == 0 and p[1][1] == -rec[a]['g'][0]) if name.startswith('V1') else (p[1])] += 1 if name.startswith('V1') else 0
    if name.startswith('V1'): P('tick 1 from (a,0,0): (k,m) = (0, -bit_1) for', c1[True], '/240')
    # Question A over 30 ticks, lift (a,0,0)
    stats = Counter(); 
    for a in roots:
        p = track(a,0,0,order,30); g = rec[a]['g']
        for t in range(30):
            dk = p[t+1][0]-p[t][0]; dm = p[t+1][1]-p[t][1]
            stats[(g[t]==0, 'k rests' if dk==0 else 'k moves', 'm rests' if dm==0 else 'm moves')] += 1
    P('Q A, lift (a,0,0), 30 ticks x 240: (E9 bit zero?, k, m):'); 
    for k in sorted(stats): P('   ', k, stats[k])
    # (k_t, m_t) sample for first root of a few classes
    for cl in [(0,30),(10,20),(15,15),(24,6)]:
        a = next(a for a in roots if (rec[a]['E'],rec[a]['Q'])==cl)
        p = track(a,0,0,order,12)
        P('   class', cl, 'root', a, 'E9 bits', rec[a]['g'][:12]); P('      (k_t,m_t) t=0..12:', p)
    # Question B: day (Delta m, Delta k) and 300 tick ratio
    byc = defaultdict(list)
    for a in roots:
        p = track(a,0,0,order,300)
        dm, dk = p[30][1]-p[0][1], p[30][0]-p[0][0]
        byc[(rec[a]['E'],rec[a]['Q'])].append((dm,dk,p[300][1],p[300][0]))
    P('Q B/C: by class: distinct (Dm,Dk) over a day; ratio m/k at t=300 (min..max over the class)')
    for cl in sorted(byc):
        L = byc[cl]
        rat = [Fraction(x[2], x[3]) for x in L if x[3] != 0]
        P('   ', cl, 'n=%d'%len(L), 'distinct (Dm,Dk):', len(set((x[0],x[1]) for x in L)), 'ratio m300/k300 min %.12f max %.12f'%(float(min(rat)), float(max(rat))), ' E/Q=%.6f'%(cl[0]/cl[1]))
    allr = [Fraction(x[2],x[3]) for L in byc.values() for x in L if x[3]!=0]
    P('   over all 240: ratio m300/k300 min %.15f max %.15f'%(float(min(allr)), float(max(allr))))
    # also lifts (a,0,1) and (a,1,0)
    for (k0,m0) in [(0,1),(1,0)]:
        rr=[]
        for a in roots:
            p = track(a,k0,m0,order,300)
            if p[300][0]!=0: rr.append(Fraction(p[300][1],p[300][0]))
        P('   lift (a,%d,%d): m300/k300 over 240 roots min %.15f max %.15f'%(k0,m0,float(min(rr)),float(max(rr))))
