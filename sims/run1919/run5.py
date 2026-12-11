import os, math
from collections import Counter, defaultdict
from fractions import Fraction as F
from lib import *
import numpy as np
out = open(os.path.join(HERE, 'out5.txt'), 'w')
def P(*a):
    s = ' '.join(str(x) for x in a); print(s); out.write(s+'\n')
roots = e8_roots()
rec = {}
for a in roots:
    v = lift(a,0,0); g=[]
    for t in range(30):
        v2 = apply(v, TICK9); g.append(-(dec(v2)[1]-dec(v)[1])); v = v2
    E_ = g.count(0); rec[a] = dict(g=g, E=E_, Q=30-E_, f=sum(g))
def path(a, order, T, k0=0, m0=0):
    v = lift(a,k0,m0); p=[dec(v)]
    for t in range(T): v = apply(v, order); p.append(dec(v))
    return p
V1 = TICK9+[9]; V2 = [9]+TICK9
ok1 = ok2 = True
for a in roots:
    p = path(a, V1, 60); ok1 &= all(p[t+1][1] == p[t][2] for t in range(60))   # k_{t+1} = m_t
    p = path(a, V2, 60); ok2 &= all(p[t+1][2] == p[t][1] for t in range(60))   # m_{t+1} = k_t
P('V1 (W9 then s9): k_{t+1} = m_t for all 240 roots, 60 ticks:', ok1)
P('V2 (s9 then W9): m_{t+1} = k_t for all 240 roots, 60 ticks:', ok2)
# day vector (Dm, Dk) vs counts; correlations
for name, order in (('V1', V1), ('V2', V2)):
    X=[]; Y=[]; rows=[]
    for a in roots:
        p = path(a, order, 30); dm = p[30][2]; dk = p[30][1]
        rows.append((a, dm, dk))
    P(name, 'day (Dm, Dk): number of roots with Dk != 0:', sum(1 for r in rows if r[2]), ' with Dm=Dk=0:', sum(1 for r in rows if r[1]==0 and r[2]==0))
    # proportional to (E,Q)?  Dm*Q == Dk*E ?
    P('   Dm*Q == Dk*E (proportional to (E,Q)) for', sum(1 for a,dm,dk in rows if dm*rec[a]['Q'] == dk*rec[a]['E']), 'roots; Dm*omega == Dk*alpha is same')
    P('   Dm*Q == Dk*E for roots with (E,Q) != (15,15)?', sum(1 for a,dm,dk in rows if dm*rec[a]['Q'] == dk*rec[a]['E'] and rec[a]['E']!=rec[a]['Q']))
    P('   (Dm,Dk) proportional to (1, f):', sum(1 for a,dm,dk in rows if dk == dm*rec[a]['f']), ' (Dm,Dk)=(0,-f)?', sum(1 for a,dm,dk in rows if dm==0 and dk==-rec[a]['f']), ' (-f,0)?',  sum(1 for a,dm,dk in rows if dk==0 and dm==-rec[a]['f']))
    dmf = Counter((dm == -rec[a]['f'], dk == -rec[a]['f']) for a,dm,dk in rows)
    P('   (Dm == -f, Dk == -f) counts:', dict(dmf))
    # pooled day sum over all roots and over ring
    P('   sum over 240 roots of Dm, Dk:', sum(r[1] for r in rows), sum(r[2] for r in rows))
# per 30 ticks growth factor: |(k,m)| at t=30j ratio
a = roots[100]
p = path(a, V1, 300); import math
P('growth of k_t at t=30j (V1, one root):', [p[30*j][1] for j in range(1,11)])
P('k_{30(j+1)}/k_{30 j} ->', [round(p[30*(j+1)][1]/p[30*j][1], 4) for j in range(3,9)], ' rho^30 =', 1.17628081826**30)
