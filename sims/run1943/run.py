# Run 1943. Machine side. Charge in ticks: the electric charge, weak isospin and hypercharge of every root as counts of its dots
# on even and on odd ticks (tick's-frame labels; standard order; ticks numbered 0..29 as physics.tick.bits).
import os, sys
sys.dont_write_bytecode=True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from fractions import Fraction as F
from collections import Counter
from physics import e8, tick, labels
out=[]; bad=Counter(); tab=Counter()
for r in e8.ROOTS:
    g=tick.bits(r); ev=sum(g[0::2]); od=sum(g[1::2]); lab=labels.tick_frame_label(r)
    Y=F(-(ev+od),6); T3=F(ev-od,30); Q=F(-(2*ev+3*od),15)
    if F(lab.Y)!=Y: bad['Y']+=1
    if F(lab.T3)!=T3: bad['T3']+=1
    if F(lab.charge)!=Q: bad['Q']+=1
    tab[(lab.kind,ev,od,str(Q),str(T3),str(Y))]+=1
out.append(('mismatches over 240 roots (Y = -(e+o)/6, T3 = (e-o)/30, Q = -(2e+3o)/15)',dict(bad)))
for k,n in sorted(tab.items()): out.append((k,n))
# thirds: dots by tick mod 3 and mod 5 for the record
t3=Counter(); 
for r in e8.ROOTS:
    g=tick.bits(r); lab=labels.tick_frame_label(r)
    t3[(lab.kind,tuple(sum(g[i::3]) for i in range(3)))]+=1
out.append(('dots by tick mod 3, per kind (distinct triples and counts)',sorted(t3.items())))
here=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here,'out.txt'),'w') as f:
    for o in out: f.write(str(o)+'\n')
print(out[0]); print(len(out))
for o in out[-1][1][:40]: print(o)
