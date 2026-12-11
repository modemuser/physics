# Run 1932. Machine side. The roots with a bit of size two are the tick's two rings through theta and -theta.
import numpy as np, os, sys
sys.dont_write_bytecode=True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from collections import Counter
from physics import e8, tick, labels
W=np.array(tick.tick_matrix()); th=tuple(tick.THETA)
def orbit(r):
    o=[tuple(r)]; v=W@np.array(r)
    while tuple(int(x) for x in v)!=tuple(r): o.append(tuple(int(x) for x in v)); v=W@v
    return o
A=orbit(th); B=orbit(tuple(-x for x in th)); S=set(A)|set(B)
two={tuple(r) for r in e8.ROOTS if any(abs(b)==2 for b in tick.bits(r))}
out=[]
out.append(('ring of theta',len(A),'ring of -theta',len(B),'disjoint',not set(A)&set(B)))
out.append(('roots with a bit of size two',len(two),'equal to the two rings',two==S))
out.append(('each of the 60 has exactly one bit of size two a day',all(sum(1 for b in tick.bits(r) if abs(b)==2)==1 for r in two)))
ok=True
for r in two:
    bs=tick.bits(r); t=[i for i,b in enumerate(bs) if abs(b)==2][0]; v=np.array(r)
    for _ in range(t): v=W@v
    ok&=tuple(int(x) for x in v) in (th,tuple(-x for x in th))
out.append(('at that tick the root is theta or -theta',ok))
simple=[tuple(int(i==k) for i in range(8)) for k in range(8)]
out.append(('simple roots on ring A or B (node numbers, sign)',[(k+1,'+' if s in S else '-') for k,s in enumerate(simple) if s in S or tuple(-x for x in s) in S]))
out.append(('ring A: day sums',dict(Counter(tick.day_sum(x) for x in A)),'ring B',dict(Counter(tick.day_sum(x) for x in B))))
out.append(('tick-frame kinds of the 60',dict(Counter(labels.tick_frame_label(x).kind for x in two))))
out.append(('old-label kinds of the 60',Counter(labels.old_label(x).kind for x in two).most_common()))
out.append(('B is minus A',set(B)=={tuple(-x for x in a) for a in A}))
here=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here,'out.txt'),'w') as f:
    for o in out: f.write(str(o)+'\n'); print(o)
