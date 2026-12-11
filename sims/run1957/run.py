# Run 1957. Machine side for the day sums; E12's four links as a lattice. How many of the four links does a root's frame occupy?
import os, sys
sys.dont_write_bytecode=True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'))
from collections import Counter, defaultdict
from physics import e8, tick, labels, frame
rows=defaultdict(Counter); tot=Counter(); which=defaultdict(Counter)
for r in e8.ROOTS:
    fr=frame.frame(r); nz=sum(1 for x in fr if x!=0); lab=labels.old_label(r); tf=labels.tick_frame_label(r)
    rows[nz][(lab.kind,sum(fr),frame.kind_of_frame(fr))]+=1; tot[nz]+=1
    which[nz][tuple(i for i,x in enumerate(fr) if x==0)]+=1
    rows[('tick',nz)][tf.kind]+=1
out=[('roots by number of links occupied',dict(sorted(tot.items())))]
for nz in (0,2,3,4):
    out.append((nz,'links: old labels (kind, own time T, reading)',sorted(rows[nz].items(),key=lambda kv:(str(kv[0][0]),kv[0][1]))))
    out.append((nz,'links: empty link positions',dict(which[nz])))
    out.append((nz,'links: tick-frame kinds',dict(rows[('tick',nz)])))
here=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here,'out.txt'),'w') as f:
    for o in out: f.write(str(o)+'\n')
for o in out:
    if 'empty' in str(o[1]) or 'tick-frame' in str(o[1]) or o[0]=='roots by number of links occupied': print(o)
