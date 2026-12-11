"""Run 1314, side check: the wall whose openings are ordinary places (they scatter) instead of handing on.
Sorkin's quantity for squares, two-way and one-way wall; the start has nothing behind the wall."""
import sys, json, itertools
sys.path.insert(0,'sims/run1314')
import numpy as np, run as R
A=R.Y0-8; B=R.Y0+8; C=R.Y0
out={}
for ow in (False,True):
    I={}
    for r in range(1,4):
        for S in itertools.combinations([A,B,C],r):
            I[S],_,_=R.run(0.0,1.0,list(S),oneway=ow)
    kap=I[(A,B,C)]-I[(A,B)]-I[(A,C)]-I[(B,C)]+I[(A,)]+I[(B,)]+I[(C,)]
    out['oneway' if ow else 'twoway']={'max|kappa|/peak':float(abs(kap).max()/I[(A,B,C)].max())}
    print(out)
json.dump(out,open('sims/run1314/results_scatter_wall.json','w'),indent=1)
