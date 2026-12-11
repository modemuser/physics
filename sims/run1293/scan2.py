import sys, json
sys.argv=[sys.argv[0]]
exec(open('run.py').read().split("res = {")[0])
from fractions import Fraction
out={}
cfg=[(d,N) for d in (1,2,3,4,5,6) for N in range(1,13) if N+d<=15]
for kind in ('rot','not'):
    for d,N in cfg:
        m,tab=mean_table(d,N,kind)
        out[f'{kind}-d{d}-N{N}']=dict(mean=str(m),n_vals=len(tab),frac_third=str(Fraction(tab.get(Fraction(1,3),0),2**(N+d))))
        print(kind,d,N,m,flush=True)
json.dump(out,open('results_scan2.json','w'),indent=1)
