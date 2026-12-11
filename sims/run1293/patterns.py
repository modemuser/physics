import sys, json, itertools
sys.argv=[sys.argv[0]]
exec(open('run.py').read().split("res = {")[0])
from fractions import Fraction
out={}
for d in (1,2,3):
    for P in (2,4,6,8,10,12):
        for k in range(0,P+1):
            vals=[]
            for w in itertools.product((0,1),repeat=P):
                if sum(w)!=k: continue
                for h in itertools.product((0,1),repeat=d):
                    p,L=share_on_cycle(h,rot_step(w),w,d); vals.append(p)
            r=Fraction(k,P); pred=(1-r)/(2-r)
            mean=sum(vals)/len(vals)
            out[f'd{d}P{P}k{k}']=dict(r=str(r),pred=str(pred),mean=str(mean),min=str(min(vals)),max=str(max(vals)),n_distinct=len(set(vals)))
            if k==P//2: print(d,P,k,'r=',r,'pred',pred,'mean',mean,'min',min(vals),'max',max(vals),'distinct',len(set(vals)),flush=True)
json.dump(out,open('results_patterns.json','w'),indent=1)
