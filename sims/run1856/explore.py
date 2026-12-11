from setup import *
L0=RA['labels'][0]
print({k:(v if k not in('y','yp','w') else '..') for k,v in L0.items()})
print(RB['labels'][0])
print(collections.Counter(l['col'] for l in RA['labels']), collections.Counter(l['wk'] for l in RA['labels']))
for ri,o in enumerate(rings):
    g=ring_gains(o);A,B=AB(g)
    print(ri,len(o),Fv[o[0]],A,B,collections.Counter(kindA(i) for i in o), [RA['labels'][i]['col'] for i in o][:6], [RA['labels'][i]['wk'] for i in o][:3])
