import json,sys
sys.argv=['x']
exec(open('<local-path>').read().split("# ---- Task 1")[0].split("OUT['b_spectrum']")[0])
from collections import Counter
TR=[(1,0,0),(1,1,0),(1,1,1),(-3,-2,-1)]
trip=lambda r:(r[5],r[6],r[7])
bq=lambda r: ip(r,b)
O={}
for t in TR:
    L=[r for r in roots if trip(r)==t]
    O[str(t)]=dict(hub_c4=dict(sorted(Counter(r[3] for r in L).items())),c6=set(r[5] for r in L).pop(),
      e_b=dict(sorted(Counter(bq(r) for r in L).items())),
      joint_c4_eb=dict(sorted(Counter((r[3],bq(r)) for r in L).items())),
      neg_hub=dict(sorted(Counter(-r[3] for r in L).items())))
# dominant-chamber image of b
v=b; word=[]
while True:
    k=[j for j in range(8) if ip(v,simple[j])<0]
    if not k: break
    j=k[0]; v=refl(simple[j],v); word.append(j+1)
O['dominant_image_of_b_labels']=[ip(v,s) for s in simple]; O['dominant_image_coords']=v; O['n_reflections']=len(word)
# omega4
omega4=(10,15,20,30,24,18,12,6)
O['omega4_labels']=[ip(omega4,s) for s in simple]; O['omega4_norm']=ip(omega4,omega4)
# hub spectrum
O['hub_spectrum_240']=dict(sorted(Counter(r[3] for r in roots).items()))
# the b-labels: e.b = sum_j e_j (b.B_j)
O['b_labels']=[ip(b,s) for s in simple]
# is b a sign/Weyl conjugate of omega4? compare dominant
O['b_conj_omega4']=(v==omega4)
# b = -6*?: express b in omega basis check: b.B4=-6
# does the hub coweight omega4 give three copies >=0 and fourth <=-3 (CRY-216)
# lowest: which W(E8) conjugates? count roots of each copy by e.omega4


def fx(o):
    if isinstance(o,dict): return {str(k):fx(v) for k,v in o.items()}
    if isinstance(o,(list,tuple,set)): return [fx(v) for v in o]
    return o
O=fx(O)
json.dump(O,open('<local-path>','w'),indent=1)
print(json.dumps(O))
