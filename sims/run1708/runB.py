import sys; sys.path.insert(0,'<local-path>')
from search import *
which=sys.argv[1]
d=4
qs=[np.pi*np.array(q,float) for q in itertools.product([0,1],repeat=d)]
u0=chirality0_u(0)
if which=='W':   Uf,S=tick_gen(Wax(0.5),8,u0); Rs=hyperoct(4)
elif which=='C2R':
    Uf,S=tick_gen(C2R(),8,np.eye(8)[0])
    # S5 acting on the 4D frame: R = s^T P s ; plus signs (-1)
    Rs=[]
    for p in itertools.permutations(range(5)):
        P=np.eye(5)[list(p)]; R=s5.T@P@s5; Rs.append(R); Rs.append(-R)
else: raise SystemExit
out=scan(Uf,d,which,qs,nk=4,Rs=Rs)
json.dump(out,open('<local-path>'%which,'w'),indent=1,default=float)
for k,v in out.items():
    if k not in('sample_twists',): print(k,':',v if k not in('real_J_sq_minus1','antiunit_sq_minus1') else (len(v),v[:6]))
