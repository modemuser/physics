import numpy as np, json, random, time
from math import log
OUT={}
# E8 Cartan Bourbaki
A8=np.zeros((8,8),dtype=np.int64)
for i in range(8): A8[i,i]=2
for a,b in [(1,3),(3,4),(4,5),(5,6),(6,7),(7,8),(2,4)]:
    A8[a-1,b-1]=A8[b-1,a-1]=-1
b=-np.array([1,0,0,3,0,2,0,1],dtype=np.int64)
print("b.b",b@A8@b,"alpha_j.b",(A8@b).tolist())
assert b@A8@b==30
GM=np.eye(4,dtype=np.int64)-np.ones((4,4),dtype=np.int64)
def pairing_delta(m,j): return -int((GM@m)[j])      # x.delta_j, delta_j=-n_j
def E(m,e,j,sign):
    # sign=+1: E(delta,b);  sign=-1: E(delta,-b)
    xd=pairing_delta(m,j); eb=int(e@A8@b)
    m2=m.copy(); e2=e.copy()
    # x' = x - s (x.b) delta + (x.delta) s b - 15 (x.delta) delta, s=sign
    coef=-sign*eb-15*xd          # multiplies delta = -n_j
    m2[j]-=coef                  # delta=-e_j
    e2=e+sign*xd*b
    return m2,e2
# check inverse and Q invariance, and non-commutation
random.seed(3)
def Q(m,e): return int(m@GM@m)+int(e@A8@e)
for trial in range(5):
    m=np.array([random.randint(-3,3) for _ in range(4)],dtype=np.int64); e=np.array([random.randint(-2,2) for _ in range(8)],dtype=np.int64)
    for j in range(4):
        m1,e1=E(m,e,j,1); assert Q(m1,e1)==Q(m,e)
        m2,e2=E(m1,e1,j,-1); assert (m2==m).all() and (e2==e).all(),"inverse"
print("Eichler: Q invariant, inverse ok")
def words(x0,L,gens=range(4)):
    layer=[x0]; seen={ (tuple(x0[0]),tuple(x0[1])) }
    rows=[]
    allm=[x0]
    rows.append({'L':0,'new':1,'N':1,'maxT':abs(int(x0[0].sum())),'max_mass2':-int(x0[0]@GM@x0[0])})
    for l in range(1,L+1):
        new=[]
        for (m,e) in layer:
            for j in gens:
                for s in (1,-1):
                    m2,e2=E(m,e,j,s)
                    key=(tuple(m2),tuple(e2))
                    if key not in seen:
                        seen.add(key); new.append((m2,e2))
        layer=new
        Ts=[abs(int(m.sum())) for m,_ in new]; M2=[-int(m@GM@m) for m,_ in new]
        rows.append({'L':l,'new':len(new),'N':len(seen),'maxT':max(Ts),'medT':float(np.median(Ts)),'max_mass2':max(M2),'med_mass2':float(np.median(M2)),'wordcount':8*7**(l-1)})
        print(rows[-1],flush=True)
    return rows
starts={'generic':(np.array([2,-1,1,3],dtype=np.int64),np.array([1,0,2,-1,0,1,0,3],dtype=np.int64)),
        'link_n2_plus_root':(np.array([0,1,0,0],dtype=np.int64),np.array([0,0,0,0,0,0,0,1],dtype=np.int64))}
for name,x0 in starts.items():
    print(name,"Q0",Q(*x0)); t0=time.time()
    OUT[name]=words(x0,6 if name=='generic' else 6)
    print("secs",time.time()-t0)
# rapidity of pairwise products: charpoly D1 D2 etc via matrices on 12-dim: build linear map on (m,e) with e in Z^8
def mats(j,sign):
    M=np.zeros((12,12),dtype=object)
    for c in range(12):
        v=np.zeros(12,dtype=np.int64); v[c]=1
        m2,e2=E(v[:4].copy(),v[4:].copy(),j,sign)
        M[:,c]=np.concatenate([m2,e2])
    return M
import sympy as sp
D=[sp.Matrix(mats(j,1).tolist()) for j in range(4)]
x=sp.symbols('x')
for (i,j) in [(0,1),(0,2),(1,3)]:
    cp=sp.factor((D[i]*D[j]).charpoly(x).as_expr()); print("D%dD%d"%(i+1,j+1),cp)
    OUT['charpoly_D%dD%d'%(i+1,j+1)]=str(cp)
# growth of |t| along the word (D1 D2)^k applied to generic start
m,e=starts['generic']; m=m.astype(object); e=e.astype(object); A8=A8.astype(object); b=b.astype(object); GM=GM.astype(object); ts=[]
for k in range(1,9):
    m,e=E(m,e,0,1); m,e=E(m,e,1,1); ts.append((k,abs(int(m.sum())),-int(m@GM@m),int(e@A8@e)))
print("(D1 D2)^k: (k,|t|,mass^2,e8norm2)",ts); OUT['D1D2_powers']=ts
print("ratio of |t| per D1D2:",[ts[i+1][1]/ts[i][1] for i in range(len(ts)-1)])
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
