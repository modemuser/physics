import numpy as np, itertools, json
exec(open('<local-path>').read().split("res={}")[0])
pairs=list(itertools.combinations(range(4),2))
# pair states e_i (x) e_j + e_j (x) e_i (forward links i,j arriving at the same place), normalised
def pstate(i,j):
    vv=np.zeros((8,8)); vv[i,j]=1; vv[j,i]=1; return (vv/np.sqrt(2)).reshape(64)
PS=np.array([pstate(i,j) for i,j in pairs]).T   # 64 x 6
def bandproj(k):
    w,V=np.linalg.eig(U(k)); Vi=np.linalg.inv(V)
    fro=[i for i in range(8) if abs(w[i]-1)<1e-7 or abs(w[i]+1)<1e-7]
    mov=[i for i in range(8) if i not in fro]
    Pf=V[:,fro]@Vi[fro,:]; Pm=V[:,mov]@Vi[mov,:]
    return Pm,Pf,w
# irreps projectors in the pair basis (i<j ordering as part12): sums/ diffs: A1=(1..1)/sqrt6, E, T2 from opposite pair differences
opp=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
ix={p:n for n,p in enumerate(pairs)}
A1=np.ones(6)/np.sqrt(6)
Eb=[];T2b=[]
for a,(p,q_) in enumerate(opp):
    vv=np.zeros(6); vv[ix[p]]=1; vv[ix[q_]]=-1; T2b.append(vv/np.sqrt(2))
sums=[]
for p,q_ in opp:
    vv=np.zeros(6); vv[ix[p]]=1; vv[ix[q_]]=1; sums.append(vv/np.sqrt(2))
# E = sums orthogonal to A1
S3=np.array(sums); sm=S3.sum(0)/np.sqrt(3)  # = A1
E1=(S3[0]-S3[1])/np.sqrt(2); E2=(S3[0]+S3[1]-2*S3[2])/np.sqrt(6)
Q={'A1':np.array([A1]),'E':np.array([E1,E2]),'T2':np.array(T2b)}
N=20; ax=np.linspace(0,4*np.pi,N,endpoint=False)
Kvec=[np.zeros(3),0.4*np.array([0,0,1.]),0.4*np.array([1,1,1.])/np.sqrt(3)]
res={}
for K in Kvec:
    acc={c:np.zeros((6,6),complex) for c in ('mm','mf','fm','ff')}; cnt=0
    emin=1e9; 
    for x in ax:
        for y in ax:
            for z in ax:
                qq=np.array([x,y,z])
                k1=K/2+qq; k2=K/2-qq
                Pm1,Pf1,_=bandproj(k1); Pm2,Pf2,_=bandproj(k2)
                for c,(A,B) in {'mm':(Pm1,Pm2),'mf':(Pm1,Pf2),'fm':(Pf1,Pm2),'ff':(Pf1,Pf2)}.items():
                    acc[c]+=PS.conj().T@np.kron(A,B)@PS
                cnt+=1
    tot=sum(acc.values())/cnt
    out={'norm_check_diag':np.round(np.diag(tot).real,4).tolist()}
    for c in acc:
        W=acc[c]/cnt
        out[c]={n:float(np.trace(Qn@W@Qn.T).real/len(Qn)) for n,Qn in Q.items()}
    res[str(np.round(K,3).tolist())]=out; print(np.round(K,3),out)
json.dump(res,open('<local-path>','w'),indent=1)
