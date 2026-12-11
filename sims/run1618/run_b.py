import numpy as np, json
rng=np.random.default_rng(3)
s=0.5*np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
D=lambda k,V:np.diag(np.exp(-1j*(V@k)))
C=np.ones((4,4))/2-np.eye(4)
U2=lambda k:D(k,-s)@C@D(k,s)@C
R={}
# direct small-k cone of the two-tick operator
sp=[]
for n in rng.normal(size=(40,3)):
    n/=np.linalg.norm(n); w=np.angle(np.linalg.eigvals(U2(1e-4*n)))/2/1e-4   # per tick
    sp.append(sorted(w))
sp=np.array(sp); R['alt_grover_U2_small_k_per_tick_omega/|k|']={'min':sp.min(0).tolist(),'max':sp.max(0).tolist()}
# full dispersion vs old law cos(2w)?  compare eigenphases with 2w = +-2 arccos(C8) or arccos(Cprod)
err1=err2=0;maxsp=0;
for t in range(300):
    k=rng.uniform(-2*np.pi,2*np.pi,3); ph=np.sort(np.angle(np.linalg.eigvals(U2(k))))
    c=np.prod(np.cos(k/2)); w=np.arccos(c)
    cand1=np.sort(np.angle(np.exp(1j*np.array([2*w,-2*w,0,0]))))
    err1=max(err1,np.abs(np.sort(np.abs(ph))-np.sort(np.abs(cand1))).max())
    # speed bound via fd of each band
    for ph0 in ph:
        g=[]
        for a in range(3):
            e=np.zeros(3);e[a]=1e-6;v=[]
            for sg in(1,-1):
                ww=np.angle(np.linalg.eigvals(U2(k+sg*e)));v.append(ww[np.argmin(abs(np.angle(np.exp(1j*(ww-ph0)))))])
            g.append(-np.angle(np.exp(1j*(v[0]-v[1])))/2e-6/2)
        maxsp=max(maxsp,np.linalg.norm(g))
R['alt_grover_full']={'eigenphase_vs_cosw=prod cos(k/2) (phases 0,0,+-2w) max err':err1,'max band speed per tick sampled':maxsp}
# simplex Grover alternating, d=1..8: M spectrum per tick
tab=[]
for d in range(1,9):
    E=np.eye(d+1)-1/(d+1); u,sv,vt=np.linalg.svd(E); V=E@vt[:d].T; V*=np.sqrt(d/(d+1))/np.linalg.norm(V[0])
    P=np.ones((d+1,d+1))/(d+1); Cg=2*P-np.eye(d+1); sp=[]
    for n in rng.normal(size=(30,d)):
        n/=np.linalg.norm(n);Vn=np.diag(V@n);M=Cg@Vn@Cg-Vn;sp.append(np.sort(np.linalg.eigvalsh(M))/2)
    sp=np.array(sp); absS=np.sqrt(d/(d+1))
    bound=1/np.sqrt(d) if d%2==1 else (d+1)/(d*np.sqrt(d+2))
    tab.append({'d':d,'Grover-alt c':float(sp.max()),'1/sqrt(d+1)':1/np.sqrt(d+1),'spread over n':float(sp.std(0).max()),'bound c_max':float(bound*absS),'ratio Grover/bound':float(sp.max()/(bound*absS))})
R['simplex_grover_alt']=tab
json.dump(R,open('results_b.json','w'),indent=1)
print(json.dumps(R,indent=1))
