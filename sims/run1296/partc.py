import numpy as np, json, sys, time
from lib import Net, U
rng=np.random.default_rng(12961)
def merge(L,SH,P,B=200,laps=1000):
    net=Net(L,SH,P); n=3*L
    a=[rng.integers(0,2**63,B,dtype=np.uint64)&net.mask for _ in range(3)]
    # warm up 3 laps of the ring (so the start is not literally random wires)
    for _ in range(3): a=list(net.F(*a))
    ks=rng.integers(0,P,B); bs=rng.integers(0,n,B)
    Af=[None]*3
    # flips at offset k: advance each by k ticks (grouped), flip, finish lap
    A=[np.zeros(B,dtype=U) for _ in range(3)]; Bf=[np.zeros(B,dtype=U) for _ in range(3)]
    for k in range(P):
        sel=np.where(ks==k)[0]
        if len(sel)==0: continue
        x=[v[sel].copy() for v in a]
        for j in range(k): x,_=net.step(*x,j==0)
        f=[v.copy() for v in x]; b=bs[sel]
        for sl in range(3):
            m=(b//L)==sl; f[sl][m]^=(U(1)<<(b[m]%L).astype(U))
        tdiff=np.zeros(len(sel),dtype=np.int64)
        for j in range(k,P):
            x,ta=net.step(*x,j==0); f,tb=net.step(*f,j==0)
        for sl in range(3): A[sl][sel]=x[sl]; Bf[sl][sel]=f[sl]
    tm=-np.ones(B,dtype=np.int64)
    e=(A[0]==Bf[0])&(A[1]==Bf[1])&(A[2]==Bf[2]); tm[e]=0
    for lap in range(1,laps+1):
        A=list(net.F(*A)); Bf=list(net.F(*Bf))
        e=(A[0]==Bf[0])&(A[1]==Bf[1])&(A[2]==Bf[2]); tm[e&(tm<0)]=lap
        if (tm>=0).all(): break
    m=tm>=0
    return {'L':L,'SH':SH,'P':P,'flips':B,'laps_cap':laps,'frac_merged':float(m.mean()),'merged_at_first_wall_after_flip':float((tm==0).mean()),
            'frac_merged_by_10_laps':float(((tm>=0)&(tm<=10)).mean()),'frac_merged_by_100_laps':float(((tm>=0)&(tm<=100)).mean()),
            'median_merge_laps_among_merged':float(np.median(tm[m])) if m.any() else None}
if __name__=='__main__':
    out=[]
    for SH in ([-1,1,-1],[0,1,-1]):
        for L in [8,16,32,64]:
            for P in sorted({L//2,L,2*L,4*L,L+1}):
                laps=1000 if P<=2*L else 400
                d=merge(L,SH,P,laps=laps); out.append(d); print(json.dumps(d),flush=True)
                json.dump(out,open('partc.json','w'),indent=1)
    for L in [7,15,31]:
        for P in [L,2*L,4*L]:
            d=merge(L,[-1,1,-1],P,laps=1000); out.append(d); print(json.dumps(d),flush=True)
            json.dump(out,open('partc.json','w'),indent=1)
