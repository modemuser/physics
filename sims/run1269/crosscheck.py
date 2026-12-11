"""Run 1269 cross-check (floats, said as such): the exact engine of run.py against a plain dense complex simulation of the same box, 12 variants x 5 chords at 8 slots."""
import sys, numpy as np, itertools
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import run as R
def op1(n,q,U):
    M=np.array([[1]],complex)
    for i in reversed(range(n)):  # bit i of index = slot i ; kron order: highest slot first
        M=np.kron(M, U if i==q else np.eye(2))
    return M
def sim(n,mixer,lj,chord_mode,order,chord,rounds):
    D=2**n; x=np.arange(D)
    ph=np.exp(2j*np.pi*R.layer_phases(n)/24)
    lat=np.exp(2j*np.pi*lj*((x>>(n-2))&1)/24)
    Hm=np.array([[1,1],[1,-1]])/np.sqrt(2)
    if mixer=='Hall':
        Mix=np.eye(D)
        for q in range(n): Mix=op1(n,q,Hm)@Mix
    else:
        Mix=np.eye(D,dtype=complex)
        blk=np.array([[1,1j],[1j,1]])/np.sqrt(2) if mixer=='sqiswap' else np.array([[1,1j],[1,-1j]])/np.sqrt(2)
        for k in range(n//2):
            p,q=k,k+n//2; G=np.eye(D,dtype=complex)
            for y in range(D):
                bp,bq=(y>>p)&1,(y>>q)&1
                if bp!=bq:
                    y01 = y if bp==0 else y^(1<<p)^(1<<q)   # p=0,q=1
                    y10 = y01^(1<<p)^(1<<q)
                    G[y01,y01]=blk[0,0];G[y01,y10]=blk[0,1];G[y10,y01]=blk[1,0];G[y10,y10]=blk[1,1]
            Mix=G@Mix
    L=Mix@np.diag(ph)
    v=np.zeros(D,complex);v[0]=1
    for r in range(rounds):
        m=chord if (chord_mode=='every' or r==0) else 0
        X=np.zeros((D,D));X[x^m,x]=1
        if order=='layer_first': v=lat*(L@(X@(L@v)))
        else: v=L@(lat*(L@(X@v)))
    return abs(v)**2
mx=0
for mixer in ['Hall','sqiswap','HSd']:
  for cm in ['every','once']:
    for o in ['layer_first','input_first']:
      box=R.make_box(8,mixer,3,cm,o)
      for chord in [0,1,0b10001000,0b01010111,255]:
        w=R.render(8,chord,3,box); Q,k=w.probs(); p=(Q.astype(float)@R.ZC).real/2**k
        mx=max(mx,np.max(abs(p-sim(8,mixer,3,cm,o,chord,3))))
print('max diff exact engine vs dense float', mx)
