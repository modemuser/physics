import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from scipy.optimize import brentq
def matrix(mx):
    N=len(mx); D=16*N; Mx=np.zeros((D,D),complex)
    for j in range(D):
        psi=np.zeros((16,N),complex); psi[j//N,j%N]=1
        Mx[:,j]=tick16(psi,mx).reshape(-1)
    return Mx
def dirac_levels(m0,d,c=0.5):
    f=lambda w,n: w*d/c-np.arccos(w/m0)-n*np.pi
    lv=[]
    for n in range(-3,6):
        try:
            if f(-m0*(1-1e-12),n)*f(m0*(1-1e-12),n)<0: lv.append(brentq(f,-m0*(1-1e-12),m0*(1-1e-12),args=(n,)))
        except Exception: pass
    return sorted(lv)
def cavity(m0,d,Nc=100):
    N=2*Nc; mx=np.full(N,m0); a=N//2-int(d); b=a+2*int(d); mx[a:b]=0.0   # slab width d cubes (2d grid)
    M=matrix(mx); ev,vec=np.linalg.eig(M)
    ph=np.angle(ev); E=-ph
    w=(abs(vec.reshape(16,N,-1))**2).sum(0)  # (N,nev)
    inslab=w[a:b].sum(0)
    sel=[i for i in range(len(E)) if abs(E[i])<m0-1e-4 and abs(E[i])>1e-5]
    return E,inslab,sel,w,a,b
if __name__=='__main__':
    out={}
    for m0,d in ((0.3,6),(0.3,12),(0.15,12)):
        E,ins,sel,w,a,b=cavity(m0,d,Nc=80)
        lv=dirac_levels(m0,d)
        got=sorted([(E[i],ins[i]) for i in sel])
        print('m0',m0,'d',d,'Dirac levels',np.round(lv,5)); 
        print('  lattice in-gap (|E|<m0, nonzero), E and slab weight:',[(round(e,5),round(x,3)) for e,x in got][:40],flush=True)
        n0=sum(1 for i in range(len(E)) if abs(E[i])<1e-5)
        print('  number at E=0 (flat/static):',n0,' number with |E|=m0 within 1e-5:',sum(1 for e in E if abs(abs(e)-m0)<1e-5))
        out[f'{m0}_{d}']=dict(dirac=lv,lattice=[(float(e),float(x)) for e,x in got])
    json.dump(out,open('t9.json','w'))
