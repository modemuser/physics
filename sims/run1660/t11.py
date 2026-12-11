import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
def bump(m0,w,k0,N=3072,s=30,start='L'):
    a=N//2; b=a+int(2*w); mx=np.zeros(N); mx[a:b]=m0
    v0=np.zeros(16,complex); 
    if start=='L': v0[:8]=1
    else: v0[8:]=1
    psi=make_packet(N,(N//4)/2.0,k0,s,0.0,v0=v0)
    nrm0=(abs(psi[:8])**2).sum(),(abs(psi[8:])**2).sum()
    T=int(((a-N//4)/2.0)/0.5+w/0.3+ 4*s/0.3+300)
    for t in range(T): psi=tick16(psi,mx)
    d=lambda sl,part:(abs(psi[part,sl])**2).sum()
    left=slice(0,a); right=slice(b,N); inn=slice(a,b)
    return dict(k0=k0,om=k0/2,m0=m0,w=w,L0=float(nrm0[0]),R0=float(nrm0[1]),
        refl_L=float(d(left,slice(0,8))),refl_R=float(d(left,slice(8,16))),tran_L=float(d(right,slice(0,8))),tran_R=float(d(right,slice(8,16))),inside=float((abs(psi[:,inn])**2).sum()))
if __name__=='__main__':
    out=[]
    for m0,w in ((0.25,20.0),):
        for k0 in (0.2,0.4,0.6,0.8,1.2,2.0):
            r=bump(m0,w,k0); out.append(r); print({a:round(b,4) for a,b in r.items()},flush=True)
    r=bump(0.25,20.0,0.8,start='R'); out.append(r); print('start R:',{a:round(b,4) for a,b in r.items()})
    json.dump(out,open('t11.json','w'))
