import sys, json, os; sys.path.insert(0,'<local-path>')
from t19 import *
def analyse2(m,k0,qE,N=512,s=8.0,T=1024):
    psi=make_packet(N,N/4.0,k0,s,m); mx=np.full(N,m)
    ks=4*np.pi*np.fft.fftfreq(N,1.0/N)/N
    win=np.where((abs(ks)>0.3)&(abs(ks)<1.2))[0]
    ser=np.zeros((T,2,64,len(win)),complex)
    for t in range(T):
        b=bil(psi); bt=np.fft.fft(b,axis=1)/N
        ser[t,0]=(Pp@bt)[:,win]; ser[t,1]=(Pm@bt)[:,win]
        psi=tickg(psi,mx,-0.5*qE*t)
    S=(np.abs(np.fft.fft(ser,axis=0))**2).sum((1,2))     # (T,K)
    om=2*np.pi*np.fft.fftfreq(T,1.0)
    tot=S.sum(); res={}
    ratio=np.abs(om)[:,None]/(np.abs(ks[win])[None,:]/2)
    for lo,hi in ((0.0,0.05),(0.05,0.8),(0.8,0.9),(0.9,0.97),(0.97,1.03),(1.03,1.5),(1.5,100)):
        res['%g-%g'%(lo,hi)]=float(S[(ratio>=lo)&(ratio<hi)].sum()/tot)
    # exclude omega=0 bin dominated by DC: also fraction of the weight with |omega| > 0.03
    return dict(m=m,k0=k0,qE=qE,T=T,tot=float(tot),ratio_hist=res,kfinal=k0+qE*T)
if __name__=='__main__':
    m=float(sys.argv[1]); k0=float(sys.argv[2]); qE=float(sys.argv[3])
    r=analyse2(m,k0,qE); print(json.dumps(r),flush=True)
