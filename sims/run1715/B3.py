from libB import *
import sys, json, time
S4=frame12(); c=0.5
def window_scan(g,K,dirn,share,M=1024,epss=(0.02,0.01,0.005),win=2.0,nphi=240,nu_tot=0.0,tag=''):
    d=np.asarray(dirn,float); d/=np.linalg.norm(d)
    ka=K*share*d; kb=K*(1-share)*d
    t0=time.time(); pair=Pair(S4,ka,kb,nu_tot/2,nu_tot/2,M=M)
    phis=np.linspace(-win*c*K,win*c*K,nphi)
    res={e:scan(pair,g,phis=phis,eps=e)[1] for e in epss}
    s=res[epss[-1]]
    cand=[i for i in range(1,nphi-1) if s[i]<s[i-1] and s[i]<=s[i+1]]
    cand=sorted(cand,key=lambda i:s[i])[:8]
    out=[]
    for i in cand:
        out.append((float(phis[i]),[float(res[e][i]) for e in epss]))
    return out,pair
if __name__=='__main__':
    g=float(sys.argv[1]); K=float(sys.argv[2]); dirn=eval(sys.argv[3]); share=float(sys.argv[4])
    out,pair=window_scan(g,K,dirn,share)
    print('g=%.3f K=%.3f dir=%s share=%.2f  cK=%.4f  (phase window +-2cK, flat bands at 0 expected)'%(g,K,dirn,share,c*K))
    for p,v in out: print('  phi=%+.4f (phi/cK=%+.3f) sigma(eps .02,.01,.005)=%.4f %.4f %.4f ratios %.2f %.2f'%(p,p/(c*K),v[0],v[1],v[2],v[1]/v[0],v[2]/v[1]))
