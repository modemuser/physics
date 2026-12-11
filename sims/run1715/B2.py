from libB import *
import sys, json
def run(Sl,g,ka,kb,M=512,nphi=720,epss=(0.04,0.02,0.01),nu_tot=0.0,top=6,label=''):
    pair=Pair(Sl,ka,kb,nu_tot/2,nu_tot/2,M=M)
    res={}
    for e in epss:
        ph,sm=scan(pair,g,nphi=nphi,eps=e); res[e]=sm
    # candidates: local minima at the finest eps, with ratios
    e0,e1,e2=epss; s0,s1,s2=res[e0],res[e1],res[e2]
    cand=[i for i in range(nphi) if s2[i]<s2[i-1] and s2[i]<=s2[(i+1)%nphi]]
    cand=sorted(cand,key=lambda i:s2[i])[:top]
    # refine around candidate on a finer grid
    out=[]
    for i in cand:
        phs=ph[i]+np.linspace(-2*np.pi/nphi,2*np.pi/nphi,41)
        vals=[]
        for e in epss:
            _,sm=scan(pair,g,phis=phs,eps=e); vals.append(sm)
        j=np.argmin(vals[2]); out.append((float(phs[j]),[float(v[j]) for v in vals]))
    return out
if __name__=='__main__':
    Sl=s1d(); c=1/np.sqrt(2)
    g=float(sys.argv[1]); K=float(sys.argv[2]); share=float(sys.argv[3]) if len(sys.argv)>3 else 0.5
    out=run(Sl,g,np.array([K*share]),np.array([K*(1-share)]))
    print('g',g,'K',K,'share',share,'cK',c*K)
    for p,v in out: print('  phi=%.4f  sigma_min at eps .04/.02/.01 = %.4f %.4f %.4f ratio(.02/.04)=%.2f ratio(.01/.02)=%.2f'%(p,v[0],v[1],v[2],v[1]/v[0],v[2]/v[1]))
