from B3 import *
import sys
idx=[(a,b) for a in range(8) for b in range(a,8)]
B=np.zeros((64,36))
for n,(a,b) in enumerate(idx):
    if a==b: B[a*8+a,n]=1
    else: B[a*8+b,n]=B[b*8+a,n]=1/np.sqrt(2)
def scan_sym(pair,g,phis,eps):
    Delta=np.exp(-1j*g)-1; out=[]
    for ph in phis:
        z=(1+eps)*np.exp(1j*ph); P=pair.Pi(z); Ps=B.T@P@B
        out.append(np.linalg.svd(np.eye(36)-Delta*(z*Ps-np.eye(36)),compute_uv=False).min())
    return np.array(out)
if __name__=='__main__':
    g=float(sys.argv[1]); K=float(sys.argv[2]); dirn=eval(sys.argv[3]); M=int(sys.argv[4]); sc=float(sys.argv[5])
    d=np.array(dirn,float); d/=np.linalg.norm(d)
    pair=Pair(S4,K/2*d,K/2*d,0,0,M=M)
    epss=(0.02*sc,0.01*sc,0.005*sc); phis=np.linspace(-2*c*K,2*c*K,200)
    res={e:scan_sym(pair,g,phis,e) for e in epss}; s=res[epss[-1]]
    cand=sorted([i for i in range(1,199) if s[i]<s[i-1] and s[i]<=s[i+1]],key=lambda i:s[i])[:5]
    print('SYM sector (identical bosons, equal sharing) g=%.3f K=%.3f dir=%s cK=%.4f'%(g,K,dirn,c*K))
    for i in cand:
        v=[res[e][i] for e in epss]; print('  phi=%+.4f phi/cK=%+.3f sigma %.4f %.4f %.4f ratios %.2f %.2f'%(phis[i],phis[i]/(c*K),*v,v[1]/v[0],v[2]/v[1]))
