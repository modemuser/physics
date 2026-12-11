from B5 import *
g=float(sys.argv[1]); K=float(sys.argv[2]); M=int(sys.argv[3])
pair=Pair(S4,np.array([0,0,K/2]),np.array([0,0,K/2]),0,0,M=M)
phis=np.linspace(-0.96*c*K,0.96*c*K,97)
out={}
for eps in (0.004,0.002):
    out[eps]=scan_sym(pair,g,phis,eps)
s=out[0.002]
cand=sorted([i for i in range(1,96) if s[i]<s[i-1] and s[i]<=s[i+1]],key=lambda i:s[i])[:3]
print('g=%.3f K=%.2f gap window (-cK,cK):'%(g,K),[(round(phis[i]/(c*K),3),round(out[0.004][i],4),round(s[i],4),round(s[i]/out[0.004][i],2)) for i in cand],'  (phi/cK, sigma(eps=.004), sigma(.002), ratio)')
