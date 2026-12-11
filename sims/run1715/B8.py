from B5 import *
g=float(sys.argv[1]); K=float(sys.argv[2]); dirn=eval(sys.argv[3]); M=int(sys.argv[4])
d=np.array(dirn,float); d/=np.linalg.norm(d)
pair=Pair(S4,K/2*d,K/2*d,0,0,M=M)
sc=K/0.2; epss=(0.01*sc,0.005*sc,0.0025*sc)
phis=np.linspace(-1.3*c*K,-0.7*c*K,121)
res={e:scan_sym(pair,g,phis,e) for e in epss}; s=res[epss[-1]]
i=int(np.argmin(s)); 
# refine parabola
v=[res[e][i] for e in epss]
print('g=%.2f K=%.2f dir=%s: min sigma at phi=%.5f (phi/cK=%.4f)  sigma(eps)=%.4f %.4f %.4f ratios %.2f %.2f  (omega_s(K) on axis = %.5f)'%(g,K,dirn,phis[i],phis[i]/(c*K),*v,v[1]/v[0],v[2]/v[1],c*K))
