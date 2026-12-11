"""Scan the source-strength factor: body i feels source j with strength m_j (1 - c u_i(x_j)), u_i = m_i/(2r),
on top of run2125's boosted (Doppler-link) rule. Equal masses."""
import sys,numpy as np
sys.path.insert(0,'../run2125');from boosted import rhs,precession
gr=6*np.pi/(100*0.91);c=float(sys.argv[1]);q=float(sys.argv[2]) if len(sys.argv)>2 else 1.0
m1=1/(1+q);m2=1-m1
f=lambda s,m: rhs(s,m,extra=lambda m,i,j,r: 1-c*m[i]/(2*r))
print(f"c={c:<5} q={q}: ratio to GR {precession(f,m1,m2)/gr:.4f}",flush=True)
