"""GUIDE, not a result: model B plus the one EIH term it lacks, put in by hand as a rescaled source strength
m_j -> m_j (1 - 5 m_i / r) (= m_j (1 - 10 u_i(x_j)) at this order). If the ratio returns to the test-mass value,
the whole deficit of model B is that term."""
import sys,numpy as np
from boosted import rhs,precession
gr=6*np.pi/(100*0.91);q=float(sys.argv[1]);m1=1/(1+q);m2=1-m1;nu=m1*m2
f=lambda s,m: rhs(s,m,extra=lambda m,i,j,r: 1-5*m[i]/r)
adv=precession(f,m1,m2)
print(f"q={q:<6} nu={nu:.3f} B+5m1m2 (guide): adv/orbit {adv:.5f} ratio to GR {adv/gr:.4f}",flush=True)
