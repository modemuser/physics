import sys, math; sys.dont_write_bytecode=True
import numpy as np
from atomlib import *
m=math.pi/4; Mi=1.0
for aB in (4,8,16):
    g=math.pi/aB; S=Setup(128,g,m); r=S.r
    phi=np.exp(-r/aB); phi=phi/np.linalg.norm(phi); phi=phi.astype(complex)
    T=lambda f:S.apply_symbol(S.Eq,f); Tl=lambda f:S.apply_symbol(S.lam/math.tan(m),f)
    eT=lambda f:S.apply_symbol(np.exp(-1j*S.Eq),f)
    V=S.V; U=np.exp(-1j*V)*eT(phi)
    R1=1j*(U-phi)-(T(phi)+V*phi); R2=T(phi)-Tl(phi)
    print(aB, 'R1',np.linalg.norm(R1),'R2',np.linalg.norm(R2),'Tphi',np.linalg.norm(T(phi)),'Vphi',np.linalg.norm(V*phi),'Hphi',np.linalg.norm(T(phi)+V*phi), '<H>', np.vdot(phi,T(phi)+V*phi).real, 'sum check', np.sum(np.abs(phi)**2))
