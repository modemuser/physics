import sys; sys.path.insert(0,'sims/run1614')
from run import *
C,T,cp,B = pocket(13,8); Bm=Matrix.hstack(*B); GV=Bm.T*C*Bm
E8b=Matrix.eye(13)[:,:8]; C88=C[:8,:8]
projE=E8b*C88.inv()*(E8b.T*C*Bm); projM=Bm-projE
M = Matrix.hstack(*nullints(C[:8,:]))
# complement of span(projM) in M4
orth = (projM.T*C*M).nullspace()
u = M*orth[0]; u = u*sp.ilcm(*[sp.fraction(e)[1] for e in u])
print("complement line in M4:", list(u), "norm", (u.T*C*u)[0])
w1=Matrix([0,-1,0,0,1,0,-1,0,1,0,-1,0,1])
Cw=C[:8,:8].inv()*(C[:8,:]*w1); pw=w1-E8b*Cw
print("M-projection of (x+1) vector:", list(pw), "parallel to complement?", Matrix.hstack(pw,u).rank())
# is V's M-part sublattice's 4 vectors: Gram sig
print("V_M Gram eigen sig", sig_num(projM.T*C*projM))
