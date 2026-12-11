import sys; sys.path.insert(0,'sims/run1614')
from run import *
import json
R = {}
C, T, cp, B = pocket(13, 8)
Bm = Matrix.hstack(*B)
GV = Bm.T*C*Bm
# T on V
TB = T*Bm
Tm = GV.inv()*(Bm.T*C*TB)   # coordinates (T Bm = Bm Tm)
assert Bm*Tm == TB
print("T|V =", Tm.tolist()); R['T_on_V']=Tm.tolist()
print("T^4 = -I:", Tm**4 == -eye(4), " minpoly", sp.factor(Tm.charpoly(x).as_expr()))
print("Tm^T GV Tm == GV:", Tm.T*GV*Tm == GV, " det T|V", Tm.det())
R['GramV']=GV.tolist(); R['detV']=int(GV.det())
# rational canonical form: cyclic vector
for k in range(4):
    e = eye(4)[:,k]
    K = Matrix.hstack(e, Tm*e, Tm**2*e, Tm**3*e)
    if K.det()!=0:
        print("cyclic vector e%d, det of Krylov %s" % (k+1, K.det())); 
        print(" companion check:", (K.inv()*Tm*K).tolist()); R['cyclic_vector']=k+1; R['krylov_det']=int(K.det()); break
# Z[zeta8] module: Krylov index 
# Invariant real planes over Q(sqrt2)
s2 = sp.sqrt(2)
for sign, name in ((1,'pi/4 plane (T^2 - sqrt2 T + 1 = 0)'), (-1,'3pi/4 plane (T^2 + sqrt2 T + 1 = 0)')):
    Kmat = Tm**2 - sign*s2*Tm + eye(4)
    ns = Kmat.nullspace()   # complex eigen? Kmat is real; kernel of T^2-sqrt2T+1 is 2-dim real
    # that's the plane where T^2 = sqrt2 T - 1, i.e. eigenvalue cos+-... 
    P = Matrix.hstack(*ns).applyfunc(sp.simplify)
    GP = (P.T*GV*P).applyfunc(sp.simplify)
    print(name, "plane dim", P.shape[1], " Gram", GP.tolist(), "det", sp.simplify(GP.det()))
    R[name]={'dim':P.shape[1],'gram':str(GP.tolist())}
# orthogonality of the two planes
Pa = Matrix.hstack(*(Tm**2 - s2*Tm + eye(4)).nullspace()); Pb = Matrix.hstack(*(Tm**2 + s2*Tm + eye(4)).nullspace())
print("planes orthogonal:", (Pa.T*GV*Pb).applyfunc(sp.simplify)==zeros(2,2))
# Pa pairs: T acts as rotation by pi/4: check trace of T on plane a
print("trace of T on V:", Tm.trace(), " expect 0 (sum of e^{i pi k/4}, k odd)")
# do the planes have real angles? T-eigenvalues numeric
import numpy as np
print("eigs T|V:", np.round(np.linalg.eigvals(np.array(Tm.tolist(),dtype=float)),6))

# ---- relation to E8-perp ----
print("(Cv)_6 on V:", list((C[5,:]*Bm)), "support nodes:", [i+1 for i in range(13) if any(Bm[i,j]!=0 for j in range(4))])
# V ∩ (D5 + A7) decomposition
Td5 = None
# projections of null links
M4 = nullints(C[:8,:]); Mm = Matrix.hstack(*M4)
import itertools
exec(open('sims/run1614/part3.py').read().split("for N in (12, 13):")[0].split("import itertools")[1]) if False else None
links = [[-4,-6,-8,-12,-10,-8,-6,-4,-2,-1,-2,-2,-1],[-4,-6,-8,-12,-10,-8,-6,-4,-2,-1,-1,-2,-1],[-2,-3,-4,-6,-5,-4,-3,-2,-1,-1,-1,-1,-1],[-2,-3,-4,-6,-5,-4,-3,-2,-1,-1,-1,-1,0],[-2,-3,-4,-6,-5,-4,-3,-2,-1,0,0,0,0]]
L = Matrix(links).T
proj = Bm*GV.inv()*(Bm.T*C*L)
print("V-projections of null links (coords in V basis):", (GV.inv()*(Bm.T*C*L)).tolist())
Gp = (proj.T*C*proj); print("Gram of V-projections of links:", Gp.tolist(), "rank", Gp.rank())
print("sum of 5 projections =", list(GV.inv()*(Bm.T*C*sum((L[:,j] for j in range(5)), zeros(13,1)))))
R['links_V_proj_gram']=Gp.tolist()
# orbit of null link under T: growth
v = L[:,0]
for k in range(1,9):
    v = T*v
    print(k, "max|coord|", max(abs(e) for e in v), " V-component stays", end="; ")
print()
# decomposition of Q^13 and whether M4 meets the Salem/(x+1) parts: cp = (x+1)*Phi8*Salem
W1 = (T+eye(13)).nullspace()
Sal = sp.Poly(x**8-x**5-x**4-x**3+1,x)
A = zeros(13,13)
for c,k in zip(Sal.all_coeffs()[::-1], range(9)): A += c*T**k
W2 = A.nullspace()
print("dims: (x+1):",len(W1)," Salem:",len(W2))
# signature of Salem part and (x+1) part
W1m = Matrix.hstack(*W1); W2m = Matrix.hstack(*W2)
print("(x+1) Gram", (W1m.T*C*W1m).tolist(), " Salem sig", sig_num(W2m.T*C*W2m), "det",(W2m.T*C*W2m).det())
print("W1 vector:", list(W1m[:,0]))
R['xplus1']=list(W1m[:,0]); R['salem_sig']=sig_num(W2m.T*C*W2m)
# does V ∩ M4 =0 and is M4 ∩ ... the E8-perp relation: M4 vectors' Phi8 components
json.dump(R, open('sims/run1614/part4.json','w'), default=str, indent=1)
