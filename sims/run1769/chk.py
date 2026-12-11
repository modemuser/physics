from pairlib import *
print(sp.simplify(K*K+sp.eye(16))==sp.zeros(16,16))
Uc=coeffs(U); tot=sum((Uc[e]*sp.Mul(*[(c[a] if e[a]==0 else s[a]) for a in range(3)]) for e in Uc),sp.zeros(16,16))
print((tot-U).applyfunc(sp.expand)==sp.zeros(16,16))
# compare with sims numerics
sys.path.insert(0,'<local-path>')
import common as C
k=np.array([0.3,-1.1,2.0]); print(abs(num(U,k)-C.U0(k)).max(), abs(num(K,k)-C.Kr).max() if False else abs(np.array(K.tolist(),float)-C.Kr).max())
