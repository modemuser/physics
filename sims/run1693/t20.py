import sys; sys.path.insert(0,'<local-path>')
import re
src=open('<local-path>').read()
pre=src.split("# ---------- dimension facts ----------")[0]
exec(pre)
sp=np.zeros((5,4))
for a in range(4):
    e=np.zeros(4); e[a]=1e-4
    sp[:,a]=np.angle(np.diag(A_perm(e)))/1e-4
print("link vectors s' of the permutation tick (A = diag e^{i k.s'_i}):"); print(np.round(sp,4))
print('Gram s s^T:'); print(np.round(sp@sp.T,4)); print("sum s's'^T:"); print(np.round(sp.T@sp,4)); print('sum s_i',np.round(sp.sum(0),4))
