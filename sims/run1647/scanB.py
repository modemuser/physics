import sys, json; sys.path.insert(0,'<local-path>')
from scan import *
rows=[]
def Cpair(j,al,be): return Hs[j]@np.diag([1]*8)@Hs[j]*0 + (Hs[j]@pairdiag(j,al,be)@Hs[j])
def pairdiag(j,al,be):
    # on pair (t, F_j t): in Walsh-like basis of H_j: first (sum) gets e^{i al}, second (difference) e^{i be}.
    # H_j diagonalised: H_j basis vector for index pair is determined by sign t_j: plus->sum, minus->diff
    return np.diag([np.exp(1j*al) if t[j]==1 else np.exp(1j*be) for t in L])
for al,be in [(0,np.pi),(0,np.pi/2),(0,np.pi/3),(0.3,1.1),(np.pi/2,-np.pi/2),(0.7,-0.2)]:
    for o in itertools.permutations(range(3)):
        def U(k,o=o,al=al,be=be):
            M=np.eye(8,dtype=complex)
            for j in o: M=G(j,k)@Hs[j]@pairdiag(j,al,be)@Hs[j]@M
            return M
        # commutation check of thirds
        res=scan_item(U)
        anti=max(max(v['anti'] for v in cm.values()) for p,d,cm in res)
        sym=max(max(v['sym'] for v in cm.values()) for p,d,cm in res)
        rows.append(dict(al=al,be=be,order=o,anti=anti,sym=sym,groups=[(round(p,3),d) for p,d,cm in res]))
# do the thirds commute pairwise, and does order matter at finite k?
k=np.array([0.7,-0.4,1.1]);al,be=0.3,1.1
Ms=[G(j,k)@Hs[j]@pairdiag(j,al,be)@Hs[j] for j in range(3)]
print("pair-coin thirds commutators:",[np.abs(Ms[i]@Ms[j]-Ms[j]@Ms[i]).max() for i in range(3) for j in range(i+1,3)])
print(len(rows),"pair-coin variants; max anti",max(r['anti'] for r in rows),"; max sym",max(r['sym'] for r in rows))
for r in rows[:6]: print(r)
# order dependence for variant C (Grover split in thirds) at finite k and small k : eigenphase differences
def Cvar(order,frac=1/3):
    c=coin_op(0,np.pi,np.pi,np.pi,frac)
    return variantC(c,order)
for kmag in [0.2,0.1,0.05]:
    n=np.array([0.5,0.3,0.8]);n/=np.linalg.norm(n); k=kmag*n
    pa=np.sort(np.angle(np.linalg.eigvals(Cvar((0,1,2))(k)))); pb=np.sort(np.angle(np.linalg.eigvals(Cvar((2,1,0))(k))))
    p0=np.sort(np.angle(np.linalg.eigvals(Gall(k)@S8)))
    print("kmag",kmag,"max|phase(xyz)-phase(zyx)|=%.3e"%np.abs(pa-pb).max()," max|phase(xyz)-old tick|=%.3e"%np.abs(pa-p0).max())
    print("   phases xyz",np.round(pa,5))
