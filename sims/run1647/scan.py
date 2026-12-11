import sys, json; sys.path.insert(0,'<local-path>')
from analysis import *
np.set_printoptions(precision=4,suppress=True,linewidth=160)
Js_Jd = None
def coin_op(al,be,gs,gd,frac=1.0):
    Rm=np.zeros((8,8)); 
    # basis change: u0,u1, Js (3), Jd (3)
    T=np.eye(8,dtype=complex)
    for a in range(3):
        T[2+a,2+a]=1/np.sqrt(2); T[2+a,5+a]=1/np.sqrt(2)
        T[5+a,2+a]=1/np.sqrt(2); T[5+a,5+a]=-1/np.sqrt(2)
    ph=np.array([al,be,gs,gs,gs,gd,gd,gd])*frac
    D=np.diag(np.exp(1j*ph))
    return Q@T@D@T.conj().T@Q.T   # (J_s=(Jf+Jb)/sqrt2: T rows)
def variantC(coin, order):
    def U(k):
        M=np.eye(8,dtype=complex)
        for j in order:           # first applied = order[0]
            M = G(j,k)@coin@M
        return M
    return U
def scan_item(Ufun):
    U0,out=effective(Ufun); res=[]
    for p,V,B in out:
        q=Jblock(V,B); cm=curl_measure(q)
        res.append((p,V.shape[1],cm))
    return res
if __name__=="__main__":
    # check: S8 coin
    c8=coin_op(0,np.pi,np.pi,np.pi,1.0); print("coin(0,pi,pi,pi)=S8:",np.abs(c8-S8).max())
    grid=[0,np.pi/2,-np.pi/2,np.pi]
    rows=[]
    for be,gs,gd in itertools.product(grid,grid,grid):
        for order in itertools.permutations(range(3)):
            c3=coin_op(0,be,gs,gd,1/3)
            Uf=variantC(c3,order)
            res=scan_item(Uf)
            anti=max(max(v['anti'] for v in cm.values()) for p,d,cm in res)
            sym=max(max(v['sym'] for v in cm.values()) for p,d,cm in res)
            rows.append(dict(be=float(be),gs=float(gs),gd=float(gd),order=order,anti=anti,sym=sym,
                             groups=[(round(p,3),d) for p,d,cm in res]))
    print(len(rows),"variants; with anti>1e-6:",sum(r['anti']>1e-6 for r in rows),"; with sym>1e-6:",sum(r['sym']>1e-6 for r in rows))
    for r in rows:
        if r['anti']>1e-6: print(r)
    json.dump(rows,open('<local-path>','w'),default=float)
