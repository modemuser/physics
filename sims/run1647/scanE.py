import sys, json; sys.path.insert(0,'<local-path>')
from scan import *
def Phi(gam):
    return np.diag([np.exp(1j*gam) if t in f else np.exp(-1j*gam) for t in L])
S1=lambda frac: coin_op(0,np.pi,np.pi,np.pi,frac)
rows=[]
def run(name,Ufun,verbose=True):
    res=scan_item(Ufun)
    anti=max(max(v['anti'] for v in cm.values()) for p,d,cm in res)
    sym=max(max(v['sym'] for v in cm.values()) for p,d,cm in res)
    lam=[(round(p,3),d,{k:(round(v['curl_lam'].real,4),round(v['curl_lam'].imag,4),round(v['resid'],4)) for k,v in cm.items() if abs(v['curl_lam'])>1e-6}) for p,d,cm in res]
    rows.append(dict(name=name,anti=anti,sym=sym,groups=[(round(p,3),d) for p,d,cm in res]))
    if verbose: print(name,"| groups",[(round(p,3),d) for p,d,cm in res],"| max sym %.3f anti %.3f"%(sym,anti), "| curl lam",lam if anti>1e-6 else "")
    return anti,sym
orders=list(itertools.permutations(range(3)))
for gam in [np.pi/4,np.pi/2,np.pi/3]:
    # (a) Phi once per tick, S8 once, moves commute
    run("a: Gall S8 Phi(%.3f)"%gam, lambda k,g=gam: Gall(k)@S1(1.0)@Phi(g))
    # (b) per third: G_j Phi(g/3) S8^(1/3)
    for o in [(0,1,2),(2,1,0),(0,2,1)]:
        def Uf(k,o=o,g=gam):
            M=np.eye(8,dtype=complex)
            for j in o: M=G(j,k)@Phi(g/3)@S1(1/3)@M
            return M
        run("b: thirds G_j Phi(%.3f/3) S^(1/3), order %s"%(gam,o),Uf)
    # (c) per third: Phi^(1/3) only, with S8 once at the end
    for o in [(0,1,2)]:
        def Uf(k,o=o,g=gam):
            M=np.eye(8,dtype=complex)
            for j in o: M=G(j,k)@Phi(g/3)@M
            return Gall(k)@np.eye(8)@S1(1.0)@M if False else S1(1.0)@M
        run("c: S8 after thirds G_j Phi(%.3f/3), order %s"%(gam,o),Uf)
json.dump(rows,open('<local-path>','w'),default=float)
