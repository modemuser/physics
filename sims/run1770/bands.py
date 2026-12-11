from tick import *
import sys
np.set_printoptions(precision=4,suppress=True,linewidth=170)
def clusters(M,tol=1e-7):
    w,v=np.linalg.eig(M)
    # M normal: use Schur via eigh of hermitian combos for stability
    idx=np.argsort(np.angle(w)); w=w[idx]; v=v[:,idx]
    cl=[]
    for i,x in enumerate(w):
        for c in cl:
            if abs(c[0]-x)<tol: c[1].append(i); break
        else: cl.append([x,[i]])
    return w,v,cl
def projectors(V,tol=1e-6):
    # exact normal projectors via polynomial in V using distinct eigenvalues
    w=np.linalg.eigvals(V)
    ds=[]
    for x in w:
        if all(abs(x-d)>tol for d in ds): ds.append(x)
    P=[]
    for l in ds:
        Pl=np.eye(8,dtype=complex)
        for m in ds:
            if m is not l: Pl=Pl@(V-m*np.eye(8))/(l-m)
        P.append((l,Pl))
    return sorted(P,key=lambda t:np.angle(t[0]))
def table(k,M=None,label=""):
    V=Vs(k) if M is None else M
    print(f"--- {label} k={np.round(k,4)}")
    for l,P in projectors(V):
        d=round(np.trace(P).real)
        r=lambda O:(np.trace(P@O).real/d, np.linalg.norm(O@P-P@O))
        print(f" lam=exp(i*{np.angle(l)/np.pi:+.5f}pi) dim {d} | Rev {r(Rev)[0]:+.3f}({r(Rev)[1]:.1e}) S8 {r(S8)[0]:+.3f}({r(S8)[1]:.1e}) Cas {r(Cas)[0]:.3f}({r(Cas)[1]:.1e})"
              f" | K_xyz(half turns about x,y,z) " + " ".join(f"{r(K[j])[0]:+.2f}({r(K[j])[1]:.0e})" for j in (1,2,0)))
if __name__=="__main__":
    table([0.9,0.5,1.3],label="generic")
    table([0.9,0,0],label="axis x")
    table([0.9,0.9,0],label="face diag xy")
    table([0.9,0.9,0.9],label="body diag")
