import sys; sys.path.insert(0,'<local-path>')
from scanE import Phi,S1
from scan import *
import scipy.optimize as so, json
def spec(U): return np.angle(np.linalg.eigvals(U))
def dist(a,b):
    A=np.exp(1j*a); B=np.exp(1j*b); C=np.abs(A[:,None]-B[None,:]); r,c=so.linear_sum_assignment(C); return C[r,c].max()
n=np.array([1,1,1])/np.sqrt(3); res={}
def Ub(g,o=(0,1,2)):
    def U(k):
        M=np.eye(8,dtype=complex)
        for j in o: M=G(j,k)@Phi(g/3)@S1(1/3)@M
        return M
    return U
for name,mk in [("old Gall S8",lambda k:Gall(k)@S8),("C: S^(1/3) per third",variantC(S1(1/3),(0,1,2))),("b: Phi(pi/4) thirds",Ub(np.pi/4)),("a: Gall S8 Phi(pi/4)",lambda k:Gall(k)@S8@Phi(np.pi/4))]:
    print(name)
    for kmag in [0.4,0.2,0.1]:
        k=kmag*n; d=dist(spec(mk(k)),spec(mk(-k)))
        # moving-band frequency along k and -k
        def moving(U):
            ph=spec(U); 
            # largest |phase| not at pi/0 flat: pick eigenvalue with max |angle| below 3
            return sorted(np.round(ph,6))
        print("  k=%.1f  spectral dist U(k),U(-k): %.3e   spectrum(k)=%s"%(kmag,d,moving(mk(k))))
        res[name+" k=%.1f"%kmag]=float(d)
json.dump(res,open('<local-path>','w'))
