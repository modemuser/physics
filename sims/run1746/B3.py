# run 1746 B(iii): the static two-body field of the working rules (psi = 1 + sum M_a/(2 rho_a), harmonic) read on the four links; the pair counts P_ij = psi_i psi_j,
# link amplitude psi_i = psi(x + l s_i) (reading R1: value at the link's far place), s_i = eps_i/2; reading R2: link amplitude = psi + l s_i.grad psi - only the gradient part is the link's own.
import numpy as np, json, os
HERE=os.path.dirname(os.path.abspath(__file__))
EPSV=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float); S=EPSV/2
pairs=[(i,j) for i in range(4) for j in range(i+1,4)]; sym=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
M=np.zeros((6,6))
for r,(i,j) in enumerate(pairs):
    for c,(a,b) in enumerate(sym): M[r,c]=S[i,a]*S[j,b] if a==b else S[i,a]*S[j,b]+S[i,b]*S[j,a]
Minv=np.linalg.inv(M)
def hmat(P):
    x=Minv@P; h=np.zeros((3,3))
    for c,(a,b) in enumerate(sym): h[a,b]=h[b,a]=x[c]
    return h
B1=np.array([-1.,0,0]); B2=np.array([1.,0,0]); Mm=1.0
def d(x,b): return Mm/(2*np.linalg.norm(x-b))
def grad(x,b): r=x-b; return -Mm*r/(2*np.linalg.norm(r)**3)
def hess(x,b): r=x-b; n=np.linalg.norm(r); return -Mm/2*(np.eye(3)/n**3-3*np.outer(r,r)/n**5)
def Cross(x,l,reading):
    # links amplitudes of field1 and field2 (delta parts) at link places; bilinear cross term C_ij=d1_i d2_j + d2_i d1_j (order M1 M2)
    d1=np.array([d(x+l*S[i],B1) for i in range(4)]); d2=np.array([d(x+l*S[i],B2) for i in range(4)])
    if reading=='R2':
        d1=np.array([d(x,B1)*0+ (l*S[i]@grad(x,B1)) for i in range(4)]); d2=np.array([(l*S[i]@grad(x,B2)) for i in range(4)])
    return np.array([d1[i]*d2[j]+d2[i]*d1[j] for (i,j) in pairs])
def tl(h): return h-np.trace(h)/3*np.eye(3)
rng=np.random.default_rng(1)
pts=[]
while len(pts)<12:
    x=rng.normal(size=3)*2.0
    if min(np.linalg.norm(x-B1),np.linalg.norm(x-B2))>1.3: pts.append(x)
out=[]
for reading in ('R1','R2'):
    ls=np.array([0.01,0.02,0.03,0.04,0.05,0.06])
    A=[];Bv=[];Xs=[];Ys=[];per=[]
    for x in pts:
        H=np.array([hmat(Cross(x,l,reading)) for l in ls])    # (nl,3,3)
        # polynomial in l: orders 0..5
        V=np.vander(ls,6,increasing=True); coef=np.linalg.solve(V,H.reshape(len(ls),9)).reshape(6,3,3)
        h2=tl(coef[2]); 
        g1=grad(x,B1); g2=grad(x,B2); X=tl(np.outer(g1,g2)+np.outer(g2,g1))
        Y=d(x,B1)*hess(x,B2)+d(x,B2)*hess(x,B1)
        # A1 content at orders l^0,l^1,l^2 and T2/E? just norms
        per.append(dict(l0=float(np.linalg.norm(coef[0])),l1=float(np.linalg.norm(coef[1])),l2_tl=float(np.linalg.norm(h2)),l2_trace=float(abs(np.trace(coef[2])))))
        Xs.append(X.reshape(9)); Ys.append(Y.reshape(9)); A.append(h2.reshape(9))
    Xs=np.array(Xs).reshape(-1); Ys=np.array(Ys).reshape(-1); A=np.array(A).reshape(-1)
    Mfit=np.stack([Xs,Ys],1); sol,res,_,_=np.linalg.lstsq(Mfit,A,rcond=None)
    resid=np.linalg.norm(Mfit@sol-A)/np.linalg.norm(A)
    # fit with only X
    s1=(Xs@A)/(Xs@Xs); r1=np.linalg.norm(s1*Xs-A)/np.linalg.norm(A)
    # per point correlation
    print('%s: l^2 traceless part = alpha X + beta Y, X=d_a d1 d_b d2+sym (traceless), Y=d1 dd d2+d2 dd d1: alpha=%.4f beta=%.4f rel.resid=%.2e ; X only: alpha=%.4f rel.resid=%.3f'%(reading,sol[0],sol[1],resid,s1,r1))
    print('   sizes (point 0): order l^0 %.3e, l^1 %.3e, l^2 traceless %.3e, l^2 trace %.3e'%(per[0]['l0'],per[0]['l1'],per[0]['l2_tl'],per[0]['l2_trace']))
    out.append(dict(reading=reading,alpha=float(sol[0]),beta=float(sol[1]),resid=float(resid),alpha_X_only=float(s1),resid_X_only=float(r1)))
    # A1 : T2 : E content of the l^2 tensor, and of Newtonian stress X: compute cube-group shares for the traceless part
    def shares(hs):
        # hs list of 3x3 traceless; E = diag part, T2 = offdiag
        e=sum(np.sum(np.diag(h)**2) for h in hs); t=sum(2*(h[0,1]**2+h[0,2]**2+h[1,2]**2) for h in hs); return e/(e+t)
    Hs=[tl(np.linalg.solve(np.vander(ls,6,increasing=True),np.array([hmat(Cross(x,l,reading)) for l in ls]).reshape(len(ls),9)).reshape(6,3,3)[2]) for x in pts]
    Xl=[tl(np.outer(grad(x,B1),grad(x,B2))+np.outer(grad(x,B2),grad(x,B1))) for x in pts]
    print('   E share of traceless l^2 part: %.3f ; of Newtonian-stress tensor X: %.3f'%(shares(Hs),shares(Xl)))
json.dump(out,open(os.path.join(HERE,'B3.json'),'w'))
