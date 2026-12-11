exec(open('t3.py').read().split("rows2=")[0])
from scipy.linalg import expm
inv=np.linalg.inv
Pp1=lambda k: Pstep(k,H1[0],H1[1],1)[0]
Pp2=lambda k: Pstep(k,H2[0],H2[1],-1)[0]
z=np.zeros(3)
axis=[np.array([q]*3) for q in (0,.2,.5,-.4)]
M=np.vstack(rows+[eqs(Pp1(k),inv(Pp2(-k))) for k in axis]); Nn=null_space(M,rcond=1e-9); print('null dim',Nn.shape[1])
rng=np.random.default_rng(11)
W=sum(rng.normal()*Nn[:,i].reshape(8,8) for i in range(Nn.shape[1]))
Uu,s,Vh=np.linalg.svd(W); Wo=Uu@Vh; print('singvals of W',np.round(s,4))
Z=np.zeros((8,8)); X=np.block([[Z,Wo],[Wo.T,Z]]); I16=np.eye(16)
def U(k): return np.block([[T1(k),Z],[Z,T2(-k)]])
def PP(k): return np.block([[Pp1(k),Z],[Z,Pp2(-k)]])
print('X^2=1',abs(X@X-I16).max())
for q in (0,.3,.7):
    k=np.array([q]*3)
    print('q',q,'|XUX-U^-1|',abs(X@U(k)@X-inv(U(k))).max(),'|XPX-P^-1|',abs(X@PP(k)@X-inv(PP(k))).max(),'|[P,U]|',abs(PP(k)@U(k)-U(k)@PP(k)).max(),'|P^3-U^-1|',abs(np.linalg.matrix_power(PP(k),3)-inv(U(k))).max())
# mass meeting
m=0.2
for q in (0,.3):
    k=np.array([q]*3)
    Um=expm(-1j*m*X)@U(k); P=PP(k)
    print('q',q,'m',m,'|P Um P^-1 - Um|',abs(P@Um@inv(P)-Um).max(),' |P X P^-1 - P^2 X|',abs(P@X@inv(P)-P@P@X).max())
    # P Um P^-1 = exp(-i m P X P^-1) U ; P X P^-1 = P^2 X
    om=np.sort(np.angle(np.linalg.eigvals(Um)))
    print('  eigenphases U_m',np.round(om,4)[:16], 'cos w=cos m cos phi? ',max(min(abs(np.cos(w)-np.cos(m)*np.cos(p)) for p in np.angle(np.linalg.eigvals(U(k)))) for w in om))
# candidate P_m = P exp(i m X/3): test
for q in (0,.3):
    k=np.array([q]*3); P=PP(k); Um=expm(-1j*m*X)@U(k)
    for nm,Pm in (('P e^{imX/3}',P@expm(1j*m*X/3)),('e^{imX/3} P',expm(1j*m*X/3)@P)):
        print(nm,'q',q,'|Pm^3-Um^-1|',abs(np.linalg.matrix_power(Pm,3)-inv(Um)).max(),'|[Pm,Um]|',abs(Pm@Um-Um@Pm).max())
# rest: S3 decomposition and eigenphases
P0=PP(z); print('P(0) eigenphases/(2pi/3):',sorted(np.round(np.angle(np.linalg.eigvals(P0))/(2*np.pi/3),5)))
# symmetrised meeting: X_j = P^j X P^-j ; sum
Xs=[X, P0@X@inv(P0), P0@P0@X@inv(P0@P0)]
Xsum=(Xs[0]+Xs[1]+Xs[2])/3
print('X_j involutions',[abs(Y@Y-I16).max() for Y in Xs])
ev=np.linalg.eigvalsh((Xsum+Xsum.conj().T)/2); print('eig of (X0+X1+X2)/3:',np.round(np.sort(ev),4))
# P-sector projectors
for jj in (0,1,2):
    Pr=sum(np.linalg.matrix_power(P0,n)*np.exp(-2j*np.pi*jj*n/3) for n in range(3))/3
    print('sector',jj,'dim',round(np.trace(Pr).real,3),'  |Xsum Pr|',round(np.linalg.norm(Xsum@Pr),4),' X on sector trace',round(np.trace(X@Pr).real,4))
