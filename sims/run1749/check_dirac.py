import numpy as np, itertools
np.set_printoptions(linewidth=200, precision=4, suppress=True)
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],float)
Rx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]],float)
Ry=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]],float)
Rz=np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]],float)
I4=np.eye(4);Z4=np.zeros((4,4))
def blk(a,b,c,d): return np.block([[a,b],[c,d]])
Rev=blk(Z4,I4,I4,Z4); J8=np.ones((8,8)); S8=J8/4-np.eye(8)
def D2(x,y): return blk(x,Z4,Z4,y)
def F(c,s,L): return c*I4-s*L
def Vs(c,s,Ls):
    A=F(c[2],s[2],Ls[2])@F(c[1],s[1],Ls[1])@F(c[0],s[0],Ls[0])
    B=F(c[0],s[0],Ls[0])@F(c[1],s[1],Ls[1])@F(c[2],s[2],Ls[2])
    return Rev@D2(A,B)@S8
Lw=(np.eye(4)-Lx-Ly-Lz)/2; C=np.diag([1,-1,-1,-1.]); Mm=Lw@C
T2=D2(Mm,Mm); T1=-S8@T2
K=np.block([[np.zeros((8,8)),-T1.T],[T1,np.zeros((8,8))]])
X=np.block([[np.zeros((8,8)),T1.T],[T1,np.zeros((8,8))]])
def U(k):
    c=np.cos(np.array(k)/2); s=np.sin(np.array(k)/2)
    return np.block([[Vs(c,s,[Lx,Ly,Lz]),np.zeros((8,8))],[np.zeros((8,8)),Vs(c,s,[Rx,Ry,Rz])]])
def W(k,m): return (np.cos(m)*np.eye(16)-np.sin(m)*K)@U(k)
U0=U([0,0,0])
print("U0 sym",np.allclose(U0,U0.T),"U0^2=1",np.allclose(U0@U0,np.eye(16)), "K U0 = U0 K",np.allclose(K@U0,U0@K))
print("K^2=-1",np.allclose(K@K,-np.eye(16)))
# first order generators
h=1e-6
G=[]
for a in range(3):
    e=np.zeros(3);e[a]=h
    dU=(U(e)-U(-e))/(2*h)       # d/dk_a
    G.append(U0.T@dU)
for a in range(3): print("G antisym",np.allclose(G[a],-G[a].T,atol=1e-8))
# exact: G_a = -(1/2) diag(S8 D2(L) S8 , S8 D2(R) S8)
Gam=[]
for L,R in [(Lx,Rx),(Ly,Ry),(Lz,Rz)]:
    Gam.append(np.block([[-S8@D2(L,L)@S8,np.zeros((8,8))],[np.zeros((8,8)),-S8@D2(R,R)@S8]]))
for a in range(3): print("G_a = Gam_a/2",np.allclose(G[a],Gam[a]/2,atol=1e-7))
# Clifford on full space
for a in range(3):
    for b in range(3):
        ac=Gam[a]@Gam[b]+Gam[b]@Gam[a]
        print(a,b,"Gam anticomm = -2delta (full)",np.allclose(ac,-2*(a==b)*np.eye(16)), end=' | ')
    print()
for a in range(3): print("K Gam + Gam K ==0 full?",np.allclose(K@Gam[a]+Gam[a]@K,0))
# projector on +1 eigenspace of U0
P=(np.eye(16)+U0)/2
print("rank P",np.linalg.matrix_rank(P))
for a in range(3): print("[P,Gam_a]=0?",np.allclose(P@Gam[a],Gam[a]@P), " K Gam P+...:",np.allclose(P@(K@Gam[a]+Gam[a]@K)@P,0))
# relations of PGamP on E
Gp=[P@g@P for g in Gam]
Kp=P@K@P
for a in range(3):
    for b in range(3):
        ac=Gp[a]@Gp[b]+Gp[b]@Gp[a]
        print(a,b,"P-proj anticomm vs -2P:",np.allclose(ac,-2*(a==b)*P),end=' | ')
    print()
for a in range(3): print("PKP anticomm PGP",np.allclose(Kp@Gp[a]+Gp[a]@Kp,0))
# eigenspace structure
w,v=np.linalg.eigh(P@(Gam[0]@Gam[0])@P)
print("eig of P Gam_x^2 P (on E):",np.round(np.sort(w),4))

print("=== octet Q (Rev=-1 on each hand) ===")
q=(np.eye(8)-Rev)/2
Qp=blk(np.block([[q,np.zeros((8,8))],[np.zeros((8,8)),q]]) ,np.zeros((8,8)),np.zeros((8,8)),np.zeros((8,8))) if False else np.block([[q,np.zeros((8,8))],[np.zeros((8,8)),q]])
print("rank Q",np.linalg.matrix_rank(Qp),"U0 Q = Q",np.allclose(U0@Qp,Qp))
print("S8 q = -q",np.allclose(S8@q,-q))
for a in range(3):
    print(a,"[Q,Gam]=0",np.allclose(Qp@Gam[a],Gam[a]@Qp),"[Q,K]=0",np.allclose(Qp@K,K@Qp),"Q(KGam+GamK)=0",np.allclose(Qp@(K@Gam[a]+Gam[a]@K),0))
# remainder structure: U(k) vs lin
rng=np.random.default_rng(1)
k=rng.normal(size=3)*0.3
c=np.cos(k/2);s=np.sin(k/2)
Ulin=U0@(c[0]*c[1]*c[2]*np.eye(16)+s[0]*c[1]*c[2]*Gam[0]+c[0]*s[1]*c[2]*Gam[1]+c[0]*c[1]*s[2]*Gam[2])
print("U - Ulin size",np.linalg.norm(U(k)-Ulin), "|k|^2=",k@k)
# axis exact
for a in range(3):
    t=0.9; e=np.zeros(3); e[a]=t
    print("axis",a,np.allclose(U(e),U0@(np.cos(t/2)*np.eye(16)+np.sin(t/2)*Gam[a])))
# generator square on Q
m=0.37; kk=np.array([0.2,-0.1,0.3])
Gen=-m*K+sum(kk[a]/2*Gam[a] for a in range(3))
print("Q Gen^2 = -(m^2+|k|^2/4) Q:",np.allclose(Qp@Gen@Gen,-(m**2+kk@kk/4)*Qp))
# exact shell: spectrum of W on Q-ish
Wm=W(kk,m)
ev=np.linalg.eigvals(Wm); om=np.abs(np.angle(ev))
Pi=np.prod(np.cos(kk)); 
print("sin^2 omega candidates:",np.sort(np.round(np.sin(om)**2,6))[::2])
print("pred sin^2 m+cos^2 m (1-Pi)/2 =",np.sin(m)**2+np.cos(m)**2*(1-Pi)/2, " other:", np.sin(m)**2+np.cos(m)**2*(1+Pi)/2)
# complex gammas
g0=1j*K; ga=[-K@Gam[a] for a in range(3)]
print("gamma real? ",[np.allclose(x.imag,0) for x in ga])
for mu,g1 in enumerate([g0]+ga):
    for nu,g2 in enumerate([g0]+ga):
        eta=(1 if mu==0 else -1)*(mu==nu)
        ok=np.allclose(Qp@(g1@g2+g2@g1),2*eta*Qp)
        print(mu,nu,ok,end=' | ')
    print()
# helicity J, Z, plane for Bell
Jx=Rev@D2(Lx,Lx); print("Jx^2=-1",np.allclose(Jx@Jx,-np.eye(8)),"antisym",np.allclose(Jx.T,-Jx))
Zt=D2(Ly@Rz,Ly@Rz); print("Z sym",np.allclose(Zt,Zt.T),"Z^2=1",np.allclose(Zt@Zt,np.eye(8)),"ZJ=-JZ",np.allclose(Zt@Jx,-Jx@Zt))
w,v=np.linalg.eigh(Zt); print("Z eig",w)
print(Ly@Rz)
