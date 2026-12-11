# Run 1196, second pass: factors set right (odd part = half the difference), and the table
# split into its ticking part t+_k t-_l and its direction part -c_kl x+_k x-_l.
import numpy as np
m=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)/np.sqrt(3)
Lf=np.hstack([np.ones((4,1)),m]); Li=np.linalg.inv(Lf); to_st=lambda T: Li@T@Li.T
bodies=[(np.array([0.,0.,0.]),0.30,0.10),(np.array([3.,1.,-2.]),0.12,0.25)]
def u(x,s): return sum(b[1+s]/np.linalg.norm(x-b[0]) for b in bodies)
def grad(x,s): return sum(-b[1+s]*(x-b[0])/np.linalg.norm(x-b[0])**3 for b in bodies)
def hess(x,s):
    H=np.zeros((3,3))
    for b in bodies:
        d=x-b[0]; r=np.linalg.norm(d); H+=b[1+s]*(3*np.outer(d,d)/r**5-np.eye(3)/r**3)
    return H
x0=np.array([1.3,-0.7,0.9])
up,um=u(x0,0),u(x0,1); gp,gm=grad(x0,0),grad(x0,1); chi,psi=1+up,1+um
G=psi*gp-chi*gm; cr=np.cross(gp,gm); C=np.outer(gp,gm)+np.outer(gm,gp)
off=lambda H: np.array([H[1,2],H[2,0],H[0,1]]); hp,hm=off(hess(x0,0)),off(hess(x0,1))
vec=lambda S: np.array([S[1,2],S[2,0],S[0,1]])
rel=lambda a,b: np.linalg.norm(a-b)/np.linalg.norm(b)
def parts(a,mode):
    t=np.zeros((2,4)); xx=np.zeros((2,4))
    for s in range(2):
        for k in range(4):
            f=(1+u(x0-a*m[k],s))/4; b=(1-u(x0+a*m[k],s))/4
            if mode=="bits": b=0
            t[s,k]=f+b; xx[s,k]=f-b
    return np.outer(t[0],t[1]), -(m@m.T)*np.outer(xx[0],xx[1])
sp=lambda T:(to_st((T+T.T)/2),to_st((T-T.T)/2))
for a in [0.04,0.02,0.01]:
    Tt,Tx=parts(a,"full"); St,At=sp(Tt); Sx,Ax=sp(Tx)
    print("full chi, cell size a = %.2f"%a)
    print("  ticking part   odd: time-space vs (a/8)grad(u+ - u-) %.1e ; space-space vs (a^2/8) grad u+ x grad u- %.1e"%(rel(At[0,1:],a/8*(gp-gm)),rel(vec(At[1:,1:]),a*a/8*cr)))
    print("                 even: time-time vs 1/4 %.1e ; time-space vs -(a/8)grad(u+ + u-) %.1e ; space-space vs (a^2/8) cross term %.1e"%(abs(St[0,0]-.25),rel(St[0,1:],-a/8*(gp+gm)),rel(St[1:,1:],a*a/8*C)))
    lat=a*a/(12*np.sqrt(3))*(um*hp-up*hm)
    print("  direction part odd: time-space vs a^2/(12 sqrt3) (u- h+ - u+ h-) %.1e (size against the ticking part's %.1e) ; space-space size %.1e"
          %(min(rel(Ax[0,1:],lat),rel(Ax[0,1:],-lat)),np.linalg.norm(Ax[0,1:])/np.linalg.norm(At[0,1:]),np.linalg.norm(vec(Ax[1:,1:]))))
    D=Sx[1:,1:]+0.25*up*um*np.eye(3)
    print("                 even: space-space vs -u+u-/4 diagonal %.1e ; what is left, against the size of the ticking part's cross term: %.2f ; time-time %.1e ; time-space size against ticking part's %.1e"
          %(rel(Sx[1:,1:],-0.25*up*um*np.eye(3)),np.linalg.norm(D)/np.linalg.norm(a*a/8*C),abs(Sx[0,0]),np.linalg.norm(Sx[0,1:])/np.linalg.norm(St[0,1:])))
for a in [0.02,0.01]:
    Tt,Tx=parts(a,"bits"); S,A=sp(Tt+Tx)
    print("bits alone, a = %.2f: odd time-space vs (a/24)(psi grad chi - chi grad psi) %.1e, vs first order alone %.1e ; space-space vs (a^2/24) grad chi x grad psi %.1e"
          %(a,rel(A[0,1:],a/24*G),rel(A[0,1:],a/24*(gp-gm)),rel(vec(A[1:,1:]),a*a/24*cr)))
