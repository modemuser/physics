# Run 1196: are the ten even cross meetings Einstein's ten, the six odd ones the field?
# Frame: line k's forward half goes (1; m_k). A table T[k,l] over lines is a space-time table
# S[mu,nu] with T[k,l] = sum S[mu,nu] l_k[mu] l_l[nu].
# Reading of the chi on a line in a smooth field: forward half omega(x - a m)/2 from the cell
# behind, back half alpha(x + a m)/2 from the cell ahead.
import numpy as np
rng=np.random.default_rng(1196)
m=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)/np.sqrt(3)
Lf=np.hstack([np.ones((4,1)),m])                       # rows l_k = (1; m_k)
print("F1  determinant of the four directions (1; m_k): %.4f"%np.linalg.det(Lf))
Li=np.linalg.inv(Lf)
to_st=lambda T: Li@T@Li.T                              # line table -> space-time table
# two tables: fields of two bodies with different shapes (harmonic away from the bodies)
bodies=[(np.array([0.,0.,0.]),0.30,0.10),(np.array([3.,1.,-2.]),0.12,0.25)]   # place, plus, minus
def u(x,s): return sum(b[1+s]/np.linalg.norm(x-b[0]) for b in bodies)
def grad(x,s): return sum(-b[1+s]*(x-b[0])/np.linalg.norm(x-b[0])**3 for b in bodies)
x0=np.array([1.3,-0.7,0.9])
def table(a,mode):
    t=np.zeros((2,4)); xx=np.zeros((2,4))
    for s in range(2):
        for k in range(4):
            om=(1+u(x0-a*m[k],s))/2; al=(1-u(x0+a*m[k],s))/2
            f=om/2; b=al/2
            if mode=="bits": b=0
            t[s,k]=f+b; xx[s,k]=f-b
    c=m@m.T
    return t[0][:,None]*t[1][None,:]-c*xx[0][:,None]*xx[1][None,:]
up,um=u(x0,0),u(x0,1); gp,gm=grad(x0,0),grad(x0,1)
chi,psi=1+up,1+um; G=psi*gp-chi*gm; W=up*gm-um*gp; cr=np.cross(gp,gm)
C=np.outer(gp,gm)+np.outer(gm,gp)
def vec(Sa): return np.array([Sa[1,2],Sa[2,0],Sa[0,1]])
def rel(a,b): return np.linalg.norm(a-b)/np.linalg.norm(b)
for mode in ["full","bits"]:
    print("\n%s chi on the lines"%mode)
    for a in [0.02,0.01]:
        M=table(a,mode); S=to_st((M+M.T)/2); A=to_st((M-M.T)/2)
        e=A[0,1:]; b=vec(A[1:,1:])
        print(" cell size a = %.3f"%a)
        if mode=="full":
            print("  O1 time-space slots against (a/4) grad(u- - u+): off by %.1e ; against (a/4) of the exact flux (sign fitted): %.1e"
                  %(rel(e,a/4*(gm-gp)),min(rel(e,a/4*G),rel(e,-a/4*G))))
            print("  O2 space-space slots against (a^2/4) grad u+ x grad u-: off by %.1e"%rel(b,a*a/4*cr))
            print("  E1 even time-time %.6f (1/4 = 0.25); time-space against -(a/8) grad(u+ + u-): off by %.1e"%(S[0,0],rel(S[0,1:],-a/8*(gp+gm))))
            Sij=S[1:,1:]; pred=-0.25*up*um*np.eye(3)+a*a/8*C
            print("  E2 even space-space against -u+u-/4 on the diagonal: off by %.1e ; what is left against (a^2/8) cross term: off by %.1e"
                  %(rel(Sij,-0.25*up*um*np.eye(3)),rel(Sij+0.25*up*um*np.eye(3),a*a/8*C)))
        else:
            k=a/12
            print("  O1 time-space slots against (a/12) of the exact flux psi grad chi - chi grad psi: off by %.1e ; against first order alone: %.1e"
                  %(rel(e,k*G),rel(e,k*(gp-gm))))
            print("  O2 space-space slots against (a^2/12) grad chi x grad psi: off by %.1e"%min(rel(b,a*a/12*cr),rel(b,-a*a/12*cr)))
            print("  even: time-time %.5f, against chi psi/16 = %.5f"%(S[0,0],chi*psi/16))
# what an odd table can be: two simple pieces
print("\nodd part of sixteen free amounts: E.B of its space-time table (0 would mean one simple piece)")
for i in range(3):
    f=rng.uniform(0.1,0.9,(2,4)); bb=rng.uniform(0.1,0.9,(2,4)); t=f+bb; xx=f-bb
    M=t[0][:,None]*t[1][None,:]-(m@m.T)*xx[0][:,None]*xx[1][None,:]; A=to_st((M-M.T)/2)
    At=to_st((np.outer(t[0],t[1])-np.outer(t[1],t[0]))/2)
    print("  all: %.4f   tickings alone: %.1e"%(A[0,1:]@vec(A[1:,1:]),At[0,1:]@vec(At[1:,1:])))
