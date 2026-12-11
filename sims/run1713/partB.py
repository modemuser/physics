from common import *
import math
om = sp.exp(2*sp.pi*sp.I/3)
def circ(X):
    X=sp.Matrix(X)
    beta = sum(X[(j+1)%3,j] for j in range(3))/3
    gamma= sum(X[j,(j+1)%3] for j in range(3))/3
    a = X.trace()/3
    Xc = a*sp.eye(3)+beta*Pc+gamma*Pc.T
    return a,beta,gamma,Xc
def koide(vals):
    s=sum(vals); 
    return None
def Q_amp(lams):   # m = lam^2 signed root
    s=sum(lams); return float(sum(l*l for l in lams)/s**2)
def Q_mass(lams):
    if min(lams)<-1e-12: return None
    r=[math.sqrt(max(l,0)) for l in lams]; return float(sum(lams)/sum(r)**2)
out={}
# B10
a,b=sp.symbols('a b',positive=True)
lam=[a+2*b*sp.cos(2*sp.pi*k/3) for k in (0,1,2)]
print("B10 Q amplitude (3a^2+6b^2)/(9a^2):",sp.simplify(sum(l**2 for l in lam)/sum(lam)**2))
for name in [9,13,18,25,38,"par","E61"]:
    X=SX[name]; B3=X[:3,:3]
    a_,be,ga,Xc=circ(B3)
    N=B3-Xc
    sym = (B3==B3.T)
    b_=sp.re(be); c_=sp.im(be)
    ratio2 = sp.nsimplify(sp.simplify(be*ga/a_**2)) if a_!=0 else None
    ev=sorted([float(x) for x in np.linalg.eigvalsh(np.array(B3.tolist(),dtype=float))])
    evc=sorted([float(x) for x in np.linalg.eigvalsh(np.array(Xc.tolist(),dtype=float))])
    fc=float(sum(x**2 for x in Xc)); fn=float(sum(x**2 for x in N))
    # 4x4 copy-4 coupling mean
    w=sum(X[i,3] for i in range(3))/3
    # eigenvalues of the circulant part in closed form
    print("\n==",name,"symmetric block:",sym)
    print(" a =",a_," beta=",be," gamma=",ga," b=",b_," c=",c_)
    print(" (|b|/a)^2 = ",ratio2, " |b|/a = ",float(sp.sqrt(ratio2)) if ratio2 is not None else None,"  (1/2 means Q=2/3)")
    print(" block eig:",ev," circ eig:",evc)
    print(" ||circ||^2=",fc," ||noncirc||^2=",fn," share noncirc=",fn/(fc+fn))
    print(" Q_amp(circ)=",Q_amp(evc)," Q_mass(circ)=",Q_mass(evc)," Q_amp(block)=",Q_amp(ev)," Q_mass(block)=",Q_mass(ev))
    print(" copy4 coupling mean w =",w," d44 =",X[3,3])
    print(" noncirc part:",N.tolist())
    out[str(name)]=dict(a=str(a_),beta=str(be),b2_over_a2=str(ratio2),ev=ev,evc=evc,nc=fn,c=fc,w=str(w),d=str(X[3,3]))
    # (ii)
    Cm=B3*Pc-Pc*B3
    print(" ||[X,P]||^2 =",sum(x**2 for x in Cm)," antisym part of X P norm^2:", sum(x**2 for x in ((B3*Pc-(B3*Pc).T)/2)))
    C4=X*Pc4-Pc4*X
    print(" 4x4 ||[X,P+1]||^2 =",sum(x**2 for x in C4))
json.dump(out,open("partB.json","w"),indent=1)
