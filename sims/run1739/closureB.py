import numpy as np, sympy as sp
from scipy.optimize import brentq, fsolve
print("B1 exact arithmetic at alpha=1/3")
a,w=sp.Rational(1,3),sp.Rational(2,3)
s=2*sp.sqrt(a*w); print(" s =",s,"; omega/s =",sp.simplify(w/s),"; 3 a w =",3*a*w)
al=sp.symbols('alpha',positive=True)
print(" 3 a w = omega -> alpha:",sp.solve(sp.Eq(3*al*(1-al),1-al),al))
print(" m with m*s = 3 a w:",sp.simplify(3*a*w/s)," = (3/2)sqrt(a w):",sp.simplify(sp.Rational(3,2)*sp.sqrt(a*w)),"; numeric",float(3*a*w/s)," rad =",np.degrees(float(3*a*w/s)),"deg; pi/4 =",np.pi/4)
print(" tan, sin of m=1/sqrt2:",np.tan(2**-.5),np.sin(2**-.5))
print(" Bloch: cos(theta_B)=alpha-omega=-1/3 -> theta_B=",np.degrees(np.arccos(-1/3)),"deg (tetrahedral), half-angle",np.degrees(np.arccos(np.sqrt(1/3))),"(magic angle)")
print("B2 exact walk phase E - k v at v=1/3 (cosE=cos m cos k, v=cos m sin k/sin E)")
def Ev(m,k):
    E=np.arccos(np.cos(m)*np.cos(k)); v=np.cos(m)*np.sin(k)/np.sin(E); return E,v
def solve(target_v,target_ph):
    def F(x):
        E,v=Ev(*x); return [v-target_v,E-x[1]*v-target_ph]
    return fsolve(F,[0.7,0.5],xtol=1e-14)
m,k=solve(1/3,2/3); E,v=Ev(m,k)
print(" solve v=1/3, E-kv=2/3: m=%.6f k=%.6f E=%.6f  s=sin m/sin E=%.6f (2sqrt2/3=%.6f)"%(m,k,E,np.sin(m)/np.sin(E),2*np.sqrt(2)/3))
print("   m vs 1/sqrt2: %.6f vs %.6f, relative gap %.4f"%(m,2**-.5,(m-2**-.5)/2**-.5))
# with m=1/sqrt2 and v=1/3 -> k, then E-kv
m0=2**-.5
kk=brentq(lambda k:Ev(m0,k)[1]-1/3,1e-6,0.9)
E0,v0=Ev(m0,kk); print(" m=1/sqrt2, v=1/3: k=%.6f, E-kv=%.6f (m s=%.6f, 2/3=%.6f), E=%.6f"%(kk,E0-kk*v0,m0*np.sin(m0)/np.sin(E0),2/3,E0))
print(" exact E-kv/(m s) =",(E0-kk*v0)/(m0*np.sin(m0)/np.sin(E0)))
print("B3 closure for the stack: omega_n = arccos(cos(m sigma_n) cos nu), nu = 2/3 plays the role of k (phi) in cosE=cos m cos phi")
lam=[1+np.sqrt(2)*np.cos(2/9+2*np.pi*j/3) for j in range(3)]; sig=np.array(sorted([l*l for l in lam])); print(" sigma = lam^2:",sig,"sum",sig.sum())
nu=2/3
def row(mu):
    Eo=np.arccos(np.cos(mu)*np.cos(nu)); v=np.cos(mu)*np.sin(nu)/np.sin(Eo); s=np.sin(mu)/np.sin(Eo)
    return Eo,v,s,(1+v)/2,(1-v)/2
for mm in (0.07,):
    print(" m=%.4f (put in, run 1704):"%mm)
    for sg in sig:
        mu=mm*sg; Eo,v,s,x,y=row(mu); print("   sigma=%.6f mu=%.6f w=%.6f v=%.6f s=%.6f shares=(%.6f,%.6f) s^2+v^2=%.12f"%(sg,mu,Eo,v,s,y,x,s*s+v*v))
# solve which mass angle mu gives v=1/3 at phi=nu=2/3
mu1=brentq(lambda mu:row(mu)[1]-1/3,1e-6,1.5); print(" mu with shares (1/3,2/3) at phi=nu=2/3: mu=%.6f ; w=%.6f ; mu s=%.6f ; E-kv-type check: w itself=%.6f"%(mu1,row(mu1)[0],mu1*row(mu1)[2],row(mu1)[0]))
print("   compare 1/sqrt2=%.6f, 2/3=%.6f, mu1/sigma_n for m: heavy %.5f mid %.5f light %.5f"%(2**-.5,2/3,mu1/sig[2],mu1/sig[1],mu1/sig[0]))
print(" m=1/sqrt2 times sigma_n:",2**-.5*sig," (heavy exceeds pi/2: cos(mu)<0)")
for name,mu in (("heavy mu=1/sqrt2",2**-.5),):
    Eo,v,s,x,y=row(mu); print(" ",name,": w=%.6f v=%.6f s=%.6f shares=(%.6f,%.6f)"%(Eo,v,s,y,x))
mh=2**-.5/sig[2]; print("  then m=%.6f, mu_n:"%mh,mh*sig)
for mu in mh*sig:
    Eo,v,s,x,y=row(mu); print("    mu=%.6f w=%.6f v=%.6f s=%.6f shares=(%.6f,%.6f) 3*a*w=%.6f"%(mu,Eo,v,s,y,x,3*x*y))
print(" which mu has bit share omega_share = nu=2/3 exactly? that is v=1/3 (above), mu1 =",mu1)
print(" does the closure make anything overdetermined? count: free (m, nu, alpha) ; closure nu=3 a w=omega gives alpha=1/3 only; bridge A fixes s=sin m/sin w : with phi=nu one more relation links m: m1 above.")
