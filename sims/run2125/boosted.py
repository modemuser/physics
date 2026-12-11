"""Model B: each body moves on the geodesic of the OTHER body's static modem field, Lorentz-boosted with the
other's instantaneous velocity (uniform-motion boost; to all orders this is the eight-link D^4 rule).
State: positions and coordinate velocities. Compared with 1PN EIH (run2123) on the same data and measurement."""
import numpy as np,sys
sys.path.insert(0,'../run2123');from binary import eih_rhs,rk4,initial
def static_acc(xr,vr,m):
    """coordinate acceleration d2x/dt2 in the static metric -N^2dt^2+psi^4dx^2, u=m/(2r), source at origin"""
    r=np.linalg.norm(xr);u=m/(2*r);gu=-m/2*xr/r**3;N=(1-u)/(1+u);psi=1+u
    gN=-2*gu/(1+u)**2;gpsi=gu
    G=(2/psi)*(np.outer(vr,vr)@gpsi*0)  # placeholder
    gam=(2/psi)*(2*vr*(vr@gpsi)-(vr@vr)*gpsi)       # Gamma^i_jk v^j v^k
    return -N*gN/psi**4-gam+vr*(2*(vr@gN)/N)
def boost(V):
    v2=V@V
    if v2==0: return np.eye(4)
    g=1/np.sqrt(1-v2);L=np.eye(4);L[0,0]=g;L[0,1:]=-g*V;L[1:,0]=-g*V
    L[1:,1:]+= (g-1)*np.outer(V,V)/v2;return L
def acc_in_field(xa,va,xb,Vb,mb,k_mass=1.0):
    V=np.array([*Vb,0.]);L=boost(V);Li=boost(-V)
    d=np.array([0.,*(xa-xb),0.]);xr=(L@d)[1:]               # rest-frame position relative to source
    T1,*X1=L@np.array([1.,*va,0.]);vr=np.array(X1)/T1       # rest-frame velocity
    ar=static_acc(xr,vr,mb*k_mass)
    # rest frame: d/dt' x = (1,vr), d2/dt'2 x = (0,ar); back to lab
    D1=Li@np.array([1.,*vr]);D2=Li@np.array([0.,*ar])
    return ((D2[1:]*D1[0]-D1[1:]*D2[0])/D1[0]**3)[:2]
def rhs(s,m,extra=None):
    x=s[:4].reshape(2,2);v=s[4:].reshape(2,2);a=np.zeros((2,2))
    for i,j in((0,1),(1,0)):
        kmass=1.0 if extra is None else extra(m,i,j,np.linalg.norm(x[i]-x[j]))
        a[i]=acc_in_field(x[i],v[i],x[j],v[j],m[j],kmass)
    return np.concatenate([v.ravel(),a.ravel()])
def precession(f,m1,m2,a=100.,e=0.3,norb=6,spo=12000):
    m=np.array([m1,m2]);M=m1+m2;x,v=initial(m1,m2,a,e,0.);s=np.concatenate([x.ravel(),v.ravel()])
    T=2*np.pi*np.sqrt(a**3/M);dt=T/spo;rs=[];ang=[]
    for i in range(int(norb*spo)):
        s=rk4(f,s,m,dt);rel=s[2:4]-s[0:2];rs.append(np.hypot(*rel));ang.append(np.arctan2(rel[1],rel[0]))
    rs=np.array(rs);ang=np.unwrap(ang);peri=[]
    for i in range(1,len(rs)-1):
        if rs[i]<rs[i-1] and rs[i]<=rs[i+1]:
            y0,y1,y2=rs[i-1],rs[i],rs[i+1];o=0.5*(y0-y2)/(y0-2*y1+y2);peri.append(ang[i]+o*(ang[i+1]-ang[i-1])/2)
    return np.mean(np.diff(peri)-2*np.pi)
if __name__=="__main__":
    gr=6*np.pi/(100*0.91);which=sys.argv[1];q=float(sys.argv[2]);m1=1/(1+q);m2=1-m1;nu=m1*m2
    f={'eih':eih_rhs,'B':rhs}[which]
    adv=precession(f,m1,m2)
    print(f"q={q:<6} nu={nu:.3f} {which:4}: adv/orbit {adv:.5f}  ratio to GR {adv/gr:.4f}   predicted 1-(5/3)nu = {1-5/3*nu:.4f}",flush=True)
