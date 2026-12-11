"""Head-on free fall from rest, modem rule vs 1PN EIH vs Newton: coordinate time to reach separation d_end."""
import numpy as np,sys
sys.path.insert(0,'../run2123');from binary import modem_rhs,eih_rhs,rk4,modem_p_from_v
def newt(s,m):
    x=s[:4].reshape(2,2);v=s[4:].reshape(2,2);a=np.zeros((2,2))
    for i,j in((0,1),(1,0)):
        d=x[i]-x[j];r=np.hypot(*d);a[i]=-m[j]*d/r**3
    return np.concatenate([v.ravel(),a.ravel()])
def fall(model,m1,m2,d0,d_end,dt=0.02):
    m=np.array([m1,m2]);M=m1+m2;x=np.array([[-m2/M*d0,0.],[m1/M*d0,0.]]);v=np.zeros((2,2))
    f={'modem':modem_rhs,'eih':eih_rhs,'newton':newt}[model]
    s=np.concatenate([x.ravel(),(modem_p_from_v(x,v,m) if model=='modem' else v).ravel()]);t=0.
    while True:
        s2=rk4(f,s,m,dt);d2=s2[2]-s2[0]
        if d2<=d_end:
            d1=s[2]-s[0];return t+dt*(d1-d_end)/(d1-d2)
        s=s2;t+=dt
d0,d_end=40.,10.
print(f"from rest at d0={d0} to d={d_end} (M=1); time excess over Newton")
for q in (1e-3,0.25,1.):
    m1=1/(1+q);m2=1-m1;nu=m1*m2
    tn=fall('newton',m1,m2,d0,d_end);te=fall('eih',m1,m2,d0,d_end);tm=fall('modem',m1,m2,d0,d_end)
    print(f" q={q:<5} nu={nu:.3f}: Newton {tn:8.3f}  EIH excess {te-tn:+7.3f}  modem excess {tm-tn:+7.3f}  modem/EIH excess {(tm-tn)/(te-tn):.3f}",flush=True)
