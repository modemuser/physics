import math, numpy as np
M=0.12279; r0=7.0; v0=math.sqrt(M/r0)
def NL(x):
    r=np.linalg.norm(x); u=M/(2*r); N=(1-u)/(1+u); L=(1+u)**2
    dN=(2*u/r)/(1+u)**2 * x/r      # grad N  (dN/dr = 2u/(r(1+u)^2))
    dL=-(2*u/r)*(1+u) * x/r        # grad L
    return N,L,dN,dL
def run(f, dt, ruler=True, turnsmax=4):
    x=np.array([r0,0.0]); N,L,_,_=NL(x); v=f*v0; p=np.array([0.0, L*v/math.sqrt(1-v*v)])  # local speed v
    tot=0; last=0; rs=[]; ang=[]; T=2*math.pi*math.sqrt(r0**3/M)
    for t in range(int(turnsmax*T/dt)):
        N,L,dN,dL=NL(x); q2=p@p/L**2; E=math.sqrt(1+q2)
        dp=-E*dN + (N*q2/E)*dL/L if ruler else -E*dN
        p=p+dt*dp; q2=p@p/L**2; E=math.sqrt(1+q2)
        x=x+dt*N*p/(L**2*E)
        th=math.atan2(x[1],x[0]); d=(th-last+math.pi)%(2*math.pi)-math.pi; tot+=d; last=th
        rs.append(np.linalg.norm(x)); ang.append(tot)
    rs=np.array(rs); idx=[i for i in range(1,len(rs)-1) if rs[i]<rs[i-1] and rs[i]<=rs[i+1]]
    a=(rs.min()+rs.max())/2; e=(rs.max()-rs.min())/(rs.max()+rs.min()); pp=a*(1-e*e)
    return rs.min(), rs.max(), pp, [math.degrees(ang[idx[j+1]]-ang[idx[j]])-360 for j in range(len(idx)-1)]
for ruler in (True, False):
    lo,hi,p,turn=run(0.8,0.01,ruler)
    print("ruler's slope" if ruler else "clock only  ","r %.3f..%.3f p %.3f"%(lo,hi,p),["%.2f"%t for t in turn],"Einstein 6piM/p %.2f"%math.degrees(6*math.pi*M/p))
