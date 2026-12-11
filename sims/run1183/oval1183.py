import math, numpy as np
M=0.12279; r0=7.0; v0=math.sqrt(M/r0)
def pull(x, exact=True):
    r=np.linalg.norm(x); u=M/(2*r)
    # -grad ln N, N=(1-u)/(1+u):  d lnN/dr = (2u/r)/(1-u^2)
    return -(2*u/r)/(1-u*u)*x/r if exact else -M*x/r**3
def run(f, dt, speed="tanh", turnsmax=4):
    x=np.array([r0,0.0]); phi=np.array([0.0,math.atanh(f*v0)]); tot=0; last=0; rs=[]; ang=[]
    T=2*math.pi*math.sqrt(r0**3/M)
    for t in range(int(turnsmax*T/dt)):
        phi=phi+dt*pull(x); s=np.linalg.norm(phi)
        r=np.linalg.norm(x); u=M/(2*r)
        c = 1.0 if speed=="tanh" else (1-u)/(1+u)**3   # light's speed in the cell, N/L
        x=x+dt*c*math.tanh(s)*phi/s
        th=math.atan2(x[1],x[0]); d=(th-last+math.pi)%(2*math.pi)-math.pi; tot+=d; last=th
        rs.append(np.linalg.norm(x)); ang.append(tot)
    rs=np.array(rs); idx=[i for i in range(1,len(rs)-1) if rs[i]<rs[i-1] and rs[i]<=rs[i+1]]
    a=(rs.min()+rs.max())/2; e=(rs.max()-rs.min())/(rs.max()+rs.min()); p=a*(1-e*e)
    turn=[math.degrees(ang[idx[j+1]]-ang[idx[j]])-360 for j in range(len(idx)-1)]
    return rs.min(), rs.max(), p, turn
for sp in ("tanh","light"):
    for dt in (1.0,0.1,0.01):
        lo,hi,p,turn=run(0.8,dt,sp)
        print(sp,"dt",dt,"r %.3f..%.3f p %.3f"%(lo,hi,p),"turn/deg",["%.2f"%t for t in turn],
              "| 2piM/3p %.2f  Einstein 6piM/p %.2f"%(math.degrees(2*math.pi*M/(3*p)),math.degrees(6*math.pi*M/p)))
