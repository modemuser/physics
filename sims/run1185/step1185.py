import math, numpy as np
M=0.12279; r0=7.0; v0=math.sqrt(M/r0)
def field(x):
    r=np.linalg.norm(x); u=M/(2*r); N=(1-u)/(1+u); L=(1+u)**2
    glnN=(2*u/r)/(1-u*u)*x/r; glnL=-(2*u/r)/(1+u)*x/r
    return N,L,glnN,glnL
def run(f, dt, turnsmax=4, light=False):
    x=np.array([r0,0.0]); n=np.array([0.0,1.0]); phi=math.atanh(f*v0); tot=0; last=0; rs=[]; ang=[]; en=[]
    T=2*math.pi*math.sqrt(r0**3/M)
    for t in range(int(turnsmax*T/dt)):
        N,L,gN,gL=field(x); c=N/L; v=math.tanh(phi)
        gNs=gN-n*(n@gN); gLs=gL-n*(n@gL)
        phi+=dt*c*(-(n@gN)); n=n+dt*c*(-gNs/v+v*gLs); n/=np.linalg.norm(n)
        x=x+dt*c*math.tanh(phi)*n
        th=math.atan2(x[1],x[0]); d=(th-last+math.pi)%(2*math.pi)-math.pi; tot+=d; last=th
        rs.append(np.linalg.norm(x)); ang.append(tot); en.append(field(x)[0]*math.cosh(phi))
    rs=np.array(rs); idx=[i for i in range(1,len(rs)-1) if rs[i]<rs[i-1] and rs[i]<=rs[i+1]]
    en=np.array(en)
    return rs.min(), rs.max(), [math.degrees(ang[idx[j+1]]-ang[idx[j]])-360 for j in range(len(idx)-1)], en.max()/en.min()-1
for dt in (0.1,0.01):
    lo,hi,turn,de=run(0.8,dt)
    print("dt",dt,"r %.3f..%.3f"%(lo,hi),"turn/deg",["%.2f"%t for t in turn],"clock*cosh spread %.1e"%de)
# slow, weak limit: a wide circle; time for a turn against Kepler's
x=np.array([60.0,0.0]); n=np.array([0.0,1.0]); phi=math.atanh(math.sqrt(M/60)); t=0; dt=0.05; tot=0; last=0
while tot<2*math.pi:
    N,L,gN,gL=field(x); c=N/L; v=math.tanh(phi); gNs=gN-n*(n@gN); gLs=gL-n*(n@gL)
    phi+=dt*c*(-(n@gN)); n=n+dt*c*(-gNs/v+v*gLs); n/=np.linalg.norm(n); x=x+dt*c*math.tanh(phi)*n; t+=dt
    th=math.atan2(x[1],x[0]); d=(th-last+math.pi)%(2*math.pi)-math.pi; tot+=d; last=th
print("circle at 60: one turn %.1f ticks, Kepler %.1f, ratio %.4f; r end %.3f"%(t,2*math.pi*math.sqrt(60**3/M),t/(2*math.pi*math.sqrt(60**3/M)),np.linalg.norm(x)))
