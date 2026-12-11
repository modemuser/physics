# Run 1210: scattering with a turn, on a flat net of four links a cell (two lines).
# A[d][x,y] = amount arriving at (x,y) travelling along d. At each cell, with th = m N(cell):
#   sent back along the link it came on = (2 cos th / 4) * (sum of what came in) - e^{i th} * (what came in on it).
# th = 0 is R1. Packet at rest: all four amounts equal. Clock N = 1 - g * (distance along the slope).
import numpy as np
D=[(1,0),(-1,0),(0,1),(0,-1)]; opp=[1,0,3,2]
def run(m,g,slope,T,n=1100,sigma=45.0,marks=(0.97,0.95,0.92,0.90)):
    x=np.arange(n)-n//3; X,Y=np.meshgrid(x,x,indexing='ij'); sx,sy=slope
    N=np.clip(1-g*(sx*X+sy*Y),0.05,None); th=m*N; c=np.cos(th); e=np.exp(1j*th)
    env=np.exp(-(X**2+Y**2)/(4*sigma**2)); A=[env/2+0j for _ in D]; nrm=np.sqrt(sum((abs(a)**2).sum() for a in A)); A=[a/nrm for a in A]
    out=[]; marks=list(marks)
    for t in range(T):
        S=A[0]+A[1]+A[2]+A[3]
        O=[None]*4
        for i in range(4): O[opp[i]]=(c/2)*S-e*A[i]          # travels along -d_i
        A=[np.roll(O[i],D[i],axis=(0,1)) for i in range(4)]
        if t%10==0:
            P=[(abs(a)**2) for a in A]; tot=sum(p.sum() for p in P)
            vx=(P[0].sum()-P[1].sum())/tot; vy=(P[2].sum()-P[3].sum())/tot
            R=sum(P); xm=(R*X).sum()/tot; ym=(R*Y).sum()/tot; Nm=1-g*(sx*xm+sy*ym)
            while marks and Nm<=marks[0]:
                along=vx*sx+vy*sy; across=-vx*sy+vy*sx
                out.append((marks.pop(0),along,across,[p.sum()/tot for p in P],tot,t))
            if not marks: break
    return out
m,g=0.2,4e-4; cw=1/np.sqrt(2)
law=lambda s: cw*np.sqrt(1-np.sin(m*s)**2/np.sin(m)**2)
print("m = %.1f, g = %.0e; speed down the slope (cells a tick); net's wave speed %.4f"%(m,g,cw))
print(" clock/start   law c*sqrt(1-sin^2/sin^2)   slope along a line   slope between two lines   speed across (both)")
A=run(m,g,(1.0,0.0),6000); B=run(m,g,(1/np.sqrt(2),1/np.sqrt(2)),6000)
for a,b in zip(A,B):
    print("   %.2f           %.5f                  %.5f              %.5f                 %.1e, %.1e"%(a[0],law(a[0]),a[1],b[1],a[2],b[2]))
print("shares of the amount on the four directions (+x,-x,+y,-y) at the last mark:")
print("   slope along x:        ",np.round(A[-1][3],4))
print("   slope between x and y:",np.round(B[-1][3],4))
print("total amount kept: %.12f %.12f ; ticks %d %d"%(A[-1][4],B[-1][4],A[-1][5],B[-1][5]))
