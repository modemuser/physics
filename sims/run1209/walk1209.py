# Run 1209: the plainest moving thing. Two halves on a line: R goes one cell forward a tick, L one
# cell back; they turn into each other by the angle th(x) = m * N(x) a tick (the body ticks at the
# rate of the clock where it is). Nothing about a pull is put in. Does a packet at rest fall with
# speed sqrt(1 - (N/N0)^2)? Speed read as (forward amount - back amount)/(total).
import numpy as np
def run(m,g,sigma,T,nsite=16000,x0=2500):
    x=np.arange(nsite,dtype=float); N=np.clip(1-g*(x-x0),0.02,None)     # clock falls towards larger x
    th=m*N; c=np.cos(th); s=np.sin(th)
    env=np.exp(-(x-x0)**2/(4*sigma**2)); R=env/np.sqrt(2)+0j; L=env/np.sqrt(2)+0j
    nrm=np.sqrt((abs(R)**2+abs(L)**2).sum()); R/=nrm; L/=nrm
    out=[]; marks=[0.95,0.9,0.8,0.7,0.6,0.5,0.4]
    for t in range(T):
        R,L=c*R-1j*s*L,-1j*s*R+c*L                 # turn
        R=np.roll(R,1); L=np.roll(L,-1)            # go one cell
        if t%20==0:
            f=(abs(R)**2).sum(); b=(abs(L)**2).sum(); xm=((abs(R)**2+abs(L)**2)*x).sum()/(f+b)
            Nm=1-g*(xm-x0)
            while marks and Nm<=marks[0]:
                wid=np.sqrt(((abs(R)**2+abs(L)**2)*(x-xm)**2).sum())
                out.append((marks.pop(0),(f-b)/(f+b),f+b,wid,t))
            if not marks: break
    return out
print("clock at the packet / start   Einstein sqrt(1-(N/N0)^2)   walk: m=0.3,g=2e-4   m=0.6,g=2e-4   m=0.3,g=1e-4   (width, tick for the first)")
A=run(0.3,2e-4,80,60000); B=run(0.6,2e-4,80,60000); C=run(0.3,1e-4,80,90000,nsite=24000)
for a,b,c in zip(A,B,C):
    print("      %.2f                     %.5f                  %.5f           %.5f          %.5f        (%.0f, %d)"%(a[0],np.sqrt(1-a[0]**2),a[1],b[1],c[1],a[3],a[4]))
print("total amount kept:",A[-1][2],B[-1][2])
print("\nagainst the walk's own law on whole ticks, v^2 = 1 - sin^2(m N)/sin^2(m N0):")
print("  clock   m=0.3: walk, law      m=0.6: walk, law")
law=lambda m,n: np.sqrt(1-np.sin(m*n)**2/np.sin(m)**2)
for a,b in zip(A,B):
    print("  %.2f    %.5f  %.5f      %.5f  %.5f"%(a[0],a[1],law(0.3,a[0]),b[1],law(0.6,b[0])))
