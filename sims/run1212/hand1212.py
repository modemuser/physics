# Run 1212: the hand angle as a phase along links; does a mass from it fall like the other?
# Lattice's eight links d = (+-1,+-1,+-1), chi(d) = product of signs (which four). Scattering with a
# turn th at each cell; along a link the amount gets the phase e^{i beta chi(d)}.
import numpy as np, itertools
rng=np.random.default_rng(1212)
Dl=[np.array(s) for s in itertools.product((1,-1),repeat=3)]; chi=[int(np.prod(d)) for d in Dl]
opp=[[n for n,e in enumerate(Dl) if (e==-d).all()][0] for d in Dl]
def stepmat(k,th,ph):          # ph[i] = phase picked up arriving along link i
    T=np.zeros((8,8),complex)
    for i,d in enumerate(Dl):
        for n in range(8):
            T[i,n]=np.exp(-1j*np.dot(k,d)+1j*ph[i])*(np.cos(th)*2/8-(np.cos(th)+1j*np.sin(th))*(n==opp[i]))
    return T
print("H1  phases on the four lines = a shift of the wave number + one hand angle (the mean): the law")
print("    cos E = cos th (cos b ccc - sin b sss) at the shifted wave number; smallest distance over 200 random cases")
m4=np.array([d for d,c in zip(Dl,chi) if c==1],float)
worst=0
for _ in range(200):
    k=rng.uniform(-1,1,3); th=rng.uniform(0,1); phl=rng.uniform(-0.6,0.6,4)        # one phase per line, minus going back
    ph=np.zeros(8)
    for i,d in enumerate(Dl):
        l=[j for j in range(4) if (m4[j]==d).all() or (m4[j]==-d).all()][0]; ph[i]=phl[l]*(1 if (m4[l]==d).all() else -1)
    b=phl.mean(); a=(m4*(phl-b)[:,None]).sum(0)/4*1.0                              # phl = b + a.m, a_j = sum (phl-b) m_j /4
    kk=k-a; c=np.cos(kk); s=np.sin(kk)
    want=np.cos(th)*(np.cos(b)*c.prod()-np.sin(b)*s.prod())
    ev=np.linalg.eigvals(stepmat(k,th,ph)); worst=max(worst,np.abs(ev.real-want).min()) if True else worst
print("    %.1e"%worst)
print("H2  three axis lines (six links): any three phases are a shift only; spectrum against the shifted one without phases")
D6=[np.array(v) for v in [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]]
def step6(k,th,ph):
    T=np.zeros((6,6),complex)
    for i,d in enumerate(D6):
        j=i^1
        for n in range(6): T[i,n]=np.exp(-1j*np.dot(k,d)+1j*ph[i])*(np.cos(th)*2/6-(np.cos(th)+1j*np.sin(th))*(n==j))
    return T
w=0
for _ in range(100):
    k=rng.uniform(-1,1,3); th=rng.uniform(0,1); a=rng.uniform(-0.6,0.6,3); ph=np.array([a[0],-a[0],a[1],-a[1],a[2],-a[2]])
    e1=np.sort_complex(np.linalg.eigvals(step6(k,th,ph))); e2=np.sort_complex(np.linalg.eigvals(step6(k-a,th,np.zeros(6))))
    w=max(w,np.abs(np.sort(np.angle(e1))-np.sort(np.angle(e2))).max())
print("    %.1e"%w)
# the fall: slope along x, the packet a sheet (no change along y, z): eight amounts depending on x
def fall(m,b0,follow,g=4e-4,n=4000,x0=1200,sigma=60.0,T=4000):
    x=np.arange(n,dtype=float); N=np.clip(1-g*(x-x0),0.05,None); th=m*N; be=b0*N if follow else b0+0*N
    ev,vec=np.linalg.eig(stepmat(np.zeros(3),m,[b0*c for c in chi])); E0=np.arccos(np.cos(m)*np.cos(b0))
    v0=vec[:,np.argmin(np.abs(ev-np.exp(-1j*E0)))]
    env=np.exp(-(x-x0)**2/(4*sigma**2)); A=[env*v0[i] for i in range(8)]; c=np.cos(th); e=np.exp(1j*th); rows=[]; marks=[0.97,0.95,0.92,0.90]
    for t in range(T):
        S=sum(A); O=[None]*8
        for i in range(8): O[opp[i]]=(c/4)*S-e*A[i]
        A=[np.roll(np.exp(1j*be*chi[i])*O[i],Dl[i][0]) for i in range(8)]
        if t%10==0:
            P=[abs(a)**2 for a in A]; tot=sum(p.sum() for p in P); v=sum(P[i].sum()*Dl[i][0] for i in range(8))/tot
            xm=(sum(P)*x).sum()/tot; Nm=1-g*(xm-x0)
            while marks and Nm<=marks[0]:
                bm=b0*Nm if follow else b0; cp=np.cos(E0)/(np.cos(m*Nm)*np.cos(bm)); law=np.cos(m*Nm)*np.cos(bm)*np.sqrt(max(1-cp*cp,0))/np.sin(E0)
                rows.append((marks.pop(0),v,law,np.sqrt(1-Nm*Nm)))
            if not marks: break
    return rows
print("K   let fall from rest, turn th = 0.2 N; the hand angle 0.2")
print("    clock    hand angle fixed: speed, law     hand angle follows the clock: speed, law     Einstein sqrt(1-(N/N0)^2)     no hand angle: speed")
A1=fall(0.2,0.2,False); A2=fall(0.2,0.2,True); A0=fall(0.2,0.0,True)
for r1,r2,r0 in zip(A1,A2,A0):
    print("    %.2f       %.5f  %.5f                 %.5f  %.5f                         %.5f                      %.5f"%(r1[0],r1[1],r1[2],r2[1],r2[2],r2[3],r0[1]))
