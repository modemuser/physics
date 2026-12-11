# Run 1213: two-state amounts on links, turned about the link's own direction as they go (angle
# alpha; going back undoes it). Scattering at a cell is R1 on the links, the two states untouched.
import numpy as np, itertools
rng=np.random.default_rng(1213)
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
def turn(d,al):
    n=np.array(d,float)/np.linalg.norm(d); return np.cos(al)*np.eye(2)-1j*np.sin(al)*sum(n[i]*sig[i] for i in range(3))
nets={"three lines (axes)":[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)],
      "four lines (lattice)":[s for s in itertools.product((1,-1),repeat=3)],
      "six lines":[d for d in itertools.product((-1,0,1),repeat=3) if sorted(map(abs,d))==[0,1,1]]}
def stepmat(D,k,al):
    q=len(D); opp=[[n for n,e in enumerate(D) if tuple(-np.array(e))==tuple(D[i])][0] for i in range(q)]
    T=np.zeros((2*q,2*q),complex)
    for i,d in enumerate(D):
        U=np.exp(-1j*np.dot(k,d))*turn(d,al)
        for n in range(q):
            T[2*i:2*i+2,2*n:2*n+2]=U*(2/q-(n==opp[i]))
    return T
def Kmat(D,k,al):
    q=len(D); C=np.mean([np.cos(np.dot(k,d)) for d in D])
    b=sum(np.sin(np.dot(k,d))*np.array(d,float)/np.linalg.norm(d) for d in D)/q
    return np.cos(al)*C*np.eye(2)-np.sin(al)*sum(b[i]*sig[i] for i in range(3)),C,b
print("P1  cos(phase) of the walk against cos al C -+ sin al |b|  (largest miss over 100 random k, al)")
for name,D in nets.items():
    w=0
    for _ in range(100):
        k=rng.uniform(-1,1,3); al=rng.uniform(0,1.4); ev=np.linalg.eigvals(stepmat(D,k,al)); K,C,b=Kmat(D,k,al)
        for sgn in (1,-1):
            w=max(w,np.abs(ev.real-(np.cos(al)*C-sgn*np.sin(al)*np.linalg.norm(b))).min())
    print("    %-22s %.1e"%(name,w))
print("P2  the two states: spin along / against the motion; carried round a full circle of directions")
for name,D in nets.items():
    al=0.4; ax=rng.normal(size=3); ax/=np.linalg.norm(ax); e1=np.cross(ax,[1,0,0]); e1/=np.linalg.norm(e1); e2=np.cross(ax,e1)
    vs=[]; al_dot=[]
    for ph in np.linspace(0,2*np.pi,241)[:-1]:
        k=0.2*(np.cos(ph)*e1+np.sin(ph)*e2); K,C,b=Kmat(D,k,al); w,v=np.linalg.eigh(K); v0=v[:,0]; vs.append(v0)
        s=np.array([np.real(v0.conj()@sig[i]@v0) for i in range(3)]); al_dot.append(s@k/np.linalg.norm(k))
    prod=1
    for j in range(len(vs)): prod*=np.vdot(vs[j],vs[(j+1)%len(vs)])
    print("    %-22s spin along the motion: %.4f .. %.4f ; after the full circle the state is multiplied by %.4f%+.4fi"%(name,min(al_dot),max(al_dot),prod.real/abs(prod),prod.imag/abs(prod)))
print("P3  speeds of the two states at small k (slope of the phase in |k|), several directions, al = 0.4")
for name,D in nets.items():
    out=[]
    for _ in range(5):
        n=rng.normal(size=3); n/=np.linalg.norm(n); h=1e-3
        K1,_,_=Kmat(D,(0.05+h)*n,0.4); K0,_,_=Kmat(D,(0.05-h)*n,0.4)
        e1=np.arccos(np.linalg.eigvalsh(K1)); e0=np.arccos(np.linalg.eigvalsh(K0)); out.append(np.sort((e1-e0)/(2*h)))
    out=np.array(out); print("    %-22s slower %.4f .. %.4f, faster %.4f .. %.4f"%(name,out[:,0].min(),out[:,0].max(),out[:,1].min(),out[:,1].max()))
# probe: the turn and its mirror image together, a flip between the two hands at each cell
print("probe  two hands (turn +al and -al), flipped into each other by mu at each cell; lowest phases against sqrt(mu^2 + v^2 k^2)")
D=nets["four lines (lattice)"]
def two_hands(k,al,mu,imag):
    q=len(D); Tp=stepmat(D,k,al); Tm=stepmat(D,k,-al); Z=np.zeros_like(Tp)
    c,s=np.cos(mu),np.sin(mu); I=np.eye(2*q)
    F=np.block([[c*I,(-1j*s if imag else -s)*I],[(-1j*s if imag else s)*I,c*I]])
    return np.block([[Tp,Z],[Z,Tm]])@F
for imag in (False,True):
    for al in (0.0,0.4):
        row=[]
        for kk in (0.0,0.05,0.1,0.2):
            k=kk*np.array([0.6,0.64,0.48]); ev=np.angle(np.linalg.eigvals(two_hands(k,al,0.15,imag))); pos=np.sort(ev[(ev>1e-6)&(ev<1.0)])[:4]
            row.append(np.round(pos,4))
        print("    flip %s, al = %.1f: k = 0, .05, .1, .2 ->"%("with i" if imag else "plain",al),row)
print("    sqrt(mu^2 + c^2 k^2), c = 1 (the lattice's wave speed along k):",np.round([np.sqrt(0.15**2+kk**2) for kk in (0,0.05,0.1,0.2)],4))
print("\nprobe 2  one hand: scatter then go (phase e^{-i al} a tick taken off); the other hand: the inverse (go, then scatter);")
print("         flipped into each other by mu at each cell. Lowest phases at wave number 0.06 in 6 random directions, mu = 0.1, al = 0.7")
for name,D in nets.items():
    q=len(D); al,mu=0.7,0.1; rows=[]; cw=np.sqrt(np.mean([np.dot(d,d) for d in D])/3)
    for _ in range(6):
        n=rng.normal(size=3); n/=np.linalg.norm(n); k=0.06*n
        T=np.exp(-1j*al)*stepmat(D,k,al); Ti=np.linalg.inv(T); Z=np.zeros_like(T); I=np.eye(2*q); c,s=np.cos(mu),np.sin(mu)
        W=np.block([[T,Z],[Z,Ti]])@np.block([[c*I,-s*I],[s*I,c*I]])
        ev=np.angle(np.linalg.eigvals(W)); pos=np.sort(ev[(ev>1e-6)&(ev<0.5)])[:2]; rows.append(pos)
    rows=np.array(rows); v=np.sqrt(rows.mean()**2-mu**2)/0.06
    print("    %-22s the two lowest: %.5f .. %.5f and %.5f .. %.5f ; speed from sqrt(E^2 - mu^2)/k: %.4f ; net's wave speed %.4f ; ratio %.4f (1/sqrt3 = 0.5774)"
          %(name,rows[:,0].min(),rows[:,0].max(),rows[:,1].min(),rows[:,1].max(),v,cw,v/cw))
