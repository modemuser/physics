# Run 1211: the ruler without the lattice. Scattering with a turn (Kinds.mass_law), the turn angle
# mu + th at one tick and mu - th at the next. Law expected for the phase E a tick of two ticks:
#   sin^2 E = sin^2 mu * C^2 + cos^2 th * (1 - C^2),  C = mean over directions of cos(k.d).
import numpy as np
rng=np.random.default_rng(1211)
def stepmat(dirs,k,a):
    q=len(dirs); T=np.zeros((q,q),complex)
    for i,d in enumerate(dirs):
        j=[n for n,e in enumerate(dirs) if np.allclose(e,-np.array(d))][0]      # arrives travelling d: was sent back on the link of -d
        for n in range(q):
            T[i,n]=np.exp(-1j*np.dot(k,d))*(np.cos(a)*2/q-(np.cos(a)+1j*np.sin(a))*(n==j))
    return T
nets={"four links":[(1,0),(-1,0),(0,1),(0,-1)],
      "six links":[(np.cos(t),np.sin(t)) for t in np.arange(6)*np.pi/3]}
print("J1  two ticks with angles mu+th, mu-th: is 2(sin^2 mu C^2 + cos^2 th (1-C^2)) among 1 - cos(E2)?  (smallest distance)")
for name,dirs in nets.items():
    worst=0
    for _ in range(200):
        k=rng.uniform(-np.pi,np.pi,2); mu,th=rng.uniform(0,1.2,2)
        W=stepmat(dirs,k,mu-th)@stepmat(dirs,k,mu+th); ev=np.linalg.eigvals(W)
        C=np.mean([np.cos(np.dot(k,d)) for d in dirs]); want=2*(np.sin(mu)**2*C**2+np.cos(th)**2*(1-C**2))
        worst=max(worst,np.abs(1-ev.real-want).min()); un=np.abs(np.abs(ev)-1).max()
    print("    %-10s 200 random k, mu, th: %.1e (sizes of the phases off one by %.1e)"%(name,worst,un))
# J2, J3 on the four-link net
D=[(1,0),(-1,0),(0,1),(0,-1)]; opp=[1,0,3,2]
def evolve(mu,th,X,Y,A,T,read):
    cs=[(np.cos(mu+th),np.exp(1j*(mu+th))),(np.cos(mu-th),np.exp(1j*(mu-th)))]
    for t in range(T):
        c,e=cs[t%2]; S=A[0]+A[1]+A[2]+A[3]; O=[None]*4
        for i in range(4): O[opp[i]]=(c/2)*S-e*A[i]
        A=[np.roll(O[i],D[i],axis=(0,1)) for i in range(4)]
        if t%20==19 and read(t,A): break
    return A
n=900; x=np.arange(n)-n//3; X,Y=np.meshgrid(x,x,indexing='ij')
print("J2  light (mu = 0): a packet of the light wave at wave number 0.25 along x; speed over the net's wave speed, against cos th")
for th0 in [0.3,0.8,1.2]:
    k0=np.array([0.25,0.0]); W=stepmat(D,k0,-th0)@stepmat(D,k0,th0); ev,vec=np.linalg.eig(W)
    C=np.mean([np.cos(np.dot(k0,d)) for d in D]); E2=2*np.arcsin(np.cos(th0)*np.sqrt(1-C*C))
    j=np.argmin(np.abs(ev-np.exp(-1j*E2))); v0=vec[:,j]
    env=np.exp(-(X**2+Y**2)/(4*40.0**2))*np.exp(1j*k0[0]*X); A=[env*v0[i] for i in range(4)]
    pos=[]
    def read(t,A):
        P=sum(abs(a)**2 for a in A); pos.append((t,(P*X).sum()/P.sum())); return False
    evolve(0.0,th0,X,Y,A,600,read)
    v=(pos[-1][1]-pos[5][1])/(pos[-1][0]-pos[5][0])
    print("    th = %.1f: %.4f against %.4f (and the law's own slope dE/dk: %.4f)"%(th0,abs(v)*np.sqrt(2),np.cos(th0),np.cos(th0)*np.cos(k0[0])/np.sqrt(1-np.cos(th0)**2*(1-C*C))/np.sqrt(2)*np.sqrt(2)*abs(np.sin(k0[0]))/2/np.sqrt(1-C*C)*C*np.sqrt(2)))
print("J3  a packet at rest, clock N = 1 - U and ruler L = 1 + U sloping together (U = g x); mu = m N, cos th = N/L")
m,g=0.2,4e-4; U=np.clip(g*X,-0.3,0.3); N=1-U; L=1+U; mu=m*N; th=np.arccos(np.clip(N/L,-1,1))
env=np.exp(-(X**2+Y**2)/(4*45.0**2)); A=[env/2+0j for _ in D]; hist=[]
def read3(t,A):
    R=sum(abs(a)**2 for a in A); hist.append((t,(R*X).sum()/R.sum())); return 1-g*hist[-1][1]<0.89
evolve(mu,th,X,Y,A,9000,read3)
h=np.array(hist)
for s_ in [0.97,0.95,0.92,0.90]:
    i=np.argmax(1-g*h[:,1]<=s_); v=(h[i+1,1]-h[i-1,1])/(h[i+1,0]-h[i-1,0]); xm=h[i,1]; Nm=1-g*xm; cl=(1-g*xm)/(1+g*xm)
    exact=np.sqrt(max(cl*cl-np.sin(m*Nm)**2,0))/np.cos(m)/np.sqrt(2)*np.sqrt(1-np.sin(m*Nm)**2/np.sin(m)**2)
    print("    clock %.2f: speed %.5f ; the two-angle law %.5f ; small-angle form (N/L)(1/sqrt2)sqrt(1-(N/N0)^2) = %.5f ; with light at full speed %.5f"
          %(Nm,v,exact,cl/np.sqrt(2)*np.sqrt(1-Nm**2),1/np.sqrt(2)*np.sqrt(1-np.sin(m*Nm)**2/np.sin(m)**2)))
