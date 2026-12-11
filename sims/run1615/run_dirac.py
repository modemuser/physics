# Part 4: spin walks. numeric + exact small-k via sympy (light)
import numpy as np, sympy as sp, json, itertools
np.set_printoptions(precision=6, suppress=True, linewidth=150)
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex)
def ex(k,sig): return np.cos(k)*np.eye(2)+1j*np.sin(k)*sig
R={}
# three-shift walk, step h along each axis (h=1 unit, or 1/2 in M units): U = e^{i kz sz} e^{i ky sy} e^{i kx sx}
def Uw(k,h=1.0): return ex(k[2]*h,sz)@ex(k[1]*h,sy)@ex(k[0]*h,sx)
rng=np.random.default_rng(2); mx=0
for _ in range(200):
    k=rng.uniform(-3,3,3); ph=np.angle(np.linalg.eigvals(Uw(k)))
    cE=np.cos(k[0])*np.cos(k[1])*np.cos(k[2])-np.sin(k[0])*np.sin(k[1])*np.sin(k[2])
    mx=max(mx,abs(np.cos(ph[0])-cE))
R['weyl_cosE_residual']=mx; print('Weyl 3-shift: cosE = cx cy cz - sx sy sz, resid',mx)
# series: E^2 to quartic
X,Y,Z,e=sp.symbols('kx ky kz eps')
c=sp.cos(e*X)*sp.cos(e*Y)*sp.cos(e*Z)-sp.sin(e*X)*sp.sin(e*Y)*sp.sin(e*Z)
t=sp.symbols('t')
ser=sp.series(c,e,0,7).removeO()
# E^2 from cos E = c:  E^2 = 2(1-c) + (1/3)(1-c)^2*... : use acos series: E^2 = 2u + u^2/3 + 4u^3/45, u=1-c
u=sp.expand(1-ser)
E2=sp.expand(2*u+u**2/3+4*u**3/45)
E2=sp.expand(sp.series(E2,e,0,7).removeO())
for p in (2,4,6): print('E^2 coeff eps^%d:'%p, sp.factor(E2.coeff(e,p)))
R['weyl_E2_k2']=str(sp.factor(E2.coeff(e,2))); R['weyl_E2_k4']=str(sp.factor(E2.coeff(e,4))); R['weyl_E2_k6']=str(sp.factor(E2.coeff(e,6)))
print(' quartic expanded:', sp.expand(E2.coeff(e,4)))
# support of one tick on the 8 corners: amplitude of psi after P^z_e3 P^y_e2 P^x_e1
def proj(sig,eps): return (np.eye(2)+eps*sig)/2
rng=np.random.default_rng(3); psi=rng.normal(size=2)+1j*rng.normal(size=2); psi/=np.linalg.norm(psi)
tot=0; rows=[]
for e1,e2,e3 in itertools.product((1,-1),repeat=3):
    a=proj(sz,e3)@proj(sy,e2)@proj(sx,e1)@psi; w=np.vdot(a,a).real; tot+=w; rows.append((e1,e2,e3,e1*e2*e3,round(w,6)))
print('support weights on corners (e1,e2,e3,product,weight):'); [print(' ',r) for r in rows]; print(' total',tot)
R['weyl_support_weights']=rows
# scan of 4-component coins on the 4 tetra links: D(k) G ; measure cone isotropy near k=0
s=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2.0
def D4(k): return np.diag(np.exp(1j*(s@k)))
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])/2.0
F=np.array([[np.exp(2j*np.pi*a*b/4) for b in range(4)] for a in range(4)])/2
J=np.ones((4,4))/2-np.eye(4)
coins={'Grover S=J/2-I':J,'-Grover':-J,'Hadamard4':H,'Fourier4':F,'Fourier4^*':F.conj(),'Had*diag(1,i,-1,-i)':H@np.diag([1,1j,-1,-1j])}
dirs=[np.array(v,float)/np.linalg.norm(v) for v in [(1,0,0),(1,1,0),(1,1,1),(1,2,3),(1,-1,-1)]]
for name,G in coins.items():
    G=np.array(G,complex); Ug=G
    ph0=np.sort(np.angle(np.linalg.eigvals(D4(np.zeros(3))@G)))
    # speeds: for each direction at eps=1e-3, the spread of phase offsets from each k=0 cluster
    out=[]
    for n in dirs:
        ph=np.sort(np.angle(np.linalg.eigvals(D4(1e-3*n)@G)))
        out.append(np.round((ph-ph0)/1e-3,3).tolist())
    print('coin',name,' k=0 phases',np.round(ph0,3)); [print('   dir',i,out[i]) for i in range(len(out))]
json.dump(R,open('results_dirac.json','w'),indent=1,default=str)
