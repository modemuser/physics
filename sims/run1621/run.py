import numpy as np, sympy as sp, json, itertools
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=np.array(eps)/2.0
J=np.ones((4,4))
def Sth(t): return (np.cos(t)/2)*J-np.exp(1j*t)*np.eye(4)
def D(k): return np.diag(np.exp(1j*(s@k)))
def Wa(k,t): return D(-k)@Sth(t)@D(k)@Sth(t)
def Wb(k,t): return D(-k)@Sth(-t)@D(k)@Sth(t)
def phases(W): return np.sort(np.angle(np.linalg.eigvals(W)))
out={}
# unitarity and decomposition
t=0.7; S=J/2-np.eye(4); Pt=J/4; Ps=np.eye(4)-Pt
S_=Sth(t)
out['unitary_err']=float(np.abs(S_@S_.conj().T-np.eye(4)).max())
out['decomp_err']=float(np.abs(S_-(np.exp(-1j*t)*Pt-np.exp(1j*t)*Ps)).max())
out['decomp2_err']=float(np.abs(S_-(np.cos(t)*S-1j*np.sin(t)*np.eye(4))).max())
# exact char poly (sympy), symbols z_j via k
kx,ky,kz,T=sp.symbols('kx ky kz T',real=True)
x=sp.symbols('x')
c,sn=sp.cos(T),sp.sin(T)
def sps(sgn):
    return sp.Rational(1,2)*sp.cos(T)*sp.ones(4,4)-sp.exp(sgn*sp.I*T)*sp.eye(4)
ssym=[sp.Matrix([e*sp.Rational(1,2) for e in v]) for v in eps]
def Dsym(sg): return sp.diag(*[sp.exp(sg*sp.I*(kx*v[0]+ky*v[1]+kz*v[2])/2) for v in eps])
def charpoly(Wm):
    p=sp.Matrix(Wm).charpoly(x).all_coeffs()
    return [sp.simplify(sp.expand(sp.expand_complex(q).rewrite(sp.cos))) for q in p]
# numeric checks of structure of char poly: coefficients via traces
def cp_numeric(W): return np.poly(np.linalg.eigvals(W))
import random
# fit: for Wa, coefficients are functions of C,Sg and others; test det=1 and palindromic structure
for name,Wf in (('a',Wa),('b',Wb)):
    k=np.array([0.7,-0.4,1.1]);t=0.6
    out['det_'+name]=[complex(np.linalg.det(Wf(k,t))).real, complex(np.linalg.det(Wf(k,t))).imag]
# small-k: fit E^2 = m^2 + c^2 k^2 for each band via eigenphases
def bands(Wf,k,t): 
    W=Wf(k,t); ev=np.linalg.eigvals(W); return ev
def band_tracks(Wf,t,n,eps_=1e-3):
    # eigenphases at k=0 and at small k along direction n
    k0=np.zeros(3); ph0=np.sort(np.angle(np.linalg.eigvals(Wf(k0,t))))
    ph=np.sort(np.angle(np.linalg.eigvals(Wf(eps_*np.array(n),t))))
    return ph0,ph
res={}
for name,Wf in (('a',Wa),('b',Wb)):
    res[name]={}
    for t in [0.1,0.3,0.6,1.0,np.pi/4,1.3,np.pi/2]:
        ph0,_=band_tracks(Wf,t,[1,0,0])
        row={'k0_phases':ph0.tolist()}
        for nm,n in (('x',[1,0,0]),('d',[1,1,1]),('y',[0,1,0]),('o',[1,2,-1])):
            n=np.array(n,float);n/=np.linalg.norm(n)
            e=1e-3
            # slope of eigenphase differences: track each k=0 eigenphase degenerate cluster
            ph=np.sort(np.angle(np.linalg.eigvals(Wf(e*n,t))))
            row['kphases_'+nm]=ph.tolist()
        res[name][f'{t:.4f}']=row
out['smallk']=res
json.dump(out,open('<local-path>','w'),indent=1,default=str)
print(json.dumps({k:out[k] for k in out if k!='smallk'},default=str))
for name in 'ab':
    for t,row in res[name].items():
        print(name,t,np.round(row['k0_phases'],4),np.round(row['kphases_x'],5),np.round(row['kphases_d'],5))
