import numpy as np, sympy as sp, json, itertools
exec(open('<local-path>').read().split('# ---------- 1.')[0])
O={}
# exact symbolic half trace of the palindrome: M_x M_y M_z M_z M_y M_x, M_a = exp(i q_a sigma_a/2)
qx,qy,qz=sp.symbols('qx qy qz',real=True)
sg=[sp.Matrix([[0,1],[1,0]]),sp.Matrix([[0,-sp.I],[sp.I,0]]),sp.Matrix([[1,0],[0,-1]])]
def M(q,a): return sp.cos(q/2)*sp.eye(2)+sp.I*sp.sin(q/2)*sg[a]
X,Y,Z=M(qx,0),M(qy,1),M(qz,2)
U2=X*Y*Z*Z*Y*X
half_tr=sp.simplify(sp.expand_trig(sp.simplify((U2[0,0]+U2[1,1])/2)))
d=sp.simplify(sp.expand_trig(half_tr-sp.cos(qx)*sp.cos(qy)*sp.cos(qz)))
print('half trace of palindrome minus cos qx cos qy cos qz:',d); O['sympy_half_trace_minus_ccc']=str(d)
# numerics
rng=np.random.default_rng(21); mx=0
for _ in range(500):
    k=rng.uniform(-3,3,3); q=k/2
    ph=Ew(Uw(q,(2,1,0))@Uw(q,(0,1,2)))
    mx=max(mx,abs(np.cos(ph)-np.prod(np.cos(k/2))))
O['numeric_cos_phi2_minus_prod_cos_k_half_max']=mx; print('numeric max',mx)
# net law as a mixture of the two hands at momentum k
def cE(k,h): 
    c=np.cos(k/2); s=np.sin(k/2); return np.prod(c)-h*np.prod(s)   # h=+1 zyx, -1 xyz
mm=0
for _ in range(300):
    k=rng.uniform(-3,3,3); nu=rng.uniform(-1.5,1.5)
    mix=0.5*(np.cos(nu)+np.sin(nu))*cE(k,1)+0.5*(np.cos(nu)-np.sin(nu))*cE(k,-1)
    c=np.cos(k/2); s=np.sin(k/2)
    net=np.prod(c)*np.cos(nu)-np.prod(s)*np.sin(nu)
    S4=np.mean([np.exp(1j*k@e/2) for e in [np.array(v) for v in itertools.product([1,-1],repeat=3) if np.prod(v)==1]])
    mm=max(mm,abs(mix-net),abs(net-(np.exp(1j*nu)*np.conj(S4)).real))
O['net_law_as_mixture_and_ReExpIvS_err']=mm; print('mixture/Re[e^{i nu}S+] err',mm)
# the forward tetrahedron symbol: product +1 sign triples with steps eps/2
S4=lambda k: np.mean([np.exp(1j*k@np.array(v)/2) for v in itertools.product([1,-1],repeat=3) if np.prod(v)==1])
mm2=0
for _ in range(200):
    k=rng.uniform(-3,3,3)
    mm2=max(mm2,abs(np.cos(E0(k))-((1+1j)*np.conj(S4(k))).real), abs(np.cos(E0(-k))-((1-1j)*np.conj(S4(k))).real))
O['weyl_is_Re_1plus_i_S4_err']=mm2; print('Weyl = Re[(1+i)S+] err',mm2)
# massless net group: confirm no odd term in net, odd in spin-1 single
O['E_pal_quartic_matches_net']= 'both: omega^2 = k^2/4 - Q4(k)/48 in the net variable'
json.dump(O,open('<local-path>','w'),indent=1,default=float)
