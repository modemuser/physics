import numpy as np, itertools, json
np.set_printoptions(precision=5,suppress=True,linewidth=160)
res={}
# ---- Cl(5) Dirac square root of the walk's continuum law
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1,-1]).astype(complex); I2=np.eye(2)
g=[np.kron(sx,sx),np.kron(sx,sy),np.kron(sx,sz),np.kron(sy,I2)]   # 4 anticommuting
g5=np.kron(sz,I2)
for a in range(4):
    for b in range(4):
        assert np.allclose(g[a]@g[b]+g[b]@g[a],2*(a==b)*np.eye(4))
    assert np.allclose(g[a]@g5+g5@g[a],0)
assert np.allclose(g5@g5,np.eye(4))
s5=np.sqrt(5)
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/2
S=np.zeros((5,4)); S[:4,:3]=eps; S[:4,3]=-1/(2*s5); S[4,3]=2/s5
Gam=[g5/s5+sum(S[i,A]*g[A] for A in range(4)) for i in range(5)]
ok=all(np.allclose(Gam[i]@Gam[j]+Gam[j]@Gam[i],2*(i==j)*np.eye(4)) for i in range(5) for j in range(5))
print('five link matrices Gamma_i = g5/sqrt5 + s_i.gamma anticommute, square 1:',ok)
res['Gamma_clifford']=bool(ok)
rng=np.random.default_rng(3)
mx=0
for t in range(100):
    k=rng.normal(size=4)*0.5; nu=rng.normal()*0.4
    H=sum(Gam[i]*(S[i]@k-nu) for i in range(5))/s5
    ev=np.sort(np.linalg.eigvalsh(H)); pred=np.sqrt(k@k/5+nu**2)
    mx=max(mx,np.abs(ev-np.array([-pred,-pred,pred,pred])).max())
print('Dirac H=(1/sqrt5) sum Gamma_i p_i : bands +-sqrt(|k|^2/5+nu^2) doubly degenerate, max err',mx)
res['dirac_band_err']=mx
# spin content under 3D rotations of x3: J_ab = (i/4)[g_a,g_b]
J=[ (1j/4)*(g[1]@g[2]-g[2]@g[1]), (1j/4)*(g[2]@g[0]-g[0]@g[2]), (1j/4)*(g[0]@g[1]-g[1]@g[0]) ]
Jsq=sum(Ji@Ji for Ji in J); print('J^2 eigenvalues',np.round(np.linalg.eigvalsh(Jsq),6),'(spin 1/2: 0.75)')
res['J2']=[float(x) for x in np.linalg.eigvalsh(Jsq)]
# helicity of eigenstates along k=z, k_y=0, nu=0 and with hidden ky
k=np.array([0,0,0.3,0.0]); H=(g[2]*k[2]+0*g[0])/s5; 
for ky in (0.0,0.2):
    H=(g[2]*0.3+g[3]*ky)/s5 - 0.1*g5
    ev,V=np.linalg.eigh(H); hel=[np.real(V[:,i].conj()@J[2]@V[:,i]) for i in range(4)]
    print('ky',ky,'energies',ev,' J_z (helicity) of eigenstates',np.round(hel,4))
# ---- pair (two-quanta) continuum with the exact walk dispersion
def om(k): return np.arccos(np.mean(np.cos(S@k)))
K=0.3; Kv=np.array([0,0,K,0.0])
print('pair energy E(K,q) - omega(K), scalar band, K along z (3D axis):')
for q in (0.0,0.02,0.05,0.1):
    for name,dirn in (('x',[1,0,0,0]),('y(hidden)',[0,0,0,1]),('z(collinear)',[0,0,1,0])):
        qv=q*np.array(dirn,float); E=om(Kv/2+qv)+om(Kv/2-qv)
        print('  q=%.2f along %-13s  E-omega(K)=%.3e   (2c q^2/K=%.3e)'%(q,name,E-om(Kv),2*q**2/K/s5))
# ---- ladder table
from math import comb
print('\nladder table: n  q=n-8 links  d=q-1  pairs  S_q content  space metric d(d+1)/2  spacetime metric (d+1)(d+2)/2  on Coxeter ladder')
ladder={9,13,18,25,38}
rows=[]
for n in list(range(9,16))+[18,25,38]:
    q=n-8; d=q-1; pairs=comb(q,2)
    if q>=4: cont='1 + %d + %d'%(q-1,q*(q-3)//2)
    elif q==3: cont='1 + 2'
    elif q==2: cont='1'
    else: cont='-'
    rows.append(dict(n=n,q=q,d=d,pairs=pairs,content=cont,space=d*(d+1)//2,spacetime=(d+1)*(d+2)//2,ladder=n in ladder))
    print(rows[-1])
res['ladder']=rows
# restriction of the q(q-3)/2 irrep to S_{q-1}: [q-2,2] -> [q-3,2]+[q-2,1]: dims
for q in (4,5,6,7):
    a=q*(q-3)//2; b=(q-1)*(q-4)//2; c=(q-2)
    print('q=%d: [q-2,2] dim %d restricts to S_%d as [q-3,2] dim %d + [q-2,1] dim %d'%(q,a,q-1,b,c))
json.dump(res,open('<local-path>','w'),indent=1,default=str)
