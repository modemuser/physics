import numpy as np, itertools, json
from lib import *
OUT={}
D=4;q=8;L=16
_,v,rev=links(D)
def step_th(psi,theta):
    # S_theta at each place: cos(th) S - i sin(th)
    S=S8(q)
    out=np.einsum('lm,...m->...l',S,psi)*np.cos(theta)[...,None]-1j*np.sin(theta)[...,None]*psi
    new=np.zeros_like(psi)
    for l in range(q):
        new[...,rev[l]]=np.roll(out[...,l],shift=tuple(v[l]),axis=tuple(range(D)))
    return new
X=np.array(np.meshgrid(*([np.arange(L)]*D),indexing='ij'))
c=L//2
def plaq_psi(i,j):
    psi=np.zeros((L,)*D+(q,),complex)
    y=np.array([c]*D); yi=y.copy(); yi[i]+=1; yj=y.copy(); yj[j]+=1
    for (z,k,s) in [(y,i,1),(yi,j,1),(yj,i,-1),(y,j,-1)]:
        z2=z.copy(); z2[k]+=1
        psi[tuple(z)+(k,)]+=s*0.5; psi[tuple(z2)+(D+k,)]+=-s*0.5
    return psi
gd=np.abs(X-c).sum(0)
def run(g,th0,T,direction=0):
    theta=th0+g*(X[direction]-c)
    psi=plaq_psi(0,1)
    rows=[]
    for t in range(1,T+1):
        psi=step_th(psi,theta)
        if t in (1,2,4,8,16,30):
            ps=psi.sum(-1)
            rows.append(dict(t=t,norm=float((np.abs(psi)**2).sum()),placesum_share=float((np.abs(ps)**2).sum()/8),near=float((np.abs(psi[gd<=3])**2).sum())))
    return rows
for th0 in (0.5,):
    for g in (0.0,0.01,0.03,0.1,0.3):
        OUT[f'g{g}_th0{th0}']=run(g,th0,30)
# a gradient along the all-ones (time-like w) direction and a transverse spatial gradient, one g
OUT['g0.03_gradient_along_n2']=run(0.03,0.5,30,direction=2)
json.dump(OUT,open('<local-path>','w'),indent=1)
for k,rows in OUT.items():
    print(k)
    for r in rows: print('  ',r)
