"""The sigma -> infinity limit of the tick's moment sum_x x_b j_a(x), in k-space, exactly up to
finite differences at q = 0:  M_ba = Re[ i u^dag V_a d_b u + u^dag K_ba u ](q=0)
V_a(q) = sum_s O_s^dag alpha_a O_s, K_ba(q) = sum_s i O_s^dag alpha_a d_b O_s, alpha_a = -i G_a,
O_s(q) = (shifts of the group before sub-step s) . S8-rows of the group; u(q) = P_+(q) ref / norm."""
import numpy as np, json
from lib2186 import *
S16=np.zeros((16,16)); S16[:8,:8]=S8; S16[8:,8:]=S8
def Fq(a,q,G): return np.cos(q[a])*np.eye(4)-np.sin(q[a])*G[a]
def Os(q):
    """list of (axis a, alpha_a (4x4), O_s (4x16))"""
    out=[]
    for gi,(sl,G,order) in enumerate(GROUPS):
        O=S16[sl,:].astype(complex)
        for a in order:
            out.append((a,-1j*G[a],O.copy()))
            O=Fq(a,q,G)@O
    return out
def V_K(q,h=1e-6):
    V=[np.zeros((16,16),complex) for a in range(3)]; K=np.zeros((3,3,16,16),complex)
    base=Os(q)
    dO=[]
    for b in range(3):
        e=np.zeros(3); e[b]=h
        p=Os(q+e); mm=Os(q-e); dO.append([(P[2]-M[2])/(2*h) for P,M in zip(p,mm)])
    for i,(a,al,O) in enumerate(base):
        V[a]+=O.conj().T@al@O
        for b in range(3): K[b,a]+=1j*O.conj().T@al@dO[b][i]
    return V,K
def u_of(q,m,ref,TOL=1e-7):
    ph,Vv=eig_b(U_b(np.array([q]),m)); ph=ph[0]; Vv=Vv[0]
    ow=om_w(np.array([q]),m)[0]; ot=om_t(np.array([q]),m)[0]
    use=(np.abs(np.exp(1j*ph)-np.exp(-1j*ow))<TOL)|(np.abs(np.exp(1j*ph)-np.exp(-1j*ot))<TOL)
    P=Vv[:,use]@Vv[:,use].conj().T; v=P@ref; return v/np.linalg.norm(v), int(use.sum())
def moment_limit(m,ref,h=1e-4):
    V,K=V_K(np.zeros(3))
    u0=ref/np.linalg.norm(ref)
    M=np.zeros((3,3))
    du=[]
    for b in range(3):
        e=np.zeros(3); e[b]=h
        up,n1=u_of(e,m,ref); um,n2=u_of(-e,m,ref)
        # fix phase to u0
        up*=np.exp(-1j*np.angle(u0.conj()@up)); um*=np.exp(-1j*np.angle(u0.conj()@um))
        du.append((up-um)/(2*h))
    for b in range(3):
        for a in range(3):
            M[b,a]=np.real(1j*u0.conj()@V[a]@du[b]+u0.conj()@K[b,a]@u0)
    return M, [float(np.real(u0.conj()@V[a]@u0)) for a in range(3)]
def main():
    out=[]
    for m in [0.05,0.1,0.2,0.3,0.4,0.5,0.6,0.7,0.8,0.9,1.0,1.2]:
        refs,cnt=rest_refs(m)
        row=dict(m=m)
        for key in [('up','w'),('up','t')]:
            M,v0=moment_limit(m,refs[key])
            mz=M[0,1]-M[1,0]          # sum (x j_y - y j_x) per tick, per unit norm
            row[key[0]+'_'+key[1]]=dict(mz=mz,mx=M[1,2]-M[2,1],my=M[2,0]-M[0,2],sym_xy=M[0,1]+M[1,0],v0=v0)
        S=0.5
        mz=row['up_w']['mz']
        row['bN_per_S']=mz/S                 # spin coefficient of sum x x j_N
        row['aN_per_L']=1/np.tan(m)          # orbital coefficient (shell: v/q -> 1/tan m)
        row['gN']=row['bN_per_S']/row['aN_per_L']
        row['gN_t']=(row['up_t']['mz']/S)*np.tan(m)
        # symmetric source per unit J: spin part E*b/2 (E=m), orbital (E*a + 1)/2
        row['ratio_sym']=(m*row['bN_per_S']/2)/((m/np.tan(m)+1)/2)
        row['ratio_E']=(m*row['bN_per_S'])/(m/np.tan(m))
        out.append(row); print(json.dumps(row))
    json.dump(out,open('kmoment.json','w'),indent=1)

if __name__=="__main__": main()
