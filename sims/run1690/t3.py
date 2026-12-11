from lib90 import *
out={}
S8=np.ones((8,8))/4-np.eye(8)
# --- (1) second-order form
revmap=[ (i+4)%8 for i in range(8)]   # Rev swaps blocks: link i <-> link i+4 (opposite corners)
def M2(k):
    Dk=np.diag(D(k)); M=np.zeros((64,64),complex)
    for j in range(8):
        for kk in range(8):
            l=revmap[kk]
            for m in range(8):
                M[l*8+m, j*8+kk]+= S8[m,l]*Dk[kk]
    return M
rng=np.random.default_rng(5); errs=[]
from scipy.optimize import linear_sum_assignment
for _ in range(5):
    k=rng.uniform(-2,2,3); ev=np.linalg.eigvals(Unet(k)); e2=np.linalg.eigvals(M2(k)); nz=np.abs(e2)>1e-9; e2=e2[nz]
    C=np.abs(ev[:,None]-e2[None,:]); r,c=linear_sum_assignment(C); errs.append(float(C[r,c].max()))
out['second_order_vs_U_max_err']=errs; out['second_order_nonzero_count']=int(nz.sum())
# --- helicity content of the (in,out) pair table of ONE net walker (moving band), K along z and (111)
corn=np.array(order,float)/2   # link vectors s_i (corner/2)
def helic(h,n):
    """h 3x3 complex tensor; decompose w.r.t. axis n into |m| components of sym traceless + trace"""
    n=u_unit(n); a=np.cross(n,[1,0,0]); 
    if np.linalg.norm(a)<1e-6: a=np.cross(n,[0,1,0])
    e1=u_unit(a); e2=np.cross(n,e1)
    B=np.array([e1,e2,n])  # rows
    t=B@h@B.T
    hs=(t+t.T)/2
    tr=np.trace(hs)/3; hs0=hs-tr*np.eye(3)
    w0=abs(tr)**2*3+abs(hs0[2,2])**2*1.5     # trace and zz (m=0)
    w1=2*(abs(hs0[0,2])**2+abs(hs0[1,2])**2)*1.0  # m=+-1 (symmetric ones)
    w2=(abs(hs0[0,0]-hs0[1,1])**2/2+2*abs(hs0[0,1])**2)  # m=+-2
    tot=np.sqrt(np.sum(abs(hs0)**2)+3*abs(tr)**2)  # not needed
    return dict(m0=float(w0),m1=float(w1),m2=float(w2))
hel={}
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('123',[1,2,3])]:
    n=u_unit(n); K=0.2; k=K*n/2; Un=Unet(k); w,V=np.linalg.eig(Un)
    i=int(np.argmax(np.abs(np.angle(w))*(np.abs(np.angle(w))<2.5))); a=V[:,i]/np.linalg.norm(V[:,i])
    # event amplitudes E_jk = S_kj a_j ; pair content h_ab = sum_jk E_jk s_j^a s_k^b
    E=np.array([[S8[kk,j]*a[j] for kk in range(8)] for j in range(8)])
    h=np.einsum('jk,ja,kb->ab',E,corn,corn)
    hel[name]=dict(phase_over_K=float(np.angle(w[i])/K),**helic(h,n))
out['one_walker_event_pair_helicity']=hel
# --- (2) turn table content under O_h
els=[]
for p in itertools.permutations(range(3)):
    for s in itertools.product([1,-1],repeat=3):
        R=np.zeros((3,3))
        for r,(c,sg) in enumerate(zip(p,s)): R[r,c]=sg
        els.append(R)
def cls(R):
    det=round(np.linalg.det(R)); Rp=det*R; tr=round(np.trace(Rp))
    if tr==3: c='E'
    elif tr==0: c='C3'
    elif tr==1: c='C4'
    else: c='C2' if np.allclose(Rp,np.diag(np.diag(Rp))) else "C2'"
    return det,c
chi={'A1':dict(E=1,C3=1,**{"C2'":1,'C4':1,'C2':1}),'A2':dict(E=1,C3=1,**{"C2'":-1,'C4':-1,'C2':1}),'E':dict(E=2,C3=-1,**{"C2'":0,'C4':0,'C2':2}),
     'T1':dict(E=3,C3=0,**{"C2'":-1,'C4':1,'C2':-1}),'T2':dict(E=3,C3=0,**{"C2'":1,'C4':-1,'C2':-1})}
irreps=[(nm+p,nm,p) for nm in chi for p in ('g','u')]
def chiof(nm,p,R):
    det,c=cls(R); return chi[nm][c]*(1 if (p=='g' or det==1) else -1)
tidx={tuple(t):i for i,t in enumerate(order)}
def perm_of(R):
    return [tidx[tuple(int(round(x)) for x in R@np.array(order[i]))] for i in range(8)]
def rep_matrix(R,space):
    pm=perm_of(R); P=np.zeros((8,8)); 
    for i in range(8): P[pm[i],i]=1
    if space=='full64':   # X -> P X P^T on 8x8 matrices flattened
        return np.kron(P,P)
    return None
def content(basis,name):
    """basis: columns spanning an invariant subspace of the 64-dim matrix space; irreps multiplicity by characters"""
    Bq,_=np.linalg.qr(basis)
    res={}
    for ir,nm,p in irreps:
        ch=0
        for R in els:
            ch+=chiof(nm,p,R)*np.trace(Bq.T@rep_matrix(R,'full64')@Bq)
        d={'A':1,'E':2,'T':3}[nm[0]]
        res[ir]=round(float(ch*d/len(els)/d),3)   # multiplicity = (1/|G|) sum chi* chi_rep
    return res
# invariant subspaces: diagonal matrices (8), sym offdiag (28), antisym (28)
def unit(i,j): v=np.zeros(64); v[i*8+j]=1; return v
diag=np.array([unit(i,i) for i in range(8)]).T
off=np.array([unit(i,j)+unit(j,i) for i in range(8) for j in range(i+1,8)]).T
anti=np.array([unit(i,j)-unit(j,i) for i in range(8) for j in range(i+1,8)]).T
out['content_diag8']=content(diag,'diag'); out['content_offdiag_sym28']=content(off,'off'); out['content_antisym28']=content(anti,'anti')
# first-order variations of the turn table from unitary deformations S -> S exp(tA)
A_basis=[]
for i in range(8):
    for j in range(i+1,8):
        A=np.zeros((8,8)); A[i,j]=1; A[j,i]=-1; A_basis.append(A)
cols=[]
for A in A_basis:
    dS=S8@A; dT=2*S8*dS    # d(S_ij^2) = 2 S_ij dS_ij
    cols.append(dT.ravel())
Img=np.array(cols).T
u,s,vh=np.linalg.svd(Img); rk=int((s>1e-9).sum()); Bimg=u[:,:rk]
out['turn_table_first_order_image_dim']=rk
# image is not O_h-invariant necessarily (S8 is perm invariant so yes invariant). content
out['turn_table_first_order_image_content']=content(Bimg,'img')
# symmetric part of image (probabilities table made symmetric) 
Sym=(Img+Img.reshape(8,8,28).transpose(1,0,2).reshape(64,28))/2
u,s,vh=np.linalg.svd(Sym); rk2=int((s>1e-9).sum()); out['turn_table_first_order_sym_image_dim']=rk2; out['turn_table_first_order_sym_image_content']=content(u[:,:rk2],'imgs')
for k_,v in out.items(): print(k_,v)
json.dump(out,open('res3.json','w'),indent=1,default=float)
