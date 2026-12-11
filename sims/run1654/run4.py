from lib54 import *
import itertools
OUT={}
w=np.array([.5,.5,.5,.5]); wi=np.array([.5,-.5,-.5,-.5])
P=Lm(w)@Rm(wi)
print('P = Ad_w: P L_x P^-1 = L_y?',abs(P@L[0]@P.T-L[1]).max(),' P L_y P^-1=L_z',abs(P@L[1]@P.T-L[2]).max(),' E_x->E_y',abs(P@Ea[0]@P.T-Ea[1]).max(),'  P^3=1',abs(np.linalg.matrix_power(P,3)-np.eye(4)).max())
print('P (link permutation?):\n',np.round(P).astype(int))
M=[1j*L[a] for a in range(3)]
# eigen-bases of M_x
ev,V=np.linalg.eigh(M[0]); 
plus=V[:,ev>0]; minus=V[:,ev<0]
# finite U(2) group: Clifford with 8th-root phases
def gen_group():
    H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j]); ph=np.exp(1j*np.pi/4)*np.eye(2)
    gens=[H,S,ph]; seen={}; 
    def key(g): return tuple(np.round(g.flatten()*1e6).astype(complex).tolist()) if False else tuple(np.round(np.r_[g.real.flatten(),g.imag.flatten()],5)+0.0)
    frontier=[np.eye(2,dtype=complex)]; seen[key(frontier[0])]=frontier[0]
    while frontier:
        new=[]
        for g in frontier:
            for h in gens:
                x=h@g; kx=key(x)
                if kx not in seen: seen[kx]=x; new.append(x)
        frontier=new
    return list(seen.values())
G2=gen_group(); print('2x2 group size',len(G2))
# also include the real structure: bases of plus/minus are fixed up to this group
def Wfrom(gp,gm):
    return np.hstack([plus@gp, minus@gm])   # columns 0,1 -> plus ; 2,3 -> minus  (E_x = diag(+,+,-,-))
assert np.allclose(np.diag(Ea[0]),[1,1,-1,-1])
Eplus=np.diag([1,1,-1,-1])
def nnz(X,t=1e-9): return int((abs(X)>t).sum())
best=[]
# NOTE plus/minus columns come from eigh in arbitrary basis; also allow general mixing through the group acting on a nice starting basis
u1=np.array([1,1j,0,0])/np.sqrt(2); u2=np.array([0,0,1,1j])/np.sqrt(2)
v1=np.array([1,-1j,0,0])/np.sqrt(2); v2=np.array([0,0,1,-1j])/np.sqrt(2)
plus=np.array([u1,u2]).T; minus=np.array([v1,v2]).T
assert np.allclose(M[0]@plus,plus) and np.allclose(M[0]@minus,-minus)
rows=[]
for ip,gp in enumerate(G2):
    Wp=plus@gp
    for im,gm in enumerate(G2):
        W=np.hstack([Wp,minus@gm])
        T=P@W.conj().T@P.T@W      # T_yx = W_y^dag W_x
        Q=W.conj().T@P.T@W
        rows.append((nnz(T),nnz(W),ip,im,W,T))
rows.sort(key=lambda r:(r[0],r[1]))
print('best nnz(T_yx):',[(r[0],r[1]) for r in rows[:10]])
cnt={}
for r in rows: cnt[r[0]]=cnt.get(r[0],0)+1
print('histogram nnz(T):',sorted(cnt.items()))
def show(X): return np.array2string(np.round(X*np.sqrt(2)**2,3),max_line_width=200)
nn=rows[0][0]
cands=[r for r in rows if r[0]==nn]
# prefer real T and small nnz(W)
def isreal(X): return abs(X.imag).max()<1e-9
cr=[r for r in rows if isreal(r[5])]
print('number with T real:',len(cr),' with T real and min nnz:',min([r[0] for r in cr]) if cr else None)
OUT['hist_nnzT']=sorted(cnt.items())
OUT['n_T_real']=len(cr)
pick=sorted(cr,key=lambda r:(r[0],r[1]))[0] if cr else rows[0]
W=pick[4]; T=pick[5]
print('chosen W (x2):\n',np.round(W*np.sqrt(2),3)); print('T_yx real? nnz',pick[0],'\n',np.round(T,3))
print('check W E_x W^dag = iL_x:',abs(W@Ea[0]@W.conj().T-M[0]).max())
np.save('<local-path>',W)
# is T a signed permutation / in the quaternion group?
def is_signed_perm(X): 
    return isreal(X) and all((abs(X)>1e-9).sum(0)==1) and all((abs(X)>1e-9).sum(1)==1)
print('T signed perm?',is_signed_perm(T))
# T relation to quaternion mult: check if T = L_u R_v for a Hurwitz unit pair, or conj etc.
units=[np.array(q) for q in itertools.product([1,-1],[0],[0],[0])]
hur=[]
for s in itertools.product([1,-1],repeat=4):
    hur.append(np.array([s[0],0,0,0])); 
base=[np.eye(4)[i]*s for i in range(4) for s in (1,-1)]+[np.array(s)/2 for s in itertools.product([.5,-.5],repeat=4) for s in [tuple(2*np.array(s))]]
base=[np.array(b,float) for b in base]
found=[]
for u in base:
    for v in base:
        X=Lm(u)@Rm(v)
        for Cflag in (0,1):
            Y=X@(np.diag([1,-1,-1,-1]) if Cflag else np.eye(4))
            if isreal(T) and abs(Y-T).max()<1e-9: found.append((u.tolist(),v.tolist(),Cflag))
print('T = L_u R_v (C) for Hurwitz u,v:',found[:4])
OUT['T_quaternion_form']=found[:4]
OUT['T']=np.round(T,4).tolist()
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
