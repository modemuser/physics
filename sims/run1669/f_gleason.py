import numpy as np, json
from scipy.optimize import linprog
L=np.load('lines.npy'); U=L/np.sqrt(2)   # unit vectors
G=np.rint(L@L.T).astype(int); orth=(G==0)
nb=[set(np.nonzero(orth[i])[0]) for i in range(120)]
frames=[]
def ext(cl,cands):
    if len(cl)==8: frames.append(cl); return
    for c in sorted(cands):
        if c>cl[-1]: ext(cl+[c],cands&nb[c])
for i in range(120): ext([i],nb[i])
print(len(frames))
A=np.zeros((len(frames),120))
for r,f in enumerate(frames): A[r,f]=1
out={'n_frames':len(frames)}
# every line in how many frames
out['frames_per_line']=[int(x) for x in sorted(set(A.sum(0).astype(int)))]
# solution space of A w = c 1
Aug=np.hstack([A,-np.ones((len(frames),1))])
sv=np.linalg.svd(Aug,compute_uv=False); null_aug=int(np.sum(sv<1e-9))+max(0,Aug.shape[1]-len(sv))
print('rank A',np.linalg.matrix_rank(A),'rank [A,-1]',np.linalg.matrix_rank(Aug),'nullity [A,-1]',null_aug)
out['rank_A']=int(np.linalg.matrix_rank(A)); out['rank_Aug']=int(np.linalg.matrix_rank(Aug)); out['solution_space_dim_(w,c)']=null_aug
# B: 120 x 36 map M -> u^T M u
idx=[(i,j) for i in range(8) for j in range(i,8)]
B=np.zeros((120,36))
for t,(i,j) in enumerate(idx):
    B[:,t]=U[:,i]*U[:,j]*(1 if i==j else 2)
out['rank_B']=int(np.linalg.matrix_rank(B))
# is image of B inside the solution space? A B has constant rows?
AB=A@B
tr=np.array([1.0 if i==j else 0.0 for (i,j) in idx])
out['AB_equals_ones_trace_err']=float(np.max(np.abs(AB-np.outer(np.ones(len(frames)),tr))))
# solutions space = image(B)? compare dimension: nullity_aug == rank_B ?
out['solution_space_equals_image_of_B']=bool(null_aug==out['rank_B'])
# positivity: LP over M (36 params) with trM=1, w_l>=0; minimise x^T M x
def minform(x):
    c=np.array([x[i]*x[j]*(1 if i==j else 2) for (i,j) in idx])
    res=linprog(c,A_ub=-B,b_ub=np.zeros(120),A_eq=tr[None,:],b_eq=[1.0],bounds=[(None,None)]*36,method='highs')
    return res
def tomat(m):
    M=np.zeros((8,8))
    for t,(i,j) in enumerate(idx): M[i,j]=M[j,i]=m[t]
    return M
rng=np.random.default_rng(0); worst=0; best=None
for trial in range(40):
    x=rng.normal(size=8); x/=np.linalg.norm(x)
    for it in range(6):
        r=minform(x); M=tomat(r.x); w,v=np.linalg.eigh(M); x=v[:,0]
    if w[0]<worst: worst=w[0]; best=M.copy()
print('most negative eigenvalue of an admissible M (trace 1, nonneg on all 120 lines):',worst)
out['min_eig_nonneg_on_lines']=float(worst)
if best is not None:
    wl=np.einsum('li,ij,lj->l',U,best,U); out['min_weight_on_lines_of_that_M']=float(wl.min()); out['eigs_of_that_M']=[float(e) for e in np.linalg.eigvalsh(best)]
    print(out['eigs_of_that_M'],wl.min())
# PSD admissible always fine; also: the uniform weight is M=I/8
json.dump(out,open('results_f.json','w'),indent=1,default=float)
print(out)
