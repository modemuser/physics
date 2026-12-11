import numpy as np, itertools, json
from lib import *
OUT={}
rng=np.random.default_rng(5)
# turn: flat bands at which eigenvalues
for th in (0.3,0.7,1.2):
    c=[]
    for _ in range(4):
        p=rng.uniform(0,2*np.pi,4)
        w=np.linalg.eigvals(bloch(p,4,th)); ph=np.sort(np.angle(w))
        # flat ones: those equal to +-e^{i th} up to 1e-9
        t=np.exp(1j*th)
        nf=int((np.abs(w-t)<1e-9).sum()); nm=int((np.abs(w+t)<1e-9).sum())
        c.append((nf,nm))
    OUT[f'turn_th{th}_counts_at_exp(i th),-exp(i th)']=c
# moving bands under turn: cos E = cos th * C? compare
p=rng.uniform(0,2*np.pi,4)
for th in (0.3,0.7):
    w=np.linalg.eigvals(bloch(p,4,th)); E=np.angle(w)
    mov=[e for e in E if abs(abs(np.exp(1j*e)-np.exp(1j*th))) >1e-8 and abs(np.exp(1j*e)+np.exp(1j*th))>1e-8]
    C=np.mean(np.cos(p))
    OUT[f'turn_th{th}_moving_cosE']=[float(np.cos(e)) for e in mov]
    OUT[f'turn_th{th}_cos(th)*C']=float(np.cos(th)*C)
# frozen projectors
def projectors(p,D,th=0.0):
    q=2*D; U=bloch(p,D,th); u=np.ones(q)/np.sqrt(q)
    K=[u]
    for n in range(q-1): K.append(U.conj().T@K[-1])
    K=np.array(K).T
    Uk,s,_=np.linalg.svd(K); r=int((s>1e-9*s[0]).sum())
    Pm=Uk[:,:r]@Uk[:,:r].conj().T
    return Pm,np.eye(q)-Pm,r
rk=[projectors(rng.uniform(0,2*np.pi,4),4)[2] for _ in range(20)]
OUT['mobile_rank_random_p']=rk
# frozen weight of a single-link start, averaged over p: exact (q-2)/q ; and localisation
for D in (2,3,4):
    q=2*D;L={2:48,3:24,4:14}[D]
    ps=2*np.pi*np.arange(L)/L
    tot=0; 
    # average over grid of P_f[l,l]
    grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T
    acc=np.zeros(q)
    for p in grid:
        _,Pf,_=projectors(p,D); acc+=np.real(np.diag(Pf))
    OUT[f'd{D-1}_frozen_share_single_link_mean_over_grid']=(acc/len(grid)).tolist()
    OUT[f'd{D-1}_(q-2)/q']=(q-2)/q
# localisation for D=4 (d=3): frozen part of e_0 in real space on L=16 grid: weight vs distance
L=16;D=4;q=8
ps=2*np.pi*np.arange(L)/L
grid=np.array(np.meshgrid(*([ps]*D),indexing='ij')).reshape(D,-1).T
Pf=np.zeros((len(grid),q,q),complex)
for n,p in enumerate(grid): Pf[n]=projectors(p,D)[1]
# geometry: s_i = (1/2)(eps_i); positions x = sum x_i s_i
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/2.
X=np.array(list(itertools.product(range(L),repeat=D)))
Xc=np.where(X>L//2,X-L,X)
pos=Xc@eps
r=np.linalg.norm(pos,axis=1)
tot=np.zeros(len(X)); res={}
shares={}
for l in range(q):
    col=Pf[:,:,l].reshape((L,)*D+(q,))    # psi_hat(p)=P_f e_l
    # real space psi(x) = 1/N sum psi_hat e^{ipx} -> ifft over the 4 axes
    psi=np.fft.ifftn(col,axes=tuple(range(D)))
    w=(np.abs(psi)**2).sum(-1).reshape(-1)
    tot+=w/q
OUT['frozen_single_link_total_weight']=float(tot.sum())
# but the origin site must be at 0 and lattice-coordinate distance includes ONLY the n-basis; M-> space is not injective (kernel Z w): 
# the w-direction (sum n_i) is invisible in space: sites differing by w are the same point; report both: by place and by projected position
for R in (0,0.5,1.0,1.5,2.0,3.0):
    OUT[f'frozen_weight_places_within_{R}_cubes_(space-projected_r,all_w_images)']=float(tot[r<=R+1e-9].sum())
# also by lattice distance in Z^4 (graph distance)
gd=np.abs(Xc).sum(1)
for g in range(0,7):
    OUT[f'frozen_weight_graph_dist<={g}']=float(tot[gd<=g].sum())
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(OUT,indent=1,default=str))
