from common import *
import json
res={}
cm=lambda A,B: float(abs(A@B-B@A).max())
R8=[np.kron(np.eye(2),Rr[a]) for a in range(3)]
L8=[np.kron(np.eye(2),L3[a]) for a in range(3)]
# generators and their planes
res['L_a^2+1']=[float(abs(L@L+np.eye(4)).max()) for L in L3]
res['L_x L_y - L_z, L_x L_y + L_y L_x']=[float(abs(Lx@Ly-Lz).max()),float(abs(Lx@Ly+Ly@Lx).max())]
planes={}
for nm,L in zip('xyz',L3):
    pl=[]
    for i in range(4):
        for j in range(i+1,4):
            if abs(L[i,j])>0.5: pl.append((i,j))
    planes[nm]=pl
res['2-planes (basis 1,i,j,k as 0..3) rotated by L_x,L_y,L_z in each block (fwd 0-3, back 4-7)']=planes
res['R_a^2+1, [R_a,L_b]']=[float(abs(Rr[a]@Rr[a]+np.eye(4)).max()) for a in range(3)],[[cm(Rr[a],L3[b]) for b in range(3)] for a in range(3)]
rng=np.random.default_rng(4); ks=[rng.uniform(-3,3,3) for _ in range(5)]
Dk=lambda k: blockD(k)
res['[R8_a, Rev], [R8_a, D(k)] max']=[max(cm(R,Rv) for R in R8),max(cm(R,Dk(k)) for R in R8 for k in ks)]
res['[R8_a, S8] (norm)']=[cm(R,S8) for R in R8]
res['[R8_a, V*] max']=max(cm(R,Vstar(k)) for R in R8 for k in ks)
# V* = -Rev D + 2 Rev D w w^T  (H-linear part + real rank-one kick)
k=ks[0]; V=Vstar(k); H=-Rv@Dk(k)
res['V* - (-RevD + 2 RevD |w><w|)']=float(abs(V-(H+2*Rv@Dk(k)@np.outer(w0,w0))).max())
res['H=-Rev D is right-H-linear: max [R8_a,H]']=max(cm(R,-Rv@Dk(k)) for R in R8 for k in ks)
# complex tick V'_n
n=(1,0,0); Pc=Pproj([w0,np.kron(np.eye(2),Rn(n))@w0]); Vp=lambda k: Rv@Dk(k)@(2*Pc-I8)
res['V\'_x = -Rev D + 2 Rev D P_c, kick rank']=int(round(np.trace(Pc)))
res['V\'_x C-linear (R_x): ']=max(cm(R8[0],Vp(k)) for k in ks)
res['V\'_x vs R_y,R_z']=[max(cm(R8[a],Vp(k)) for k in ks) for a in (1,2)]
# kick ranks and the K-line ladder
res['kick rank ladder: line over R (V*) / C (V\'_n) / H (S\'=Rev): ranks 1,2,4; commutant dims']=[len(commutant(Vstar,KS)),len(commutant(lambda k:tick(k,coin((1,0,0))),KS)),len(commutant(lambda k:tick(k,coin(None,quat=True)),KS))]
# commutator of V* with R8_a, rank
k=ks[1]
res['rank of [R8_x, V*] (real kick: 2 expected)']=int(np.linalg.matrix_rank(R8[0]@Vstar(k)-Vstar(k)@R8[0],tol=1e-9))
# H-structure: is there an anti-linear? skip.
json.dump(res,open('tB4_results.json','w'),indent=1,default=str)
for a,b in res.items(): print(a,b)
