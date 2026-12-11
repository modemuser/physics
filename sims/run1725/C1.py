# C1: the composite on the net's four links; decomposition under the cube/tetrahedral group (A1, E, T2); helicity content
import os,json
from lib25 import *
HERE=os.path.dirname(os.path.abspath(__file__))
EPS4=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)],float)    # link directions eps_i (s_i = eps_i/2)
# 1. dictionary: the walker's 8 labels are the four link ends and their opposites; PHI rows
print('PHI rows (x sqrt8):'); print(np.round((PHI*np.sqrt(8)).real,3))
# find the label permutation matching eps_i
rows=np.sign((PHI*np.sqrt(8)).real)
match=[]
for j in range(8):
    for i in range(4):
        for s in (1,-1):
            if np.allclose(rows[j],s*EPS4[i]): match.append((j,i,s))
print('label j -> (link i, sign):',match)
# check v = PHI e for a band vector (weight in triplet) and Sum_i v_i = 0
for d in ([0,0,1],[1,1,1],[1,2,3]):
    n=np.array(d,float); n/=np.linalg.norm(n); k=0.4*n
    e,p,v=pol(k); print(d,'|v-PHI e|=%.1e'%np.linalg.norm(v-PHI@e),' sum over four forward link ends: %.1e'%abs(sum(v[j] for (j,i,s) in match if s==1)),' sum of all 8: %.1e'%abs(v.sum()))
# 2. pair counts: P_ij = s_i^a s_j^b h_ab with s=eps/2 ; the six-by-six map and its determinant; gauge B inverse
S=EPS4/2; pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
idx=[(0,0),(1,1),(2,2),(1,2),(2,0),(0,1)]
M=np.zeros((6,6))
for r,(i,j) in enumerate(pairs):
    for c,(a,b) in enumerate(idx):
        M[r,c]=S[i,a]*S[j,b]*(1 if a==b else 1)+ (S[i,b]*S[j,a] if a!=b else 0)
print('det of h(6 sym comps)->P_ij (P=s_i^a s_j^b h_ab):',np.linalg.det(M))
# 3. composite from the actual walker band: link-end products vs P_ij
LINKOF={0:0,1:3,2:1,3:2}      # label j (0..3) -> link i (read off the sign rows above); labels 4..7 repeat 0..3 in the triplet sector
def lk(v):
    a=np.zeros(4,complex)
    for j in range(4): a[LINKOF[j]]=v[j]
    return a
res={}
Pm=np.zeros((3,3))
for nm,d in (('z',[0,0,1]),('110',[1,1,0]),('111',[1,1,1]),('123',[1,2,3])):
    n=np.array(d,float); n/=np.linalg.norm(n)
    for K in (0.2,0.8):
        k1=0.5*K*n; k2=0.5*K*n
        e1,_,v1=pol(k1); e2,_,v2=pol(k2)
        h=np.outer(e1,e2); hs=(h+h.T)/2
        a1=lk(v1); a2=lk(v2)
        link=np.array([[a1[i]*a2[j] for j in range(4)] for i in range(4)])    # ten (sym) numbers h_ij = psi_i psi_j
        link=(link+link.T)/2
        P=np.array([S[i]@hs@S[j] for (i,j) in pairs])           # pair counts of h_ab
        Lij=np.array([link[i,j] for (i,j) in pairs])
        ratio=Lij/P
        rowsum=np.abs(link.sum(1)).max()
        # decomposition of hs into A1, E, T2 (Frobenius-normalised): weights
        tr=np.trace(hs)/np.sqrt(3); 
        eE=[(hs[0,0]-hs[1,1])/np.sqrt(2),(2*hs[2,2]-hs[0,0]-hs[1,1])/np.sqrt(6)]
        eT=[np.sqrt(2)*hs[1,2],np.sqrt(2)*hs[2,0],np.sqrt(2)*hs[0,1]]
        tot=np.linalg.norm(hs)**2
        wA=abs(tr)**2/tot; wE=sum(abs(x)**2 for x in eE)/tot; wT=sum(abs(x)**2 for x in eT)/tot
        # helicity weights of the symmetric tensor: eigen-decomposition of S_n (x) 1 + 1 (x) S_n on Sym^2(C^3) (6 dim)
        S2=np.kron(sn(n),np.eye(3))+np.kron(np.eye(3),sn(n)); vec=hs.reshape(9)
        w,V=np.linalg.eigh(S2); wm={}
        for m in (-2,-1,0,1,2): 
            sel=np.abs(w-m)<1e-6; wm[m]=float(np.linalg.norm(V[:,sel].conj().T@vec)**2/np.vdot(vec,vec).real) if sel.any() else 0.0
        res['%s_K%.1f'%(nm,K)]=dict(link_over_P_min=float(ratio.real.min()),link_over_P_max=float(ratio.real.max()),rowsum=float(rowsum),A1=float(wA),E=float(wE),T2=float(wT),hel=wm,
            traceless_hel2_fraction=(wm[2]+wm[-2])/(1-wA) if wA<1 else None)
        print(nm,K,'link/P in [%.6f, %.6f] rowsum %.1e | A1 %.4f E %.4f T2 %.4f | helicity weights m=-2..2: %s'%(ratio.real.min(),ratio.real.max(),rowsum,wA,wE,wT,[round(wm[m],5) for m in (-2,-1,0,1,2)]))
json.dump(res,open(HERE+'/C1.json','w'),indent=1)
