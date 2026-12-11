import itertools, json, numpy as np
from fractions import Fraction
RES={}
pairs=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
idx={p:k for k,p in enumerate(pairs)}
def lam2(perm):  # action on e_i^e_j -> e_pi(i)^e_pi(j) on 6-dim basis
    M=np.zeros((6,6))
    for (i,j),k in idx.items():
        a,b=perm[i],perm[j]
        if a<b: M[idx[(a,b)],k]=1
        else: M[idx[(b,a)],k]=-1
    return M
def ctype(p):
    # cycle type
    seen=set(); ct=[]
    for s in range(4):
        if s in seen: continue
        l=0;x=s
        while x not in seen: seen.add(x); x=p[x]; l+=1
        ct.append(l)
    return tuple(sorted(ct))
chiT1={(1,1,1,1):3,(1,1,2):-1*-1,(1,3):0,(2,2):-1,(4,):1}
# T_d classes: E:(1,1,1,1) ; sigma_d: transposition (1,1,2); C3:(1,3); C2:(2,2); S4:(4,)
chiT1={(1,1,1,1):3,(1,1,2):-1,(1,3):0,(2,2):-1,(4,):1}
chiT2={(1,1,1,1):3,(1,1,2):1,(1,3):0,(2,2):-1,(4,):-1}
G=list(itertools.permutations(range(4)))
def proj(chi,sub=None):
    S=G if sub is None else sub
    return sum(chi[ctype(g)]*lam2(g) for g in S)*3/len(S)
P1=proj(chiT1); P2=proj(chiT2)
print('rank T1,T2:',np.linalg.matrix_rank(P1),np.linalg.matrix_rank(P2), 'orthogonal:',np.allclose(P1@P2,0),'sum=1:',np.allclose(P1+P2,np.eye(6)))
RES['rank_T1_T2']=[int(np.linalg.matrix_rank(P1)),int(np.linalg.matrix_rank(P2))]
chars=[(ctype(g),np.trace(lam2(g))) for g in G]
RES['character_Lambda2_by_class']={str(k):float(v) for k,v in dict(chars).items()}
print('chi Lambda2 by class',RES['character_Lambda2_by_class'])
def vec(d):
    v=np.zeros(6)
    for (i,j),c in d.items():
        if i<j: v[idx[(i,j)]]+=c
        else: v[idx[(j,i)]]-=c
    return v
Om0=np.ones(6)   # ordered 2-form sum_{i<j} e_ij, chain order 1<2<3<4 (index 0..3)
print('|Omega0|^2',Om0@Om0,' T1 part',Om0@P1@Om0,' T2 part',Om0@P2@Om0)
RES['Omega0_norm2_T1_T2']=[float(Om0@Om0),float(Om0@P1@Om0),float(Om0@P2@Om0)]
# T1/T2 explicit bases: polar triple / axial triple. Which pairs: 
def show(name,v): print(name,dict((pairs[k],round(float(x),3)) for k,x in enumerate(v) if abs(x)>1e-9))
# 3-cycle (0 1 2) fixing link 3
c3=(1,2,0,3); M=lam2(c3)
w,V=np.linalg.eig(M)
inv=[V[:,k].real for k in range(6) if abs(w[k]-1)<1e-9]
# real invariant subspace via null space of M-1
U,S,Vt=np.linalg.svd(M-np.eye(6)); null=Vt[np.abs(S)<1e-9]
print('dim invariants of 3-cycle(0 1 2):',len(null))
star=vec({(0,3):1,(1,3):1,(2,3):1}); tri=vec({(0,1):1,(1,2):1,(2,0):1})
show('star',star); show('tri',tri)
print('star in T1/T2 norm2:',star@P1@star,star@P2@star,'  tri:',tri@P1@tri,tri@P2@tri,'  star.P1.tri',star@P1@tri,star@P2@tri)
RES['3cycle_invariants']={'dim':int(len(null)),'star_T1_T2':[float(star@P1@star),float(star@P2@star)],'tri_T1_T2':[float(tri@P1@tri),float(tri@P2@tri)]}
# Omega0 pairing
print('Omega0.star',Om0@star,' Omega0.tri',Om0@tri)
RES['Omega0_dot_star_tri']=[float(Om0@star),float(Om0@tri)]
# other 3-cycles fixing a different link: pairing Omega0 with their invariants
for f in range(4):
    others=[x for x in range(4) if x!=f]
    st=vec({(min(f,o),max(f,o)):(1 if f<o else -1) for o in others})  # e_f ^ e_o ... orientation e_f^(sum e_o)
    # e_f ^ e_o: sign + if f<o
    st=np.zeros(6)
    for o in others:
        if f<o: st[idx[(f,o)]]+=1
        else: st[idx[(o,f)]]-=1
    a,b,c=others
    tr=vec({(a,b):1,(b,c):1,(c,a):1})
    print('fixed link',f+1,': Omega0.star(e_f^sum)=',Om0@st,' Omega0.tri(a->b->c)=',Om0@tr)
    RES[f'fixed{f+1}']=[float(Om0@st),float(Om0@tr)]
# chain reversal i->3-i
rev=(3,2,1,0); print('chain reversal on Omega0:', lam2(rev)@Om0)
RES['reversal_Omega0']=list(map(float,lam2(rev)@Om0))
# stabiliser of Omega0 in S4 (plain perm rep), up to sign
stab=[g for g in G if np.allclose(lam2(g)@Om0,Om0)]; stabm=[g for g in G if np.allclose(lam2(g)@Om0,-Om0)]
print('stabiliser of Omega0:',stab,' sign-flip elements:',stabm)
RES['stab_Omega0']=[str(stab),str(stabm)]
# consecutive-pairs form
chain=vec({(0,1):1,(1,2):1,(2,3):1}); print('chain form',chain, 'Om0.chain',Om0@chain, 'reversal:',lam2(rev)@chain)
stab_c=[g for g in G if np.allclose(lam2(g)@chain,chain)]; stab_cm=[g for g in G if np.allclose(lam2(g)@chain,-chain)]
print('stab chain form',stab_c,'sign-flip',stab_cm)
RES['chain_form']={'stab':str(stab_c),'signflip':str(stab_cm),'T1T2':[float(chain@P1@chain),float(chain@P2@chain)]}
# T-only (even perms): decomposition of Lambda2 into isotypic; dimension of space invariant under a Z3
even=[g for g in G if np.linalg.det(np.eye(4)[list(g)])>0]
print('T subgroup order',len(even))
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
