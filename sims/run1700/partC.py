from lib import *
from partAB import pocket
from collections import Counter
import json, math, itertools
SM = standard_model.build(); COPY=SM["COPY"]; MEMBER=SM["member"]; LAB=standard_model.LAB
R8=e8.ROOTS
OUT={}
x=sp.symbols('x')
for N,h in [(9,5),(13,8),(21,8)]:
    R={}
    C,Fm,Gm,T,K = pocket(N,h)
    Bm=sp.Matrix(K).T; G=Bm.T*C*Bm
    Tm=(Bm.T*Bm).inv()*Bm.T*(T*Bm)
    # commutant dims over Q of T and of T^2 (or T^(h//2 ...)) in End(V)
    def commutant_dim(M):
        n=4; syms=sp.symbols('z0:16'); X=sp.Matrix(4,4,syms)
        eqs=list(X*M-M*X)
        sol=sp.linsolve(eqs,syms)
        s=list(sol)[0]
        free=set().union(*[e.free_symbols for e in s])
        return len(free)
    R['commutant_dim_T']=commutant_dim(Tm)
    if h==8:
        J=Tm**2
        assert J*J==-sp.eye(4)
        R['commutant_dim_J']=commutant_dim(J)
        # isometry check
        R['J_orthogonal']=bool(J.T*G*J==G)
        # J antisymmetric w.r.t G? G J antisymmetric
        R['GJ_antisym']=bool((G*J).T==-(G*J))
    # Aut(V): brute force over images of basis
    sv=short_vectors(G,int(max(G[i,i] for i in range(4))))
    cand=[]
    Gint=G
    allv=[c for n,l in sv.items() for c in l]
    Gf=[[int(G[i,j]) for j in range(4)] for i in range(4)]
    def ip(c,d): return sum(c[i]*Gf[i][j]*d[j] for i in range(4) for j in range(4))
    cands=[[c for c in allv if ip(c,c)==Gf[i][i]] for i in range(4)]
    auts=[]
    def rec(i,ch):
        if i==4:
            auts.append(tuple(ch)); return
        for c in cands[i]:
            if all(ip(c,ch[j])==Gf[i][j] for j in range(i)):
                rec(i+1,ch+[c])
    rec(0,[])
    # each aut as matrix with columns images
    Aut=[sp.Matrix(a).T for a in auts]  # columns = images of basis vectors (coordinates)
    R['order_Aut_V']=len(Aut)
    # centralizer of T in Aut
    cent=[A for A in Aut if A*Tm==Tm*A]
    R['order_centralizer_T_in_Aut']=len(cent)
    # elements squaring to -1
    R['n_Aut_square_minus1']=sum(1 for A in Aut if A*A==-sp.eye(4))
    R['n_Aut_commuting_with_J_squaring_-1']=sum(1 for A in Aut if A*A==-sp.eye(4) and (h!=8 or A*(Tm**2)==(Tm**2)*A))
    # powers of T in Aut: order of T
    o=1; M=Tm
    while M!=sp.eye(4): M=M*Tm; o+=1
    R['order_T_on_V']=o
    # quaternion pair inside Aut: A,B with A^2=B^2=-1, AB=-BA, both commuting with J?
    q_pairs=0; qpairs_cJ=0
    sq=[A for A in Aut if A*A==-sp.eye(4)]
    for A in sq:
        for B in sq:
            if A*B==-B*A:
                q_pairs+=1
                if h==8 and A*Tm**2==Tm**2*A and B*Tm**2==Tm**2*B: qpairs_cJ+=1
    R['n_anticommuting_pairs_squaring_-1']=q_pairs; R['n_such_pairs_commuting_with_J']=qpairs_cJ
    # T's own pair: does T^2 anticommute pair with something commuting with T
    qT=0
    for A in sq:
        for B in sq:
            if A*B==-B*A and A*Tm==Tm*A and B*Tm==Tm*B: qT+=1
    R['n_quaternion_pairs_commuting_with_T']=qT
    # plane decomposition numerically & plane norms for root projections
    Gn=np.array(G.tolist(),dtype=float); Tn=np.array(Tm.tolist(),dtype=float)
    ev,evec=np.linalg.eig(Tn)
    ang=sorted(set(round(abs(math.atan2(e.imag,e.real)),6) for e in ev))
    R['angles_rad']=ang; R['angles_over_pi']=[a/math.pi for a in ang]
    # real invariant planes: projectors onto eigenspaces for angle pair
    def plane_proj(a):
        # projector Pi = prod over other eigenvalue pairs ... use polynomial: (T^2 - 2cos(b) T + 1) for other angles b
        P=np.eye(4)
        for b in ang:
            if abs(b-a)>1e-6: P=P@(Tn@Tn-2*math.cos(b)*Tn+np.eye(4))/(2-2*math.cos(b-a) if False else 1)
        # normalise: P maps onto plane a; make idempotent
        # idempotent normalisation via P/ (value on plane)
        # find scalar c with (cP)^2=cP
        P2=P@P
        c=np.trace(P)/np.trace(P2) if abs(np.trace(P2))>1e-12 else 1
        return c*P
    planes=[plane_proj(a) for a in ang]
    R['plane_idempotent_ok']=[bool(np.allclose(p@p,p,atol=1e-8)) for p in planes]
    # plane-norms of the minimal vectors and the (matter) root projections
    Gi=np.linalg.inv(Gn)
    def coords(r):
        v=sp.Matrix(list(r)+[0]*(N-8)); p=Bm.T*C*v
        return np.array([float(t) for t in (G.inv()*p)])
    def pnorms(c): return [float(c@p.T@Gn@p@c) for p in planes]
    minv=[ [int(sum(c[i]*K[i][j] for i in range(4))) for j in range(1)] for c in sv[min(sv)] ]
    mv=[np.array(c,dtype=float) for c in sv[min(sv)]]
    R['plane_norms_of_shortest']=sorted(set(tuple(round(t,6) for t in pnorms(c)) for c in mv))
    # roots: zero roots, copies: plane norm pairs
    stat={}
    for r in R8:
        c=COPY.get(r)
        if c in LAB:
            cc=coords(r); pn=tuple(round(t,6) for t in pnorms(cc))
            stat.setdefault(str(c),Counter())[pn]+=1
    R['root_plane_norms']={k:{str(a):b for a,b in sorted(v.items())} for k,v in stat.items()}
    print("=====",N,h)
    for k,v in R.items(): print(k,v)
    OUT[f"E{N}"]=R
json.dump(OUT,open('partC.json','w'),default=str)
