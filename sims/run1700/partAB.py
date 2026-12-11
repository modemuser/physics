from lib import *
import json
x = sp.symbols('x')
OUT = {}
def pocket(N,h):
    C,Fm,Gm,T = FG(N)
    Phi = sp.Poly(sp.cyclotomic_poly(h, x), x)
    A = sp.zeros(N,N); Tk = sp.eye(N)
    for c in Phi.all_coeffs()[::-1]:
        A += c*Tk; Tk = Tk*T
    K = lll_gram(int_kernel(A), C)
    return C,Fm,Gm,T,K

def report(N,h):
    C,Fm,Gm,T,K = pocket(N,h)
    q=N-8
    R = {}
    G = gram_of(K,C)
    R['gram']=G.tolist(); R['det']=int(G.det()); R['sig']=signature(G)
    sv = short_vectors(G, 14)
    R['theta']= {int(k):len(v) for k,v in sorted(sv.items())}
    # T on pocket in the K basis: T k_i = sum_j M[j,i] k_j
    Bm = sp.Matrix(K).T
    TB = T*Bm
    Mx = (Bm.T*Bm).inv()*Bm.T*TB   # coordinates
    assert Bm*Mx == TB
    R['T_on_V']=Mx.tolist(); R['T_charpoly']=str(sp.factor(Mx.charpoly(x).as_expr()))
    # decomposition of basis
    dec=[]
    for k in K:
        e,a,Tt = split(k,N)
        qe,qw,xx = Qlink(a)
        dec.append(dict(vec=k, e=e, a=a, T=Tt, e_norm=int(e8norm(e)), QE=int(qe), QW=str(qw), xx=str(xx), node_z=None))
    R['basis_split']=dec
    # Gram of E8 part and M part and walk form
    Ge = sp.zeros(4,4); GM=sp.zeros(4,4); GW=sp.zeros(4,4); Gx=sp.zeros(4,4)
    Es=[sp.Matrix(d['e']) for d in dec]; As=[sp.Matrix(d['a']) for d in dec]
    J = sp.ones(q,q); I=sp.eye(q)
    for i in range(4):
        for j in range(4):
            Ge[i,j]=(Es[i].T*E8G*Es[j])[0,0]
            GM[i,j]=(As[i].T*(I-J)*As[j])[0,0]
            GW[i,j]=(As[i].T*(I-sp.Rational(2,q)*J)*As[j])[0,0]
            Gx[i,j]=(As[i].T*(I-sp.Rational(1,q)*J)*As[j])[0,0]
    assert Ge+GM==G
    R['Gram_E8part']=Ge.tolist(); R['Gram_Mpart']=GM.tolist(); R['Gram_walk_total']=(Ge+GW).tolist()
    R['sig_E8part']=signature(Ge); R['sig_Mpart_QE']=signature(GM); R['det_Mpart']=str(GM.det())
    R['sig_Mpart_QW']=signature(GW); R['sig_total_walkform']=signature(Ge+GW); R['det_E8part']=str(Ge.det())
    R['Gram_xx']=Gx.tolist(); R['sig_xx']=signature(Gx)
    # overlaps: V cap E8 (a=0 and T... : vectors with M-part 0): coefficients c with sum c_i a_i = 0
    Amat = sp.Matrix.hstack(*As)   # q x 4
    Emat = sp.Matrix.hstack(*Es)
    R['dim_V_cap_E8']=4-Amat.rank(); R['dim_V_cap_M']=4-Emat.rank()
    R['rank_proj_E8']=Emat.rank(); R['rank_proj_M']=Amat.rank()
    # time of the pocket vectors
    R['T_values']=[d['T'] for d in dec]
    # pairing with n_1 = delta: p.delta = -(sum_{i>=2} a_i)
    R['p_dot_delta']=[-(sum(d['a'][1:])) for d in dec]
    # theta pairing: e.theta (E8 part with top root)
    th = sp.Matrix(THETA)
    R['e_dot_theta']=[int((sp.Matrix(d['e']).T*E8G*th)[0,0]) for d in dec]
    # node z coefficient and pitch relation
    zero_node = {9:5,13:6,21:6}[N]
    R['zero_node']=zero_node
    R['node_z_coeffs']=[k[zero_node-1] for k in K]
    R['omega_z_dot_e']=[d['e'][zero_node-1] for d in dec]
    R['minus_theta_z_T']=[-THETA[zero_node-1]*d['T'] for d in dec]
    # complement line of M-projection inside M (rational): vectors in M orthogonal to all projections
    if q>=2:
        Gm=(I-J)
        # orth complement of span(As) in Q^q wrt (I-J)
        # solve a^T Gm A_i =0
        Mm = sp.Matrix.hstack(*[ (Gm*A_) for A_ in As]).T
        ns = Mm.nullspace()
        R['complement_line_in_M']=[ (n*sp.ilcm(*[sp.fraction(t)[1] for t in n])).tolist() for n in ns]
        if ns:
            n=ns[0]; n=n*sp.ilcm(*[sp.fraction(t)[1] for t in n])
            R['complement_norm_QE']=str((n.T*Gm*n)[0,0]); R['complement_sumT']=str(sum(n))
    # link involvement: for the shortest vectors (norm min) list a-vectors
    mn=min(sv.keys())
    sh=[]
    for c in sv[mn]:
        v=[sum(c[i]*K[i][j] for i in range(4)) for j in range(N)]
        e,a,Tt=split(v,N)
        sh.append(dict(c=c,v=v,a=a,T=Tt,e_norm=int(e8norm(e))))
    R['shortest']=sh[:40]; R['n_shortest']=len(sh); R['min_norm']=int(mn)
    # S_q: reflections s_k (k>=10) act as link transpositions; dim of V cap s_k V
    ints=[]
    for k in range(10,N+1):
        Sk=refl(C,k)
        SV=Sk*Bm
        # dim of V + SV
        r=sp.Matrix.hstack(Bm,SV).rank()
        ints.append((k,4-(r-4)*1 if False else 8-r))
    R['dim_V_cap_sk_V_for_k_10_to_N']=ints
    # family 3-cycle P=(s7 s8)^2
    P=(refl(C,7)*refl(C,8))**2
    assert P**3==sp.eye(N)
    PV=P*Bm
    R['dim_V_cap_PV']=8-sp.Matrix.hstack(Bm,PV).rank()
    R['comm_T_P_zero']=bool((T*P-P*T)==sp.zeros(N,N))
    # also with the family structure of A78 (s7 s8) etc
    # T^k P on V
    return R, (C,Fm,Gm,T,K)

if __name__=="__main__":
    for N,h in [(9,5),(13,8),(21,8)]:
        R,_=report(N,h); OUT[f"E{N}_Phi{h}"]=R
        print("=====",N,h)
        for k,v in R.items():
            if k in ('shortest',): print(k,"n=",len(v)); continue
            print(k,v)
    json.dump(OUT,open('<local-path>','w'),default=str)
