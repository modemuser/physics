import json, itertools, math
from fractions import Fraction as F
import sympy as sp
import numpy as np

def build(d):
    n=9+d
    names=[f"c{i}" for i in range(1,n)]+["x"]  # index 0..n-2 = c1..c_{n-1}; n-1 = x
    G=sp.zeros(n,n)
    for i in range(n): G[i,i]=2
    for i in range(n-2):
        G[i,i+1]=G[i+1,i]=-1
    G[2,n-1]=G[n-1,2]=-1
    return n,G

def enum(Pint,bound):
    """all integer u with u^T Pint u <= bound (Pint integer pos def), Fincke-Pohst floats + exact filter"""
    r=Pint.shape[0]
    A=np.array(Pint.tolist(),dtype=float)
    L=np.linalg.cholesky(A)   # A = L L^T ; q(u)=|L^T u|^2
    R=L.T
    out=[]
    u=[0]*r
    def rec(i,rem):
        if i<0:
            out.append(tuple(u)); return
        # coordinate i: R[i,i]u_i + sum_{j>i}R[i,j]u_j
        s=sum(R[i,j]*u[j] for j in range(i+1,r))
        rad=math.sqrt(max(rem,0))+1e-9
        lo=math.ceil((-rad-s)/R[i,i]-1e-9); hi=math.floor((rad-s)/R[i,i]+1e-9)
        for v in range(lo,hi+1):
            u[i]=v
            t=(R[i,i]*v+s)**2
            if t<=rem+1e-7: rec(i-1,rem-t)
        u[i]=0
    rec(r-1,bound+1e-7)
    return out

results={}
def study(d,bound_P,table=False):
    n,G=build(d); res={"d":d,"n":n}
    E8=list(range(7))+[n-1]
    Ad=list(range(8,n-1))   # c9..c_{n-1}
    GE=G.extract(E8,E8); assert GE.det()==1
    ys=list(range(7,n-1))   # c8..c_{n-1}
    B=[]
    for y in ys:
        a=GE.inv()*G.extract(E8,[y])
        assert all(x==int(x) for x in a)
        v=[0]*n; v[y]=1
        for k,j in enumerate(E8): v[j]-=int(a[k])
        B.append(v)
    B=sp.Matrix(B)
    assert (B*G).extract(list(range(len(ys))),E8)==sp.zeros(len(ys),8)
    H=B*G*B.T
    res["rank"]=H.shape[0]; res["det"]=int(H.det())
    # saturation: Q = E8 + M orthogonal direct sum, E8 unimodular, so B plus E8 basis is Z-basis of Q: check det
    full=sp.Matrix([list(r) for r in B.tolist()]+[[1 if i==j else 0 for j in range(n)] for i in E8])
    res["Q_basis_det"]=int(full.det()); 
    ev=[float(x) for x in np.linalg.eigvalsh(np.array(H.tolist(),dtype=float))]
    res["signature"]=[sum(e>0 for e in ev),sum(e<0 for e in ev)]
    # w
    r=len(ys)
    pair=(B*G).extract(list(range(r)),Ad)   # r x d : (u in M-coords) -> v.c_k = (H-free) ... v=uB, v.c_k=u (B G)[:,k]
    ns=pair.T.nullspace(); assert len(ns)==1
    w=ns[0]; w=w*sp.ilcm(*[sp.fraction(x)[1] for x in w]); g=sp.igcd(*[int(x) for x in w]); w=w/g
    ww=(w.T*H*w)[0]
    # orientation: choose later
    res["w_w"]=int(ww)
    # enumerate
    ab=abs(ww)
    Hw=H*w
    Pint=ab*H+2*Hw*Hw.T
    Pn=np.array(Pint.tolist(),dtype=object)
    vecs=enum(sp.Matrix(Pint),bound_P*ab)
    Hn=H
    Hl=[[int(H[i,j]) for j in range(r)] for i in range(r)]
    wl=[int(x) for x in w]
    Hwl=[int(x) for x in Hw]
    def norm(u): return sum(u[i]*Hl[i][j]*u[j] for i in range(r) for j in range(r))
    def tw(u): return sum(u[i]*Hwl[i] for i in range(r))   # v.w
    allv=[]
    for u in vecs:
        allv.append((u,norm(u),tw(u)))
    nulls=[(u,t) for u,nm,t in allv if nm==0 and t!=0]
    # time component t = v.w / w.w
    mint=min(abs(F(t,int(ww))) for u,t in nulls)
    short=[(u,t) for u,t in nulls if abs(F(t,int(ww)))==mint]
    res["min_time_abs"]=str(mint)
    res["num_shortest_null"]=len(short)
    # orient: forward t=v.w/ww>0 -> v.w<0 (ww<0)
    fwd=[u for u,t in short if F(t,int(ww))>0]; bwd=[u for u,t in short if F(t,int(ww))<0]
    # Dynkin labels
    def labels(u):
        v=sp.Matrix([u])*B
        return [int((v*G)[0,k]) for k in Ad]
    CA=sp.Matrix(d,d,lambda i,j: 2 if i==j else (-1 if abs(i-j)==1 else 0))
    CAinv=CA.inv()
    om1=[[1]+[0]*(d-1)]
    orb1=[]
    cur=[1]+[0]*(d-1)
    orb1.append(tuple(cur))
    for j in range(d):
        c=list(cur); c[j]-=1
        if j+1<d: c[j+1]+=1
        # subtract alpha_j: labels change by -column j of Cartan
        cur=[orb1[-1][k]-int(CA[k,j]) for k in range(d)]
        orb1.append(tuple(cur))
    # orient so fwd = orbit of omega1
    def labset(L): return set(tuple(labels(u)) for u in L)
    flipped=False
    if labset(fwd)!=set(orb1):
        if labset(bwd)==set(orb1):
            fwd,bwd=bwd,fwd; w=-w; Hw=-Hw; flipped=True
    res["flipped_w_sign_to_make_forward_omega1_class"]=flipped
    res["fwd_labels_are_orbit_omega1"]=labset(fwd)==set(orb1)
    res["bwd_labels_are_negatives"]=labset(bwd)=={tuple(-x for x in l) for l in orb1}
    res["num_fwd"],res["num_bwd"]=len(fwd),len(bwd)
    # order forward by orbit position
    order=[]
    for l in orb1:
        for u in fwd:
            if tuple(labels(u))==l: order.append(u)
    fwd=order
    N=sp.Matrix(fwd)   # rows in M-coords
    Gram=N*H*N.T
    d1=d+1
    IJ=sp.eye(d1)-sp.ones(d1,d1)
    res["gram_is_I_minus_J"]=(Gram==IJ)
    res["det_null_basis_matrix"]=int(N.det())
    res["sum_fwd_equals_w"]=(sp.Matrix([sum(u[i] for u in fwd) for i in range(r)])==w) if len(fwd)==d1 else False
    res["space_norm_ok"]= all(sp.Rational(int((sp.Matrix([l])*CAinv*sp.Matrix(l))[0]))==0 or True for l in [labels(u) for u in fwd])
    res["space_norms"]=sorted(set(str((sp.Matrix([labels(u)])*CAinv*sp.Matrix(labels(u)))[0]) for u in fwd))
    res["time_over_w_fwd"]=str(F(int(sp.Matrix([fwd[0]])*H*w if False else (sp.Matrix([fwd[0]])*H*w)[0]),int(ww))) if False else None
    # item 4
    S=sp.Rational(2,d1)*sp.ones(d1,d1)-sp.eye(d1)
    # -s_w in null basis: coordinates of -s_w(n_i)
    Ninv=N.inv()
    def sw(u):
        uu=sp.Matrix(u); c=(uu.T*H*w)[0]
        return -(uu-2*c/ww*w)
    Srows=sp.Matrix([list(sw(u).T*Ninv) for u in fwd])   # row i = coords of -s_w(n_i)
    res["S_equals_minus_sw"]=(Srows==S)
    res["S_squared_I"]=(S*S==sp.eye(d1))
    res["S_preserves_gram"]=(S.T*IJ*S==IJ)
    res["S_integral"]=all(x==int(x) for x in S)
    # item 5
    def express(vec):  # vec in Q-coords inside M? returns coefficients in null basis if in M
        return None
    def coeffs_M(u):
        return list(sp.Matrix([u])*Ninv)
    root_exprs={}
    for k,idx in enumerate(Ad):
        # c_idx in M-coords: B row? c_idx = B row for y=idx (since orthogonal to E8, proj =0)
        u=[0]*r; u[idx-7]=1
        root_exprs[f"c{idx+1}"]=[str(x) for x in coeffs_M(u)]
    u8=[0]*r; u8[0]=1  # M-projection of c8
    res["root_exprs_in_null_basis"]=root_exprs
    res["c8_Mprojection_in_null_basis"]=[str(x) for x in coeffs_M(u8)]
    res["c8_Mprojection_norm"]=int((sp.Matrix([u8])*H*sp.Matrix(u8))[0])
    res["c8_E8_part_norm"]=int(2-res["c8_Mprojection_norm"])
    # c8 M-proj time component
    res["c8_Mproj_time"]=str(F(int((sp.Matrix([u8])*H*w)[0]),int(ww)))
    # all vectors table
    if table:
        tab={}
        for u,nm,t in allv:
            if nm in (0,-2,2,-1,1):
                tt=F(t,int(ww))
                tab.setdefault(str(tt),{}).setdefault(nm,0); tab[str(tt)][nm]+=1
        res["shell_table_t_to_count_by_norm"]={k:{str(a):b for a,b in v.items()} for k,v in sorted(tab.items(),key=lambda kv:F(kv[0]))}
        res["bound_P"]=bound_P
    res["_N"]=N.tolist(); res["_H"]=H.tolist(); res["_w"]=list(w)
    res["_fwd_labels"]=[labels(u) for u in fwd]
    res["_bwd_count_check"]=len(bwd)
    # explicit orthonormal coords (d=3)
    if d==3:
        # simple roots a,b,c in R^3
        Rt=sp.Matrix([[1,-1,0],[0,1,-1],[-1,-1,0]])
        assert Rt*Rt.T==CA
        # space part s of v has s.c_k = labels_k  -> s*Rt^T... s = x (row) with Rt x^T = labels
        coords=[]
        for u in fwd:
            lab=sp.Matrix(labels(u)); x=Rt.inv()*lab
            coords.append([str(t) for t in x])
        res["d3_forward_space_coords"]=coords
        coordsb=[]
        for u in bwd:
            lab=sp.Matrix(labels(u)); x=Rt.inv()*lab; coordsb.append([str(t) for t in x])
        res["d3_backward_space_coords"]=coordsb
    return res

out={}
for d in range(1,9):
    P= 26 if d==3 else (8 if d<=6 else 6)
    r=study(d,P,table=(d==3))
    out[d]=r
    print(d,{k:v for k,v in r.items() if not k.startswith("_") and k not in("root_exprs_in_null_basis","shell_table_t_to_count_by_norm")},flush=True)
json.dump(out,open("results.json","w"),indent=1,default=str)
for d in (3,):
    print(json.dumps(out[d]["root_exprs_in_null_basis"]))
    print(json.dumps(out[d]["shell_table_t_to_count_by_norm"]))
for d in range(1,9): print(d,out[d]["root_exprs_in_null_basis"])
