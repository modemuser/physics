"""Run 1762: periods in frames up the ladder. Exact (sympy / integers). Window errors via run 1756's formula (mpmath)."""
import sympy as sp, json, itertools, math
from sympy import Matrix, eye, zeros, symbols, Poly, ZZ
from sympy.polys.matrices import DomainMatrix
x = symbols('x'); OUT = {}
def P(*a): print(*a, flush=True)

def cartan(N):
    C = zeros(N, N)
    for i in range(N): C[i, i] = 2
    ed = [(1,3),(3,4),(4,2),(4,5)] + [(k,k+1) for k in range(5,N)]
    ed = [e for e in ed if e[1] <= N and e[0] <= N]
    for a,b in ed: C[a-1,b-1] = C[b-1,a-1] = -1
    return C
def refl(C,k):
    n=C.shape[0]; M=eye(n)
    for j in range(n): M[k-1,j]-=C[k-1,j]
    return M
def bip(N):   # run 1614's bipartite turn
    C=cartan(N)
    Fn=[i for i in range(1,N+1) if i in (2,3) or (i>=5 and i%2==1)]
    Gn=[i for i in range(1,N+1) if i not in Fn]
    Fm=eye(N)
    for k in Fn: Fm=refl(C,k)*Fm
    Gm=eye(N)
    for k in Gn: Gm=refl(C,k)*Gm
    return C,Gm*Fm
def plain(N):  # product of mirrors in node order 1..N
    C=cartan(N); M=eye(N)
    for k in range(1,N+1): M=refl(C,k)*M
    return M
def charpoly(M):
    dm=DomainMatrix.from_Matrix(M).convert_to(ZZ)
    return Poly(dm.charpoly(), x, domain=ZZ)

# ---------- (1) E9 ----------
C9,T9=bip(9)
delta=Matrix([2,3,4,6,5,4,3,2,1]); assert C9*delta==zeros(9,1)
def ip(u,v): return (u.T*C9*v)[0]
def mirror(r):  # reflection in root r (vector in Z^9)
    return lambda v: v-ip(v,r)*r
def frame(v): return v[8]            # coefficient of node 9 = coefficient of delta
def evec(v):  # E8 part in simple root coords of nodes 1..8
    n=frame(v); return [v[i]-n*delta[i] for i in range(8)]
def mk(a8,n): return Matrix(list(a8)+[0])+n*delta
# E8 roots: orbit of simple roots under nodes 1..8 mirrors
simple=[Matrix([1 if j==i else 0 for j in range(9)]) for i in range(8)]
roots=set(tuple(s) for s in simple); fr=list(roots)
S=[mirror(simple[i]) for i in range(8)]
while fr:
    new=[]
    for r in fr:
        for s in S:
            t=tuple(s(Matrix(r)))
            if t not in roots: roots.add(t); new.append(t)
    fr=new
roots=[Matrix(r) for r in sorted(roots)]; assert len(roots)==240
P("E8 roots:",len(roots))
a_idx={tuple(r):i for i,r in enumerate(roots)}
# Coxeter element(s) of E9
def act(M,v): return M*v
for name,T in (("bipartite",T9),("plain order",plain(9))):
    cp=sp.factor(charpoly(T).as_expr()); P("E9",name,"charpoly",cp)
OUT['E9_charpoly']=str(sp.factor(charpoly(T9).as_expr()))
# order of finite part & shift
T30=T9**30
bvec=None
res={}
shifts={}
for r in roots:
    w=T30*r
    d=w-r
    k=-frame(d) if d==frame(d)*delta else None   # d = (frame)*delta
    assert d==frame(d)*delta
    shifts[tuple(r)]=int(frame(d))
from collections import Counter
cnt=Counter(shifts.values()); P("frame shift of T9^30 over the 240 roots:",sorted(cnt.items()))
OUT['T30_frame_shift_histogram']=sorted(cnt.items())
# smallest k with T^k r = r + n delta (return up to frames), and exact return
upto=Counter(); exact=Counter(); upto_shift={}
for r in roots:
    v=r; ku=None
    for k in range(1,121):
        v=T9*v
        d=v-r
        if ku is None and d==frame(d)*delta: ku=k; upto_shift[tuple(r)]=int(frame(d))
        if d==zeros(9,1): exact[k]+=1; break
    upto[ku]+=1
P("return up to frames, k (nine-turns) -> number of roots:",sorted(upto.items()))
P("exact return in <=120 nine-turns:",sorted(exact.items()))
OUT['E9_return_upto_frames_k_histogram']=sorted(upto.items()); OUT['E9_exact_return_histogram']=sorted(exact.items())
# frame shift at first return up to frames, per k
byk={}
for r in roots:
    pass
# after j days (30 turns): (shift j * s). 4 days:
OUT['frames_after_4_days_range']=[min(cnt)*4,max(cnt)*4]
# b and (x.b): T30 x = x - (x.b) delta -> x.b = -shift
bnorm=None
# level one: basis alpha_1..9, Lambda0 ; Gram [[C9,e9],[e9^T,0]]
G=zeros(10,10); G[:9,:9]=C9; G[8,9]=G[9,8]=1
def refl10(k):
    M=eye(10)
    for j in range(10): M[k-1,j]-=G[k-1,j]
    return M
Fn=[2,3,5,7,9]; Gn=[1,4,6,8]
F=eye(10)
for k in Fn: F=refl10(k)*F
Gm=eye(10)
for k in Gn: Gm=refl10(k)*Gm
T10=Gm*F
assert T10[:9,:9]==T9
lam0=Matrix([0]*9+[1])
lev={}
for j in range(1,9):
    v=T10**(30*j)*lam0-lam0
    c=v[8]; b8=[v[i]-c*delta[i] for i in range(8)]
    C8=C9[:8,:8]; bb=(Matrix(b8).T*C8*Matrix(b8))[0]
    lev[j]={'delta_coeff':int(c),'b_norm_sq':int(bb),'b_coords':[int(t) for t in b8],'v9':int(v[8]),'lambda0_coeff':int(v[9])}
    P("level one, j days:",lev[j])
OUT['level_one_translation']=lev
# the translation: j days -> j*b, delta coefficient
# --- the place and its four arms in E9 ---
def ip8(u,v): return ip(u,v)
h=roots[0]
nb=[r for r in roots if ip(h,r)==-1]
P("roots pairing -1 with h:",len(nb))
fours=[q for q in itertools.combinations(range(len(nb)),4)
       if all(ip(nb[i],nb[j])==0 for i,j in itertools.combinations(q,2)) and (2*h+sum((nb[i] for i in q),zeros(9,1)))==zeros(9,1)]
P("fours of arms (mutually orthogonal, 2h + sum = 0):",len(fours))
OUT['arm_fours_per_place']=len(fours)
q=fours[0]; arms=[nb[i] for i in q]
def run_arms(h0,arms,ups,order):
    v=h0
    for i in order:
        v=mirror(arms[i]+ups[i]*delta)(v)
    return v
# all fours, all 24 orders, ups all 1
results=Counter(); 
for q in fours:
    arms=[nb[i] for i in q]
    for order in itertools.permutations(range(4)):
        v=run_arms(h,arms,[1,1,1,1],order)
        results[(v==-h+4*delta)]+=1
P("four arm mirrors, each a frame up, any four, any order: place -> -h + 4 delta ?",dict(results))
OUT['four_arms_each_up_gives_minus_h_plus_4delta']=dict((str(k),v) for k,v in results.items())
# one arm up
res1=Counter()
for q in fours:
    arms=[nb[i] for i in q]
    for order in itertools.permutations(range(4)):
        for up in range(4):
            ups=[0]*4; ups[up]=1
            v=run_arms(h,arms,ups,order)
            res1[v==-h+delta]+=1
P("one arm a frame up: place -> -h + delta ?",dict(res1))
OUT['one_arm_up']=dict((str(k),v) for k,v in res1.items())
# return of the place to itself: apply two rounds (second round with arms of -h, i.e. -a_i)
arms=[nb[i] for i in fours[0]]
v=run_arms(h,arms,[1]*4,range(4)); P("after 4 hops:",'-h+4delta' if v==-h+4*delta else v.T)
v2=run_arms(v,[-a for a in arms],[1]*4,range(4)); P("after 8 hops:", 'h+8delta' if v2==h+8*delta else v2.T)
OUT['place_opposite_after_frames']=4; OUT['place_itself_after_frames']=8 if v2==h+8*delta else None
# fewer hops: the smallest number of frames at which the place returns, using any of the 8 neighbour-arm hops in a closed walk? (the 4 arm mirrors only)
# with arms always the same four a_i (not -a_i): h -> -h+4d -> ? (second round uses the same arms)
v3=run_arms(v,arms,[1]*4,range(4)); P("second round with the SAME arms:",('h+8delta' if v3==h+8*delta else ('h-ish' if v3[:8]==h[:8] else v3.T)))
# a single arm mirror twice
OUT['same_arms_second_round_returns']=bool(v3==h+8*delta)
# order of single arm product on Q(E9) ignoring frames: (s_a1 s_a2 s_a3 s_a4) has order 2 on E8 part
# --- exact period of the product of four arm mirrors each a frame up as a matrix on Z^9
Mq=eye(9)
for i in range(4): Mq=Matrix(sp.Matrix(mirror_mat:=eye(9)))*Mq if False else Mq
def mirror_matrix(r):
    return eye(9)-r*(r.T*C9)
Mf=eye(9)
for i in range(4): Mf=mirror_matrix(arms[i]+delta)*Mf
k=next(k for k in range(1,50) if Mf**k==eye(9)) if any((Mf**k==eye(9)) for k in range(1,50)) else None
P("matrix of the four arm hops (each a frame up): order",k," charpoly",sp.factor(charpoly(Mf).as_expr()))
OUT['four_hops_matrix_order']=k
# the 24 places: orbit under the four-hop matrices (round of four over all places?) skip
# ---------- (2) Coxeter polynomials of E_n ----------
def En_closed(n):
    num=Poly(x**(n-2)*(x**3-x-1)+(x**3+x**2-1),x)
    q,r=sp.div(num,Poly(x-1,x)); assert r.is_zero; return q
rows={}
def phi(m): return sp.totient(m)
cyc_cache={}
def cyc(m):
    if m not in cyc_cache: cyc_cache[m]=Poly(sp.cyclotomic_poly(m,x),x)
    return cyc_cache[m]
def analyse(pl):
    fl=pl.factor_list()[1]
    cycl={}; other=[]
    for f,mult in fl:
        d=f.degree()
        found=None
        for m in range(1,400):
            if phi(m)==d and cyc(m).monic()==f.monic(): found=m;break
        if found: cycl[found]=mult
        else: other.append((f,mult))
    return cycl,other
for n in (3,4,5,6,7,8,9,10,11,12,13):
    p=En_closed(n); pm=charpoly(bip(n)[1])
    assert p==pm or p==-pm, n
P("closed form for the Coxeter polynomial matches the bipartite turn's charpoly for n=3..13")
for n in (14,18,25,38):
    pm=charpoly(bip(n)[1]); assert pm==En_closed(n); P("verified matrix charpoly n=",n)
OUT['closed_form_verified_for']=[3,4,5,6,7,8,9,10,11,12,13,14,18,25,38]
mp_ok=True
import mpmath as mp
mp.mp.dps=30
table={}
for n in list(range(5,70)):
    p=En_closed(n)
    cycl,other=analyse(p)
    orders=sorted(cycl)
    L=1
    for m in orders: L=sp.ilcm(L,m)
    big=[o for f,mu in other for o in [f]]
    # largest real root >1
    rts=mp.polyroots([int(c) for c in p.all_coeffs()],maxsteps=500,extraprec=200)
    lam=max((r.real for r in rts if abs(r.imag)<1e-20),default=None)
    lamv=lam if lam is not None and lam>1+1e-9 else None
    table[n]={'cyclotomic_orders':{int(m):int(mu) for m,mu in cycl.items()},'lcm':int(L),
              'other_factor_degrees':[int(f.degree()) for f,mu in other],
              'lambda':(mp.nstr(lamv,12) if lamv else None),'log_lambda':(mp.nstr(mp.log(lamv),10) if lamv else None)}
    P(n,table[n])
OUT['E_n']=table
# which n contain Phi_m: residue classes
resid={}
for m in range(2,121):
    cls=[]
    for n in range(3,3+m):
        # Phi_m | N_n ?
        e=(n-2)%m
        num=Poly(x**e*(x**3-x-1)+(x**3+x**2-1),x)
        if num.rem(cyc(m)).is_zero: cls.append(n%m)
    if cls: resid[m]=sorted(set(cls))
P("Phi_m divides E_n iff n mod m in:",{m:c for m,c in resid.items()})
OUT['phi_m_divides_En_iff_n_mod_m_in']={str(m):c for m,c in resid.items()}

# ---- more E9 returns ----
shift_by_k={}
for r in roots:
    v=r
    for k in range(1,31):
        v=T9*v
        d=v-r
        if d==frame(d)*delta:
            shift_by_k.setdefault(k,Counter())[int(frame(d))]+=1; break
P("first return up to frames: k -> {frame shift: roots}:",{k:dict(sorted(c.items())) for k,c in shift_by_k.items()})
OUT['E9_first_return_upto_frames']={str(k):dict((str(a),b) for a,b in sorted(c.items())) for k,c in shift_by_k.items()}
OUT['same_arms_second_round_gives']='h at frame 0' if v3==h else str(v3.T)
P("second round with the SAME arms gives h at frame 0:",v3==h)
# ---- lcm over rungs from the residue rule ----
rule={2:1,3:0,5:4,8:5,12:6,18:7,30:8}
def orders_at(n):
    s=[m for m,r in rule.items() if n%m==r]
    if n==9: s=sorted(set(s+[1]))
    return s
def lcm_(l):
    L=1
    for m in l: L=sp.ilcm(L,m)
    return int(L)
# validate rule against computed table
for n in range(5,70):
    got=sorted(table[n]['cyclotomic_orders']); 
    assert [m for m in got if m!=1]==[m for m in orders_at(n) if m!=1], (n,got,orders_at(n))
P("residue rule reproduces the computed cyclotomic factors for n=5..69")
mx=max((lcm_(orders_at(n)),n) for n in range(10,3000))
first360=next(n for n in range(10,5000) if lcm_(orders_at(n))==360)
P("largest lcm of one rung (n<3000):",mx,"first n with lcm 360:",first360, "all n<3000 with lcm 360:",[n for n in range(10,3000) if lcm_(orders_at(n))==360])
OUT['max_single_rung_lcm']=[int(mx[0]),int(mx[1])]; OUT['first_rung_with_lcm_360']=first360
ladder=[9,10,12,13,18,25,38,61]
cum=1; cumrows=[]
for n in range(9,70):
    cum=sp.ilcm(cum,lcm_(orders_at(n)))
    if n in ladder or n in (21,29,54,69): cumrows.append((n,int(cum)))
P("cumulative lcm of turning periods from E9 up to rung n:",cumrows)
cum=1; firsts={}
for n in range(9,400):
    new=sp.ilcm(cum,lcm_(orders_at(n)))
    if new!=cum: firsts[n]=int(new)
    cum=new
P("rungs where the cumulative lcm grows:",firsts)
OUT['cumulative_lcm_grows_at']=firsts; OUT['cumulative_lcm_selected']=cumrows
# ---- window errors (run 1756's formula: c1 = (W/2) E[1/(L'(L'+1)); L'>=1] / E[1/max(L,1)], L ~ Bin(W,1/4), L' ~ Bin(W-1,1/4)) ----
mp.mp.dps=40
def pmf_terms(n,p):
    mean=n*p; sd=mp.sqrt(n*p*(1-p)); lo=max(0,int(mean-40*sd)); hi=min(n,int(mean+40*sd)+1)
    lp=mp.log(p); lq=mp.log(1-p)
    for L in range(lo,hi+1):
        yield L, mp.exp(mp.loggamma(n+1)-mp.loggamma(L+1)-mp.loggamma(n-L+1)+L*lp+(n-L)*lq)
def c1(W):
    p=mp.mpf(1)/4
    E=mp.fsum(q/max(L,1) for L,q in pmf_terms(W,p))
    Ep=mp.fsum(q/(L*(L+1)) for L,q in pmf_terms(W-1,p) if L>=1)
    return W*Ep/(2*E)
for W in (30,120,900): P("check c1",W,mp.nstr(c1(W),8))
cands=[
 ("day: E8 Coxeter turn",30,"return: every E8 root returns (CRY-626, Lean)"),
 ("4 frames x day ",120,"E9: place -> opposite in 4 frames (CRY-123) times the day; also lcm(30,8) at E13 and CRY-218's 120"),
 ("8 frames x day (place returns to itself)",240,"return: place -> itself after 8 frames (computed here) times the day"),
 ("lcm of turning periods, E9..E38 ladder, all five rungs",360,"return of the five pockets together (clocks side by side), not of one turn"),
 ("lcm of turning periods, E9 and E13 only",120,"return"),
 ("pointer round, 192 frames x day",5760,"return of the pointer walk (CRY-191) times the day; combination only"),
 ("192 x 120",23040,"count"),
 ("4 frames per rung, 5 rungs: 4^5 x 30",30720,"count only"),
 ("8 frames per rung, 5 rungs: 8^5 x 30",983040,"count only"),
 ("product of the five pocket orders 5*8*12*18*30",259200,"count only (their joint return is the lcm, 360)"),
 ("product of the per-rung turn lcm 30*8*12*18*30",1555200,"count only"),
 ("product of the storeys' Coxeter numbers (nested clock, CRY-218)",6220800,"return of nested hands; storeys, not the rungs above E9"),
 ("level one: 4 days -> 240 frames, window 240*30",7200,"count: frames shifted at level one by 4 days = 15*16"),
]
rowsW=[]
for name,W,why in cands:
    if W<=1500000:
        c=c1(W); exact=float((c-2)/2*100)
    else: exact=None
    lead=400.0/W
    rowsW.append({'rule':name,'W':W,'leading_error_pct_4_over_W':round(lead,5),'exact_error_pct':(round(exact,5) if exact is not None else None),'above_1e5':W>1e5,'reason':why})
    P(name,W,"lead %.4f%%"%lead,"exact",exact,">1e5" if W>1e5 else "")
OUT['windows']=rowsW
# W needed for given error (leading 4/W): 1%, 0.1%, 1e-3 %
OUT['W_for_error_pct']={'1':400,'0.1':4000,'0.01':40000,'0.001':400000}
# growth factors: 1/log(lambda)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
