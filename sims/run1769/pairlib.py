# exact (sympy) and numeric builds of the pair tick W(k;m), same matrices as Physics/Storeys (sims/run1653 lib, run1696 lib96)
import sympy as sp, numpy as np, sys, itertools
sys.path.insert(0,'<local-path>')
import lib as L0
def S(M): return sp.Matrix(np.round(np.asarray(M)*8).astype(int).tolist())/8   # all entries are multiples of 1/8
Lq=[S(L0.L[a]) for a in range(3)]; Rq=[S(L0.R[a]) for a in range(3)]
I4=sp.eye(4); Z4=sp.zeros(4,4)
def blk(A,B): return sp.Matrix(sp.BlockMatrix([[A,Z4],[Z4,B]]))
Rev=S(L0.Rev); S8=S(L0.S8)
# S8 = ones/4 - I : entries 1/4-1 -> multiples of 1/4, ok with /8 rounding
c=sp.symbols('c0 c1 c2'); s=sp.symbols('s0 s1 s2')
def F(a,sg=1,G=None):
    G=Lq if G is None else G
    return c[a]*I4 - sg*s[a]*G[a]
def Astar(sg=1,G=None):  return F(2,sg,G)*F(1,sg,G)*F(0,sg,G)
def Arev(sg=1,G=None):   return F(0,sg,G)*F(1,sg,G)*F(2,sg,G)
Vst=Rev*blk(Astar(),Arev())*S8
AR=Astar(1,Rq); B=Astar(-1,Rq).T
VR=Rev*blk(AR,B)*S8
U=sp.Matrix(sp.BlockMatrix([[Vst,sp.zeros(8,8)],[sp.zeros(8,8),VR]])).applyfunc(sp.expand)
Lwb=(sp.eye(4)-Lq[0]-Lq[1]-Lq[2])/2
C4=sp.diag(1,-1,-1,-1)
T2=sp.kronecker_product(sp.eye(2),Lwb*C4); T1=-S8*T2
K=sp.Matrix(sp.BlockMatrix([[sp.zeros(8,8),-T1.T],[T1,sp.zeros(8,8)]]))
Zh=sp.diag(*([1]*8+[-1]*8))
# coefficient matrices: U = sum_e m_e U_e, m_e = prod_a (c_a if e_a=0 else s_a)
def coeffs(M):
    out={}
    P=sp.Poly
    for e in itertools.product([0,1],repeat=3):
        mon=sp.Mul(*[(c[a] if e[a]==0 else s[a]) for a in range(3)])
        out[e]=M.applyfunc(lambda x: sp.Poly(x,*c,*s).coeff_monomial(mon))
    return out
def num(M,k):
    sub={}
    for a in range(3): sub[c[a]]=np.cos(k[a]/2); sub[s[a]]=np.sin(k[a]/2)
    f=sp.lambdify(list(c)+list(s),M,'numpy')
    return np.array(f(*[sub[x] for x in list(c)+list(s)]),float)
