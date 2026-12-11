import json, random, itertools
from fractions import Fraction as F
random.seed(1336)

def ring(n,k):
    return n,[(i,(i+1)%n) for i in range(n) for _ in range(k)]
def torus2(L):
    ids=lambda x,y:(x%L)*L+(y%L)
    return L*L,[(ids(x,y),ids(x+1,y)) for x in range(L) for y in range(L)]+[(ids(x,y),ids(x,y+1)) for x in range(L) for y in range(L)]
def bcc(P):
    ids=lambda x,y,z:((x%P)*P+(y%P))*P+(z%P)
    hops=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]
    return P**3,[(ids(x,y,z),ids(x+a,y+b,z+c)) for x in range(P) for y in range(P) for z in range(P) for a,b,c in hops]

class Net:
    def __init__(s,N,links):
        s.N=N; s.links=links
        s.head=lambda a: links[a//2][1] if a%2==0 else links[a//2][0]
        s.tail=lambda a: links[a//2][0] if a%2==0 else links[a//2][1]
        s.A=2*len(links)
        s.ins=[[] for _ in range(N)]
        for a in range(s.A): s.ins[s.head(a)].append(a)
        s.q=len(s.ins[0]); assert all(len(x)==s.q for x in s.ins)
        s.U={}   # column a -> list of (o, entry)
        q=F(s.q)
        for v in range(N):
            ins=s.ins[v]
            for j,a in enumerate(ins):
                s.U[a]=[(ins[k]^1, F(2)/q-(1 if k==j else 0)) for k in range(s.q)]
    def prop(s,vec,m,eps=None):
        for _ in range(m):
            new={}
            for a,x in vec.items():
                for o,e in s.U[a]:
                    w=e*x*(eps[o] if eps else 1)
                    new[o]=new.get(o,0)+w
            vec={k:v for k,v in new.items() if v!=0}
        return vec
    def color(s):
        c={}; adj=[[] for _ in range(s.N)]
        for u,v in s.links: adj[u].append(v); adj[v].append(u)
        for r in range(s.N):
            if r in c: continue
            c[r]=0; st=[r]
            while st:
                u=st.pop()
                for v in adj[u]:
                    if v not in c: c[v]=1-c[u]; st.append(v)
                    elif c[v]==c[u]: return None
        return c
    def z2class(s,sigma):
        """arc digraph: transitions a->o (o=out arc). sigma(a,o) in {0,1}. Return number of
        fundamental loops with odd sum on a BFS tree of the UNDIRECTED arc graph (0 = pure relabelling)."""
        adj={a:[] for a in range(s.A)}
        for a in range(s.A):
            for o,_ in s.U[a]: adj[a].append((o,sigma(a,o))); adj[o].append((a,sigma(a,o)))
        pot={}; odd=0; tot=0
        for r in range(s.A):
            if r in pot: continue
            pot[r]=0; st=[r]
            while st:
                u=st.pop()
                for v,sg in adj[u]:
                    if v not in pot: pot[v]=pot[u]^sg; st.append(v)
        for a in range(s.A):
            for o,_ in s.U[a]:
                tot+=1
                if (pot[a]^pot[o]^sigma(a,o)): odd+=1
        return odd,tot

res={}
nets={'ring n=3 q=4':ring(3,2),'ring n=4 q=4':ring(4,2),'ring n=5 q=4':ring(5,2),'ring n=5 q=8':ring(5,4),
      'torus 2x2 q=4':torus2(2),'torus 3x3 q=4':torus2(3),'torus 4x4 q=4':torus2(4),'bcc P=2 q=8':bcc(2),'bcc P=3 q=8':bcc(3)}
# ---- (1) class of candidate sign readings on the arc graph
res['classes']={}
for name,(N,L) in nets.items():
    n=Net(N,L)
    rev=lambda a,o:1 if o==(a^1) else 0
    cand={'minus per turning back (the rule)':rev,'minus per link (every step)':lambda a,o:1,
          'minus per transmission (-U)':lambda a,o:0 if o==(a^1) else 1,'all plus':lambda a,o:0}
    res['classes'][name]={k:n.z2class(f) for k,f in cand.items()}
    # difference between rule and 'minus per link': class of the product
    res['classes'][name]['rule vs minus-per-link: odd of tot']=n.z2class(lambda a,o:rev(a,o)^1)
    res['classes'][name]['bipartite places']=n.color() is not None
# ---- (2) gauge test: random sign D on arcs (so any relabelling of directions and of places), diag amplitudes
res['gauge']={}
for name in ['ring n=3 q=4','torus 3x3 q=4','torus 2x2 q=4','bcc P=2 q=8']:
    N,L=nets[name]; n=Net(N,L); M=6
    D=[random.choice([1,-1]) for _ in range(n.A)]
    # U'[o,a]=D[o]U[o,a]D[a]; amplitude <a|U'^m|a> = D[a]^2 <a|U^m|a>... check directly
    ok=True; offchg=0; offtot=0; diag_nonzero=0
    for a in random.sample(range(n.A),min(6,n.A)):
        v0={a:F(1)}; v1={a:F(1)}
        w0=v0; w1=v1
        for m in range(1,M+1):
            w0=n.prop(w0,1)
            # scatter with D: weights multiply D[o] on output and (D[a] on input) -- apply D after each scatter and before
            w1={k:x*D[k] for k,x in w1.items()}
            w1=n.prop(w1,1)
            w1={k:x*D[k] for k,x in w1.items()}
            # now w1 = (D U D)^m D e_a style, with D^-1=D
            if w0.get(a,0)!=0: diag_nonzero+=1
            if w0.get(a,0)!=w1.get(a,0): ok=False
            for k in set(w0)|set(w1):
                offtot+=1
                if w0.get(k,0)*D[k]*D[a]!=w1.get(k,0): ok=False
                if D[k]*D[a]==-1 and w0.get(k,0)!=0: offchg+=1
    res['gauge'][name]={'DUD amplitudes equal diag, off-diag by D[b]D[a] (all checked)':ok,'nonzero diag returns':diag_nonzero,'offdiag entries that change sign':offchg}
# ---- (3) winding sector return amplitudes on a ring, with reversal counts, plain vs seam
def lap_table(n,k,M):
    # states (arc, winding); arc direction relative: ring arcs: link i=(i,i+1); arc 2i forward, 2i+1 backward
    N,L=ring(n,k); net=Net(N,L)
    start=0   # forward arc of link 0, head at place 1
    out={}
    for seam in (False,True):
        # state: (arc, disp, r) -> amplitude pieces; track by dict key (arc,disp,r) with weight positive magnitude and sign via parity r
        st={(start,0,0):1}
        eps=[1]*net.A
        res_rows={}
        for m in range(1,M+1):
            new={}
            for (a,d,r),c in st.items():
                for o,e in net.U[a]:
                    isrev=(o==(a^1))
                    # displacement: forward arc (even) moves +1 place, backward -1
                    dd=d+(1 if o%2==0 else -1)
                    cc=c*abs(e)
                    key=(o,dd,r+(1 if isrev else 0))
                    new[key]=new.get(key,0)+cc
            st=new
            for W in (0,1,-1):
                tot=F(0); byr={}
                for (a,d,r),c in st.items():
                    if a==start and d==W*n:
                        sgn=(-1)**r
                        if seam: sgn*= (-1)**(abs(W))  # a seam flips every winding-odd sector (net crossing parity = winding parity)
                        tot+=sgn*c; byr[r]=byr.get(r,0)+c
                if byr: res_rows.setdefault(f'W={W}',{})[m]={'amplitude':str(tot),'by_reversals(unsigned weight sums)':{str(r):str(v) for r,v in sorted(byr.items())}}
        out['seam' if seam else 'plain']=res_rows
    return out
res['lap']={}
for n,k,M in [(3,2,9),(4,2,10),(5,2,9)]:
    t=lap_table(n,k,M)
    # keep only first 3 closure times for W=1
    res['lap'][f'ring n={n} q={2*k}']={s:{w:{m:v for m,v in list(d.items())[:4]} for w,d in t[s].items() if w=='W=1'} for s in t}
# ---- (3b) seam applied literally to the arc operator: flip every arc crossing link set; compare traces
def seam_eps(net,cut):
    return [(-1 if (a//2) in cut else 1) for a in range(net.A)]
res['seam_literal']={}
for name,cutfn in [('ring n=3 q=4',lambda L:{i for i,(u,v) in enumerate(L) if (u,v)==(2,0)}),
                   ('ring n=4 q=4',lambda L:{i for i,(u,v) in enumerate(L) if (u,v)==(3,0)}),
                   ('torus 3x3 q=4',lambda L:{i for i,(u,v) in enumerate(L) if u//3==2 and v//3==0 and u%3==v%3}),
                   ('torus 4x4 q=4',lambda L:{i for i,(u,v) in enumerate(L) if u//4==3 and v//4==0 and u%4==v%4})]:
    N,L=nets[name]; net=Net(N,L); cut=cutfn(L); eps=seam_eps(net,cut)
    M=10; rows={}
    diffm=[]
    for m in range(1,M+1):
        pass
    tr_p=[];tr_s=[]
    for a in range(0,net.A,max(1,net.A//12)):
        pass
    # trace of U^m by propagating all basis arcs (small nets)
    def trace(eps_):
        tr=[0]*(M+1)
        for a in range(net.A):
            v={a:F(1)}
            for m in range(1,M+1):
                v=net.prop(v,1,eps_); tr[m]+=v.get(a,0)
        return tr
    tp=trace(None); ts=trace(eps)
    res['seam_literal'][name]={'cut links':len(cut),'first m where trace differs':next((m for m in range(1,M+1) if tp[m]!=ts[m]),None),
        'trace plain':[str(x) for x in tp[1:]],'trace seam':[str(x) for x in ts[1:]]}
# ---- (4) edge of a region: exact conjugation by D(arc)=s(head)
def edge_test(name,N,L,S,M=6):
    net=Net(N,L); s=lambda v:-1 if v in S else 1
    eps=[s(net.tail(a))*s(net.head(a)) for a in range(net.A)]
    D=[s(net.head(a)) for a in range(net.A)]
    out=[a for a in range(net.A) if s(net.head(a))==1]
    ins=[a for a in range(net.A) if s(net.head(a))==-1]
    ok_out=True; ok_in_sign=True; checked=0
    starts=random.sample(range(net.A),min(8,net.A))
    for a in starts:
        w0={a:F(1)}; w1={a:F(1)}
        for m in range(1,M+1):
            w0=net.prop(w0,1); w1=net.prop(w1,1,eps)
            for k in set(w0)|set(w1):
                checked+=1
                if w1.get(k,0)!=w0.get(k,0)*D[k]*D[a]: ok_in_sign=False
                if D[k]==1 and D[a]==1 and w1.get(k,0)!=w0.get(k,0): ok_out=False
    cross=sum(1 for e in eps if e==-1)//2
    return {'links cut (crossing the edge)':cross,'outside->outside amplitudes identical (exact)':ok_out,
            'every amplitude = plain * D[b]D[a] (exact)':ok_in_sign,'entries checked':checked}
res['edge']={}
n12=ring(12,2); res['edge']['ring 12 q=4, S=places 0..5']=edge_test('r',n12[0],n12[1],set(range(6)))
t4=torus2(4); res['edge']['torus 4x4 q=4, S=2x2 block']=edge_test('t',t4[0],t4[1],{0,1,4,5})
res['edge']['torus 4x4 q=4, S=one place']=edge_test('t',t4[0],t4[1],{5})
b3=bcc(3); res['edge']['bcc P=3 q=8, S=one place']=edge_test('b',b3[0],b3[1],{13},M=4)
# ---- (5) every link a twist: eps=-1 on all arcs
def every(name,N,L,M=7):
    net=Net(N,L); eps=[-1]*net.A; col=net.color()
    rows={'bipartite places':col is not None}
    diag_eq=True; diff_m=[]; off_ok=True
    for a in random.sample(range(net.A),min(10,net.A)):
        w0={a:F(1)}; w1={a:F(1)}
        for m in range(1,M+1):
            w0=net.prop(w0,1); w1=net.prop(w1,1,eps)
            if w0.get(a,0)!=w1.get(a,0):
                diag_eq=False; diff_m.append(m)
            if col is not None:
                for k in set(w0)|set(w1):
                    s=(-1)**(col[net.head(k)]+col[net.head(a)])
                    if w1.get(k,0)!=w0.get(k,0)*s*(-1)**0 and w1.get(k,0)!=w0.get(k,0)*s: off_ok=False
    rows['diagonal return amplitudes equal for all m<=%d'%M]=diag_eq
    rows['m where a diagonal differs']=sorted(set(diff_m))
    if col is not None: rows['off-diag amplitude = plain * (+1 same colour of heads, -1 different) exact']=off_ok
    return rows
res['every_link_twist']={}
for name in nets:
    res['every_link_twist'][name]=every(name,*nets[name])
json.dump(res,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(res,indent=1,default=str)[:9000])
