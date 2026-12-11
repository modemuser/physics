"""Run 1335: signs round closed loops in the nets the map uses (BOT-336).
Z2 holonomy of a signed undirected multigraph. Nothing random. Exact integers."""
import itertools, json, collections
import numpy as np

def holonomy(nv, edges, cross=None):
    """edges: list of (u,v,sign) sign in {+1,-1}; cross: optional list of 0/1 per edge (edge crosses a horizon).
    BFS spanning forest; every non-tree edge closes one fundamental loop.
    returns dict: V,E,C,loops,odd_fund,class_nonzero, plus crossing stats if cross given."""
    adj = collections.defaultdict(list)
    for i,(u,v,s) in enumerate(edges):
        adj[u].append((v,i)); adj[v].append((u,i))
    pot = [0]*nv; seen = [False]*nv; par = [None]*nv; tree=set(); C=0; depth=[0]*nv
    for r in range(nv):
        if seen[r]: continue
        C += 1; seen[r]=True; q=collections.deque([r])
        while q:
            x=q.popleft()
            for y,i in adj[x]:
                if not seen[y]:
                    seen[y]=True; par[y]=(x,i); tree.add(i); depth[y]=depth[x]+1
                    pot[y]=pot[x]^(1 if edges[i][2]<0 else 0); q.append(y)
    odd=0; loops=0; stat=collections.Counter()
    for i,(u,v,s) in enumerate(edges):
        if i in tree: continue
        loops+=1
        sg = (1 if s<0 else 0)^pot[u]^pot[v]
        odd += sg
        if cross is not None:
            c = cross[i]; a,b=u,v
            while a!=b:
                if depth[a]<depth[b]: a,b=b,a
                x,j=par[a]; c+=cross[j]; a=x
            stat[(c, sg)] += 1
    out=dict(V=nv,E=len(edges),C=C,loops=loops,odd_fund=odd,class_nonzero=bool(odd>0))
    assert loops==len(edges)-nv+C
    if cross is not None:
        out['by_crossings_and_sign']={f"cross={c},sign={'odd' if s else 'even'}":n for (c,s),n in sorted(stat.items())}
    return out

# ---------------- (a) nets of places with eight links
S8 = list(itertools.product([1,-1],repeat=3))
def torus_places(kind, per):
    if kind=='cubic':
        return [p for p in itertools.product(range(per),repeat=3)]
    else: # bcc: period per (even), all coordinates of the same parity
        return [p for p in itertools.product(range(per),repeat=3) if len({c%2 for c in p})==1]
def hop(p,s,per): return tuple((a+b)%per for a,b in zip(p,s))
def link_graph(kind, per):
    """undirected links: (place,slot s) paired with (place+s, slot -s). returns places index, edges list (u,v)."""
    P = torus_places(kind,per); idx={p:i for i,p in enumerate(P)}
    seen=set(); E=[]
    for p in P:
        for s in S8:
            q=hop(p,s,per); ms=tuple(-c for c in s)
            key=frozenset([(p,s),(q,ms)])
            if key in seen: continue
            seen.add(key); E.append((idx[p],idx[q]))
    return P,idx,E
def transition_graph(kind, per):
    """nodes: (place, slot) arrival states. arrive at y on slot k; rule sends out on slot k' to z=y+s_k', arriving on slot -s_k'.
    sign -1 if k'==k (own entry) else +1."""
    P = torus_places(kind,per); nodes={(p,s):i for i,(p,s) in enumerate((p,s) for p in P for s in S8)}
    E=[]
    for (y,k),i in nodes.items():
        for k2 in S8:
            z=hop(y,k2,per); j=nodes[(z,tuple(-c for c in k2))]
            E.append((i,j,-1 if k2==k else 1))
    return len(nodes),E

res={}
res['a']={}
for kind,pers in (('cubic',(2,3,4,5)),('bcc',(4,6,8))):
    for per in pers:
        P,idx,E=link_graph(kind,per)
        r={}
        r['places']=len(P); r['links']=len(E)
        r['R1_each_link_minus']=holonomy(len(P),[(u,v,-1) for u,v in E])
        r['R2_each_link_plus']=holonomy(len(P),[(u,v,1) for u,v in E])
        nv,TE=transition_graph(kind,per)
        r['R3_reversal_minus']=holonomy(nv,TE)
        # R4: place rule = minus a reflection: minus on all eight links, eight NOTs, even: every hop carries even sign
        r['R4_eight_nots_a_place']=holonomy(len(P),[(u,v,1) for u,v in E])
        res['a'][f"{kind}_period{per}"]=r
        print(kind,per,len(P),len(E),{k:(v['loops'],v['odd_fund'],v['class_nonzero']) for k,v in r.items() if isinstance(v,dict)},flush=True)

# ---------------- (b)
res['b']={}
# b1 rings of NOT gates
rg={}
for n in range(2,13):
    ed=[(i,(i+1)%n,-1) for i in range(n)]
    rg[n]=holonomy(n,ed)
res['b']['ring_of_NOTs']=rg
# b2 two-slit net at wire level. source wires: S (s of them), V (v of them). port bundle: dark = P ++ flip Q, bright = P ++ Q
# P = S ++ V (no NOT), Q = S ++ flip V (first event's difference: NOT on V wires of path 2).
def two_slit(sn, vn, port):
    # nodes: one source node per source wire, one port node per port wire. each source wire has route 1 (to its copy in P part) and route 2 (to its copy in Q part).
    # A loop at one source wire: w -> port copy via route1, w -> port copy via route2; both copies are the SAME bundle position?  No: the port bundle holds both copies as distinct wires.
    # So the loop is: source wire w, its route-1 port wire a, and its route-2 port wire b, joined at the port's reading (count): count adds a and b.
    # We model the port reading as one node R (the signed count). edges w-R (route1) sign = NOTs on route1, w-R (route2) sign=NOTs on route2.
    ed=[]; coef={}
    nots2_extra = 1 if port=='dark' else 0
    for w in range(sn+vn):
        isV = w>=sn
        n1=0; n2=(1 if isV else 0)+nots2_extra
        ed.append((w,sn+vn,-1 if n1%2 else 1)); ed.append((w,sn+vn,-1 if n2%2 else 1))
        coef[w]=(1 if n1%2==0 else -1)+(1 if n2%2==0 else -1)
    return ed,coef
ts={}
for port in ('dark','bright'):
    sn,vn=3,2
    ed,coef=two_slit(sn,vn,port)
    h=holonomy(sn+vn+1,ed)
    # per loop: loop at wire w odd iff its two edges have different signs; coefficient 0 iff odd
    perw=[]
    for w in range(sn+vn):
        a,b=ed[2*w][2],ed[2*w+1][2]
        perw.append(dict(wire=('S' if w<sn else 'V')+str(w if w<sn else w-sn),loop='odd' if a*b<0 else 'even',coefficient_in_count=coef[w]))
    ts[port]=dict(holonomy=h,per_wire=perw,odd_iff_coefficient_zero=all((p['loop']=='odd')==(p['coefficient_in_count']==0) for p in perw))
res['b']['two_slit_wires']=ts
# b3 gate nets of runs 1257/1277: wire into a NOR carries -1 (nor_sign: -1/2 each input); NAND the same first-order sign
def wa_graph(kind,T):
    N=lambda t:1<<t
    ed=[]; gid={}
    for t in range(T+1):
        for j in range(N(t)): gid[(t,j)]=len(gid)
    for t in range(1,T+1):
        Nn=N(t-1)
        for j in range(N(t)):
            p=j>>1
            if kind=='a4': sl,s=t-1,(3*p+1)%Nn
            elif kind=='a1': sl,s=t-1,(p+1)%Nn
            elif kind=='a2': sl,s=t-1,(p-1 if j%2==0 else p+1)%Nn
            elif kind=='a3':
                if t==1: sl,s=0,0
                else: sl,s=t-2,((j>>2)+1)%N(t-2)
            ed.append((gid[(t,j)],gid[(t-1,p)],-1)); ed.append((gid[(t,j)],gid[(sl,s)],-1))
    return len(gid),ed
def pair_idx(W,rule,fresh):
    G=(W+1)//2 if fresh else W//2; a=np.arange(G)
    if rule=="consecutive": a=2*np.arange(G); b=a+1
    elif rule=="halves": b=a+G
    else: b=W-1-a
    if fresh:
        b=np.where((b>=W)|(b==a),W,b); left=np.zeros(0,int)
    elif rule=="fold": left=np.arange(G,W-G)
    else: left=np.arange(2*G,W)
    return a,b,left
def wb_graph(rule,fresh,T):
    src=np.array([-1,-1],dtype=np.int64); off=0; ed=[]
    for n in range(T+1):
        W=src.size; a,b,left=pair_idx(W,rule,fresh)
        ext=np.concatenate([src,[-1]]); ia,ib=ext[a],ext[b]; G=ia.size
        for g in range(G):
            for p in (ia[g],ib[g]):
                if p>=0: ed.append((off+g,int(p),-1))
        newg=np.arange(off,off+G,dtype=np.int64)
        src=np.concatenate([np.repeat(newg,3),src[left]]) if left.size else np.repeat(newg,3)
        off+=G
    return off,ed
gn={}
for kind in ('a1','a2','a3','a4'):
    nv,ed=wa_graph(kind,8); gn['W-'+kind+'_T8']=holonomy(nv,ed)
for rule in ('consecutive','halves','fold'):
    for fresh in (False,True):
        nv,ed=wb_graph(rule,fresh,9)
        gn['W-b_'+('fresh' if fresh else 'carry')+'_'+rule+'_T9']=holonomy(nv,ed)
res['b']['gate_nets_NOR_wires_minus']=gn
# NOR and NAND first-order coefficients (sign polynomial): both -1/2 on each input
def fourier(f):
    sg=lambda b:1-2*b
    pts=list(itertools.product([0,1],repeat=2))
    c0=sum(sg(f(a,b)) for a,b in pts)/4
    ca=sum(sg(f(a,b))*sg(a) for a,b in pts)/4; cb=sum(sg(f(a,b))*sg(b) for a,b in pts)/4
    cab=sum(sg(f(a,b))*sg(a)*sg(b) for a,b in pts)/4
    return dict(const=c0,first_a=ca,first_b=cb,product=cab)
res['b']['fourier']={'NOR':fourier(lambda a,b:int(not(a or b))),'NAND':fourier(lambda a,b:int(not(a and b)))}

# ---------------- (c) horizon
res['c']={}
def ring_graph(n):
    return [(i,(i+1)%n) for i in range(n)]
def torus_graph(n,dims):
    P=list(itertools.product(range(n),repeat=dims)); idx={p:i for i,p in enumerate(P)}; E=[]
    for p in P:
        for d in range(dims):
            q=list(p); q[d]=(q[d]+1)%n; E.append((idx[p],idx[tuple(q)]))
    return P,idx,E
cc={}
# ring of 12 places with plain links (+) and a stretch S=[3..8]: E flips the 2 edge links
n=12; S=set(range(3,9)); E=ring_graph(n)
cr=[1 if ((u in S)!=(v in S)) else 0 for u,v in E]
cc['ring12_stretch_edge_flips']=holonomy(n,[(u,v,-1 if c else 1) for (u,v),c in zip(E,cr)],cr)
cc['ring12_one_seam']=holonomy(n,[(u,v,-1 if i==0 else 1) for i,(u,v) in enumerate(E)],[1 if i==0 else 0 for i in range(len(E))])
# 3D torus 4^3 simple links, S = slab and ball; E on the boundary links
P,idx,E=torus_graph(4,3)
for name,Sset in (('slab_x<2',{p for p in P if p[0]<2}),('ball_one_place',{(0,0,0)}),('block_2x2x2',{p for p in P if all(c<2 for c in p)})):
    cr=[1 if ((P[u] in Sset)!=(P[v] in Sset)) else 0 for u,v in E]
    cc['torus4^3_'+name+'_edge_flips']=holonomy(len(P),[(u,v,-1 if c else 1) for (u,v),c in zip(E,cr)],cr)
# single seam on the 3D torus: one plane cut x=0|x=3 flipped (not the edge of any set)
cr=[1 if (P[u][0]==3 and P[v][0]==0) else 0 for u,v in E]
cc['torus4^3_one_seam_plane']=holonomy(len(P),[(u,v,-1 if c else 1) for (u,v),c in zip(E,cr)],cr)
# the map's body-centred net with R1 (each link -1) plus a stretch S (slab) edge flips
P,idx,E=link_graph('bcc',6)
Sset={p for p in P if p[0]<3}
cr=[1 if ((P[u][0]<3)!=(P[v][0]<3)) else 0 for u,v in E]
cc['bcc6_R1_slab_edge_flips']=holonomy(len(P),[(u,v,-(1 if c else -1) if False else (1 if c else -1)) for (u,v),c in zip(E,cr)],cr)
cc['bcc6_R1_no_horizon']=holonomy(len(P),[(u,v,-1) for u,v in E],[0]*len(E))
res['c']=cc
json.dump(res,open('<local-path>','w'),indent=1)
print(json.dumps(res['b']['ring_of_NOTs'],indent=0)[:600])
for k,v in res['b']['two_slit_wires'].items(): print(k,v['odd_iff_coefficient_zero'],v['holonomy']['odd_fund'],v['per_wire'])
for k,v in gn.items(): print(k,v['V'],v['loops'],v['odd_fund'])
for k,v in cc.items(): print(k,v['loops'],v['odd_fund'],v.get('by_crossings_and_sign'))
print(res['b']['fourier'])
