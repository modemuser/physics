import itertools, json, sys
from collections import Counter, defaultdict

# ---------- rules ----------
# source: 'F', ('I',j), ('O',j) ; pattern: tuple of n sources (slot order) ; rule: (tuple of n patterns sorted, shifts tuple or None)
def skey(x): return 'F' if x=='F' else x[0]+str(x[1])
def sources(n): return ['F']+[('I',j) for j in range(n)]+[('O',j) for j in range(n)]
def has_O(p): return any(x!='F' and x[0]=='O' for x in p)

def relabel(rule, pin, pout, eps):
    pats, d = rule
    def f(x):
        if x=='F': return x
        return (x[0], pin[x[1]] if x[0]=='I' else pout[x[1]])
    new=[]
    for p in pats:
        q=[None]*len(p)
        for s,x in enumerate(p): q[pin[s]]=f(x)     # slot s goes to slot pin[s]
        new.append(tuple(q))
    nd=None
    if d is not None:
        nd=[None]*len(d)
        for k,v in enumerate(d): nd[pout[k]]=eps*v
        nd=tuple(nd)
    return (tuple(sorted(new,key=lambda p:[skey(x) for x in p])), nd)

def canon(rule, uin):
    pats,d=rule
    if uin: pats=tuple(sorted((tuple(sorted(p,key=skey)) for p in pats),key=lambda p:[skey(x) for x in p]))
    return (pats,d)

def perms(n): return list(itertools.permutations(range(n)))
def parity(p):
    s=0
    for i in range(len(p)):
        for j in range(i+1,len(p)):
            if p[i]>p[j]: s+=1
    return s%2

def reads(rule):
    c=Counter()
    for p in rule[0]:
        for x in p: c[x]+=1
    return c

def enum_rules(n, cls):
    S=sources(n)
    out=set()
    if cls=='STRICT':
        for ss in itertools.product(range(n),repeat=n):       # O_j read in slot s_j
            pats=[]
            for j in range(n):
                p=['F']*n; p[ss[j]]=('O',j); pats.append(tuple(p))
            out.add((tuple(sorted(pats,key=lambda p:[skey(x) for x in p])),None))
        return sorted(out,key=str)
    pats_all=[p for p in itertools.product(S,repeat=n) if has_O(p)]
    if cls=='NOSKIP': pats_all=[p for p in pats_all if all(x=='F' or x[0]=='O' for x in p)]
    for combo in itertools.combinations_with_replacement(pats_all,n):
        r=reads((combo,None))
        if all(r[('O',j)]>=1 for j in range(n)):
            out.add((tuple(sorted(combo,key=lambda p:[skey(x) for x in p])),None))
    return sorted(out,key=str)

def classify(n, rules, uin, uout, shifts=False):
    """return list of dict per legal rule (deduped)"""
    P=perms(n); idp=tuple(range(n))
    legal={}
    for r in rules:
        shs=[None]
        if shifts: shs=list(itertools.product([-1,0,1],repeat=n))
        for d in shs:
            R=(r[0],d)
            c=canon(R,uin)
            ok=True
            if uin:
                ok&=all(canon(relabel(R,pi,idp,1),uin)==c for pi in P)
            if uout:
                ok&=all(canon(relabel(R,idp,po,1),uin)==c for po in P)
            if ok: legal[c]=R
    res=[]
    for c,R in legal.items():
        stab={}
        for pi in P:
            for po in P:
                for eps in ([1,-1] if shifts else [1]):
                    if canon(relabel(R,pi,po,eps),uin)==c: stab[(pi,po,eps)]=1
        def odd(p): return parity(p)==1
        # planar mirror: both reversing (n=2: swap; n=3: odd,odd)
        mir_nospace=any(odd(pi) and odd(po) and eps==1 for (pi,po,eps) in stab)
        mir_aligned=any(odd(pi) and pi==po and eps==1 for (pi,po,eps) in stab)
        mir_space=any(odd(pi) and pi==po and eps==-1 for (pi,po,eps) in stab) if shifts else None
        # any reversing at all (in-only, out-only, or both), with or without space mirror
        anyrev=any(odd(pi) or odd(po) for (pi,po,eps) in stab)
        res.append(dict(R=R,canon=c,mirror_sym=mir_nospace,mirror_aligned=mir_aligned,mirror_space_sym=mir_space,stab=len(stab)))
    return res

# ---------- graph ----------
def build(R, n, depth, lab_in, lab_out):
    pats,d=R
    nodes=[]; edges=[]
    def newnode(t): nodes.append(t); return len(nodes)-1
    gates=[]
    def newgate(ins):
        g=newnode('G'); outs=[newnode('W') for _ in range(n)]
        for s,w in enumerate(ins): edges.append((w,g,('i',s) if lab_in else ('i',)))
        for k,w in enumerate(outs): edges.append((g,w,('o',k,d[k] if d else 0) if lab_out else ('o',d[k] if d else 0)))
        gates.append((g,ins,outs)); return (g,ins,outs)
    root=newgate([newnode('W') for _ in range(n)])
    layer=[root]; layers=[layer]
    for t in range(depth):
        nxt=[]
        for (g,ins,outs) in layer:
            for p in pats:
                src=[]
                for x in p:
                    if x=='F': src.append(newnode('W'))
                    elif x[0]=='O': src.append(outs[x[1]])
                    else: src.append(ins[x[1]])
                nxt.append(newgate(src))
        layer=nxt; layers.append(layer)
    return nodes,edges,gates,layers

def wl(nodes,edges,rounds=8):
    col=[t for t in nodes]
    adj_in=defaultdict(list); adj_out=defaultdict(list)
    for u,v,l in edges: adj_out[u].append((l,v)); adj_in[v].append((l,u))
    for _ in range(rounds):
        new=[]
        for v in range(len(nodes)):
            new.append(hash((col[v],tuple(sorted((l,col[u]) for l,u in adj_in[v])),tuple(sorted((l,col[u]) for l,u in adj_out[v])))))
        # compress
        m={c:i for i,c in enumerate(sorted(set(new)))}
        col=[m[c] for c in new]
    return col,adj_in,adj_out

def iso(g1,g2):
    n1,e1=g1; n2,e2=g2
    if len(n1)!=len(n2) or len(e1)!=len(e2): return False
    # joint colour refinement on disjoint union
    N=len(n1); nodes=list(n1)+list(n2); edges=list(e1)+[(u+N,v+N,l) for u,v,l in e2]
    col,ai,ao=wl(nodes,edges)
    if Counter(col[:N])!=Counter(col[N:]): return False
    # backtrack
    byc=defaultdict(list)
    for v in range(N,2*N): byc[col[v]].append(v)
    order=sorted(range(N),key=lambda v:len(byc[col[v]]))
    mp={}; used=set()
    sig=lambda v,a:Counter((l,col[u]) for l,u in a[v])
    E2=Counter((u,v,l) for u,v,l in edges[len(e1):])
    E1=[(u,v,l) for u,v,l in e1]
    sys.setrecursionlimit(10000)
    def ok(v,w):
        for l,u in ai[v]:
            if u in mp and (mp[u]+N,w,l) not in E2: return False
        for l,u in ao[v]:
            if u in mp and (w,mp[u]+N,l) not in E2: return False
        return True
    def bt(i):
        if i==N: return True
        v=order[i]
        for w in byc[col[v]]:
            if w in used or not ok(v,w): continue
            mp[v]=w-N; used.add(w)
            if bt(i+1): return True
            del mp[v]; used.discard(w)
        return False
    return bt(0)

def mirror_rules(R,n,anyodd=False):
    P=perms(n); odd=[p for p in P if parity(p)==1]
    d=R[1]
    if anyodd: return [relabel(R,a,b,-1 if d else 1) for a in odd for b in odd]
    return [relabel(R,a,a,-1 if d else 1) for a in odd]
def mirror_rule(R,n):
    P=perms(n)
    odd=[p for p in P if parity(p)==1]
    rev=odd[0] if n==2 else odd[0]
    d=R[1]
    return relabel(R,rev,rev,-1 if d else 1)

# ---------- rings ----------
def rep3(e,n):
    e%=n
    return e if (n==2 and e==0) else (e if e<=n//2 else e-n) if n==3 else e
def edge_types(R,n,uin):
    E=set()
    for p in R[0]:
        for s,x in enumerate(p):
            if x!='F' and x[0]=='O': E.add((x[1],s))
    return E
def ring_drift(R,n):
    E=sorted(edge_types(R,n,False))
    cnt=Counter()
    for seq in itertools.product(E,repeat=3):
        if n==2: D=sum(s-k for k,s in seq)
        else:
            D=0
            for k,s in seq:
                e=(s-k)%3; D+= {0:0,1:1,2:-1}[e]
        cnt[(D>0)-(D<0)]+=1
    return dict(pos=cnt[1],neg=cnt[-1],zero=cnt[0],total=sum(cnt.values()))

def triangles(R,n,depth=4):
    nodes,edges,gates,layers=build(R,n,depth,True,True)
    gid={g:(g,ins,outs) for g,ins,outs in gates}
    src={}   # wire -> (gate, k)
    for u,v,l in edges:
        if nodes[u]=='G' and nodes[v]=='W': src[v]=(u,l[1])
    ge=[]   # (x,k,y,s)
    for u,v,l in edges:
        if nodes[u]=='W' and nodes[v]=='G' and u in src:
            x,k=src[u]; ge.append((x,k,v,l[1]))
    by_src=defaultdict(list)
    for e in ge: by_src[e[0]].append(e)
    res=Counter(); 
    for (a,k1,b,s1) in ge:
        for (b2,k2,c,s2) in by_src[b]:
            for (a2,k3,c2,s3) in by_src[a]:
                if c2==c and (a2,k3,c2,s3)!=(a,k1,b,s1):
                    src_sense=(k3>k1)-(k3<k1)      # direct leaves on the right of the long route: clockwise
                    snk_sense=(s3>s2)-(s3<s2)
                    res[(src_sense,snk_sense)]+=1
    return res

if __name__=='__main__':
    out={}
    DEPTH=4
    cases=[('ordered in, ordered out',False,False),('unordered in, ordered out',True,False),
           ('ordered in, unordered out',False,True),('unordered in, unordered out',True,True)]
    # ---- n = 2
    for cls in ['STRICT','NOSKIP','ALL']:
        rules=enum_rules(2,cls)
        out[f'n2_{cls}_total_rules']=len(rules)
        for name,uin,uout in cases:
            rs=classify(2,rules,uin,uout)
            handed=[r for r in rs if not r['mirror_sym']]
            # graph-level check
            gl=0; disc=[]
            for r in handed+[x for x in rs if x['mirror_sym']][:0]:
                g1=build(r['R'],2,DEPTH,not uin,not uout)[:2]
                g2=build(mirror_rule(r['R'],2),2,DEPTH,not uin,not uout)[:2]
                if iso(g1,g2): gl+=1; disc.append(str(r['R'][0]))
            # also unhanded rules: iso must hold
            bad=0
            for r in [x for x in rs if x['mirror_sym']]:
                g1=build(r['R'],2,3,not uin,not uout)[:2]; g2=build(mirror_rule(r['R'],2),2,3,not uin,not uout)[:2]
                if not iso(g1,g2): bad+=1
            out[f'n2_{cls}|{name}']=dict(legal_rules=len(rs),handed=len(handed),handed_graph_iso_anyway=gl,
                                      handed_graph_iso_examples=disc[:5],unhanded_not_iso=bad)
    # ---- ring senses n=2 for ordered-in/ordered-out
    for cls in ['STRICT','NOSKIP','ALL']:
        rs=classify(2,enum_rules(2,cls),False,False)
        tab=Counter(); ex={}
        for r in rs:
            D=ring_drift(r['R'],2)
            kind=('achiral' if r['mirror_sym'] else 'handed')
            if D['pos'] and D['neg']: sign='both senses'
            elif D['pos']: sign='positive only (+ straight)' if D['zero'] else 'positive only'
            elif D['neg']: sign='negative only (+ straight)' if D['zero'] else 'negative only'
            else: sign='all straight'
            tab[(kind,sign)]+=1; ex.setdefault((kind,sign),(str(r['R'][0]),D))
        out[f'n2_{cls}_rings']={f'{k[0]} | {k[1]}':v for k,v in sorted(tab.items())}
        out[f'n2_{cls}_rings_examples']={f'{k[0]} | {k[1]}':v for k,v in ex.items()}
    # ---- triangles for rules reading parent's ins (ALL, ordered)
    rs=classify(2,enum_rules(2,'ALL'),False,False)
    tc=Counter(); conf=0; withtri=0
    for r in rs:
        t=triangles(r['R'],2,4)
        if t:
            withtri+=1
            senses=set(k[0] for k in t if k[0]!=0)
            kind='handed' if not r['mirror_sym'] else 'achiral'
            tc[(kind,'src sense '+('both' if len(senses)==2 else ('one' if senses else 'none')))]+=1
            if any(k[0]!=0 and k[1]!=0 and k[0]!=k[1] for k in t): conf+=1
    out['n2_ALL_triangles']=dict(rules_with_triangles=withtri,by=({f'{a}|{b}':v for (a,b),v in sorted(tc.items())}),rules_where_source_and_sink_sense_disagree=conf)
    # ---- n = 3 strict, with and without shifts
    rules3=enum_rules(3,'STRICT')
    for name,uin,uout in cases:
        rs=classify(3,rules3,uin,uout)
        handed=[r for r in rs if not r['mirror_sym']]
        out[f'n3_STRICT|{name}']=dict(legal_rules=len(rs),handed_any_odd_pair=len(handed),handed_aligned=sum(1 for r in rs if not r['mirror_aligned']))
    for name,uin,uout in cases[:1]+cases[1:3]:
        rs=classify(3,rules3,uin,uout,shifts=True)
        out[f'n3_STRICT_shifts|{name}']=dict(legal=len(rs),handed_planar_labels_only_any_odd_pair=sum(1 for r in rs if not r['mirror_sym']),
            handed_planar_aligned=sum(1 for r in rs if not r['mirror_aligned']),
            handed_with_space_mirror_aligned=sum(1 for r in rs if not r['mirror_space_sym']),
            handed_under_both=sum(1 for r in rs if (not r['mirror_aligned']) and (not r['mirror_space_sym'])),
            shifts_all_zero_legal_and_unhanded=sum(1 for r in rs if r['R'][1]==(0,0,0) and r['mirror_space_sym']))
    # graph-level check n=3, depth 3, ordered, no shifts: unhanded (any odd,odd) iff some mirror image iso
    rs=classify(3,rules3,False,False)
    hi=0; ub=0; ha=0; ua=0
    for r in rs:
        g1=build(r['R'],3,3,True,True)[:2]
        anyiso=any(iso(g1,build(m,3,3,True,True)[:2]) for m in mirror_rules(r['R'],3,True))
        aliso=any(iso(g1,build(m,3,3,True,True)[:2]) for m in mirror_rules(r['R'],3,False))
        if r['mirror_sym']!=anyiso: ub+=1
        if r['mirror_aligned']!=aliso: ua+=1
    out['n3_graph_check']=dict(disagreements_any_odd_pair=ub,disagreements_aligned=ua,rules=len(rs))
    # ring senses n=3 strict ordered no shifts
    tab=Counter(); ex={}
    for r in rs:
        D=ring_drift(r['R'],3)
        kind='achiral' if r['mirror_aligned'] else 'handed'
        if D['pos'] and D['neg']: sign='both senses'
        elif D['pos']: sign='positive only'+(' (+ straight)' if D['zero'] else '')
        elif D['neg']: sign='negative only'+(' (+ straight)' if D['zero'] else '')
        else: sign='all straight'
        tab[(kind,sign)]+=1; ex.setdefault((kind,sign),(str(r['R'][0]),D))
    out['n3_STRICT_rings']={f'{k[0]} | {k[1]}':v for k,v in sorted(tab.items())}
    out['n3_STRICT_rings_examples']={f'{k[0]} | {k[1]}':v for k,v in ex.items()}
    # arrow reversal: edge value s-k -> k-s : D -> -D (by hand); check numerically on n=2 strict
    # abstract (unlabelled) graph: always its own mirror?
    bad=0;tot=0
    for n,rl in [(2,classify(2,enum_rules(2,'ALL'),False,False)),(3,classify(3,rules3,False,False))]:
        for r in rl:
            tot+=1
            g1=build(r['R'],n,3,False,False)[:2]; g2=build(mirror_rule(r['R'],n),n,3,False,False)[:2]
            if not iso(g1,g2): bad+=1
    out['unlabelled_graph_not_iso_to_mirror']=dict(checked=tot,not_iso=bad)
    json.dump(out,open('results.json','w'),indent=1,default=str)
    print(json.dumps(out,indent=1,default=str))
