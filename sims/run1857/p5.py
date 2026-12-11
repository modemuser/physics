from common import *
import pickle
OUT=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s,flush=True); OUT.append(s)
def oldkind(i):
    l=LB[i]; n=l['name']
    if n is None: return l['cls']
    mir=n.startswith('-'); b=n.lstrip('-')
    return {'u':'Q','d':'Q','e':'L','nu':'L','u^c':'u^c','d^c':'d^c','e^c':'e^c','nu^c':'nu^c'}[b]+('bar' if mir else '')
def kA(i): 
    k=LA[i]['kind']; return {'ubar(u)':'ubar'}.get(k,k)
oldname=lambda i: (LB[i]['name'] if LB[i]['name'] else LB[i]['cls'])
say("== 2. cross-table kind_A x (old kind, copy)")
ct=collections.defaultdict(collections.Counter)
for i in range(240): ct[kA(i)][(oldkind(i),LB[i]['copy'])]+=1
for k in sorted(ct): say("  kind_A",k,dict(sorted(ct[k].items(),key=str)))
def clock(M,n):
    P=sum(np.linalg.matrix_power(M,k) for k in range(n)); return [i for i in range(240) if not (P@R[i]).any()]
CA=clock(Wm,3); gam=clock(Wm,2); T5=clock(Wm,5)
say("(a) A's gluons (clock of three, 6 roots) in old labels:",dict(collections.Counter((LB[i]['cls'],LB[i]['copy']) for i in CA)))
say("    A's gluons old Y,T3,h:",sorted(set((str(LB[i]['Y']),str(LB[i]['T3']),LB[i]['h']) for i in CA)))
say("    +-gamma (A's W) in old labels:",[(LB[i]['cls'],str(LB[i]['T3']),str(LB[i]['Y']),LB[i]['h']) for i in gam])
say("    20 roots of the clock of five (A's nu^c/singlet) in old labels:",dict(collections.Counter((LB[i]['cls'] if LB[i]['copy'] is None else oldname(i)+'' ,LB[i]['copy']) for i in T5)))
say("    their old kinds by copy:",dict(collections.Counter((oldkind(i),LB[i]['copy']) for i in T5)))
H1=clock(Hm,2); H3=clock(Hm,3); H5=clock(Hm,5)
say("(b) H's clock of two (old W) in A's kinds:",collections.Counter(kA(i) for i in H1),"; H's clock of three (old gluons):",collections.Counter(kA(i) for i in H3),"; H's clock of five (20 roots):",collections.Counter(kA(i) for i in H5), "(old classes:",collections.Counter(LB[i]['cls'] for i in H5),")")
# turning / still / mixed membership of C_B roots
cS=RA['cs_5']; cT=RA['csB_5']
YS=np.array([[int(R[i]@C8@cS[k]) for k in range(5)] for i in range(240)]); YT=np.array([[int(R[i]@C8@cT[k]) for k in range(5)] for i in range(240)])
def typ(v):
    v=[int(x) for x in v]
    if not any(v): return '0'
    s=tuple(sorted(v))
    return {(-5,0,0,0,5):'step',(-1,-1,-1,-1,4):'obj+',(-4,1,1,1,1):'obj-',(-2,-2,-2,3,3):'pair+',(-3,-3,2,2,2):'pair-'}.get(s,str(s))
say("    C_B roots by (still type, turning type):",dict(collections.Counter((typ(YS[i]),typ(YT[i])) for i in H3)))
say("    old colour A2 = H3; H's clock of five by (still, turning):",dict(collections.Counter((typ(YS[i]),typ(YT[i])) for i in H5)))
# (c) copy vs A features
M=[i for i in range(240) if LB[i]['copy'] is not None]
def determines(feat,tgt,idx):
    d=collections.defaultdict(set)
    for i in idx: d[feat(i)].add(tgt(i))
    return all(len(v)==1 for v in d.values()), len(d)
cp=lambda i: LB[i]['copy']; cpa=lambda i: abs(LB[i]['copy'])
def involved(v):   # indices of the minority/special entries
    v=[int(x) for x in v]
    if not any(v): return ()
    from collections import Counter
    c=Counter(v); 
    if sorted(c.values())==[1,4]: val=[x for x in c if c[x]==1][0]
    elif sorted(c.values())==[2,3]: val=[x for x in c if c[x]==2][0]
    else: val=max(v)
    return tuple(i for i in range(5) if v[i]==val)
feats={'kind_A':kA,'turning raw 5y':lambda i:tuple(YT[i]),'still raw 5y':lambda i:tuple(YS[i]),'turning involved indices':lambda i:involved(YT[i]),'still involved':lambda i:involved(YS[i]),
 'kind_A+turning raw':lambda i:(kA(i),tuple(YT[i])),'kind_A+turning involved':lambda i:(kA(i),involved(YT[i])),'kind_A+still involved':lambda i:(kA(i),involved(YS[i])),'colour(A)':lambda i:LA[i]['col'],
 'colour state ranking(5y on 0,1,2)':lambda i:tuple(YS[i][:3]),'(5y on 3,4 weak)':lambda i:tuple(YS[i][3:])}
say("(c) does a feature determine |copy| on the 128 old matter+mirror roots?")
for nm,f in feats.items():
    ok,nv=determines(f,cpa,M); ok2,_=determines(f,cp,M); say("   %-28s -> |copy|: %s ; signed copy: %s  (%d feature values)"%(nm,ok,ok2,nv))
say("   what does |copy| determine? copy -> kind_A multiplicities:")
for c in (1,2,3,4):
    say("     copy +%d (16 roots) by kind_A:"%c,dict(collections.Counter(kA(i) for i in range(240) if LB[i]['copy']==c)),"; copy -%d:"%c,dict(collections.Counter(kA(i) for i in range(240) if LB[i]['copy']==-c)))
# turning ring position for copy: which turning indices appear in each copy by kind
for c in (1,2,3,4):
    say("     copy +%d turning involved-index by kind_A:"%c, dict(collections.Counter((kA(i),involved(YT[i])) for i in range(240) if LB[i]['copy']==c)))
# is copy a function of (kind_A, turning involved) mod something? how many copies see each ring index
# a cleaner feature: the W-orbit; copy of W-image
Wp=perm_of(Wm)
say("   W acting on copies: copy(W alpha) vs copy(alpha) pairs:",dict(collections.Counter((LB[i]['copy'],LB[int(Wp[i])]['copy']) for i in M)))
# (d) copy 1 by kind_A
say("(d) old sixteen of copy 1 (16 roots) by (old name, kind_A, A colour, A weak, Y_A):")
for i in sorted([i for i in range(240) if LB[i]['copy']==1],key=lambda i:oldname(i)):
    say("     ",oldname(i),kA(i),LA[i]['col'],LA[i]['wk'],str(LA[i]['Y']),"turning",involved(YT[i]),"still 5y",tuple(YS[i]))
json.dump(dict(OUT=OUT),open('p5.json','w'))
