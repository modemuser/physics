from common import *
import pickle
OUT=[]
def say(*a):
    s=" ".join(str(x) for x in a); print(s,flush=True); OUT.append(s)
def chain(S):
    S=sorted(S); a=S[0]; b=[x for x in S if PR[a,x]==-1][0]; return a,b
def clock(M,n):
    P=sum(np.linalg.matrix_power(M,k) for k in range(n)); return [i for i in range(240) if not (P@R[i]).any()]
CA=clock(Wm,3); CB=clock(Hm,3); gam=clock(Wm,2); gamr=gam[0]; a2r=IDX[(0,1,0,0,0,0,0,0)]
YAv=RA['Yv']; YBv=lh.Yv; YHv=tuple(F(int(-x),6) for x in OMEGA4)
say("== 4. groups and sets")
say("pairing matrix (counts of values) between C_A,gamma,C_B,alpha_2:")
for nm1,S1 in (("C_A",CA),("gamma",gam),("C_B",CB),("alpha2",[a2r,int(NEG[a2r])])):
    for nm2,S2 in (("C_A",CA),("gamma",gam),("C_B",CB),("alpha2",[a2r,int(NEG[a2r])])):
        if nm1<nm2: say("   ",nm1,nm2,dict(sorted(collections.Counter(int(PR[a,b]) for a in S1 for b in S2).items())))
say("Y_A vs: <C_A roots,Y_A>=0:",all(ip8(R[i],YAv)==0 for i in CA+gam),"; <C_B,Y_A> values:",sorted(set(str(ip8(R[i],YAv)) for i in CB)),"; <alpha2,Y_A>:",str(ip8(R[a2r],YAv)),"; <C_A,Y_B>:",sorted(set(str(ip8(R[i],YBv)) for i in CA)),"; <gamma,Y_B>:",str(ip8(R[gamr],YBv)),"; <C_B,Y_B>=0:",all(ip8(R[i],YBv)==0 for i in CB))
def group(C,sw,Yv): 
    a,b=chain(C); return dict(a=a,b=b,sw=sw,Y=Yv,C=set(C))
GA=group(CA,gamr,YAv); GB=group(CB,a2r,YBv); GH=group(CB,a2r,YHv)
def anom(Gp,S,verbose=False):
    a,b=Gp['a'],Gp['b']; Y=Gp['Y']; sw=Gp['sw']
    tot=dict(su3_3=F(0),su3_2_u1=F(0),su2_2_u1=F(0),u1_3=F(0),grav=F(0),w=F(0)); n3=n3b=0
    for s in S:
        x=int(PR[s,a])+2*int(PR[s,b]); y=ip8(R[s],Y); t=int(PR[s,sw])   # t = 2T3
        tot['su3_3']+=F(x**3,-6); tot['su3_2_u1']+=y*F(x*x,6); tot['su2_2_u1']+=y*F(t*t,2); tot['u1_3']+=y**3; tot['grav']+=y; tot['w']+=F(t*t,2)
    tot['witten_odd']=int(tot['w'])%2 if tot['w'].denominator==1 else 'frac'
    del tot['w']; return {k:str(v) for k,v in tot.items()}
def closed(Gp,S):
    S=set(S); roots=list(Gp['C'])+[Gp['sw']]
    bad=0
    for s in S:
        for r in roots:
            t=int(PR[s,r])
            if t!=0:
                im=IDX[tuple(int(x) for x in R[s]-t*R[r])]
                if im not in S: bad+=1
    return bad
M_B=[i for i in range(240) if (LB[i]['copy'] or 0)>0]
M_Bm=[int(NEG[i]) for i in M_B]
MATK=("Q","u^c","d^c","L","e^c")
M_A=[i for i in range(240) if LA[i]['kind'] in MATK]
M_A1=M_A+[i for i in range(240) if LA[i]['kind']=='nu^c/singlet']
gM_B=[int(GIP[i]) for i in M_B]      # g^-1(M_B)
gM_A=[int(GP[i]) for i in M_A]       # g(M_A)
say("sizes: M_B",len(M_B),"M_A",len(M_A),"M_A+20 singlets",len(M_A1),"g^-1(M_B)",len(gM_B),"g(M_A)",len(gM_A))
sets={'M_B (old 4x16, copies 1-4)':M_B,'M_A (100 matter of A)':M_A,'M_A+20 singlets':M_A1,'g^-1(M_B)':gM_B,'g(M_A)':gM_A,'M_B mirror':M_Bm,'M_A mirror':[int(NEG[i]) for i in M_A]}
groups={'G_A':GA,'G_B':GB,'G_H=g G_A g^-1':GH}
say("anomaly sums (units: fundamental 3 -> SU3^3=1; SU3^2U1: index-1 triplet gives Y; SU2^2U1: doublet gives Y; witten_odd=1 means odd number of doublets), plus Weyl-closure defect = number of (state, root of SU3xSU2) reflections leaving the set:")
for sn,S in sets.items():
    for gn,Gp in groups.items():
        say("  %-26s on %-30s : %s ; closure defect %d"%(sn,gn,anom(Gp,S),closed(Gp,S)))
# 4 combos requested
say("\nfour combinations: G_B on M_B, G_A on M_A, G_A on M_B, G_B on M_A: see rows above (set x group)")
# interesting: intersections, unions
I1=sorted(set(M_B)&set(gM_B)); say("|M_B & g^-1(M_B)| =",len(I1),"; kinds_A:",dict(collections.Counter(LA[i]['kind'] for i in I1)),"; old:",dict(collections.Counter((LB[i]['name'],LB[i]['copy']) for i in I1)))
say("anomalies of M_B & g^-1(M_B) under G_A:",anom(GA,I1),"G_B:",anom(GB,I1))
say("|M_A & M_B| =",len(set(M_A)&set(M_B)),"; |M_A & g^-1(M_B)|",len(set(M_A)&set(gM_B)),"; |M_B & g(M_A)|",len(set(M_B)&set(gM_A)))
# kinds of g^-1(M_B) in A's dictionary
say("g^-1(M_B) in A's kinds:",dict(sorted(collections.Counter(LA[i]['kind'] for i in gM_B).items())))
say("   per copy c: g^-1(copy c) kinds_A:")
for c in (1,2,3,4):
    S=[int(GIP[i]) for i in range(240) if LB[i]['copy']==c]
    say("    copy",c,dict(sorted(collections.Counter(LA[i]['kind'] for i in S).items())),"; anomaly under G_A:",anom(GA,S))
# is any g^-1(copy c) an A-sixteen (matter half or conj) ?
SIX={k:set(v) for k,v in RA['sixteens'].items()}
SIXc={k:set(int(NEG[i]) for i in v) for k,v in SIX.items()}
for c in (1,2,3,4):
    S=set(int(GIP[i]) for i in range(240) if LB[i]['copy']==c); Sm=set(int(NEG[i]) for i in S)
    best=max(((len(S&v),'16',k) for k,v in SIX.items()),default=None); bestc=max(((len(S&v),'16bar',k) for k,v in SIXc.items()))
    say("    g^-1(copy %d): best overlap with an A sixteen (k,j):"%c,best,"with a conjugate sixteen:",bestc)
# old sixteens of copies vs A sixteens directly
for c in (1,2,3,4):
    S=set(i for i in range(240) if LB[i]['copy']==c)
    say("    old copy %d: best overlap with an A sixteen:"%c,max(((len(S&v),k) for k,v in SIX.items())),", with an A sixteen conjugate:",max(((len(S&v),k) for k,v in SIXc.items())))
# --- do natural candidate sets exist where G_A, G_B both anomaly free?
say("\nsearch over natural candidate chiral sets for both G_A and G_B anomaly-free")
def free(Gp,S): 
    a=anom(Gp,S); return all(F(v)==0 for k,v in a.items() if k!='witten_odd') and a['witten_odd']==0
cands=dict(sets)
cands['M_B & g^-1 M_B']=I1
cands['M_A & M_B']=sorted(set(M_A)&set(M_B))
for c in (1,2,3,4):
    cands['old copy %d'%c]=[i for i in range(240) if LB[i]['copy']==c]
    cands['g^-1 old copy %d'%c]=[int(GIP[i]) for i in range(240) if LB[i]['copy']==c]
for nm,S in cands.items():
    say("   %-28s G_A free: %s  G_B free: %s  G_H free: %s"%(nm,free(GA,S),free(GB,S),free(GH,S)))
# --- 5. action of G_A roots on M_B
say("\n== 5. G_A's roots acting on the old matter M_B (64 roots, copy>0): alpha + r")
def land(i):
    c=LB[i]['copy']
    return 'matter' if (c or 0)>0 else ('mirror' if (c or 0)<0 else 'nonmatter')
for nm,roots in (("C_A (6 gluon roots of A)",CA),("gamma (A's W, 2 roots)",gam),("C_B (old colour, control)",CB),("alpha_2 (old W, control)",[a2r,int(NEG[a2r])])):
    cnt=collections.Counter(); cc=collections.Counter(); roots_ok=0
    for r in roots:
        for i in M_B:
            if PR[i,r]==-1:
                j=IDX[tuple(int(x) for x in R[i]+R[r])]; cnt[land(j)]+=1; 
                if land(j)=='matter': cc[(LB[i]['copy'],LB[j]['copy'])]+=1
            elif PR[i,r]==1:
                pass
            # alpha+r not a root unless pairing -1 (or alpha=-r)
    tot=sum(cnt.values())
    say("   %-26s: pairs (alpha in M_B, r) with alpha+r a root: %d -> in M_B %d, in mirror %d, non-matter %d ; same-copy vs cross-copy for matter targets: %s"%(nm,tot,cnt['matter'],cnt['mirror'],cnt['nonmatter'],{'same':sum(v for (a,b),v in cc.items() if a==b),'cross':sum(v for (a,b),v in cc.items() if a!=b)}))
say("   per-state: for each r in C_A+gamma, number of alpha in M_B with alpha+r in M_B / mirror / nonmatter:")
for r in CA+gam:
    cnt=collections.Counter(land(IDX[tuple(int(x) for x in R[i]+R[r])]) for i in M_B if PR[i,r]==-1)
    say("     r=%d (%s, old %s): %s"%(r,LA[r]['kind'],LB[r]['cls'],dict(cnt)))
# control: G_A roots on M_A
cnt=collections.Counter()
for r in CA+gam:
    for i in M_A:
        if PR[i,r]==-1: j=IDX[tuple(int(x) for x in R[i]+R[r])]; cnt['M_A' if j in set(M_A) else ('singlet' if LA[j]['kind']=='nu^c/singlet' else 'other')]+=1
say("   control: G_A roots on M_A: landing",dict(cnt))
cnt=collections.Counter()
for r in CB+[a2r,int(NEG[a2r])]:
    for i in M_B:
        if PR[i,r]==-1: j=IDX[tuple(int(x) for x in R[i]+R[r])]; cnt['M_B' if j in set(M_B) else 'other']+=1
say("   control: G_B roots on M_B: landing",dict(cnt))
# kinds of C_A roots in A-language wrt M_B
json.dump(dict(OUT=OUT),open('p6.json','w'))
