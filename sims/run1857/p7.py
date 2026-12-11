from common import *
import pickle
exec(open('p6.py').read().split("# --- do natural candidate")[0].split('say("== 4. groups and sets")')[0])  # helpers: say, chain, clock, CA...
OUT7=[]
gamr=gam[0]; a2r=IDX[(0,1,0,0,0,0,0,0)]
YHv=tuple(F(int(-x),6) for x in OMEGA4)
def group(C,sw,Yv):
    a,b=chain(C); return dict(a=a,b=b,sw=sw,Y=Yv,C=set(C))
GA=group(CA,gamr,YAv if False else RA['Yv']); GB=group(CB,a2r,lh.Yv); GH=group(CB,a2r,YHv)
M_B=[i for i in range(240) if (LB[i]['copy'] or 0)>0]; MATK=("Q","u^c","d^c","L","e^c")
M_A=[i for i in range(240) if LA[i]['kind'] in MATK]; M_A1=M_A+[i for i in range(240) if LA[i]['kind']=='nu^c/singlet']
gM_B=[int(GIP[i]) for i in M_B]; gM_A=[int(GP[i]) for i in M_A]; I1=sorted(set(M_B)&set(gM_B))

def say(*a):
    s=" ".join(str(x) for x in a); print(s,flush=True); OUT7.append(s)
d=pickle.load(open('quads.pkl','rb')); A2l=[frozenset(s) for s in d['A2l']]; quads=d['quads']; A2id={s:i for i,s in enumerate(A2l)}
YAv=RA['Yv']; YBv=lh.Yv
# old Y in the tick frame: v' = g^-1 Yold ; <alpha, v'> = <g alpha, Yold>
GIf=GI
vprime=tuple(sum(F(int(GIf[i,j]))*YBv[j] for j in range(8)) for i in range(8))
okv=all(ip8(R[a],vprime)==lh.ip(tuple(int(x) for x in R[GP[a]]),YBv) for a in range(240)); say("g^-1 Y_old vector check:",okv)
diff=tuple(a-b for a,b in zip(vprime,YAv))
say("Y_old' := g^-1 Y_old = <alpha, .> = Y_old(g alpha); minus Y_A: difference vector orth to C_A and gamma:",all(ip8(R[i],diff)==0 for i in CA+gam))
cT=RA['c_turn']; cS=RA['c_still']
# project diff on turning A4 Cartan: coefficients x_a with diff = sum x_a c'_a (c'_a sum to zero, orthonormal-ish) -> x_a = <diff,c'_a> + const
xs=[ip8(diff,cT[a]) for a in range(5)]; 
xt=[x-sum(xs)/5 for x in xs]
say("<diff,c'_a> for the five turning objects:",[str(x) for x in xs],"; <diff,Y_A>:",str(ip8(diff,YAv)),"; <Y_A,Y_A> =",str(ip8(YAv,YAv)))
lam=ip8(diff,YAv)/ip8(YAv,YAv); rest=tuple(diff[k]-lam*YAv[k] for k in range(8)); xr=[ip8(rest,cT[a]) for a in range(5)]
say("diff = lambda Y_A + ring part with lambda =",str(lam),"; ring part = sum x_a c'_a with x =",[str(x) for x in xr],"; exact:",all(sum(xr[a]*cT[a][k] for a in range(5))==rest[k] for k in range(8)),"; norm^2 of ring part",str(ip8(rest,rest)))

# ring part coefficient pattern = which turning objects? by W: x depends on a?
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

# fixed anomaly search
def free(Gp,S):
    a=anom(Gp,S); return all(F(v)==0 for k,v in a.items() if k!='witten_odd') and a['witten_odd']=='0'
Gold=dict(a=GA['a'],b=GA['b'],sw=GA['sw'],Y=vprime,C=set(CA))    # (C_A, gamma, g^-1 Y_old)
say("G_A' = (C_A, gamma, Y_old'=g^-1 Y_old) on g^-1(M_B):",anom(Gold,gM_B),"closure defect",closed(Gold,gM_B))
say("G_A (Y_A) on g^-1(M_B):",anom(GA,gM_B),"; G_B on M_B:",anom(GB,M_B))
for nm,S in {'M_B':M_B,'g^-1 M_B':gM_B,'M_A':M_A,'M_A+20':M_A1,'g M_A':gM_A,'M_B&g^-1M_B':I1}.items():
    say("   %-14s free under G_A(Y_A) %s, G_A'(Y_old') %s, G_B %s, G_H(Y_H) %s"%(nm,free(GA,S),free(Gold,S),free(GB,S),free(GH,S)))
# A's quad: g^-1(Q_B)
iA=A2id[frozenset(CA)]; iB=A2id[frozenset(CB)]
car={k:IDX[tuple(int(x) for x in v)] for k,v in lh.CARRIER_BETWEEN_COPIES.items()}
famset=frozenset(car[(i,j)] for i in (1,2,3) for j in (1,2,3) if i!=j); f=A2id[famset]
QB=[q for q in quads if f in q and iB in q][0]
GA2=[A2id[frozenset(int(GIP[i]) for i in s)] for s in A2l]   # g^-1 on A2 ids
QA=[GA2[i] for i in QB]
say("Q_B = (old colour, family, SU(3)_L-like, SU(3)_R-like) ids",QB,"; Q_A = g^-1(Q_B) =",QA)
names={QB[0]:'colour',QB[1]:'L-like',QB[2]:'R-like',QB[3]:'family'}
for i in QB:
    j=GA2[i]
    say("  factor",names[i],": g^-1 image: contains gamma:",set(gam)<=A2l[j],"; = C_A:",j==iA,"; A kinds of roots:",dict(collections.Counter(LA[r]['kind'] for r in A2l[j])),"; orth to C_A:",all(PR[a,b]==0 for a in A2l[j] for b in CA))
Wpp=perm_of(Wm); say("  does W keep Q_A?",set(A2id[frozenset(int(Wpp[i]) for i in A2l[j])] for j in QA)==set(QA))
# L-like factor: contains alpha2 +- ?
s47=A2l[QB[1]]; say("  Q_B's L-like A2 contains +-alpha_2:",{a2r,int(NEG[a2r])}<=s47)
json.dump(dict(OUT=OUT7),open('p7.json','w'))
