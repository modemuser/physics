import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
import json
from collections import Counter
J=json.load(open('<local-path>'))
ROW={tuple(r['root']):r for r in J['roots']}
A78=word_perm_matrix([7,8]); P=A78.dot(A78)
def day_of(bits):
    return day_b(turn_of_word(topo_word(bits)))
def f_of(e,pair): return -pairing_of_root(e,pair)
bits=[];dist={4:0,3:1,2:1,5:1,1:2,6:2,7:3,8:4,9:5}
for a,b in EDGES9: bits.append(0 if dist[a]<dist[b] else 1)
days={'hub_out':day_of(bits)}
# bipartite T9 of run1614: F = mirrors 2,3,5,7,9 first then G = rest (G*F): word apply order F-nodes (in increasing? they commute) then G-nodes
Fn=[2,3,5,7,9]; Gn=[1,4,6,8]
days['bipartite_1614']=day_b(turn_of_word(Fn+Gn))
print({k:v for k,v in days.items()})
members=copy_roots(1)
names={}
for e in members:
    r=ROW[e]; names[e]=(r['multiplet'],r['T3'],r['Q'],r['state'],tuple(r['colour']))
# check P keeps names
ok=all(ROW[mat_apply(P,e)]['multiplet']==ROW[e]['multiplet'] and ROW[mat_apply(P,e)]['Q']==ROW[e]['Q'] and ROW[mat_apply(P,e)]['T3']==ROW[e]['T3'] and ROW[mat_apply(P,e)]['colour']==ROW[e]['colour'] for e in R)
print("P keeps names on all 240:",ok)
out={}
for dn,pair in days.items():
    rows=[]
    steps=Counter()
    for e in members:
        e2=mat_apply(P,e); e3=mat_apply(P,e2); e4=mat_apply(P,e3); assert e4==e
        f1,f2,f3=f_of(e,pair),f_of(e2,pair),f_of(e3,pair)
        steps[(f2-f1,f3-f2,f1-f3)]+=1
        rows.append((names[e],f1,f2,f3))
    out[dn]={'steps':{str(k):v for k,v in steps.items()}}
    print(dn,"steps (1->2,2->3,3->1) over 16 members:",dict(steps))
    # charged-lepton rows
    for r in rows:
        if r[0][0] in ('lepton','e','L') or 'lep' in str(r[0][0]).lower() or r[0][2] in ('-1','0') and r[0][4]==(0,0):
            print("  ",r)
    out[dn]['rows']=[(list(map(str,r[0])),r[1],r[2],r[3]) for r in rows]
# all 256 days: steps
allsteps=Counter()
for code in range(256):
    b=[(code>>i)&1 for i in range(8)]
    pair=day_of(b)
    s=set()
    for e in members:
        e2=mat_apply(P,e); e3=mat_apply(P,e2)
        s.add((f_of(e2,pair)-f_of(e,pair),f_of(e3,pair)-f_of(e2,pair),f_of(e,pair)-f_of(e3,pair)))
    allsteps[tuple(sorted(s))]+=1
print("256 days: distinct step-triples (class function iff one triple):")
for k,v in allsteps.items(): print(" ",k,v)
out['all256']={str(k):v for k,v in allsteps.items()}
json.dump(out,open('<local-path>','w'),indent=1)
