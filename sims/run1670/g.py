import sys; sys.path.insert(0,'<local-path>')
from lib70 import *
P='<local-path>'
B0=np.load(P+'B0.npy'); out={}
RH={'uL':('2/3','0','2/3'),'dL':('-1/3','0','-1/3'),'eL':('-1','0','-1'),'nuL':('0','0','0')}   # right partner (Q,T3,Y) of X_L
rows=[]; ok_all=True
for i,e1 in enumerate(Mp):
    if copy_of[e1]!=0: continue
    for j in np.nonzero(B0[i])[0]:
        e2=Mp[j]
        if copy_of[e2]!=1: continue          # one other copy (the rest the same: B0 = A4 (x) P16)
        h=add(e1,e2); f=neg(e2); n1=stdname(e1); n2=stdname(e2)
        ok=(h in isroot and osz[h]==60 and CH.electric(h)==0 and tuple(CH.colour(h))==(0,0))
        if n1 in ('uL','dL','eL','nuL'):
            exp=RH[n1]; got=(str(CH.electric(f)),str(CH.weak(f)),str(CH.hyper_A(f)))
            colsame=tuple(CH.colour(f))==tuple(CH.colour(e1))
            rows.append((n1,n2,'h(T3,Y)=(%s,%s)'%(CH.weak(h),CH.hyper_A(h)),'f=-e2 charges (Q,T3,Y)',got,'expected right partner',exp,'match',got==exp,'colour(f)=colour(e1)',colsame,'h neutral colourless',ok))
            ok_all&=(got==exp and colsame and ok)
        else:
            # e1 is a conjugate field (X^c in M+): its mate is X_L; same relation, listed for completeness
            rows.append((n1,n2,'h neutral colourless',ok))
out['dirac_mate_table_copy0_to_copy1']=rows; out['all_left_doublet_members_checked_ok']=bool(ok_all)
for r in rows: print(r)
print('all ok',ok_all)
# members of M+ that are X^c: their M- partner f=-e(X_L) is conj of left doublet: right-handed? list: f's charges equal charges of X^c's ... skip
# E8-level: for each of 16 members, is there at least one neutral colourless joining root to another copy: yes degree 3
# conj structure: is c(-e) = -c(e) and f=-e2 has same (Q,colour) as e1 for all 192 neutral lines?
bad=0; tot=0
for i,e1 in enumerate(Mp):
    for j,e2 in enumerate(Mp):
        if B0[i,j]:
            tot+=1; f=neg(e2)
            if CH.electric(f)!=CH.electric(e1) or tuple(CH.colour(f))!=tuple(CH.colour(e1)): bad+=1
out['neutral_lines_total']=tot; out['lines_where_Q_or_colour(f)!=that(e1)']=bad
print('lines',tot,'violating Q,colour equality',bad)
# connectivity of crossing graphs (hand colouring)
import scipy.sparse as sps, scipy.sparse.csgraph as csg
def comps(Bx):
    A=np.block([[np.zeros((64,64)),Bx],[Bx.T,np.zeros((64,64))]])
    n,l=csg.connected_components(sps.csr_matrix(A)); return n
Bm=np.load(P+'B.npy'); out['components_of_full_crossing_graph_(60 roots)']=int(comps(Bm)); out['components_of_neutral_crossing_graph']=int(comps(B0))
print('components full',comps(Bm),'neutral',comps(B0))
# bipartite: every H-arc joins M+ to M-: (done); gauge hops never join M+ to M- : check
cross_g=0
for e in Mp:
    for r in Gauge:
        if ip(e,r)==-1 and add(e,r) in set(Mminus): cross_g+=1
out['gauge_hops_from_M+_landing_in_M-']=cross_g
# gauge hops neutral (Q=0, colour 0) share
cnt=Counter()
for e in Mp:
    for r in Gauge:
        if ip(e,r)==-1: cnt[('Q=0' if CH.electric(r)==0 else 'Q!=0', 'col0' if tuple(CH.colour(r))==(0,0) else 'col!=0')]+=1
out['gauge_hops_from_M+_by_(Q(r),colour(r))']={str(k):v for k,v in cnt.items()}
print(out['gauge_hops_from_M+_by_(Q(r),colour(r))'])
json.dump(out,open(P+'g_results.json','w'),indent=1,default=str)
