from lib70 import *
import sympy as sp
out={}
print('M+',len(Mplus),'M-',len(Mminus),'H',len(H))
# sanity: B symmetric, degree 15, joining roots f-e1 = -(e1+e2)
out['B_symmetric']=bool((Bm==Bm.T).all()); out['degrees']=sorted(set(Bm.sum(1).tolist()))
# bipartite check: explicit M- arcs: e in M+ , f in M-, f-e root in H
Mm=Mminus; cnt=0; ok=True
for e in Mp:
    for f in Mm:
        d=add(f,neg(e))
        if d in isroot and osz[d]==60: cnt+=1
out['arcs_M+_to_M-_via_(f-e)_in_H']=cnt
# does f-e in H hold iff f=-e2 with B? check
bad=0
for e1 in Mp:
    for e2 in Mp:
        f=neg(e2); d=add(f,neg(e1)); h_ok=(d in isroot and osz[d]==60)
        if h_ok!=bool(Bm[Midx[e1],Midx[e2]]): bad+=1
out['arc_rule_mismatch']=bad
# edges inside M+ or inside M- via H: none?
inM=0
for e in Mp:
    for e2 in Mp:
        d=add(e2,neg(e))
        if d in isroot and osz[d]==60: inM+=1
out['H_roots_joining_within_M+']=inM
# structure (member x copy)
# test B = K (x) (J-1)
K=np.zeros((16,16),int); consistent=True
blocks={}
for c1 in range(4):
    for c2 in range(4):
        blk=Bm[16*c1:16*c1+16,16*c2:16*c2+16]; blocks[(c1,c2)]=blk
        if c1==c2: assert blk.sum()==0
base=blocks[(0,1)]
out['all_off_diag_copy_blocks_equal']=all((blocks[k]==base).all() for k in blocks if k[0]!=k[1])
out['diag_copy_blocks_zero']=all(blocks[(c,c)].sum()==0 for c in range(4))
K=base
out['K_symmetric']=bool((K==K.T).all()); out['K_rowsums']=sorted(set(K.sum(1).tolist()))
# member names
mem_rep={}
for r in Mp:
    if copy_of[r]==0: mem_rep[mem_of[r]]=r
names=[stdname(mem_rep[i]) for i in range(16)]
# colour label inside quarks: use colour vector
cl=[cvec(mem_rep[i]) for i in range(16)]
out['members']=[(i,names[i],str(cl[i][0]),str(cl[i][1]),str(cl[i][2]),str(cl[i][3]),str(cl[i][4])) for i in range(16)]
out['K_rows']={i:[(j,names[j]) for j in range(16) if K[i,j]] for i in range(16)}
# exact spectra via sympy on small things; large via numeric+rational verification
def rat_spec(M,label,tol=1e-8):
    A=np.array(M,float); n=len(A)
    sym=np.allclose(A,A.T); 
    if sym: ev=np.linalg.eigvalsh(A)
    else:
        ev=np.linalg.eigvals(A)
    d=Counter()
    for x in ev:
        if abs(x.imag if np.iscomplexobj(x) else 0)>1e-7:
            d[('c',round(float(x.real),6),round(float(x.imag),6))]+=1
        else:
            xr=float(np.real(x)); fr=F(xr).limit_denominator(2000); assert abs(float(fr)-xr)<1e-8,(label,xr); d[fr]+=1
    return d
def verify_minpoly(M,spec):
    # exact check: prod over distinct real eigenvalues (M - lam) = 0 with Fractions via sympy integer matrices
    keys=[k for k in spec if not isinstance(k,tuple)]
    Ms=sp.Matrix(M.tolist()) if isinstance(M,np.ndarray) else M
    P=sp.eye(Ms.shape[0])
    for k in keys:
        P=P*(Ms-sp.Rational(k.numerator,k.denominator)*sp.eye(Ms.shape[0]))
    return all(v==0 for v in P)
def fmt(d): return {str(k):v for k,v in sorted(d.items(),key=lambda kv:str(kv[0]))}
sp15=rat_spec(Bm/15.0,'B/15'); out['spec_B_over_15']=fmt(sp15)
Bs=sp.Matrix(Bm.tolist()); P=sp.eye(64)
for k in sp15: P=P*(Bs-sp.Rational(k.numerator*15,k.denominator)*sp.eye(64))
out['B_minpoly_verified_exactly']=bool(all(v==0 for v in P))
print('B/15 spectrum',fmt(sp15),'exact verified',out['B_minpoly_verified_exactly'])
spK=rat_spec(K/5.0,'K/5'); out['spec_K_over_5']=fmt(spK); print('K/5',fmt(spK))
Ks=sp.Matrix(K.tolist()); P=sp.eye(16)
for k in spK: P=P*(Ks-sp.Rational(k.numerator*5,k.denominator)*sp.eye(16))
out['K_minpoly_verified_exactly']=bool(all(v==0 for v in P))
# eigenvectors' quantum numbers of K: eigenspaces, which members (via charges averaged)
wK,VK=np.linalg.eigh(K.astype(float))
eig_members={}
for val in sorted(set(np.round(wK,6))):
    idx=[i for i in range(16) if abs(wK[i]-val)<1e-6]
    Pj=VK[:,idx]@VK[:,idx].T
    # weight on each member name class and charge (electric) expectation
    w={}
    for i in range(16): w[names[i]]=w.get(names[i],0)+Pj[i,i]
    eig_members[str(F(val).limit_denominator(100))]={'mult':len(idx),'trace_weight_by_name':{k:round(v,4) for k,v in w.items()}}
out['K_eigenspaces']=eig_members
# B = K (x) (J-1)?
J4=np.ones((4,4),int)-np.eye(4,dtype=int)
out['B_equals_A4_kron_K']=bool((np.kron(J4,K)==Bm).all())
# eigen-structure on copy sectors: sym copy vector -> K*3 ; others -> -K
# split B_H / B_T
col0=lambda h: tuple(CH.colour(h))==(0,0)
BH=np.zeros((64,64),int); BT=np.zeros((64,64),int)
for (i,j),h in joint.items():
    (BH if col0(h) else BT)[i,j]=1
out['BH_lines_(unordered)']=int(BH.sum()//2); out['BT_lines']=int(BT.sum()//2)
out['BH_degrees']=sorted(Counter(BH.sum(1).tolist()).items()); out['BT_degrees']=sorted(Counter(BT.sum(1).tolist()).items())
print('B_H degrees',out['BH_degrees'],'B_T degrees',out['BT_degrees'])
out['BH_by_member_degree']={names[i]+'/'+str(cl[i][3:]):int(BH[i].sum()) for i in range(16)}
def spec_norm(M,label):
    deg=M.sum(1); 
    sp_raw=rat_spec(M.astype(float),label+' raw'); res={'raw':fmt(sp_raw),'degrees':sorted(set(deg.tolist()))}
    if len(set(deg.tolist()))==1 and deg[0]>0:
        res['normalised']=fmt(rat_spec(M/float(deg[0]),label+' norm'))
    return res
out['spec_BH']=spec_norm(BH,'BH'); out['spec_BT']=spec_norm(BT,'BT')
print('BH',out['spec_BH']); print('BT',out['spec_BT'])
# BH, BT also factor? 
for nmB,MB in (('BH',BH),('BT',BT)):
    bl={(c1,c2):MB[16*c1:16*c1+16,16*c2:16*c2+16] for c1 in range(4) for c2 in range(4)}
    out[nmB+'_copy_blocks_equal']=all((bl[k]==bl[(0,1)]).all() for k in bl if k[0]!=k[1])
    out[nmB+'_equals_A4_kron_block']=bool((np.kron(J4,bl[(0,1)])==MB).all())
# joining roots by type
jt=Counter()
for (i,j),h in joint.items():
    if i<j: jt[(str(CH.electric(h)),str(CH.weak(h)),str(CH.hyper_A(h)),str(tuple(map(str,CH.colour(h)))))]+=1
out['joining_roots_lines_by_(Q,T3,Y,colour)']={str(k):v for k,v in sorted(jt.items())}
# distinct joining roots
out['distinct_H_roots_used']=len(set(joint.values()))
# --- neutral colourless
Hn=[h for h in H if CH.electric(h)==0 and col0(h)]
out['n_neutral_colourless_H']=len(Hn)
out['neutral_H_roots_(T3,Y,copy-pair via A3 weight)']=[(str(CH.weak(h)),str(CH.hyper_A(h)),h[5:]) for h in Hn]
Hn_set=set(Hn)
B0=np.zeros((64,64),int); joint0={}
for (i,j),h in joint.items():
    if h in Hn_set: B0[i,j]=1; joint0[(i,j)]=h
out['B0_degrees']=sorted(Counter(B0.sum(1).tolist()).items()); out['B0_symmetric']=bool((B0==B0.T).all())
bl0={(c1,c2):B0[16*c1:16*c1+16,16*c2:16*c2+16] for c1 in range(4) for c2 in range(4)}
out['B0_copy_blocks_equal']=all((bl0[k]==bl0[(0,1)]).all() for k in bl0 if k[0]!=k[1])
P16=bl0[(0,1)]; out['P16_is_permutation']=bool((P16.sum(0)==1).all() and (P16.sum(1)==1).all()); out['P16_symmetric']=bool((P16==P16.T).all())
out['P16_pairs']=[(names[i],str(cl[i][3:]),names[j],str(cl[j][3:])) for i in range(16) for j in range(i,16) if P16[i,j]]
out['P16_all_standard_mates']=all(MATE[names[i]]==names[j] for i in range(16) for j in range(16) if P16[i,j])
out['B0_equals_A4_kron_P16']=bool((np.kron(J4,P16)==B0).all())
out['spec_B0']=spec_norm(B0,'B0')
# neutral roots per copy pair and h type
perpair=Counter()
for (i,j),h in joint0.items():
    if i<j: perpair[(i//16,j//16,str(CH.weak(h)))]+=1
out['B0_lines_by_(copy_i,copy_j,T3 of h)']={str(k):v for k,v in sorted(perpair.items())}
# conserved quantities under crossing: label charge of M+ point e: c(e); of M- point f=-e2: c(f)=-c(e2). joining edge e1 -- f=-e2: c(f)-c(e1) = -c(h)
def cons(joint_map):
    res=Counter()
    for (i,j),h in joint_map.items():
        res[(str(CH.electric(h)),str(CH.weak(h)),str(CH.hyper_A(h)),str(tuple(map(str,CH.colour(h)))),str(h[5]))]+=1
    return res
out['charge_change_of_crossing_by_joining_root_(Q,T3,Y,col,node6)_B0']={str(k):v for k,v in cons(joint0).items()}
# node-6 selection: copies 1,2,3 (idx 0,1,2) -2/3 ; copy 4
def node6(h): return F(-1,3)*h[5]
sel={}
for (i,j),h in joint0.items():
    sel[(i//16,j//16,str(node6(h)))]=sel.get((i//16,j//16,str(node6(h))),0)+1
out['B0_node6_U1_charge_of_joining_root_by_copy_pair']={str(k):v for k,v in sorted(sel.items())}
json.dump(out,open('<local-path>','w'),indent=1,default=str)
np.save('<local-path>',Bm); np.save('<local-path>',B0)
for k,v in out.items():
    if k not in ('K_rows','members','K_eigenspaces'): print(k,':',v)
