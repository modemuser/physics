import itertools, json
from fractions import Fraction
import numpy as np
Link = list(itertools.product([0,1],repeat=3))  # 0 plus, 1 minus (false,true)
def sgn(a,b): return -1 if (a and b) else 1
def rnd(k):
    # matches TickAsRounds.round1/2/3
    M=np.zeros((8,8),int)
    for i,s in enumerate(Link):
        for j,t in enumerate(Link):
            if all(s[m]==t[m] for m in range(3) if m!=k):
                M[i,j]=sgn(s[k],t[k])
    return M
R=[rnd(0),rnd(1),rnd(2)]
norSign=np.diag([1 if s==(0,0,0) else -1 for s in Link])
nandSign=np.diag([-1 if s==(1,1,1) else 1 for s in Link])
scatter8=np.array([[2-(8 if i==j else 0) for j in range(8)] for i in range(8)])
P=R[0]@R[1]@R[2]
assert (P@norSign@P==scatter8).all()
# wire bundles: list of (source_id, negated)
def event_round(bun,k):
    new=[None]*8
    for i,s in enumerate(Link):
        if s[k]==0:
            partner=Link.index(tuple(1 if m==k else s[m] for m in range(3)))
            A=bun[i];B=bun[partner]
            new[i]=A+B                       # sum: A ++ B
            new[partner]=A+[(x,not n) for x,n in B]   # difference: A ++ flip B  (link with sign true)
    return new
def sign_row(bun,idx):  # NOT on every wire of the links idx
    return [[(x,not n) for x,n in b] if i in idx else b for i,b in enumerate(bun)]
def coeff(bun):
    # returns occurrence matrix (links x sources) and signed coefficient
    occ={};sg={}
    for i,b in enumerate(bun):
        for x,n in b:
            occ[(i,x)]=occ.get((i,x),0)+1
            sg[(i,x)]=sg.get((i,x),0)+(-1 if n else 1)
    return occ,sg
def brute_flips(bun,srcbits,x):
    # actual bit values: source bit value v; wire value = v xor negated. flip bit x -> count wires that change per link
    out=[]
    for b in bun:
        out.append(sum(1 for y,n in b if y==x))
    return out
res={}
for m in (1,2):
    nsrc=8*m
    start=[[ (i*m+q,False) for q in range(m)] for i in range(8)]
    stages={}
    bun=start
    names=['r0']
    stages['r0']=bun
    order=[0,1,2]
    for r,k in enumerate(order,1):
        bun=event_round(bun,k); stages[f'r{r}']=bun
    # full tick: NOT row on link (1,1,1) NAND version, then three rounds
    nandb=sign_row(stages['r3'],{Link.index((1,1,1))})
    b=nandb
    for k in order: b=event_round(b,k)
    stages['tick_nand']=b
    norb=sign_row(stages['r3'],{i for i,s in enumerate(Link) if s!=(0,0,0)})
    b=norb
    for k in order: b=event_round(b,k)
    stages['tick_nor']=b
    info={}
    for name,bun in stages.items():
        occ,sg=coeff(bun)
        lens=sorted(set(len(b) for b in bun))
        # matrix by source link j (sum over its m bits): signed coefficient of source bit
        parity_odd=[ (i,x) for i in range(8) for x in range(nsrc) if occ.get((i,x),0)%2==1]
        # check bit independence: coefficient of bit x in link i depends only on link of x, per bit
        mat=np.zeros((8,8),int);occm=np.zeros((8,8),int)
        ok=True
        for i in range(8):
            for j in range(8):
                vals=[sg.get((i,j*m+q),0) for q in range(m)]
                ovals=[occ.get((i,j*m+q),0) for q in range(m)]
                if len(set(vals))>1 or len(set(ovals))>1: ok=False
                mat[i,j]=vals[0];occm[i,j]=ovals[0]
        # parity vs signed coefficient: occ ≡ coeff mod 2
        parity_match=all((occ.get((i,x),0)-sg.get((i,x),0))%2==0 for i in range(8) for x in range(nsrc))
        info[name]={'wires_per_link':lens,'odd_pairs_count':len(parity_odd),'matrix':mat.tolist(),'occ':occm.tolist(),'bits_alike':ok,'occ_eq_coeff_mod2':parity_match}
    res[m]=info
# compare matrices with products
chk={}
chk['r1']=(np.array(res[1]['r1']['matrix'])==R[0]).all()
chk['r2']=(np.array(res[1]['r2']['matrix'])==R[0]@R[1]).all() or (np.array(res[1]['r2']['matrix'])==R[1]@R[0]).all()
chk['r2_exact']=(np.array(res[1]['r2']['matrix'])==R[1]@R[0]).all()
chk['r3']=(np.array(res[1]['r3']['matrix'])==P).all()
chk['tick_nor']=(np.array(res[1]['tick_nor']['matrix'])==P@norSign@P).all()
chk['tick_nand']=(np.array(res[1]['tick_nand']['matrix'])==P@nandSign@P).all()
chk['tick_nand_mirror8']=(np.array(res[1]['tick_nand']['matrix'])==np.array([[ (8 if i==j else 0)-2*np.prod([-1 if Link[i][k] else 1 for k in range(3)])*np.prod([-1 if Link[j][k] else 1 for k in range(3)]) for j in range(8)] for i in range(8)])).all()
# Q4 : eight link counts, one source bit per link, all 256 assignments
def vec_kind(v):
    # v in doubled coords as Fractions; classify
    if any(x.denominator!=1 for x in v): return 'off whole'
    ints=[int(x) for x in v]
    if all(abs(x)==1 for x in ints): return 'pattern even' if sum(1 for x in ints if x<0)%2==0 else 'pattern odd'
    if sorted(abs(x) for x in ints)==[0]*6+[2,2]: return 'pair'
    return 'other'
q4={'even_start':{}, 'odd_start':{}}
flipchg={}
for bits in itertools.product([0,1],repeat=8):
    s=[1 if b==0 else -1 for b in bits]      # count of one-wire bundle: nought +1, one -1
    out=[Fraction(int(x),8) for x in scatter8@np.array(s)]
    kind=vec_kind(out)
    nminus=sum(bits)
    inkind='even_start' if nminus%2==0 else 'odd_start'
    q4[inkind][kind]=q4[inkind].get(kind,0)+1
    # flip each source bit, change in number of links whose reading (sign of count) changes, and whether flip parity of links
    for j in range(8):
        b2=list(bits);b2[j]^=1
        s2=[1 if b==0 else -1 for b in b2]
        out2=[Fraction(int(x),8) for x in scatter8@np.array(s2)]
        def sg(x): return (x>0)-(x<0)
        ch=sum(1 for a,b in zip(out,out2) if sg(a)!=sg(b))
        key=(inkind,ch)
        flipchg[key]=flipchg.get(key,0)+1
# parity of flips per link after a full tick: occurrence counts
q4['flipchg_signs_changed (start parity, #links with sign change): count of (assignment, bit)']={str(k):v for k,v in flipchg.items()}
# the E8 side: even patterns after one tick staying in roots; check
out={'chk':{k:bool(v) for k,v in chk.items()},'res':res,'q4':q4}
for nm in ('r1','r2','r3','tick_nor','tick_nand'):
    print(nm,'wires/link',res[1][nm]['wires_per_link'],res[2][nm]['wires_per_link'],'odd (link,bit) pairs m=1:',res[1][nm]['odd_pairs_count'],'m=2:',res[2][nm]['odd_pairs_count'],'bits alike',res[1][nm]['bits_alike'],res[2][nm]['bits_alike'],'occ==coef mod2',res[1][nm]['occ_eq_coeff_mod2'],res[2][nm]['occ_eq_coeff_mod2'])
    print(np.array(res[1][nm]['matrix'])); print('occ');print(np.array(res[1][nm]['occ']))
print(chk); print(json.dumps(q4,indent=1))
json.dump(out,open('<local-path>','w'),default=int)

# ---- extension (same round, written after seeing the first output: slip logged in lab_notes) ----
ext={}
start=[[ (i,False)] for i in range(8)]
bun=start
for r,k in enumerate([0,1,2,0,1,2],1):
    bun=event_round(bun,k)
    occ,sg=coeff(bun)
    om=np.array([[occ.get((i,j),0) for j in range(8)] for i in range(8)]); cm=np.array([[sg.get((i,j),0) for j in range(8)] for i in range(8)])
    ext[f'six_rounds_no_NOT_r{r}']={'wires':len(bun[0]),'occ_set':sorted(set(om.flatten().tolist())),'coef_set':sorted(set(cm.flatten().tolist())),'odd_entries':int((om%2).sum())}
print(json.dumps(ext,indent=1))
# six rounds without a NOT = 8 I ?
print('P@P==8I',(P@P==8*np.eye(8,dtype=int)).all())
# NOT row on TTT: change in coefficients
Dn=P@nandSign@P-P@P
print('NAND minus no-NOT: entries',sorted(set(Dn.flatten().tolist())),'= -2 p p^T',(Dn==-2*np.outer(P[:,7],P[:,7])).all(), 'link order index of TTT',Link.index((1,1,1)))
# any single NOT row: parity of coefficient matrix for every one of the 8 links
for t in range(8):
    D=np.eye(8,dtype=int);D[t,t]=-1
    M=P@D@P
    assert (M%2==0).all()
# all 256 NOT-sets
cnt=0
for ds in itertools.product([1,-1],repeat=8):
    M=P@np.diag(ds)@P
    cnt+= int((M%2==0).all())
print('NOT sets (all 256) with every coefficient even:',cnt)
out['ext']=ext
json.dump(out,open('<local-path>','w'),default=int)
