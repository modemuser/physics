exec(open('A3.py').read().split("signs=list")[0])
signs=list(itertools.product((1,-1),repeat=3)); K=0.02
def builderA(eps):
    G=eps[0]*Pr['1']+eps[1]*Pr['5']+eps[2]*Pr['9']
    return (lambda k: np.diag(np.exp(1j*hop@k))@G)
dirs={'z':[0,0,1,0,0],'111':[1,1,1,0,0],'110':[1,1,0,0,0],'gen3':[.3,-.5,.7,0,0],'hid h1':[0,0,0,1,0],'gen5':[.3,-.5,.7,.4,.35]}
REV=np.kron(np.array([[0,1],[1,0]]),np.eye(15))
hopB=np.vstack([hop,-hop]); TmB=np.vstack([Tm,Tm])
def builderB(eps):
    G=eps[0]*Pr['1']+eps[1]*Pr['5']+eps[2]*Pr['9']; GG=np.kron(np.eye(2),G)
    return (lambda k: REV@np.diag(np.exp(1j*hopB@k))@GG)
def speeds(rows): return sorted(set(round(abs(o['v']),3) for o in rows if abs(o['v'])>1e-3))
for kind,bld,TT in (('A (15 pairs, no Rev)',builderA,Tm),('B (30 states, Rev)',builderB,TmB)):
  for eps in signs:
    Uf=bld(eps); out={}
    for dn,d in dirs.items():
        rows=analyse(Uf,TT,K,d,'')
        out[dn]=speeds(rows)
    # speeds that appear in all directions (isotropic)
    common=set(out['z'])
    for dn in out: common&=set(out[dn])
    print(kind,eps,'isotropic speeds (v/c, same in all six directions):',sorted(common),'| z:',out['z'],'| 111:',out['111'])
