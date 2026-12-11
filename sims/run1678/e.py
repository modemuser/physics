import sys; sys.path.insert(0,'<local-path>')
from lib import *
import pickle
RES={}
A,Ds,S8,c8,c12=pickle.load(open('<local-path>','rb'))
D=Ds[(0,1)]
nz=list(zip(*np.nonzero(D)))
print('D01 nonzero entries (copy-diag):',len(nz))
# per (L member mL, R member mR) mate pair: same-copy D value and E8 couplings to other copies
pairs=sorted(set((i%16,j%16) for i,j in nz))
print('mate member pairs:',pairs)
RES['mate_pairs']=pairs
blk=[]
for (mL,mR) in pairs:
    row=[]
    for c in range(4):
        r=[]
        for c2 in range(4):
            r.append(int(A[16*c+mL,16*c2+mR]))
        row.append(r)
    dd=[int(D[16*c+mL,16*c+mR]) for c in range(4)]
    blk.append(((mL,mR),dd,row))
for b in blk[:4]: print(b)
RES['blocks_first4']=[str(b) for b in blk[:4]]
# how many E8 nonzeros per L-row on the mate R member (to the three other copies), and total entries in A row for fixed mR
cnt=set()
for (mL,mR) in pairs:
    for c in range(4):
        cnt.add(tuple(int(abs(A[16*c+mL,16*c2+mR])) for c2 in range(4)))
print('abs E8 entries pattern over copies c2 for mate pairs:',cnt)
RES['E8_abs_patterns']=sorted(cnt)
# A restricted to full 64: number of nonzeros per row
print('A nonzero per row set',set(np.count_nonzero(A,axis=1)), 'D01 per row set',set(np.count_nonzero(D,axis=1)))
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
