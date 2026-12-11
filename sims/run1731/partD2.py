from rules import *
def orbit_of(v,n=30):
    o=[np.array(v,dtype=np.int64)]
    for _ in range(n-1): o.append(T@o[-1])
    return np.array(o)
st=[TH]+[np.eye(8,dtype=np.int64)[i] for i in (0,1,2,4,5,6,7)]
allsame=True
for k in range(8,31):
    vs=[bases(orbit_of(s)[:k]) for s in st]
    if len(set(vs))>1: allsame=False; print('differs at',k,[int(v) for v in vs])
print('Vp_k identical over the 8 orbit starts for all k = 8..30:',allsame)
# autocorrelations
ac=[[int(orbit_of(s)[0]@CART@orbit_of(s)[j]) for j in range(30)] for s in st]
print('autocorrelation sequences identical:',all(a==ac[0] for a in ac))
for a in ac[:3]: print(a)
