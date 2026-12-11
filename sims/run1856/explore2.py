from setup import *
cs=RA['c_still']
print([ [str(x) for x in c] for c in cs][:2])
Wm=W_MAT
def vec(c): return np.array([float(x) for x in c])
for i in range(5):
    wc = Wm@ (np.array([float(x) for x in cs[i]]))
    print(i,[ (j, np.allclose(wc,vec(cs[j]))) for j in range(5) if np.allclose(wc,vec(cs[j]))], 'W^-1', [j for j in range(5) if np.allclose(np.linalg.inv(Wm)@vec(cs[i]),vec(cs[j]))])
for ri in (7,0,13,2,20,8,22):
    o=rings[ri]
    print(ri,[ (tuple(str(x) for x in RA['labels'][i]['y'][:3]), RA['labels'][i]['col'], RA['labels'][i]['wk']) for i in o[:6]])
