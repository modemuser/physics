from common import *
import pickle
S, keys, S0, keys0 = pickle.load(open(os.path.join(HERE,'states.pkl'),'rb'))
xs,zs = pickle.load(open(os.path.join(HERE,'tab.pkl'),'rb'))
pc=lambda v:bin(v).count('1')&1
def sup(c): return tuple(np.nonzero(abs(S[c])>1e-9)[0])
# for each chord: outputs, and phase of amplitudes relative to the first output, as multiples of 1/24 turn
def phases(c):
    s=sup(c); a=S[c][list(s)]
    ph=np.angle(a/ a[0])/(2*np.pi)*24
    return s, tuple(int(round(p))%24 for p in ph)
ph={c:phases(c) for c in range(256)}
print('distinct (support, relative phases):', len(set(ph.values())), ' distinct supports', len(set(v[0] for v in ph.values())))
# for each class (by xs) the set of supports and relative phases
cls=defaultdict(list)
for c in range(256): cls[xs[c]].append(c)
print('chords per x class', Counter(len(v) for v in cls.values()))
ex=cls[xs[0]]
print('class of empty chord: supports', Counter(ph[c][0] for c in ex).most_common(3), 'phases', Counter(ph[c] for c in ex))
# is the phase pattern a function of the chord's z/other linear data? check linear structure of the pattern over K
Kc=[c for c in range(256) if xs[c]==0]
pats=[ph[c][1] for c in Kc]
print('kernel chords phase patterns', Counter(pats))
# are the 16 chords of a class all same support? 
print('support within class same:', all(len({ph[c][0] for c in v})==1 for v in cls.values()))
# the support of chord c = support of its class representative; outputs relation: support = s0 ^ x ^ {0,e_a,e_b,e_a^e_b}?
s0=sup(0); print('support of empty chord',[format(o,'08b') for o in s0])
d=[a^b for a in s0 for b in s0]; print('differences', sorted(set(d)))
# sign pattern as function: for chord c relative to its class representative rep (min chord in class)
sgn={}
for v in cls.values():
    rep=min(v)
    for c in v:
        a=S[c][list(sup(c))]; b=S[rep][list(sup(rep))]
        r=a/b; sgn[c]=tuple(int(round(np.angle(t)/(2*np.pi)*24))%24 for t in r)
print('ratios to rep, distinct', Counter(sgn.values()).most_common(8))
