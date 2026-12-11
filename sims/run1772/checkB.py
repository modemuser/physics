import json, itertools, mpmath as mp
mp.mp.dps = 30
R = {eval(k): mp.mpf(v) for k, v in json.load(open("resB.json")).items()}
G0 = R[(0,0,0)]
print("G0 - Watson:", mp.nstr(G0 - mp.gamma(mp.mpf(1)/4)**4/(4*mp.pi**3), 3))
print("G(111) - (G0-1):", mp.nstr(R[(1,1,1)] - (G0-1), 3))
# harmonicity where all neighbours are in table (use symmetric lookup)
def g(n):
    key = tuple(sorted(abs(a) for a in n))[::-1]
    return R.get(key)
for n in sorted(R):
    if n == (0,0,0): continue
    nb = [g((n[0]+a, n[1]+b, n[2]+c)) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
    if None in nb: continue
    print("harmonic residual at", n, mp.nstr(sum(nb)/8 - R[n], 3))
# PSLQ
basis = [mp.mpf(1), G0, 1/(mp.pi**2*G0)]
print("basis 1, G0, 1/(pi^2 G0)")
for n in sorted(R):
    if max(n) > 12 or n == (0,0,0): continue
    rel = mp.pslq([R[n]] + basis, maxcoeff=10**9, maxsteps=10**6, tol=mp.mpf(10)**-24)
    print(n, mp.nstr(R[n], 25), rel)
