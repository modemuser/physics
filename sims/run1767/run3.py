"""Run 1767 part 4: are beta^2 and the E8 pairing share at E12 in Q(lambda)? (PSLQ on 1, lam, ..., lam^9 at 120 digits); is beta^2 = 16/729?"""
import json
exec(open('<local-path>').read().split('if __name__')[0])
mp.mp.dps = 120
n = 12
R, loc = analyse(n, "bipartite", orders(n)["bipartite"], full=True, dps=120); mp.mp.dps = 120
ratio = -loc["ss"]/loc["tt"]; eps8 = loc["eps_E8"]
out = {}
# lambda string has 40 digits only: recompute lambda to 120 digits from the polynomial
co = [int(c) for c in sp.Poly(sp.factor_list((sp.symbols('x')**2+sp.symbols('x')+1)*(sp.symbols('x')**10-sp.symbols('x')**8-sp.symbols('x')**5-sp.symbols('x')**2+1))[1][1][0], sp.symbols('x')).all_coeffs()]
rts = mp.polyroots(co, maxsteps=3000, extraprec=3000)
lam = max([mp.re(r) for r in rts if abs(mp.im(r)) < mp.mpf(10)**-50 and mp.re(r) > 1.0001])
out["lambda_120"] = mp.nstr(lam, 50)
for name, x in (("beta^2", ratio), ("eps8", eps8)):
    rel = mp.pslq([x] + [lam**k for k in range(10)], maxcoeff=10**8, maxsteps=10**6)
    out[name + " PSLQ over {1..lam^9}"] = str(rel)
    P(name, rel)
out["beta^2"] = mp.nstr(ratio, 40); out["(4/27)^2"] = mp.nstr(mp.mpf(16)/729, 20); out["beta"] = mp.nstr(mp.sqrt(ratio), 40)
out["eps8"] = mp.nstr(eps8, 40)
json.dump(out, open('<local-path>', 'w'), indent=1)
P(out)
