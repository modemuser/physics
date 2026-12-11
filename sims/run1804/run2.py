"""Run 1804 part 2: how much of g depends on the choice of beta (a copy-4 member)? Which 20 roots stay in E8? The 10+5+1 split."""
import sys, re
src = open('<local-path>').read()
head = src.split("# ---------------- 1. carriers")[0]
exec(head)
out2 = []
def say2(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out2.append(s_)
beta0 = beta
members4 = [v for v in R8 if copy_of(v) == 4]
roots_all = [tuple(Fr(v) for v in r) for r in R8]
res = []
for m in members4:
    be = ext(tuple(-x for x in m)); dbb = lin((1, delta[0]), (-1, be))
    tbb = lambda x, be=be, dbb=dbb: reflv(dbb, reflv(be, x))
    gb = lambda x, tbb=tbb: word(w0, tbb(minusE8(x)))
    ok = [gb(t[j]) == s[3-j] for j in range(4)]
    # split of copy 1's sixteen by link coefficients
    split = {}
    for v in R8:
        if copy_of(v) == 1:
            c, r8 = dec(gb(ext(v))); k = tuple(str(z) for z in c); split.setdefault(k, []).append(name(v))
    pat = sorted(len(x) for x in split.values())
    res.append((name(m), all(ok), pat, gb(u) == lin((Fr(1, 2), w), (-2, tau[3])), gb(tau[0]) == lin((1, n[3]), (-1, tau[3]))))
    say2("beta = -(copy-4", name(m), "): g(t_j)=s_{5-j}:", all(ok), "; split of copy 1:", pat, "; g(u)=w/2-2tau_4:", res[-1][3], "; g(tau_1) = n_4 - tau_4:", res[-1][4])
# the 20 roots that stay in E8 under g (beta = ec4 as in run.py)
stay = [r for r in roots_all if all(x == 0 for x in dec(g(ext(r)))[0])]
say2("20 roots staying in E8: pairing with tau_j:", sorted({tuple(str(ip(ext(r), x)) for x in tau) for r in stay}))
say2("   pairing with beta:", {str(ip(ext(r), beta0)) for r in stay}, "; with the day b:", sorted({str(ip(ext(r), b)) for r in stay}))
say2("   are they exactly the E8 roots orthogonal to span(tau) and beta? count of roots orthogonal to all tau_j:", sum(all(ip(ext(r), x) == 0 for x in tau) for r in roots_all),
     "; orthogonal to all tau_j and beta:", sum(all(ip(ext(r), x) == 0 for x in tau) and ip(ext(r), beta0) == 0 for r in roots_all))
# images of the 20: are they equal to -r? 
say2("   g(r) = -r for them:", all(g(ext(r)) == lin((-1, ext(r))) for r in stay), "; g(r) = -w0(r) with w0(r) = r:", all(word(w0, ext(r)) == ext(r) for r in stay))
# g on roots orthogonal to span(tau) (the other D4): 
orth = [r for r in roots_all if all(ip(ext(r), x) == 0 for x in tau)]
say2("roots orthogonal to span(tau) (a D4, 24):", len(orth), "; g(r) in E8 span for those:", sum(all(x == 0 for x in dec(g(ext(r)))[0]) for r in orth), "; g(r) = -r:", sum(g(ext(r)) == lin((-1, ext(r))) for r in orth))
# left electron image: decompose E8 part on span(tau)
for cp in (1, 4):
    v = [vv for vv in R8 if copy_of(vv) == cp and name(vv) == 'e'][0]
    c, r8 = dec(g(ext(v)))
    pr = [ip(ext(r8), x) for x in tau]
    say2(f"g(e_L of copy {cp}): links {[str(z) for z in c]}; E8 part pairs with tau_j: {[str(q) for q in pr]}; E8 part = sum <.,tau_j> tau_j + rest, |rest|^2 =",
         ip(ext(r8), ext(r8)) - sum(q*q for q in pr))
open('<local-path>', 'w').write("\n".join(out2) + "\n")
# sign of time: g(u) = -u - <u,beta>(w + P)
say2("\nsign of time vs the choice of beta:")
rows3 = []
for m in members4:
    be = ext(tuple(-x for x in m)); dbb = lin((1, delta[0]), (-1, be))
    tbb = lambda x, be=be, dbb=dbb: reflv(dbb, reflv(be, x))
    gb = lambda x, tbb=tbb: word(w0, tbb(minusE8(x)))
    c, r8 = dec(gb(ext(tuple(Fr(q) for q in [0]*8)) if False else u))
    P_ = lin((1, tau[0]), (1, tau[1]), (1, tau[2]), (-3, tau[3]))
    ok = gb(u) == lin((-1, u), (-ip(u, be), lin((1, w), (1, P_))))
    rows3.append((name(m), str(ip(u, be)), [str(z) for z in c], str(ip(ext(r8), ext(r8))), ok))
    say2("  beta = -(", name(m), "): <u,beta> =", ip(u, be), "; link coefficients of g(u):", [str(z) for z in c], "; |E8 part of g(u)|^2 =", ip(ext(r8), ext(r8)), "; g(u) = -u - <u,beta>(w+P):", ok)
open('<local-path>', 'w').write("\n".join(out2) + "\n")
