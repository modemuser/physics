"""Run 1788 F2/F4 addendum: conjugation by an eighth-turn element 1 + e (rational: x -> (1+e) x (1+e)^-1), identity on the complement."""
import io, contextlib
buf = io.StringIO()
src = open('<local-path>').read().replace("open('<local-path>', 'w').write", "(lambda s: None)")
src = src.replace("for orient in ('as given', 'reflected'):", "for orient in ('as given',):")
with contextlib.redirect_stdout(buf):
    exec(src)
out2 = []
def say2(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out2.append(s_)
for c in (1, 2, 3):
    for sg in (1, -1):
        q = tuple(Fr(1) if x == 0 else (Fr(sg) if x == c else Fr(0)) for x in range(4))
        qi = tuple(x / 2 for x in qconj(q))
        f = lambda x, q=q, qi=qi: qmul(qmul(q, x), qi)
        imgs = [label(f(t)) for t in tauq]
        say2(f"conj by {qs(q)} (a quarter turn of 3-space about e{c}; quaternion angle pi/4): automorphism of E8: {is_auto(f)}; tau_j -> {imgs}")
    q = tuple(Fr(1) if x == c else Fr(0) for x in range(4)); f = lambda x, q=q: qmul(qmul(q, x), qconj(q))
    say2(f"conj by e{c} (half turn): automorphism: {is_auto(f)}; tau_j -> {[label(f(t)) for t in tauq]}")
open('<local-path>', 'w').write("\n".join(out2) + "\n")
