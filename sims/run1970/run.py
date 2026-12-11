"""Run 1970: the rule by which a body gives off light. Exact (whole numbers). src/python/physics/ read-only.
A body is a frame v = sum f_i n_i (a root's four day sums under the turn of four, standard order);
light is one frame on one link, c n_j. Giving off: frame(A) = frame(B) + c e_j."""
import sys; sys.dont_write_bytecode = True
import physics.frame as F, physics.labels as Lb
from collections import Counter, defaultdict
R = list(F.ROOTS); fr = [tuple(F.frame(r)) for r in R]; lab = [Lb.tick_frame_label(r) for r in R]
T = [sum(f) for f in fr]; m2 = [sum(f) ** 2 - sum(x * x for x in f) for f in fr]
print('roots', len(R), '; frames time-like (m^2 > 0):', sum(m > 0 for m in m2), ' space-like:', sum(m < 0 for m in m2), ' zero:', sum(m == 0 for m in m2))
print('m^2 of the time-like frames:', sorted(Counter(m for m in m2 if m > 0).items()))
idx = defaultdict(list)
for i, f in enumerate(fr):
    for j in range(4): idx[(j, f[:j] + f[j + 1:])].append(i)
pairs = []
for (j, rest), L in idx.items():
    for a in L:
        for b in L:
            if fr[a] != fr[b]:
                c = fr[a][j] - fr[b][j]; pj = T[a] - fr[a][j]
                assert m2[a] - m2[b] == 2 * c * pj          # P1, on every pair
                pairs.append((a, b, j, c, pj))
print('P1: m_A^2 - m_B^2 = 2 c p_j holds on all', len(pairs), 'ordered pairs of root frames that differ on exactly one link')
print('values of c:', sorted(Counter(p[3] for p in pairs).items()))
print('product of the two roots <alpha_A, alpha_B>:', sorted(Counter(F.inner(R[a], R[b]) for a, b, *_ in pairs).items()))
dec = [(a, b, j, c, pj) for a, b, j, c, pj in pairs if m2[a] > m2[b] > 0]
print('sheddings between two time-like frames (body after lighter):', len(dec))
print('  by (m_A^2 -> m_B^2):', sorted(Counter((m2[a], m2[b]) for a, b, *_ in dec).items()))
print('  own times (|T_A| -> |T_B|):', sorted(Counter((abs(T[a]), abs(T[b])) for a, b, *_ in dec).items()))
print('  link:', sorted(Counter(j for _, _, j, _, _ in dec).items()), ' sign of c equals sign of T_A:', all((c > 0) == (T[a] > 0) for a, b, j, c, pj in dec))
same = Counter(); ch = Counter()
for a, b, j, c, pj in dec:
    la, lb = lab[a], lab[b]
    same[(la.kind == lb.kind, la.charge == lb.charge, la.colour == lb.colour)] += 1
    ch[(la.kind, lb.kind, str(la.charge - lb.charge))] += 1
print('  (same kind, same charge, same colour):', sorted(same.items()))
print('  kinds and the change of charge:', sorted(ch.items(), key=lambda x: -x[1]))
# chains of shedding and where they end
out = defaultdict(set)
for a, b, *_ in dec: out[a].add(b)
ground = [i for i in range(240) if m2[i] > 0 and not out[i]]
print('time-like frames from which nothing can be shed (ground states):', len(ground), sorted(Counter((lab[i].kind, m2[i]) for i in ground).items()))
def depth(i, seen=()): return 0 if not out[i] else 1 + max(depth(b) for b in out[i])
print('longest chain of sheddings:', max(depth(i) for i in range(240) if m2[i] > 0))
top = [i for i in range(240) if m2[i] > 0 and depth(i) == max(depth(k) for k in range(240) if m2[k] > 0)]
i = top[0]; chain = [i]
while out[chain[-1]]: chain.append(sorted(out[chain[-1]])[0])
print('one longest chain:', [(lab[k].kind, fr[k], abs(T[k]), m2[k]) for k in chain])
# the frequency seen by the body, omega = c p_j / m_A, and the levels
print('levels m^2 = (3 T^2 - 20)/4 for ladders: T = 6, 10, 14, 18 ->', [(3 * t * t - 20) // 4 for t in (6, 10, 14, 18)])
print('omega^2 = (c p_j)^2 / m_A^2 for the sheddings:', sorted(Counter(((c * pj) ** 2, m2[a]) for a, b, j, c, pj in dec).items()))
