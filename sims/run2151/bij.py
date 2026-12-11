"""run2151: is one tick a bijection?  Two chronons 0, 1 or 2 apart along link 1 (unordered, up to translation), D, e = +1.
Replaces the first count in sets.py, which counted each state with the two apart twice (a slip, see lab notes)."""
from common import *
from collections import Counter
RES = {}


def canon(a, b, off):                       # off = x_b - x_a along link 1
    if off < 0 or (off == 0 and b < a): a, b, off = b, a, -off
    return (int(a), int(b), int(off))


dom = {canon(a, b, off) for a in range(240) for b in range(240) for off in (0, 1, 2)}
for plus1 in ('one, lower index first', 'one, higher index first', 'own'):
    img = Counter()
    for (a, b, off) in dom:
        a1, b1 = CPERM[a], CPERM[b]
        if off == 0 and PR[a1, b1] == -1:
            st = canon(NEG[b1], NEG[a1], 0)                      # both hop -1: still together
        elif off == 0 and PR[a1, b1] == 1:
            if plus1 == 'own': st = canon(b1, a1, 0)             # both hop -1, roots exchanged
            else:
                f, s = (a1, b1) if (a < b) == (plus1 == 'one, lower index first') else (b1, a1)
                st = canon(s, f, 2)                              # r = f - s: f hops -1 and becomes s; s hops +1 and becomes f
        else:
            st = canon(a1, b1, off)
        img[st] += 1
    nopast = [s for s in dom if s not in img]
    RES[plus1] = dict(states=len(dom), distinct_images=len(img), images_outside_the_set=sum(1 for s in img if s not in dom),
                      states_by_number_of_pasts=dict(Counter(img.values())), states_without_a_past=len(nopast),
                      without_a_past_by_offset_product={str(k): v for k, v in Counter((s[2], int(PR[s[0], s[1]])) for s in nopast).items()},
                      two_pasts_by_offset_product={str(k): v for k, v in Counter((s[2], int(PR[s[0], s[1]])) for s, v in img.items() if v > 1).items()})
    log(f"{plus1}: {RES[plus1]}")
save('one_tick_as_a_map', dict(note='two chronons, link 1, D, e = +1; states unordered and up to translation: 28,920 on one pixel + 57,600 + 57,600 one and two apart', table=RES))
