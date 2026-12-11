"""run2153 part F (odd things, written after the other parts): is the A8 of a set of eight (its places, their opposites
and its movers: 72 roots) the A8 of E9's diagram without node 2 (CRY-1506, BOT-275)?  And the grade of a root over the
eight places against the tick's numbers."""
from common import *
S8 = np.load(os.path.join(HERE, 'sets.npy')).tolist()
def gen(seed):
    S = set(seed) | {int(NEG[r]) for r in seed}
    while True:
        new = set()
        for a in S:
            for b in S:
                if PR[a, b] == -1: new.add(idx(R[a] + R[b]))
        if new <= S: return S
        S |= new
I8 = np.eye(8, dtype=np.int64)
diag = gen([idx(I8[k]) for k in (0, 2, 3, 4, 5, 6, 7)] + [idx(TH)])
a8 = [gen(S) for S in S8]
out = {'diagram_A8_roots': len(diag), 'A8_of_set0': len(a8[0]), 'A8_of_set1': len(a8[1]), 'set0_equals_diagram_A8': a8[0] == diag, 'set1_equals_diagram_A8': a8[1] == diag,
       'roots_shared_set0_set1': len(a8[0] & a8[1]), 'roots_shared_set0_diagram': len(a8[0] & diag), 'roots_shared_set1_diagram': len(a8[1] & diag),
       'tick_sends_A8_of_set0_to_A8_of_set1': {int(WPERM[r]) for r in a8[0]} == a8[1]}
# grade over the eight: (sum of the eight products)/3 in -3..3; against f and sigma
for s, S in enumerate(S8):
    grade = (PR[:, S].sum(1)) // 3
    assert (PR[:, S].sum(1) % 3 == 0).all()
    out[f'set{s}_grade_counts'] = cnt(grade.tolist())
    # linear relation: 3 grade = -f + <a, r_a + r_b + r_c>; and sigma: is <a, sum of three> = -f/2 -+ (3/2) sigma ?
    three = R[S[5:]].sum(0); t3 = R @ C8 @ three
    out[f'set{s}_sum_of_three_added_places'] = three.tolist()
    for sg in (1, -1):
        out[f'set{s}_2<a,sum3>_equals_-f{"+" if sg > 0 else "-"}3sigma'] = bool((2 * t3 == -DAYSUM * 1 + sg * 3 * SIGMA).all())
    out[f'set{s}_grade_formula_6grade=-3f+s*3sigma'] = [bool((6 * grade == -3 * DAYSUM + sg * 3 * SIGMA).all()) for sg in (1, -1)]
log(json.dumps(out, indent=0)); save('F', out)
