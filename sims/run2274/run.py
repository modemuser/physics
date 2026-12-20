"""Run 2274: a body over k frames; meetings of left with right counted three ways (lab_notes.md)."""
from collections import Counter

from physics import chain, frames_body as fb
from physics.labels import old_label, tick_frame_label
from physics.tick import day_sum

print(f"lambda_12 = {fb.LAMBDA12:.10f}; ln2/ln lambda = {fb.n_mult(0, 1) - fb.n_mult(0, 2):.3f}, "
      f"ln3 = {fb.n_mult(0, 1) - fb.n_mult(0, 3):.3f}, ln4 = {fb.n_mult(0, 1) - fb.n_mult(0, 4):.3f}")
print("targets N: e 222.02, mu 199.05, tau 186.89  (additive c: 17.98, 40.95, 53.11)")

for reading in ("tick", "old"):
    lab = old_label if reading == "old" else tick_frame_label
    pairs = chain.electrons(reading)
    if reading == "old":
        pairs = [p for p in pairs if p[0][0] == p[0][1]]          # same copy
    print(f"\n===== reading {reading}: {len(pairs)} left-right pairs")
    roots = sorted({p[1] for p in pairs} | {p[2] for p in pairs})
    print("C4 orbit sizes of the electron roots:", Counter(fb.c4_orbit_size(r) for r in roots))
    print("f (day sums) of lefts:", Counter(day_sum(p[1]) for p in pairs), " rights:", Counter(day_sum(p[2]) for p in pairs))
    print("c_1 = m(eL, ec):", Counter(fb.m(p[1], p[2]) for p in pairs))
    # what C4 makes of the electrons
    kinds = Counter((lab(fb.c4_images(p[1])[i]).kind, lab(fb.c4_images(p[2])[i]).kind) for p in pairs for i in (1, 2, 3))
    print("C4^i (i=1..3) images (left kind, right kind):", dict(kinds))
    if reading == "tick":
        print("right partners e^c are the five chi:", {p[2] for p in pairs} == set(fb.screen.five_chi()))
        for side, idx in (("left", 1), ("right", 2)):
            print(f"  {side} C4 orbit sizes:", Counter(fb.c4_orbit_size(r) for r in {p[idx] for p in pairs}))
        by = {}
        for p in pairs:
            size = len({(x, y) for x, y in zip(fb.c4_images(p[1]), fb.c4_images(p[2]))})
            by.setdefault(size, []).append(tuple(fb.d1_counts(p[1], p[2], "both", True)))
        for size in sorted(by):
            print(f"  pair orbit size {size}: {len(by[size])} pairs, D1 both distinct c_k:", Counter(by[size]))
            print("     N_add at k = size:", sorted({fb.n_add(r[size - 1]) for r in by[size]}),
                  " N_mult:", sorted({round(fb.n_mult(r[size - 1], size), 2) for r in by[size]}))
    for mode in ("both", "left", "right"):
        for dist in (False, True):
            rows = [fb.d1_counts(p[1], p[2], mode, dist) for p in pairs]
            print(f"D1 {mode:5s} distinct={dist!s:5s} c_1..c_4 (pattern: #pairs):", fb.summary(rows))
            if reading == "old" and not dist:
                for p, r in zip(pairs, rows):
                    print(f"      copy {p[0][0]}: {r}  N_add {[fb.n_add(c) for c in r]}"
                          f"  N_mult {[round(fb.n_mult(c, k + 1), 2) for k, c in enumerate(r)]}")
    links = fb.ring_links()
    for turns in (False, True):
        per = [[fb.d2_count(p[1], p[2], h, turns) for h in links] for p in pairs]
        print(f"D2 link_turns={turns}: counts per link over all pairs:", dict(sorted(Counter(x for r in per for x in r).items())))
        print("     per pair (+h_0..h_4, -h_0..-h_4) patterns:", fb.summary(per))
    lv = [fb.d3_levels(p[1], p[2]) for p in pairs]
    print("D3 m_n for frames -6..6 (inner frames; ends of the 60-day window cut), #pairs:")
    for k, v in Counter(str([x.get(n, 0) for n in range(-6, 7)]) for x in lv).most_common(6):
        print(f"     {v} x {k}")
    print("D3 c_1..c_4 along the drift:", fb.summary([fb.d3_counts(p[1], p[2]) or [0] for p in pairs]))
    if reading == "old":
        for p in pairs:
            print(f"      copy {p[0][0]}: f(eL) {day_sum(p[1])}, D3 c_k {fb.d3_counts(p[1], p[2])}")
