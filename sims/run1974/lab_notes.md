# Run 1974: a mass term in frames (exact; src/python/physics/; older labels = physics.labels.old_label raw copies, unless said)
Searched first: registry.py find 'joining root', 'mass term'; seen.py 'joining root m^2', 'higgs neutrino frame'. Predictions in predictions.md (written before running).
Tested: all a+b+h=0 with a in {e,nu,u,d} (copies 1..4, positive), b in conjugates; frames linear; tables; tick-labelled neutral lepton-doublet roots; shedding.
Results (full print in out.txt):
- STRUCTURE: v(a)+v(b)+v(h)=0 (0 failures of 96). 96 triples = per kind and ordered pair i!=j of copies: 1 (e, nu), 3 (u, d; colours). Diagonal i=j never. 12 distinct h, all old kind Higgs_10_6, none in D5.
- m^2 = (3/4)T^2 - |s|^2 (240 roots, 0 failures). T_h = -(T_a+T_b) = -4 (e,d), +4 (nu,u). s_h = -(s_i+s_j), |s_i+s_j|^2 = 10 + 2 s_i.s_j = 8 (cyclic neighbours) or 4 (opposite). m^2 = 4 or 8. Tables symmetric, equal for the four kinds. Eigenvalues 16,-8,-8,0.
- Tick-labelled ten neutral roots (L): m^2 22 (x4), 44 (x2), 142 (x2), 108, -12 with T 6, 8, 14, 12, 0 and |s|^2 5, 4, 5, 0, 12: this reproduces 142,108,44,22,-12 (batch 29 B4). 108 is in D5 (pure time). None of the 12 older-label joining roots is among them.
- One slot: disjoint partners of h in frames: e.g. h(1,2) m2 -12 -> (108,142,142); h(0,4) 142 -> (-12,22,22): different values; so frame values tell h from its partners by value; Petersen relation is not a frame relation. Not a separation of roles.
- Shedding: none among the 96 triples (v(a)=-v(b)+c n_j, v(a)=v(h)+c n_j, and mirrored).
Predictions FAILED: (i) I guessed 20-40 joining roots: 12. (ii) I guessed the 142.. values to appear in the tables: they do not (different labelling gives different joining roots). Held: symmetry, cyclic pattern, no i=j, no hierarchy, no D5.
Slips: tick-neutral list first included opposites (20); fixed in 4b. Quark colours: only conjugate colours join (a colour of h is 0 by construction).
Limits: raw older copies, not the carried generation of CRY-1665 (which gives other roots, 6 per kind); shedding checked only for the triple's own h; no Lean; measured values not used.
New relative to: CRY-1735 (own time/spatial part -> now a mass-term table), CRY-1665 (there tick labels, carried generation: here raw copies in frames), CRY-1723/batch29 B4 (values reproduced and explained by m^2 = (3/4)T^2 - |s|^2).
Reading: m^2 of the joining root is a difference of observer's time and space of the pair, not an amount.
