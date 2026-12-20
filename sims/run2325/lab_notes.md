# Run 2325: the recoil from a coupled two-body walk (the reduced mass, found)
The aim: move the cloud's borrowed recoil mu = m_e / (1 + m_e/m_p) (config law_reduced_mass; matter.atom scales a_B by
1 + 1/(m_p/m_e) by hand) to found.
## Searched
registry 'reduced mass' (CRY-1985, Dirac's levels, names it only), 'two-body walk recoil', 'proton recoil hydrogen',
'electron proton mass ratio walk' (none). Code: matter.atom (the a_B scaling), matter.hydrogen (law listed).
## Put in for this run
- Two walkers on one BCC net, the electron and the proton, each hopping along the eight links with rate t = 1/(2m) in
  units of the link (the same walk as the one-electron code, one rate per body); the ratio m_p/m_e stays put in
  (config mass_ratio_mp_me). They meet by light.exchange (run 2324): attract.
## Predicted
R1. At zero total momentum the two-body walk is exactly one walker in the relative place r = x_e - x_p with hop rate
    t_e + t_p, because the eight links come in opposite pairs (a hop of the proton by -d moves r as a hop of the
    electron by +d): 1/mu = 1/m_e + 1/m_p, the reduced mass, exact on the net, not in the continuum limit.
R2. On a small periodic net (L = 6, 54 places, 2916 two-body states) with an exaggerated ratio m_p/m_e = 3 (so the
    effect is large), the ground level of the full two-body walk equals that of one walker with mu, to rounding; the
    ground state has zero total momentum. With an infinite proton the level is lower by the expected factor in the
    weak-binding limit only (on a small net the factor is not exactly mu/m_e).
R3. matter.atom's a_B scaling, wired to the two-body walk's factor (1 + m_e/m_p from t_e + t_p), gives the same numbers
    as before (the walk's factor equals the typed-in one to rounding).
## Results (physics.matter.twobody; tests/test_twobody.py; run.py, out.txt)
- R1, R2 HELD exactly. Ground levels (alpha in the net's units; the meeting from light.exchange and the walk's G):
  | net | m_p/m_e | full two-body | one walker at t_e + t_p | difference | proton held still |
  | L=6 | 3 | -0.43325999944 | -0.43325999944 | 6e-16 | -0.45093785437 |
  | L=6 | 1 (alpha 2, positronium-like) | -0.90187570873 | -0.90187570873 | 3e-15 | -1.30023154444 |
  | L=8 | 3 | -0.32518232852 | -0.32518232852 | 3e-15 | -0.34146055550 |
  | L=6 | 1836.15 | -0.45089235742 | -0.45089235742 | 2e-16 | -0.45093785437 |
  The reduced mass is exact on the net (not a continuum limit): it rests only on the links coming in opposite pairs.
- R3 HELD: matter.atom's Bohr-radius factor now calls twobody.recoil_factor; it equals 1 + m_e/m_p exactly (0.0).
- Ledger: law_reduced_mass from borrowed to found (the ratio m_p/m_e stays put in); borrowed 7 -> 6, found 3 -> 4. The
  ground level is read with the thread (law_the_thread, still borrowed), now listed for twobody too.
## Open
- m_p/m_e put in. The walkers code (manybody, feynman_kac) still holds the nucleus still (infinite mass); the factor is
  applied in matter.atom only. A hop rate 1/(2m) per body is a put-in of the walk (the same as the one-electron code).
