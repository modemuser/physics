# Run 1898: can the clock rule go? One place per tick, ruler only, and meetings as the clock (7 Dec)

Our rule obeyed throughout: every walker advances one place every tick; no wait, queue, skipped or fractional step.
Folder checked free by `ls`. Nothing outside this folder touched; no lake, git, registry.

## Searched first
Read: sims/run1889 (lab_notes, walk1d.py: U_e = diag(e^{-ik}, e^{ik}) * coin(m), cos w = cos m cos k), CRY-1205 (clock rule fall
v^2 = 1 - sin^2 m / sin^2(m N0/N)), notes/batch23/QUEUE.md Part H, batch22 notes Q1/Q2 (waits failed).

## Predictions (written before running; guides)
P1 ruler only: no fall, exactly (translation invariance in the place coordinate); light 1/psi^2 in x.
P2 a pair with size fixed in places reads no clock (rate the same everywhere); fixed in x gives 1/psi^2, but nothing fixes x.
P3 a turn-back by the field (mass angle m + eps(y)) raises the rest frequency where the field is dense and repels (eps ~ +u),
   with acceleration ~ cot m (not universal in m).
P4 (e) m(y) = m N: falls, a = -N' (universal in m to first order), light unaffected, half the bending with the ruler.
My own: P5 (b) a pure phase is a potential: force = -delta', acceleration ~ cot m for fixed coupling; (c) opposite phases
   is a gauge shift in 1D: no force. P6 (e)+ruler: by hand PPN gamma = 0, beta = 1: light and Shapiro at half, perihelion 1/3
   of Einstein's. P7 (e)'s speed law in global ticks is v^2 = (cos^2 mu - cos^2 mu0)/sin^2 mu0 (Einstein's 1 - N^2/N0^2 as m -> 0),
   NOT CRY-1205's.

## Results (full numbers in out.txt, results.json; run.py is the code; ~12 min on one core)
**new:** relative to CRY-1205 / CRY-634 / CRY-637 / batch 22 Q1-Q2 / batch 23 Part H: the clock rule tested as MEETINGS under one place per tick.
**reproduced:** CRY-634/637 light 0.5006 (ruler) and 1.003 (clock+ruler) of 4M/b; Einstein perihelion 1.005 (known, from memory: 6 pi M/p).
1 (computed + by hand): ruler only: massive packet at rest, max displacement 4e-10 places in 2000 ticks (m=0.1,0.3,0.6); light dy/dt=1 so dx/dt=1/psi^2; flat in y (two-line proof). 3D by hand: bending 2M/b (half), no force at rest.
2 (computed, classical count): fixed 200 places: rate 1/200 per tick everywhere; fixed D=200 in x: rate = 1/(places spanned), tracks the ruler, but D in x is not fixed by anything.
3 (computed): R = a/a_N (a_N = 2u'), packet sigma 20, released at rest (q0 tuned). (a) turn-back eps=g u: R=-(g/2)cot(m+eps) (repels for g>0, ~cot m, not universal), light is reflected by the core and slowed. (b) same phase: R=-(g/2)cot m, universal only if g is proportional to m; light untouched. (c) opposite phases: R ~0 (|R|<0.02 for m>=0.3; 0.44 at m=0.1, unresolved): a gauge shift. (d) event of two as rotation: R=+12.3,+2.6,+1.16 (g=+2; m=0.1,0.3,0.6), sign follows g, ~cot m, light reflected. (e) mu=mN, N=(1-u)/(1+u): R=0.997, 1.029, 0.945 (point law 0.997, 0.973, 0.887: packet 3-6% above for m>=0.3, unexplained), same for all m to ~5%; light untouched. Strong field (M=60, d=400): (e) packet -135.1 at t=800 vs (e) point -130.4, clock rule point -90.3, const Newton -120. (e)'s speed law v^2=(cos^2 mu-cos^2 mu0)/sin^2 mu0 exact on the point; differs from CRY-1205's by 1%. Quenched random occupation (p=2u): R=0.415+-0.088 (240 realisations): NOT the coherent value 1; disorder breaks it.
4 (computed, Hamiltonians of the reductions): ruler only light 0.5006; clock+ruler 1.003. Perihelion: H=N sqrt(p^2/psi^4+1) 1.005 of Einstein's; (e) H=sqrt(p^2/psi^4+N^2) 0.3336 (PPN gamma=0, beta=1: (2+2gamma-beta)/3, known, from memory).

## Predictions against results
P1 held (4e-10). P2 held. P3 held in sign and cot m, but the fall's sign depends on the sign put into g (both signs possible: not forced). P4 held for fall, universality and light unchanged; light bends by half: held (0.5006), and the perihelion is 1/3. P5 held except (c) at m=0.1. P6 held (0.3336). P7 held (formula exact; differs from CRY-1205 by ~1%).
Slips: first (c),(d) runs started with canonical q0=0, i.e. not at rest (R=-27): fixed by tuning q0 to zero initial velocity; pair-clock counter lacked a wall at both ends and double-counted even spans: fixed; an orbit-angle unwrap gave -239: fixed (wrapped difference). Unexplained: (e) packet 3-6% above the point law; the quenched value.
Put in: the field's amplitude (u, c=2) and its coupling: that the body's coin angle is m times N=(1-u)/(1+u). Not derived: why the own-meeting rate is lowered by exactly alpha/omega.
