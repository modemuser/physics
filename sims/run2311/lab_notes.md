# Run 2311: masses on the ring of five, in the one label set
Searched: registry `find` (ring of five mass; turning observer; 17 2 sqrt5; unpartnered left; massless charged
lepton): nothing. seen.py: old-map walk modes only. Nearest: run 2295 (old labels: the turn of three does not commute
with the tick; Koide's circulant cannot come from one day), run 2293 (the observer's turn per tick delta in
D(delta) = sum_t e^(i delta t) W^-t M W^t), run 2310 (the electron table in particles: 5 e x 10 L(-1), masses
m^2 = 9 {17 + 2 sqrt5, 17 - 2 sqrt5, 2}, the +-k pairs degenerate; five L without a partner).
New since 2310 (checked before predicting): the tick keeps every particle's name and moves its ring place by one,
a -> a + 1 (mod 5), on all 240 roots. So the day commutes with the ring's 5-cycle and the ring modes k = 0, +-1, +-2
(W-eigenvalue e^(2 pi i k/5)) label the day's masses exactly.
## Tested, and predictions (written before running)
1. Electron block e x L(-1), standing roots the neutral L/Lbar: masses by ring mode. Predict k = 0 -> m^2 = 18,
   |k| = 1, 2 -> 9 (17 -+ 2 sqrt5) (which is which: no prediction), and the five L without a partner one per mode.
2. The observer's turn delta per tick: D(delta). Predict: +-k split for delta != 0 (a twisted day sees k + delta*5/2pi),
   five distinct masses; at delta = 2 pi/5 a shift of the ring by one mode (k -> k + 1).
3. The lens at depth y (carriers 1, 2, 3, 5): it is built from W's parts, so it commutes with the 5-cycle: predict
   the +-k pairs stay degenerate at every depth; only the observer's turn splits them.
4. Up and down blocks: the same structure, with colour (three copies per mode).
## Results (`out.txt`; module physics.particles.masses; tests/test_masses.py)
0. Found before predicting, tested: the tick keeps every name and moves the ring by one on all 220 roots with places.
   On the forces it acts with order 6: it swaps weak isospin (L(-1) -> L(0)), so the electron's table is closed under
   W^6 (one ring step, forces fixed), not under W. Slip in the first version: the mode basis used W restricted to the
   table; fixed to W^6 on all 240 roots.
1. HELD, exactly: the electron's day masses are the ring modes, with phi = (1 + sqrt5)/2,
       m^2 / 9 = 2 (k = 0),   15 + 4 phi (|k| = 1),   19 - 4 phi (|k| = 2)          (= 17 -+ 2 sqrt5)
   and the five L(-1) without a partner are one per ring mode (k = 0, +-1, +-2). Up (per colour): k = 0: 16,
   |k| = 2: 7.960, |k| = 1: 4.317. Down: |k| = 2: 16.091, k = 0: 15.811 (= 5 sqrt10), |k| = 1: 8.431.
   Three distinct masses per charged sector, because the ring's five modes come in +-k pairs: 1 + 2 + 2 states.
2. HELD in part: a turn delta per tick splits +-k (delta = 0.05: 13.23, 12.83; 9.95, 9.56; 3.85). But a delta that is
   not a multiple of 2 pi/30 is not a sum over whole days, and the masses shrink fast (delta = 2/9: all below 1.4);
   at delta = 2 pi/30 the electron table vanishes. Not pursued: the observer's own split comes from the lens (4).
3. FAILED: the lens does not keep the +-k pairs. Of the carriers, 2 and 3 keep the ring modes and the five-carrier
   mixes them: its phases e^(2 pi i j/30), j = 6, 12, 18, 24, are W^6-phases of one ring step. The five-carrier is the
   ring's own carrier (rank 4, A4).
4. So through the lens (y > 0) every degeneracy splits: the electron at y = ln2/2 (the given depth): 58.2, 54.2, 49.1,
   12.9, 7.5; at y = 0 (all weights 1) the lens gives the bare corners 30 M: 94.87 (= 30 sqrt10), 92.33 (x2),
   21.80 (x2). Up at y = 0 has three zero masses, lifted for y > 0. The ordering of the lens's masses changes with y.
## What is new and next
- New: the ring of five labels the day's masses exactly (a closed form in phi); the five-carrier is what moves a body
  between ring modes. The unpartnered L are one per ring mode.
- Next: the five-carrier's mixing as a turn on the ring (which modes it couples, and with what phase); the five
  unpartnered L with the ring's own standing roots (run 2310: ring roots as standing roots leave three zero modes).
