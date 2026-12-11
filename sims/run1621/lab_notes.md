# run 1621: the body on the alternating four-link walk

Searched first (registry find: four-link walk mass reflection; coin angle phase mass bounce; seen.py: coin angle body bounce; alternating reflection time vector). Read: run 1615 (4-link directed walk: body NOT relativistic, cos E=cos th C fails; 8-link exact), 1618, 1619, BOD-010/014/015. Nothing found on the turned rule on the reflection walk W.

## Tested
S_th = (cos th/2) J - e^{i th} 1. W_a = D(-k) S_th D(k) S_th ; W_b = D(-k) S_{-th} D(k) S_th. Exact char poly, small-k, band fate, top speed, masses at th=(pi/2)/n and 2 pi m/30 (and halves), M^2 = e.e-2 link.

## Predictions (before running)
P1 S_th unitary, S_th = e^{-i th} P_time - e^{i th} P_space = cos(th) S - i sin(th); relative phase -e^{-2 i th}.
P2 W_b(k=0)=S_{-th}S_th = 1: no mass at all (turn and un-turn cancel). W_b stays massless, c=1/2 probably.
P3 W_a(k=0) has eigenvalues e^{-2i th} (x1) and e^{+2 i th} (x3): not a +-m pair; the gap is 4 th between them, mass-like scale 2 th. Flat bands lost (become dispersive) for th != 0.
P4 c is not constant in theta for W_a; guess c^2 = theta-dependent like th cot th/4 or similar.
P5 Max group velocity <= 1/2.

## Results (run.py, exact2.py, scan.py, final.py; results.json)
Notation: Gamma = cx cy + cx cz + cy cz (cx=cos kx ...), C^2+Sg^2=(1+Gamma)/4=cos^2 E0, sin^2 E0=(3-Gamma)/4, 3-Gamma = k^2+O(k^4). W is TWO ticks: eigenphase phi=2E, E per tick. Spectrum depends on k only through Gamma (checked by symbolic charpoly, verified on matrices to 3e-15).
1. S_th unitary (3e-18). S_th = e^{-i th} P_time - e^{+i th} P_space = cos(th) S - i sin(th) 1 (= e^{i pi/2} exp(-i(th+pi/2) S)). Relative phase time/space = -e^{-2 i th}.
2. W_b: charpoly palindromic, y=lam+1/lam: (y-2)(y-(cos^2th Gamma+3 sin^2th-1))=0. Two flat bands phi=0; pair cos phi = 1 - cos^2th (3-Gamma)/2, i.e. sin E = cos th sin E0. Massless, c=cos(th)/2. W_b(k=0)=1 (P2 confirmed).
3. W_a: charpoly = (lam-q^2)^2 [ (lam-q^2)(lam-q^-2) + (3-Gamma) cos^2th lam ], q=e^{i th}; det = e^{4 i th}. Two EXACTLY flat bands at phi=2th (E=th, all k); pair cos phi = cos 2th - cos^2th (3-Gamma)/2, i.e. EXACT cos E = cos th * cos E0 = cos th sqrt(C^2+Sg^2). (Same law as the old crystal's cos E = cos th C with C -> sqrt(C^2+Sg^2).) Small k: E^2 = th^2 + (th cot th/4) k^2, isotropic; at leading order E = th + (cot th/8) k^2, c^2 = th cot(th)/4 (the eight-link value; NOT constant: c -> 1/2 only as th->0, c=0 at pi/2).
4. Top speed: max |grad E| over BZ = cos(th)/2 (grid, both walks; a_max/cos th/ ... 0.4387 at th=.5 vs .4388); <= 1/2. v_g = c^2 k/E near the bottom (rel diff 1e-4 at k=.05).
Table items 4/5 in final report; E8 PF ratios = Zamolodchikov: 1,1.618,1.989,2.405,2.956,3.218,3.891,4.783.

## Predictions vs results
P1 confirmed. P2 confirmed (massless, c=cos th/2; plus unexpected: flat bands exactly at phi=0 and an exact sin E = cos th sin E0).
P3 partly failed: eigenvalues at k=0 as predicted (e^{-2i th} x1, e^{2 i th} x3) but the "flat bands lost" was WRONG: two of the triplet stay exactly flat for all k; one triplet joins the singlet as a Dirac-like pair +-E(k).
P4 failed in form: c^2 = th cot th /4 exactly (the eight-link value), my guess "something th-dependent" right only in spirit. P5 confirmed (cos th/2).
Slip: first reading of small-k numbers took phi as E (c looked like 1, cos th); W is two ticks.
Limits: th > pi/2 folds (E defined mod pi): m_eff = min(th, pi-th); then c^2 = m cot m/4 with that m. Group-velocity max from a 161^3 grid (kinks at conical points not resolved well). No Lean. Rest-phase reading as mass is the model's old reading (BOD-015), not derived here.
