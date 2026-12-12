# Run 2313: the tick lifted to the signs
Why: three runs (2282, 2295, 2312) met the same gap: the corners carry the sign eps(a, b) of E8's brackets
[E_a, E_b] = eps(a, b) E_(a+b), but the tick moved E_a to E_(Wa) with no sign (a put-in, physics.particles.feynman).
In run 2312 aims one ring step apart gave the same masses with unsigned corners and different ones with signed corners.
Searched: registry find (Tits lift: CRY-279, 282, 310, 322: the Tits double cover of the stack's shifts at E9-E11,
"no period doubling of the Tits lift" (CRY-310); not the tick on the corners); lift of the tick signs, sign cocycle
(CRY-581, unrelated), Frenkel Kac, automorphism lift Weyl: nothing.
## The lift
Find signs eta(a) on the 240 roots with sigma(E_a) = eta(a) E_(Wa), sigma(h) = W h an automorphism of E8's algebra:
    eta(a + b) = eta(a) eta(b) eps(Wa, Wb) eps(a, b)        (a, b, a + b roots)
    eta(-a)    = eta(a) eps(a, -a) eps(Wa, -Wa)
Then the signed tick S (S E_a = eta(a) E_(Wa)) carries the corners: S M_h S^-1 = eta(h) M_(Wh); a set of standing
amplitudes c_h is carried by the tick when c_(Wh) = eta(h) c_h.
## Predictions (before running)
1. A lift exists (every Weyl element has one; Tits): eta from the simple roots by the first rule, all checks pass.
2. S has order 30 (no period doubling, as CRY-310 found for the stack).
3. S M_h S^-1 = eta(h) M_(Wh) exactly.
4. With the signed tick and amplitudes c the tick carries, aims one ring step apart give the same masses (run 2312's
   failure goes away), and the focus pattern stays: aimed at a neutral L, the two lightest electron states on the
   aimed places.
5. The electron's day masses by ring mode change (the day is now sum_t S^-t M S^t); no prediction for the numbers.
## Results (`out.txt`; physics.particles.feynman: tick_signs, signed_tick, standing_amplitudes, corner_matrix_with;
## modem.modulation.tick_operator (carrier days take the signed tick); tests/test_masses.py, tests/test_modem.py)
1. HELD: a lift exists; every rule checked on every pair of roots. eta is -1 on 120 roots, +1 on 120.
2. FAILED as stated, and found what it hides: the lift comes in two classes (the free signs on the simple roots
   multiply S^30 by sigma^f, f the drift). With +1 on every simple root S has order 60 and
       S^30 = (-1)^f(a)                     (exactly: -1 on the 112 roots with odd drift, +1 on the 128 with even)
   The odd-drift roots are Q, Qbar, L, Lbar, X: the weak doublets (f = -6Y odd); the 128 with the Cartan close to a
   subalgebra. So a day of that lift is a full turn in weak isospin: doublets come back with a minus sign. Flipping the
   first simple root gives order 30.
   FORCED, not chosen: only the order-30 lift carries amplitudes on the standing roots (neutral L, Lbar have odd f; under
   the order-60 lift their orbits close with a minus sign: no amplitude stands). Under the order-30 lift the amplitudes
   c_h = +-1 (7 minus, 13 plus) are carried by S^6.
3. HELD: S M_h S^-1 = eta(h) M_(Wh) on all 240 roots.
4. HELD: with S and c, aims one ring step apart give the same masses (|dm| ~ 1e-14 with signed corners; run 2312's
   failure is gone). The focus pattern is now clean both ways: aimed at a neutral L the two lightest electron states
   sit on the aimed places 10/10; aimed at an Lbar the heaviest sits on an aimed place 10/10 (was 7/10).
5. The masses changed, to a closed form (lifted tick, carried amplitudes, standing roots the neutral L, Lbar):
       electron, by ring mode:  m = 15 sqrt10 (k = 0),  15 tan(pi/5) (|k| = 1),  15 tan(2 pi/5) (|k| = 2)
       (m^2/225 = 10, 5 - 2 sqrt5, 5 + 2 sqrt5; the |k| = 2 to |k| = 1 ratio is tan(2pi/5)/tan(pi/5) = 2 + sqrt5 = phi^3)
       down quark: the electron's masses exactly, once per colour, mode by mode
       up quark: the same |k| = 1, 2 masses; its k = 0 mode massless (one per colour)
   The down = electron equality is minimal SU(5)'s Yukawa relation m_d = m_e (Georgi-Glashow; at the unification
   scale it is b-tau unification, and it is known to fail for the lighter families without corrections, e.g.
   Georgi-Jarlskog). With the unlifted tick (runs 2310-2312) down and electron differed: the lift restores it.
   Without the carried amplitudes (c_h = 1) the lifted day gives m^2/9 = 50, 25 -+ 2 sqrt5 (k = 0, |k| = 1, 2).
## What is new and next
- New: the tick's lift to the signs (a put-in removed); its period-60 class is (-1)^{2T} on the weak doublets after a
  day, and the standing roots force the period-30 class; the masses in closed form; m_d = m_e.
- Not done: the package's defaults still use the unlifted tick (feynman.tick_perm) everywhere else (histories,
  vertices, the plate, earlier tests); switching the default to the lifted tick is the cascade to run next.
- Not done: m_d = m_e as an established result in the registry (a target hit, with its known limits) for Tom to see.
