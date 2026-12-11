# Run 1044: one doubling up; and the momentum directions as a flow (2026-11-18, probe; box W43)

(1) the pattern reminds us of going one dimension up; there is some issue with doubling at the
octonions. (2) With so many directions we can surely bring in the dragging of space round a mass (the bath
water twirl). No new concept goes into the papers from this run; it is a probe to discuss.

(1) One doubling up. Doubling the octonions the usual way gives 16 numbers (the sedenions). Known: there the
size of a product is no longer the product of the sizes, and two non-zero things can multiply to zero. A step
must keep sizes. On the other hand run 1043 already uses 16 numbers: the octonion of the wave at p and the
octonion of the wave at -p, with the octonion products as they are.
(2) The seven directions of the octonion. Used so far as flips: l (mass), il (dwell), jl and kl (run 1043).
The momentum sits in i, j, k, as the angles of the move. A flip along i, j or k has not been tried. Worked out:
multiplying by cos b + sin b i is the same as an axis move by -b along x, so it should shift the momentum.

Predictions.
D1. Doubling the octonions once more (same recipe): multiplying by a unit element does not keep sizes (off by
    more than 0.1 on random elements), and products of non-zero elements can vanish. So that is not a step.
D2. All seven flips of the octonion (multiplying from the left by i, j, k, l, il, jl, kl) square to -1 and
    anticommute, to 1e-15. Seven is all there are on eight numbers.
D3. A flip by b along i, the same at every step, no mass: the phases are the body's at the momentum shifted by
    b along x: cos E = ccc + sss at (p_x - b, p_y, p_z), exactly (1e-14). The same for k and z. For j and y:
    guess, not exactly (the move takes the axes in the order x, y, z), but to second order in b.
D4. With a mass as well (multiply by w, then the flip along i, then the mass flip): guess
    cos E = cos(mu) x (ccc + sss at the shifted momentum). Not sure, three multiplications in a row.
D5. What a shift of momentum does to the speed: for a slow body of mass mu, a flip b along x changes the
    speed by about -b / tan(mu), the same for every momentum (a drift), if D4 holds. So a flip of the size
    (mass x flow speed) along i, j, k moves a slow body with the flow. Light is not carried by it: its speed
    stays 1 (its momentum is shifted, its speed is not).

Results (`flow1044.py`, `res_flow.json`).
D1 held: with 16 numbers a unit times a unit has a size between 0.53 and 1.47 on 2000 random pairs;
   (e3 + e10)(e6 - e15) = 0 exactly; multiplying by (e3 + e10)/sqrt2 has rank 12 of 16: it wipes out four
   directions. So one more doubling cannot be a step.
D2 held exactly: the seven flips square to -1 and anticommute.
D3: held for i and k (8e-16, 6e-16): a steady flip by b along i (k) shifts the momentum along x (z) by b, for a
   thing without mass. Failed for j: not a shift at all, not even for small b (off by 0.014 at b = 0.01).
D4 failed for all three (0.8 to 1.7): with a mass the phases are neither cos(mu) x the shifted law nor
   cos(mu) Re(g w). Reason, after the run: multiplying by a quaternion g acts on the first half (P) as "g after
   the move" and on the second half (M) as "conj(g) after the move", which is the move followed by g the other
   way round; the two halves get different shifts once the mass joins them.
D5 has no standing: its numbers were computed from the formula of D4, which is false. (The lines in the output
   are that formula, not the step.)

Summary.
- One more doubling is out as a step. What the model already uses at 16 numbers is two octonions side by side
  (the waves at p and -p, run 1043), with the octonion product as it is.
- The seven directions: l, il keep the momentum (mass, dwell); jl, kl turn it round (run 1043); i, j, k are the
  momentum's own directions, and as flips they are not a flow: only two of the three shift the momentum, and
  only without mass.
- For the dragging of space this run gives no mechanism. What I know without a run: a shift of the
  momentum of everything alike is a phase per link, with the sign of the link's direction ("times i from the
  right"); but a shift of momentum does not carry light along (its speed stays 1), and dragging must. Dragging
  adds (flow x momentum) to the phase per step, which is an extra hop to one side. What would write it: the
  momentum that the field and the bodies have on the links (`Links.lean`), which is the box W42 (the part
  sourced by motion and stress). To discuss with us before anything is built.
- Predictions: D1, D2 held; D3 held for two of three; D4 failed; D5 void.
