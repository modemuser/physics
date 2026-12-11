# Run 1055: one tensor for the radiation and for the two-body statics? (2026-11-18; boxes W42, W46, W47)

Yes, test whether the one tensor both fixes the radiation and cancels paper I's two-body mismatch.

The tensor. Run 1028: a potential W_ij of the whole stress (bodies' and field's), entering a body's energy as a
ruler that differs by direction: (ruler)^2 = (paper I's, with U = Phi + W_kk) - 4 W_kk delta_ij + 4 W_ij.
With it the radiated power is general relativity's (run 1028, point bodies, by hand and exact sums).
The tower: gamma_ij = H^4 delta_ij + (1/2) U^2 delta_ij - 4 chi_ij, laplacian(chi_ij) = d_iU d_jU, by hand.

Worked out before the run (by hand). For bodies at rest the stress is the field's, (1/4 pi)(d_iu d_ju -
(1/2) delta |grad u|^2) with u the sum of the bodies' potentials, so laplacian(W_ij) = -(d_iu d_ju - (1/2)
delta |grad u|^2), that is W_ij = -chi_ij + (1/2) delta chi_kk, and chi_kk = u^2/2 where u is harmonic. Then
   - 4 W_kk delta + 4 W_ij = -4 chi_ij          exactly the tower's term,
and with U = u + W_kk = u + u^2/4 in paper I's ruler (1 + U/2)^4 the part that is the same in all directions is
1 + 2u + 2u^2, the tower's H^4 + (1/2)U^2 to this order. So run 1028's tensor and the tower's are one object.
The clock: paper I's N(u)^2 = 1 - 2u + 2u^2; with U = u + u^2/4 it would be 1 - 2u + (3/2)u^2.

The test (`twobody1055.py`, exact symbolic arithmetic). Static metric
   g_00 = -(1 - 2u + c0 u^2),   g_ij = (1 + 2u + c1 u^2) delta_ij - 4 kappa chi_ij,
u = eps x (a general harmonic polynomial of degree 2: every value of u, its three slopes and its five second
slopes), chi_ij the polynomial with laplacian d_iu d_ju, divergence (1/4) d_j(u^2) and trace u^2/2 (what the
solution that falls off has). Ricci tensor to order eps^2, all ten components.
Predictions.
T1. Paper I alone (c0 = 2, c1 = 3/2, kappa = 0): the Ricci tensor does not vanish at order eps^2; what is
    left is built from products of two slopes of u.
T2. There is exactly one choice of (c0, c1, kappa) for which it vanishes for every u, and it has kappa = 1 and
    c1 = 2 (the tower's and run 1028's ruler).
T3. For that choice c0 is either 2 (paper I's clock) or 3/2 (the clock read at U = u + u^2/4). I do not know
    which. If 3/2: the one tensor, fed into clock and ruler the way run 1028 does it, is the whole second
    order of general relativity for bodies at rest.

Results (`twobody1055.py`, exact symbolic arithmetic with sympy 1.14; 12 seconds).
Order eps: the Ricci tensor vanishes (u harmonic), as it must.
T1 held: paper I alone leaves the six space-space components at order eps^2, and they are
     R_ij = -(3/2) d_iu d_ju + (1/2) delta_ij |grad u|^2 + (1/2) u d_id_ju.
   (I had guessed only products of two slopes; the third term, u times a second slope, is there too. My first
   fit, without it, found nothing.) For one body, u = m/r, the three terms cancel exactly, by hand: paper I
   is exact for one source. For any other u they do not.
T2 held: the Ricci tensor vanishes at order eps^2 for every u for exactly one choice,
     c0 = 2, c1 = 2, kappa = 1.
   That is: g_ij = (1 + 2u + 2u^2) delta_ij - 4 chi_ij, the tower's H^4 + (1/2)U^2 - 4 chi_ij, with the factor
   4 and no other strength.
T3: c0 = 2: paper I's clock stays as it is. The other candidate, clock and ruler both read at
   U = u + u^2/4, leaves 7 of 10 components. So the bookkeeping "U = Phi + W_kk feeds clock and ruler alike"
   (run 1028, first order) does not carry over to second order: the ruler's part that is the same in all
   directions needs the extra (1/2)u^2, the clock does not.
The 77 free coefficients of chi_ij that were set to zero are polynomial tensors that are harmonic, without
divergence and without trace; they do not enter the Ricci tensor at this order (by hand).

Summary.
- One tensor, with the factor 4 and strength exactly 1, added to paper I's ruler as a part that differs by
  direction (plus (1/2)u^2 in the part that does not), makes empty space round any number of bodies at rest
  satisfy Einstein's equations to second order. Paper I's clock is not changed.
- By the algebra above this is the same tensor as run 1028's stress potential (the field's own stress, for
  bodies at rest), which gives the right radiation.
- So the tower's sentence "a tensor count added by hand can cancel the mismatch" is right, and now checked by
  exact computation for a general field. It is still added by hand: nothing in the model writes it.
- Not in Lean. A general harmonic polynomial of degree two covers every value of u and its first and second
  slopes at a point, which is all that enters at this order; that this suffices is an argument by hand.
