# Run 2186: predictions, written before any computation

Question. Is the flow (EIN-001, put in) supplied by the walkers' own current? Gordon's split of
Dirac's current (textbook, from memory, not opened):

  psi-bar gamma^i psi = (1/2m)[ psi-bar i d^i psi - (i d^i psi-bar) psi ]  +  (1/2m) d_j ( psi-bar sigma^{ij} psi ),

whose curl part, for a positive-energy packet at rest, is (1/2m) curl(psi^dag Sigma psi), Sigma = 2S.

Searched first (details in lab_notes.md): the old map already ran this on the OLD step. Runs 1119, 1120,
1132, 1133 (EIN-083, failed): the "energy x net hopping per link" a body writes counts its spin 1.6 to 2.2
times; run 1119 itself names this as Dirac's g = 2 and says gravity couples to momentum (spin once).
So my prior is strong that the number current gives g = 2. NEW here: the new crystal's pair step
(CRY-734, CRY-947), the exact link current of its sub-steps, and the symmetric source.

Definitions (fixed now). The step W = M(m) Rev diag(F_z F_y F_x, F_x F_y F_z) S8 (both hands), each
F_a = exp(-q_a G_a) a conditional shift by one grid unit: P+ = (1 - i G_a)/2 moves +1, P- moves -1.
Number current j_N: the flux through each link at each sub-step, |P+ phi(x)|^2 - |P- phi(x+e_a)|^2, summed
over the sub-steps of one tick. Energy flux s_E = w-bar j_N (w-bar the packet's mean energy, rad/tick).
Canonical momentum density pi(x) = Re psi^dag(x) (q-hat psi)(x), q-hat the generator of translations.
Symmetric source s_sym = (s_E + pi)/2 (the symmetric T^{0i} of Dirac's field, from memory).
The flow's equation: nabla^2 A_i = -4 pi s_i, g_0i = -4 A_i (CRY-1310, EIN-079/077; -4 and G = 1 put in).

P1. Exactness: the real-space step equals the k-space step of lib03 to 1e-14; the sub-step link fluxes
    satisfy the discrete continuity rho(t+1) - rho(t) = -div j_N exactly (to 1e-13).
P2. Curl exists: a positive-energy spin-up packet at rest has an antisymmetric moment
    sum_x (x j_N,y - y j_N,x) not zero; per unit S_z it is g_N / m_* with g_N = 2 at the continuum, and on
    the lattice g_N between 1.8 and 2.1 at m = 0.2 to 0.5 (old step gave 1.7 to 1.95).
P3. Orbital: an unpolarised vortex (L_z = 1, spins up and down mixed) gives sum x × (w-bar j_N) = a L with
    a = m/tan m within 3% (the lattice's E v / p at small q; 0.99 at m = 0.2, 0.92 at m = 0.5).
P4. Far field: the tangential A of each source in the equatorial plane falls as R^-2 (Omega as R^-3), the
    fitted power -2.00 +- 0.03 at R = 30 to 90 grid; the J read from it equals the source's moment to 2%.
P5. Spin/orbit drag per unit J with s_E (number current x energy): 2.0 +- 0.15. GR says 1, so the number
    current alone does NOT supply EIN-001; it reproduces EIN-083's "spin counted twice".
P6. With s_sym: spin/orbit per unit J = 1.00 +- 0.08 (lattice corrections of order m^2).
P7. What remains put in whatever the outcome: the weight -4, G, the coupling of the flow to a source current
    at all, and (for P6) the symmetrisation T^{(0i)}.
