# Run 2186: is the flow the walkers' own current? Gordon's split on the pair step (9 Dec)

## Searched first
- `registry.py find` "flow current curl", "Gordon spin current", "dragging spin", "Lense Thirring",
  "spin density current": 0 records hold half of the words (the tool is weak on phrases); a regex over
  every title and statement (gordon, curl/circulation, spin current, dragg, gravitomagnet/lense) found:
  - STA-061 (proven): the counts' mean currents are gradients: no circulation, no dragging.
  - EIN-001, EIN-002 (put in): the flow and the boost. EIN-076 (flow on links, weight -4 from the rule),
    EIN-077 (proven: -4 forced by no preferred frame), EIN-078 (moving body, Fresnel), EIN-079 (proven:
    far flow M_ij x_j / r^3, dragging 2J/r^3), EIN-080 (steady flow's rule, weight N^3/L), EIN-104 (open).
  - **EIN-083 (failed, old map): "Spin in the flow: counted twice, dragging once"**, runs 1119, 1120,
    1131, 1132, 1133. On the OLD step, what a body writes (energy x net hopping per link) counts its spin
    1.6 to 2.2 times (run 1119: 1.95 at mass 0.3, 1.88 at 0.1; run 1132: b/a 1.81 to 2.17). Run 1119's
    own notes already name this as Dirac's g = 2 and say gravity couples to momentum (spin once). Run 1133
    got "spin once" for the dragging through the well's 1/c^2 weighting, not understood.
  - CRY-1310 (computed, batch 19): a put-in divergence-free loop current with weight -4 gives 2J/r^3 on the
    lattice to 0.3-0.7 %; equation used here is its nabla^2 A_i = -4 pi J_i, g_0i = -4 A_i.
  - CRY-1795 (computed, run 2125): -4 from Doppler weights to the fourth power on the eight links.
  - CRY-1337, CRY-072/073 (open, top-down targets), CRY-734 (the Dirac step, Lean), CRY-947 (massive
    walker, computed), CRY-1185 (mass as a rate of meetings).
- `seen.py` with the same words: 0 lines.
- Run folder `sims/run2186` was free.

So the idea "the flow is the Dirac current" was half-run on the old map and failed there by a factor near
2. NEW here: the new crystal's 16-component pair step (CRY-734/947); its exact link current; the exact
(sigma -> infinity) moment, g = 2 with no lattice correction; and the symmetric source.

## What is tested (STRUCTURE)
The step (lib03 of run 1803, unchanged): W = M(m) Rev diag(F_z F_y F_x, F_x F_y F_z) S8 on each hand,
M(m) = cos m - i sin m X16. Each F_a(q) = cos q_a - sin q_a G_a = exp(-q_a G_a) is a conditional shift by
one grid unit:

$$ \phi'(x) = P_a^+\phi(x-e_a) + P_a^-\phi(x+e_a),\qquad P_a^\pm = \tfrac12(1 \mp iG_a),\quad \alpha_a := P^+_a - P^-_a = -iG_a .$$

The ranges of P+ and P- are orthogonal, so the density moves without interference and the flux through
the link x -> x+e_a in that sub-step is exactly

$$ f_a(x+\tfrac12 e_a) = |P_a^+\phi(x)|^2 - |P_a^-\phi(x+e_a)|^2 .$$

The tick's number current j_N is the sum of these over the twelve sub-steps (four groups of four
components, three axes each); S8, Rev and M(m) are on-site and move nothing. Hence the exact continuity

$$ \rho(t+1,x) - \rho(t,x) = -\nabla\cdot j_N(x) .$$

Moment identity (by hand, exact; for b != a the shift does not change x_b):

$$ \sum_x x_b\, j_{N,a}(x) = \sum_{s:\ \text{axis } a} \langle \phi_s |\, x_b\, \alpha_a \,|\phi_s\rangle ,$$

phi_s the state just before sub-step s. So the walk's current is psi^dag alpha psi read at the sub-steps,
with alpha_a = -i G_a anticommuting (quaternion units): the lattice form of Dirac's psi-bar gamma^i psi. In
k-space with phi_s = O_s(q) psi and x = i d_q, for psi = f(q) u(q), f a real Gaussian of width 1/sigma:

$$ \lim_{\sigma\to\infty} \sum_x x_b\, j_{N,a} = \mathrm{Re}\big[\, i\,u^\dagger V_a\,\partial_b u + u^\dagger K_{ba} u \,\big]_{q=0},\quad V_a=\sum_s O_s^\dagger\alpha_a O_s,\ K_{ba}=\sum_s i\,O_s^\dagger \alpha_a \partial_b O_s ,$$

u(q) = P_+(q) u_0 / |..|, P_+ the projector on the positive-energy spin-1/2 octet (kmoment.py).

Sources for the flow (definitions fixed in predictions.md): energy flux s_E = w-bar j_N; canonical
momentum density pi(x) = Re psi^dag (q-hat psi), q-hat the generator of unit translations; symmetric
s_sym = (s_E + pi)/2 (Dirac's symmetric T^{(0i)} = (T^{0i} + T^{i0})/2, from memory). The flow:
nabla^2 A = -4 pi s, g_0i = -4 A_i (CRY-1310; -4 and G = 1 put in).

## Predictions
In predictions.md, written before any computation (P1 to P7).

## Results (computed in digits unless said)
1. Checks (check.json). Real-space step = k-space step of lib03 to 1.3e-17; continuity with the link
   fluxes exact to 6e-19; norm to 1e-16. **P1 hit.**

2. The exact moment at infinite width (kmoment.py, kmoment_axes.py; finite differences h = 1e-4 at q = 0).
   For a positive-energy spin-1/2 state at rest, per tick,

$$ \sum_x x\times j_N \;=\; \frac{2\,S}{\tan m}\qquad(\text{and } \tfrac{L}{\tan m}\ \text{for the orbital part}) ,$$

   at all twelve m from 0.05 to 1.2: (sum x x j_N) tan m / (2S) - 1 = -1.5e-6 ... -1e-9, falling as h^2/m^2
   (the finite difference), for both doublets (w and t type) and as a vector for spin along x, y, z, the
   body diagonal and a generic direction (isotropic to 7 digits). Symmetric part and transverse components
   below 3e-11. The orbital coefficient 1/tan m is by hand from the shell cos w = cos m cos q:
   w = m + q^2/(2 tan m) + ..., so v = q / tan m.
   So Gordon's split holds on the walk with the same g = 2 and ONE lattice change: the mass in its
   denominator is tan m (the inertial mass of the shell), while the rest frequency stays m.

$$ g_N = \frac{\text{spin part per unit } S}{\text{orbital part per unit } L} = 2 \quad(\text{exact to } 10^{-6}\text{ at every } m) .$$

   **P2 hit** (predicted 1.8-2.1; it is 2.000 with no lattice correction).

3. Real-space packets (run.py, results.json; N = 64, three ticks averaged, m = 0.3, 0.5, 0.8, width
   sigma = 5, 6.5, 8). Rest spin-up packets have S = 0.43-0.49 and a small L (0.01-0.07, spin-orbit mixing
   of a finite packet); the unpolarised vortex (up and down, both L_z = +1) has L = 1.0000, S = 0.0000.
   Fit s-moment = a L + b S over the two:

   | m | sigma 5 / 6.5 / 8: g from w-bar j_N | extrapolated (1/sigma^2, quad) | limit |
   |---|---|---|---|
   | 0.3 | 2.0265 / 2.0125 / 2.0070 | 1.999 | 2 |
   | 0.5 | 2.0211 / 2.0117 / 2.0074 | 2.000 | 2 |
   | 0.8 | 2.0226 / 2.0130 / 2.0083 | 1.999 | 2 |

   Drag per unit J, spin over orbit, with s_E: 1.884/1.915/1.937 -> 1.990 (m = 0.3); 1.946/1.964/1.975 ->
   1.999 (m = 0.5); 1.981/1.988/1.992 -> 2.000 (m = 0.8). Orbital coefficient of s_E: a = 0.9652, 0.9049,
   0.7664 at sigma = 8 against m/tan m = 0.9698, 0.9152, 0.7770 (0.5 to 1.4 %). **P3 hit** (within 3 %).
   Spin-down packets give exactly minus the spin-up moment; the t-type doublet agrees with the w-type to
   0.3-1 % at finite width (equal in the limit). Net flux of every packet 1e-16 (at rest).

4. Far field (farfield.py, farfield.json; N = 48, m = 0.8, sigma = 5; direct free-space sum on rings of
   16 points at R = 30 to 152 grid units in the equatorial plane). Tangential A falls as R^-1.99984
   (rest spin-up) and R^-1.99985 (vortex); the J read from it, 2 R^2 A_phi, equals the source's moment to
   3e-4 at R = 30 and 1e-5 at R = 152. So the flow each source lays down is the turning body's
   M_ij x_j / r^3 of EIN-079, and with g_0i = -4 A the dragging is Omega = 2 J_d / r^3 with J_d the
   source's moment. **P4 hit.** (A localised source has this far field by construction once its net flux
   is zero; this checks the bookkeeping, not the physics.)
   Spin/orbit drag ratio from the far field: s_E 1.98107 (R-independent to 1e-5), s_sym 0.87240.

5. The ratio GR asks for. Number (or energy) current alone: **2.000** (exact in the limit; 1.99 +- 0.01
   from the packets). GR's Lense-Thirring J is L + S: **1**. So the walkers' current DOES carry a curl, of
   exactly Dirac's form, but as a source of the flow it counts the spin twice. **P5 hit** (2.0 +- 0.15).
   This is EIN-083's "spin counted twice" (runs 1119, 1132: 1.6-2.2 on the old step), now exact on the
   new step: it is Dirac's g = 2, not a numerical defect.
   Symmetric source s_sym = (w j_N + pi)/2 with the rest frequency w = m as the energy weight:

$$ \frac{\text{spin}}{\text{orbit}}\Big|_{\rm sym} = \frac{2r}{1+r},\qquad r = \frac{m}{\tan m} = 1 - \frac{m^2}{3} - \dots \;\Rightarrow\; 1 - \frac{m^2}{6} + \dots $$

   0.98468 (m = 0.3), 0.95575 (0.5), 0.87449 (0.8) in the limit; packets extrapolate to 0.9826, 0.9553,
   0.8743. With the inertial mass tan m as the energy weight (r = 1) the symmetric source gives exactly 1.
   **P6 partly missed**: within 0.08 of 1 at m = 0.3 and 0.5, not at m = 0.8 (0.874); I did not foresee
   that the whole lattice correction sits in the mismatch of rest frequency and inertial mass.

## What this means for EIN-001 (READING, marked)
Partly supplied. The walk itself gives, exactly and without fitting:
- a conserved link current with a curl, of Gordon's form, sourced by L and 2S over the inertial mass;
- a momentum density pi (from its translations) with no spin part, sourced by L alone.
Their mean is the symmetric source that gives GR's 1 (exactly at the inertial weight; 1 - m^2/6 with the
rest frequency). So the walk supplies the ingredients of the flow's source and fixes its spin content; it
does not decide by itself that the flow couples to the mean (T^{0i} + T^{i0})/2 rather than to the current.
In GR that choice is forced by the symmetric metric (g_0i = g_i0 takes the symmetric part of the source);
here it is a put-in, counted once. STA-061 is not contradicted: it is about the mean currents of the two
counts, not about the walkers' amplitude flux.

## GUIDE (used to look, not a result)
- That GR's source is the symmetric (Belinfante) momentum density, that Dirac's charge current has g = 2
  and that the gravitational "g" of a spin is 1: textbook, from memory, not opened.
- Expecting g = 2 from the old map's EIN-083.

## Still put in
The flow's equation nabla^2 A = -4 pi s and its coupling to a source at all; the weight -4 (EIN-077,
CRY-1795 give reasons); G = 1; the symmetrisation (T^{0i} + T^{i0})/2; the energy weight (rest frequency
m or inertial mass tan m: only the latter gives exactly 1); the step itself (pair of hands, T1, the free
mass angle m, CRY-947's put-ins).

## Slips
- First rest_refs used eps = 1e-3 to tell the w and t doublets apart; they split at fourth order, so both
  references came out the same vector (overlap 1.0). Re-run with eps = 0.05 before any result.
- I first guarded kmoment.py's main with a SystemExit, which would have killed the importing script;
  rewritten as a main() before it was imported. No results affected.

## Limits
- The current is fixed by continuity only up to a divergence-free part; the link flux of the conditional
  sub-steps is the natural choice (what crosses each link), and the curl part found is of exactly the kind
  that ambiguity could change. Another current (e.g. the k-space symmetric bilinear) was not tried.
- The energy flux is taken as w-bar x j_N with the packet's mean energy, not the mode-by-mode energy
  current; in the infinite-width limit the two agree.
- Free walker only; no bound, steady body (the packets spread; three ticks averaged); no well (run 1133's
  1/c^2 weighting not redone); first order in J; the spin operator JT (rest generators on both hands) taken from run 1803.
- The exactness of 2S/tan m is computed to 1e-6 (finite differences), not proven: a Lean target.
- The precession of a dragged spin (the other half of Gravity Probe B) is not tested.

## For Lean (noted, not chased)
- The moment identity above (exact, by hand).
- At q = 0 for the octet: Re[i u^dag V_a d_b u + u^dag K_ba u] antisymmetrised = 2 S eps_bac / tan m.

## Files
predictions.md, lib2186.py (real-space step with link fluxes; packets; sources; far field), check.py/json,
kmoment.py/json (limit, sweep in m), kmoment_axes.py/json (isotropy), run.py, run.out, results.json
(packets), farfield.py/out/json. Peak memory of run.py 270 MB.
