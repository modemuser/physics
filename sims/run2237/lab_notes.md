# run2237: the relativity principle for a source, from the field's spreading law? (10 Dec; record CRY-2069, blank B79)

## Searched first
`registry.py find retarded`, `find wave equation`, `find Wiechert`, `find Lorentz` (128 hits, read the relevant), `find harmonic profile walkers` / `continuum limit walk` / `boosted field source` (0); `seen.py deformed Lorentz`, `seen.py retarded potential`, `seen.py Lorentz covariant walk` (0). Records read by id: CRY-2066..2069, CRY-1795, CRY-1797, CRY-1798, CRY-1801..1803, EIN-002, EIN-059, CRY-775, CRY-826, CRY-829, CRY-1701, CRY-567, CRY-572, CRY-561, CRY-566, CRY-607, CRY-616, CRY-656, CRY-665, CRY-810, CRY-094, CRY-1278, CRY-1372, BOT-095, QUA-017; spine/lorentz.md; runs 1636, 1672, 1772 notes; batch18 TwoCrowdsOnTheLattice rules. Found:
- **Two count laws are on file, and the one used for the field is diffusive.**
  - CRY-567 (B) / CRY-572 (run 1636): counts are classical walkers hopping with the squares of S8 = J/4 - 1 (9/16 back, 1/16 to each other link). Steady counts = mean of the eight neighbours (the balance CRY-826, CRY-829, CRY-1701 build on), but in time 2 n(t+1) = mean_8 n(t) + n(t-1): **diffusive, D = 1/24 cube^2/tick, no wave** (run 1636: "the static field is not set up at the speed of light; it spreads like heat, t ~ 25 r^2 ticks"; the coordinator's reading there: the waves carry the propagation, the counts the long-time statistics, not shown).
  - CRY-1278 (batch 18, two crowds "with a retarded field"): rule "CRY-775_link_step", every arrival scattered 1/8 to each of the eight links: also a Markov walk, diffusive (D = 1/8 in its units); "retarded" there means only a front at one link a step.
  - CRY-567 (A): amplitudes scattered linearly by S8 obey the rule in time p(t+1) + p(t-1) = 2 mean_8 p (the wave rule; CRY-607 in Lean on the four links, CRY-616 the eight-corner leapfrog exact); **and "a static total comes with link amounts growing linearly: a static field is a steady transverse stream, not a stationary state"** (the Jordan block at C(k) = 1).
- The wave rule's cone: c = 1/2 cube side per tick (CRY-656, CRY-566: boosts hold at leading order, fail at relative O(p^2)); CRY-810 (Lean): a boosted plane wave is a wave of nearly the same mass to fourth order; CRY-168 / spine/lorentz.md: the first departure is quartic and direction-dependent.
- EIN-059 (old map, Lean): ten potentials under box Psi = -kappa T give linearised Einstein for any source, moving or not; the retarded potentials' gauge is not formalised. EIN-002 (old map): the boost put in.
- CRY-1372: the ten components evolved by the continuum wave equation (no lattice rule) radiate both polarisations; "not shown: a lattice rule whose limit is this".
- Published: Bisio, D'Ariano, Perinotti (notes/literature-check-2026-12-01.md, spine/lorentz.md): the BCC Weyl walk carries a nonlinear (deformed) realisation of the Lorentz group, ordinary at k a << 1, distorted at the lattice scale.
Nothing on file computes the field of a MOVING source under either count law.

## What is tested
1. Long-wavelength limits, symbolic: (i) the classical count law (squares of S8), (ii) the equal-scatter law of CRY-1278, (iii) the amplitude rule p(t+1) + p(t-1) = 2 mean_8 p; first lattice correction of (iii).
2. Retarded field of a source moving at V: under (iii) in the continuum (box with c = 1/2) against the boosted rest field (Lienard-Wiechert); under (i) the comoving diffusive field.
3. How a source enters each law at the link level: does a steady injection of counts give a static 1/r under the wave rule?
4. Numerics on the BCC net in 3D (doubled coordinates, separable mean_8): the wave rule with a Gaussian source moving at beta = V/c = 0.1, 0.2, 0.3 along an axis and along a body diagonal; single places ahead, behind, beside, at 45 degrees, r = 5 to 12 cubes; ratio to the same run at rest against the continuum ratio gamma r/R'; remainder against source width (k a). One run of the count law (i) with a moving source for the O(V) wake.
5. The link amounts of the wave rule's solution: do they carry D^4?

## Predicted (written before computing)
- (1) the counts' spreading law is the scattering walk, whose long-wavelength limit is box at the links' speed, so the relativity principle for a source holds to O((ka)^2), deformation at the lattice scale only. **Already in doubt from the search**: the law used for the counts (CRY-567 B, CRY-572, CRY-826, CRY-1278) is a classical walk, diffusive; only the amplitudes obey the wave rule. So I predict: (1) FAILS for the counts as on file (O(V r/D) fore-aft wake, D = 1/24) and HOLDS for the amplitude rule (fore-aft symmetric, O(beta^2) only, beside/ahead = gamma at first order beyond rest; lattice remainder of the ratio O((a/sigma)^2) and O((a/r)^2)).
- (1b) Under the wave rule at the link level a steady injection of counts (sum conserved) gives NO static 1/r: the source enters as box u = d/dt(injection); a static 1/r needs the injection to grow linearly in time (CRY-567 A's Jordan block).
- (2) the D^4 link weights come out of the retarded solution with no further input. I predict this FAILS for a scalar field: the scalar walk's link amounts change at the rate k_b^mu d_mu u (one Doppler factor per leg), not D^4; the D^4 belongs to the tensor source u u (CRY-2067's kinematics); what the retarded solution supplies is the rest-frame distance (mu = 1) and, for a tensor field with a covariant source, the whole boosted field.
- (3) what remains put in is that the field's counts spread by the same walk as light. I predict the framework does NOT state it: it states the opposite for the counts (diffusive, CRY-567 B), and the static balance it builds on does not decide between the two.

## Results

### 1. The three laws in the long-wavelength limit (`sym.py`, `sym.out`; sympy, exact series)
Symbol of the mean over the eight neighbours (cube side 1): $m(k) = \cos\frac{k_1}{2}\cos\frac{k_2}{2}\cos\frac{k_3}{2}$ (checked).
- (i) counts as classical walkers with the squares of S8 (CRY-567 B, CRY-572, the law the static balance CRY-826/829/1701 rests on): $2\lambda^2 - m\lambda - 1 = 0$, slow root $\ln\lambda = -|k|^2/24 + \dots$: **the heat equation, $\partial_t n = \tfrac1{24}\nabla^2 n$**, no wave.
- (ii) equal scatter, 1/8 to each link (CRY-1278): $\lambda = m$, $\ln\lambda = -|k|^2/8$: heat equation, $D = 1/8$.
- (iii) the wave rule $p(t+1) + p(t-1) = 2\,\mathrm{mean}_8\,p(t)$, $\cos\omega = m(k)$:
  $$\omega^2 = \tfrac14|k|^2 - \tfrac1{48}\left(k_1^2k_2^2 + k_2^2k_3^2 + k_3^2k_1^2\right) + O(k^6),$$
  so **$\Box$ at $c = 1/2$ cube side per tick**, the walk's light cone (CRY-656); first lattice term quartic, zero along the axes, $-k^4/144$ along a body diagonal (cube group, not rotations; the same $Q_4$ as CRY-566 at $\nu = 0$).
- **At the link level (exact; `links.py`: identity error 2e-16)**: the scattering walk S8 = J/4 - 1 on linear amounts $a_b$, with a source $s$ emitted 1/8 per link, has place totals
  $$u(t+1) + u(t-1) = 2\,\mathrm{mean}_8\,u(t) + \mathrm{mean}_8\,s(t) - s(t-1),$$
  and link amounts $a_b(x,t+1) - a_b(x,t-1) = \tfrac14[u(x-b,t) - u(x,t-1)] + \tfrac18[s(x-b,t) - s(x,t-1)]$ (error 1e-16). So the walk's own place total IS the wave rule; the classical counts are not.

### 2. The retarded field of a moving source (`sym.py`)
- Wave rule, comoving: $(V\partial_z)^2u - c^2\nabla^2u = s$. For a point source $q\,\delta^3(x - Vt)$:
  $$u = \frac{q\,\gamma}{4\pi c^2 R'}, \qquad R'^2 = \rho_\perp^2 + \gamma^2 z^2, \qquad \frac{u_V}{u_0} = \frac{\gamma r}{R'} = 1 + \tfrac12\beta^2\sin^2\theta + \tfrac38\beta^4\sin^4\theta + \dots$$
  (residual 0), i.e. $1/R' = D_{\rm ret}/r_{\rm ret}$ (Lienard-Wiechert, run 2236 lw.py): **the rest field seen boosted, $\mu = 1$, with no $O(\beta)$ term** (fore-aft symmetric).
- Diffusion (laws i, ii), comoving: $n = \frac{q}{4\pi D r}\,e^{-V(r + \hat V\cdot x)/2D}$ (residual 0): ratio to rest $e^{-Vr(1+\cos\theta)/2D}$, an **$O(V)$ term $-Vr(1+\cos\theta)/2D$**, $= -6\beta r(1+\cos\theta)$ for law (i) with r in cubes. Not the boosted field at any order.

### 3. Sources under the wave rule (`links.py`, `links.out`; 96^3 doubled, 40 ticks)
- Steady injection, amounts conserved (total 0, 10, 20, 30, 40): **no static field**: $r\,u(r)$ scatters about 0 (|r u| < 0.008 inside the cone), the injected amount rides out on the shell. As predicted (1b): the source enters as $\Box u = \partial_t s$.
- Injection growing linearly in time (total 0, 55, 210, 465, 820, i.e. ~t^2/2): **static $1/r$ inside the light cone**, $r\,u = 0.074$ to $0.085$ for r = 4 to 36 (doubled), against $1/(4\pi) = 0.0796$ per translate; link amounts at a place grow linearly (0.017, 0.028, 0.038, 0.048 at t = 10..40). This is CRY-567 (A)'s Jordan block: under the walk a static field is a steady stream with amounts growing in time, not a stationary state of counts.

### 4. The BCC net in 3D (`wave3d.py`, `wave3d.out`, `wave3d.json`, `settle.out`)
Doubled coordinates, 256^3 places (four translates of the net, each alone), c = 1 doubled unit per tick, float32, peak ~0.25 GB; source a Gaussian of width sigma = 1.5, 2, 3 doubled (0.75 to 1.5 cubes) moving at beta = 0.1, 0.2, 0.3 along z and along a body diagonal, sin^2 ramp 24 ticks, read at t = 110 with the source centre on a place; offsets r = 7 to 17 doubled (3.5 to 8.5 cubes), single places ahead, behind, beside (two), at 45 degrees. Images arrive only after t ~ 185. Compared: the ratio u_beta/u_0 at the same place, lattice against the continuum boosted Gaussian $\gamma\,\Phi_{\sigma,\sigma,\gamma\sigma}(x_\perp, \gamma x_\parallel)/\Phi_\sigma(x)$.
- Settled: t = 110 against 160 differ by at most 1.8e-6 (float32).
- **Fore-aft symmetric**: ahead and behind agree to 1e-5 at every place (no $O(\beta)$ term), on axis and on the diagonal.
- **Beside / ahead as boosted**: e.g. beta = 0.3, sigma = 2, axis: beside r = 16: lattice 1.04750, continuum 1.04748; ahead45 r = 17: 1.02367, 1.02367.
- **Lattice remainder** (ratio_lat - ratio_cont): largest 1.07e-3 (beta 0.3, diagonal, ahead, r = 3.5 cubes); it scales as beta^2 (ahead, r = 8, sigma = 2: 1.03e-4, 4.14e-4, 9.51e-4 at 0.1, 0.2, 0.3: /beta^2 = 0.0103, 0.0104, 0.0106), falls with distance as r^-2.2 (9.5e-4, 3.9e-4, 2.0e-4 at r = 8, 12, 16 doubled) and hardly with the source width (sigma 1.5, 2, 3: -8.4e-4, -9.5e-4, -7.1e-4): so it is $O(\beta^2 (a/r)^2)$, $a$ the net's spacing, with k ~ 1/r the field's own wavenumber; it differs between axis and diagonal (the cube group): the lattice deforms the boost at relative order $(ka)^2$ of the $\beta^2$ term, and nothing at $O(\beta)$. Relative to the boost effect itself (beta^2 sin^2 theta / 2) the remainder is 0.05 to 2.4 per cent at r = 3.5 to 8.5 cubes.
- The static field against the continuum Coulomb field: 0.995 to 1.004 (the static lattice remainder of CRY-826, anisotropic, falling with r).

### 5. The counts' law with a moving source (`diff3d.py`, `diff3d.out`; 96 x 96 x 256 doubled, periodic, mean removed)
Law (i), Gaussian sigma = 2 doubled, 3000 ticks (beta 0, 0.02), 1500 (beta 0.1):
- beta = 0.02 (V = 1 per cent of a cube a tick): ratio to rest at r = 4, 6, 8 cubes: ahead 0.48, 0.31, 0.18; behind 1.21, 1.39, 1.61; ahead/behind 0.40, 0.22, 0.11 against the continuum diffusive 0.38, 0.24, 0.15 (the wave rule: 1).
- beta = 0.1: ahead/behind 0.008 at r = 4 cubes (continuum 0.008); farther ahead the field is below the periodic box's mean (negative after the mean is removed; a box effect, the sign is not physics).
So under the count law on file a source moving at 1 per cent of light already has a wake of order one at four cubes: the field's propagation speed is $\sim 2D/r$, not c.

### 6. The link weights (prediction 2)
- The scalar walk's link amounts change at $\partial_t a_b = \tfrac18(\partial_t u - b\cdot\nabla u)$, the derivative of $u$ along the link's light-like direction (exact identity above, continuum limit): under a boost each leg takes **one** factor D. The scalar field gives $\mu = 1$ (the rest-frame distance) and the $\gamma$ of the boosted scalar; it gives no $h_{0i}$ at all (a scalar has no momentum part).
- $D^4$ is the dyad decomposition of the tensor $u_\mu u_\nu$ on the links (CRY-2067: two legs, two crowding directions; CRY-1801: the sphere average of $D^4 nn$ is the boosted isotropic stress). If each of the ten potentials obeys the same $\Box$ with source $T_{\mu\nu} = m\,u_\mu u_\nu\,\delta^3(x - Vt)/\gamma$ (EIN-059's structure), the retarded solution is $\bar h_{\mu\nu} = 4m\,u_\mu u_\nu/R'$ (continuum, textbook): $k = 4$, $\lambda = 4$, $\mu = 1$ together. So the $D^4$ comes from the retarded solution only given a tensor field with a covariant source; with a scalar count it does not come.

## Predictions against results
- (1) **Failed as worded.** The counts' spreading law on file is NOT the scattering walk: the counts are classical walkers (CRY-567 B, CRY-572), whose limit is the heat equation (D = 1/24), and a moving source's field has an $O(Vr/D)$ wake (computed, 3D). The scattering walk itself (its linear amounts) does obey $\Box$ at c = 1/2, and for it the prediction holds: the boosted rest field with no $O(\beta)$ term, lattice deformation $O(\beta^2(a/r)^2)$, anisotropic by the cube group (3D BCC net, single places, remainder <= 1.1e-3 at beta = 0.3).
- My prediction (1), written after the search (counts fail, amplitudes hold): held.
- (1b) steady injection gives no static 1/r under the wave rule; a linearly growing one does, with link amounts growing: **held** (computed).
- (2) D^4 from the retarded solution with no further input: **failed**, as I predicted: a scalar's links carry one D per leg; D^4 needs the tensor field with source $m\,u u$.
- (3) "one rule for the field and for light, which the framework may already state": **the framework does not state it; it states the opposite for the counts** (run 1636: "the count side has no wave"; CRY-567 B), and its static results (CRY-826, CRY-829, CRY-1701, Gauss CRY-795) hold under either law (the static balance is the same), so they do not decide.

## What is derived, what stays put in
Derived (computed exactly or on the net): the scattering walk's place total obeys the wave rule exactly; its limit is $\Box$ at the links' light speed 1/2 with a quartic lattice term; its retarded field of a moving source is the rest field seen boosted, $1/R' = D_{\rm ret}/r_{\rm ret}$ ($\mu = 1$), with no $O(V)$ term and an $O(\beta^2(a/r)^2)$ deformation. This is what the published walks call Lorentz covariance deformed at the lattice scale (Bisio, D'Ariano, Perinotti): here it shows as a remainder of the $\beta^2$ term falling as $(a/r)^2$, different along axes and diagonals, invisible at 1PN for $r \gg a$.
Not derived; the block, stated exactly:
1. **Which law the field's counts obey.** The relativity principle for a source follows if the excess $u$ spreads as the walk's amounts do (the wave rule), and fails at $O(V)$ if it spreads as the classical counts do (heat equation), which is the reading on file. Putting in "the field spreads by the walk, as light does" is one put-in replacing the boost.
2. **How a body is a source under the wave rule.** A conserved, steady injection gives no static field; Newton's $1/r$ needs the source on the second difference, $\Box u = -\rho$: in amounts, an injection growing linearly in time with link amounts growing (CRY-567 A). The static balance (CRY-826) and the retarded field want two different readings of the same counts. Unresolved here; a reading that would join them (run 1636's: the waves carry the propagation, the counts the long-time statistics) is not shown.
3. **The tensor and its source.** $D^4$ (k = 4, lambda = 4) needs the field to have the ten components (or the eight dyads) each spreading by the wave rule, and the body's source to be built from its four-velocity alone, $m\,u_\mu u_\nu$. This is the relativity principle moved from the field (non-local) to the source (local, at the body); it is still put in.
The continuum limit itself is a reading (the remainder is computed and small); it is not a put-in.
A body does not read its own field: untouched here (CRY-2069).

## Slips
- `diff3d.py` first indexed the source box outside the array for beta = 0.1 (the source travels 150 places); fixed with periodic indices; no numbers taken from the failed run.
- `wave3d.py` first measured "settling" as the change over one tick, which for a moving source is the convective change, not settling; replaced by the t = 110 / 160 comparison before the main run.
- `links.py`'s docstring promised check (b) before the code had it; added and run (error 1e-16).

## Limits
- The wave rule was run at the place level (the exact consequence of the link walk, with the source as $\Box u = s$); the link-level walk with a moving source was checked only for the identities (small box), not as the 3D field run.
- Scalar field only on the net; the tensor statement (ten potentials) is continuum and textbook, not run.
- Gaussian sources of width >= 0.75 cube; a point source on the net (lattice Cherenkov: a source faster than the phase speed of the shortest diagonal waves) is not tested.
- beta <= 0.3, r <= 8.5 cubes, one ramp; the diffusive run is in a periodic box with the mean removed (absolute values far ahead are box-dominated).
- No Lean; no comparison with measurement.

## Proposed sentence for the papers (lab notes only; papers not edited)
Core (replacing "Put in here: that a moving source's field is its rest field seen boosted (...) \mk{CRY-2069}."):

> Where the boost comes from: the scattering walk's place total obeys the wave rule $u(t+1) + u(t-1) = 2\,\mathrm{mean}_8\,u(t)$ exactly, whose long-wavelength limit is $\Box$ at the walk's light speed with a quartic, cubic-symmetric lattice term, and its retarded field of a source moving at $V$ is the rest field seen boosted, $1/R' = D_{\rm ret}/r_{\rm ret}$, with no term of first order in $V$ and a lattice remainder of order $\beta^2 (a/r)^2$ on the body-centred net \mk{C NEW-1, NEW-2}. The counts as walkers, the reading behind the static field, spread instead as heat, and a moving source then trails a wake of first order in $V$ \mk{C NEW-3, CRY-572}. Put in here: that the excess spreads as the walk's amounts do, not as its counts; that a body is a source of the wave rule's second difference, which under the walk means a stream growing in time (CRY-567); that the field has the ten components with a source $m\,u_\mu u_\nu$ built from the body's four-velocity alone, which gives the fourth power of the Doppler factor; and that a body does not read its own field \mk{CRY-2069, NEW-4}.

Note (the same, shorter):

> The boost of a moving source's field is the walk's own: the walk's place total obeys a wave rule whose retarded field of a moving source is the rest field seen boosted, to order $\beta^2(a/r)^2$ on the net \mk{C NEW-1, NEW-2}. Put in here: that the field's excess spreads as the walk's amounts do and not as its counts, which spread as heat \mk{C NEW-3}; that a body's source is built from its four-velocity; and that a body does not read its own field \mk{CRY-2069, NEW-4}.
