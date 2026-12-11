# Run 1100: the smooth limit of a winding direction; what kind of rest energy it gives (2026-11-20; probing)



Direction of constant size beta winding about z at rate w = 2 pi / N per step, N large. Single waves.

## Predictions
L1. Smooth limit, light at rest: energy per step = +- w cos^2(dwell) (1 - cos beta)/2, for dwells 0 to 0.6
    and sizes 0.1 to 1.2, to 1e-3 relative at N = 400 (error falling as 1/N^2).
L2. Kind of rest energy. Call it m. A mass would give sqrt(c^2 p^2 + m^2) for both spin states in every
    direction. A turning about z gives, along z, the four energies +- c p +- m (spin states 2m apart at
    every p), and across z, +- sqrt(c'^2 p^2 + m^2) in pairs. I predict the turning.
    c = cos(dwell) along z; across, c'^2 = cos^2(dwell)(1 - sin^2(beta)/2) (the time-mean table).
L3. With the body's mass flip on (0.01, comparable with m): at rest the energies are +- E_mass +- m, four
    different values (mass and turning simply add at rest).
L4. The sense of winding reversed: the same energies, with the spin states exchanged.

## Results
L1. Held without dwell (2e-5 at N = 400, falling as 1/N^2). With the dwell on my formula FAILED for larger
    sizes (-0.9% at dwell 0.25, size 0.7; -17% at dwell 0.6, size 1.2): cos^2(dwell) is only the small-size
    form. The right smooth formula (formula1100.py, 20 cases, dwells 0 to 1, sizes 0.1 to 1.5, N = 800):
        energy per step = +- w (1 - cos beta_eff) / 2,     sin(beta_eff) = cos(dwell) sin(beta),
    to 5e-6. The dwell shrinks the sine of the direction's size, the same way it shrinks the sine of the
    energy in the law. So the smooth limit works and is exact: half the solid angle of the (shrunk) cone,
    per turn.
L2. Held: it is a TURNING, not a mass. Along the axis the four energies are +-c p +- m (to 1% of m at
    c p = m/2, 8% at 4m); a mass would give pairs sqrt(c^2 p^2 + m^2) and is off by 60 to 140% of m. Across
    the axis: pairs sqrt(c'^2 p^2 + m^2) (0.5 to 3%).
L3. Held roughly, after unfolding (my script let the energies wrap round at 2 pi / N; not seen beforehand):
    with the mass flip on, the four rest energies are +- E_mass +- m, with m varying by 10% over the three
    masses. Not the root of the sum of squares.
L4. Held: reversing the sense of winding leaves the energies and exchanges the spin states (spin along the
    axis +-0.885).

## What it means
A cell whose direction winds at rate w turns the spin of whatever sits there at the rate
    W = w (1 - cos beta_eff),
with energy -+ W/2 by the spin along the axis. It is not a rest mass. It is what a turning frame does to
a spin. Only the spin's part is seen here (single waves, the same winding at every cell); the part that
acts on the path of a body (the dragging of orbits) needs a winding that differs from place to place.
My reading, not tested: this is a candidate for the flow, which so far sits on links and is put in.

## Later the same day: an exact law (helper's `Physics/WindingRate.lean`)
In the frame turning with the winding every pair of steps is the same W, and (Lean, `winding_law`)
   W + W^-1 = 2 - 4 sin^2(delta/2) (1 - cos^2(dwell) sin^2(beta)),      delta = turn per step.
Read off by hand (not in Lean): for any even N the energy per step is
   +- ( w/2 - arcsin( sin(w/2) cos(beta_eff) ) ),   w = 2 pi / N,
of which w (1 - cos beta_eff)/2 is the leading term. exact1100.py: 60 cases, N = 4 to 400, to 1.7e-16.
