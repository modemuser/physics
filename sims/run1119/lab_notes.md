# Run 1119: a turning body's source against its angular momentum: orbital and spin (2026-11-20; probing)



Lean (`static_flow_moment`): for a steady source the first moment of the momentum is antisymmetric and is
the angular momentum; the flow far away is M x / r^3 and the dragging rate 2J/r^3 (`dragging_rate`).
On the lattice the body writes into the offsets its energy x net hopping across each link (run 1115): a
current of speed. Its moment round z: J_src = sum of (x s_y - y s_x).
For a body turning with orbital angular momentum L_z the hopping gives r x v = L_z / (inertial mass), so
J_src = (E_rest d^2E/dp^2) L_z. A body with spin also has a current that goes round with no orbital
turning. For Dirac's particle that current's moment counts the spin TWICE (as an electron's magnetism
does); the angular momentum that gravity answers to is L + S, the spin once.
A free packet spreads; spreading is an outward current and does not enter x s_y - y s_x.

Three packets at rest, mass 0.3, width 6, bare step: (a) orbital turn +1, spin up; (b) orbital turn +1,
spin down; (c) no orbital turn, spin up. Read: orbital L_z and spin S_z of the state on the lattice;
J_src over 10 steps, in units of E_rest d^2E/dp^2 (= 0.88978).

## Predictions
T1. J_src in those units = L_z + 2 S_z, within 5%: (a) about 2, (b) about 0, (c) about 1.
    (If instead it is L_z + S_z: 1.5, 0.5, 0.5.)
T2. So the lattice body writes the spin twice, where the theorem's angular momentum has it once. Unsure:
    the lattice's spin may not be Dirac's in this respect.

## First pass (spin1119.py): not clean
(a) orbital turn, spin up: J_src 1.601; (b) orbital turn, spin down: 0.1175; (c) VOID: the packet was built
real where it had to be complex and the step discarded its imaginary part (step by step 0.57 to 1.14).
My readings of L_z and S_z off the state (0.81, 0.36; 0.60, -0.36) do not add to 3/2 and 1/2: I have no
checked operators for the orbital turning and the spin of the body on both sublattices, so T1 cannot be
judged from them. Solid: flipping the spin of the same turning packet changes J_src by 1.48.

## Second pass (prediction)
No operators. Five packets, the same but for the sense of turning l = +1, 0, -1 and the spin:
   a = [J(+1, up) - J(-1, up)] / 2       (what one unit of orbital turning writes)
   b = J(0, up) - J(0, down)             (what flipping the spin writes; spin +-1/2)
   times the spin is counted: g = b / a.     (Momentum's moment, L + S: g = 1. Dirac's current: g = 2.)
Masses 0.3 and 0.1.
T3. a = 1 in units of E_rest d^2E/dp^2, within 10%.
T4. g = 2 within 10% at mass 0.1; at mass 0.3 somewhat less (the first pass suggests about 1.7).

## Second pass: results (g1119.py). J_src in units of E_rest d^2E/dp^2; steady from step to step (0.5%)
   mass 0.3:  (+1, up) 1.6010;  (-1, up) -0.1175;  (0, up) 0.8388;  (0, down) -0.8388;  (+1, down) 0.1175
              a = 0.8593;  b = 1.6775 at rest, 1.4835 while turning;  g = 1.95, 1.73
   mass 0.1:  (+1, up) 0.8694;  (-1, up) -0.1579;  (0, up) 0.4819;  (0, down) -0.4819;  (+1, down) 0.1579
              a = 0.5136;  b = 0.9639 at rest, 0.7115 while turning;  g = 1.88, 1.39
T3. FAILED: one unit of orbital turning writes 0.86 (mass 0.3) and 0.51 (mass 0.1) of my unit, not 1. The
    unit takes the body as slow (speed = momentum over inertial mass). The packet is 6 cells wide, so its
    momenta are about 0.08, not small against a mass of 0.1: the unit is wrong for it, not the lattice.
T4. Held for the bodies at rest: the spin is counted 1.95 times (mass 0.3) and 1.88 times (mass 0.1). For
    the turning packets 1.73 and 1.39 (they hold more momentum, and the same wrong unit enters a and b
    differently). Not once in any case.

## What it means
What the body writes into the flow is its energy times its net hopping. Its moment round an axis is the
orbital turning plus about TWICE the spin. The angular momentum of `static_flow_moment` and
`dragging_rate` is the moment of the momentum, orbital plus spin ONCE. So for a body with a net spin the
lattice lays down a flow with the spin's part doubled. For bodies whose spins cancel, and for all orbital
turning, there is no difference.
Why (by hand): a phase on the links shifts the momentum, which is how a charge meets a vector potential,
and that coupling gives a spin-1/2 body twice its spin (the electron's g = 2). Gravity couples to the
momentum itself. In Dirac's equation in a metric the difference is one more term, the spin read directly
against the curl of the flow, which halves the spin's part. By the same token the dragged body's spin
would precess at twice the right rate with the link phases alone. Neither is tested here.
This belongs with the follow-up on matter as much as with part 7.
