# Run 1082: is the direction's turn a second octonion? (2026-11-20; probing)



What the papers have (no run needed):
- What travels is the body: four complex numbers per site = one octonion = two halves P and M, each a pair of
  complex numbers. Each half taken twice (P P^dagger) is a chronon with determinant zero; "a body is two
  chronons". So the travelling octonion already IS two chronons, each with its phase.
- What stays at a site is the turn the site makes on whatever arrives: multiply by Q. Mass, ruler flip and the
  move are multiplications from the LEFT by the units l, il and i, j, k; the phase is jl with kl (run 1042,
  1050; Lean for the three). All seven left units are in use.
- The site's ruler angle and direction are four numbers, chronon-shaped (paper IV, eq:site).
So there are two things with octonion or chronon shape already: the traveller (data) and the site's turn
(machinery). The string to pull: where does the direction's turn tau_y sigma.b sit? All seven left units are
taken. The turns of eight real numbers are 28: 7 multiplications from the left, 7 from the right, and 14 that
keep the octonion product (G2).
Test: write each of the 15 turns of the body's four complex numbers (and the direction's turn among them) as
left part + right part + rest, by least squares.
Prediction R1 (a guess, low confidence): the direction's turn tau_y sigma_n is NOT a single multiplication
from the left or from the right; it has a part in the 14.
Prediction R2: the across-turn tau_z sigma_n found in run 1080: likewise mixed.
What would be striking: if tau_y sigma_n were a multiplication from the RIGHT by a unit. Then machinery from
the left and the direction from the right would be our two octonions.

## Results (`two1082.py`, `res_two.json`)

R1 held: the direction's turn tau_y sigma_n is not one multiplication, from the left or from the right. By
least squares it is one third of a left and two thirds of a right multiplication by one unit (l for n = x,
kl for y, jl for z), with 0.82 of its size in the 14. No second octonion acting from the right.
R2 was wrong, and I should have known it: tau_z sigma_n is the left unit n itself. It is the move's own turn.
What came out instead, exact (differences below 1e-12):
every one of the 16 turns of the body's four complex numbers is one left unit or a product of TWO left units.

   | turn | as left multiplications | what it is |
   |---|---|---|
   | tau_z sigma_n | n (i, j, k) | the move; found in run 1080 as the across-reading |
   | tau_y | l | the mass |
   | tau_x | il | the ruler (dwell) |
   | tau_y sigma_n | n . il | the DIRECTION's turn: a momentum unit times the ruler unit |
   | tau_x sigma_n | n . l | a momentum unit times the mass unit |
   | sigma_n | the other two of i, j, k | spin |
   | tau_z | l . il | mass unit times ruler unit |
   | the phase | jl . kl | (run 1050, Lean) |

The ten products not among them all contain jl or kl once: they do not keep the phase.
A product of two left multiplications is not the left multiplication by the product ((il) i = -l, and
L_il L_i differs from L_(-l) by 2.00): that is where the octonion's product not being associative shows.

Reading, mine, for our questions:
- What travels: the body's octonion. It is two chronons already (its two halves, each taken twice), with
  their phases. Bits are passed besides: the counts on sites and links.
- The machinery: left multiplications by units of the same octonion. Taken once: move, mass, ruler. Taken
  twice: spin, phase, and the direction.
- "Read twice" has a second, literal sense here: the direction's turn is two units multiplied, one of momentum
  (i, j, k) and the ruler's (il). The site's four numbers (ruler angle; direction) sit on il and on il with
  i, j, k: the ruler unit times a quaternion (T; X). The move is a quaternion (r; q) of the same i, j, k.
- Two octonions: one of data, yes. The machinery is not a second octonion multiplying from the other side; it
  is the units of the one algebra, once and twice.
Not done: Lean (it is finite algebra on eight numbers and should go through); whether "il times a quaternion"
can be made the form of the site's turn in the step itself (the step has the direction in two halves round
the dwell).
