# Run 2318: the machine's hand, and masses read by it
Tom (12 Dec): "if we need ring roots to be heavy, then let's use that reading exactly and put it into code, make it
work for us ... Every reading must be code." And: a reading is the structure seen at one zoom (from afar electrons,
closer protons, quarks, the ticking); the electromagnetic field is not a thing we have but can be built on the
structure.
Searched: as run 2317 (CRY-1203: a root's two hands are a vector-like pair, the hand not forced).
## Put into code (physics.particles: Particle.grade, Particle.hand; physics.particles.masses: is_mass, split)
- The hand from E8's Z5 grading by SU(5) x SU(5): g = 2 sum(force) mod 5 in -2..2. g = -1: Q, u^c, e^c (the 10);
  g = -2: d^c, L (the 5bar); +1, +2 their conjugates; 0 the gauge roots and the ring. hand = -sign(g). Conjugates have
  opposite hands; the 0-grade roots are self-conjugate. Which sign is called left is a name; the rule below needs only
  that conjugates are opposite.
- The rule: a corner a -> b is a mass when hand(a) != hand(b), or both are 0 (a Majorana mass: only a self-conjugate
  root pairs with itself); hand(a) = hand(b) != 0 is a family hop. Then L(0) -> L(0) by a ring root is a hop (L(0) is
  neutral but not self-conjugate), ring -> ring is a Majorana mass.
## Predictions
H1. Every block the standing doublet fills joins opposite hands: all masses; every block a ring orbit fills on charged
    fields joins one hand: all hops. So the charged masses do not depend on the ring's weight G at all.
H2. Neutral masses (L(0) + ring) = [[0, m_D], [m_D^T, G M_N]]: type I seesaw. Light states: as many as L(0) has beyond
    what M_N's kernel leaves; guess 10 - rank... not predicted with confidence.
H3. The hops do not commute with the charged masses: family mixing (CKM-like for d, u; PMNS-like with the neutrinos).
## Results (`out.txt`; tests: test_particles.py::test_hand_from_the_z5_grading,
## test_masses.py::test_masses_read_by_the_hand)
- H1 HELD exactly: in every table the standing doublet gives only masses (hops 0) and a ring orbit on the charged
  tables only hops (masses 0). So the electron, down and up masses are exactly run 2316's for every ring weight G
  (checked G = 0, 10, 100, 1000; one orbit and all four).
- H2 HELD, with a remainder: on the neutral table the ring orbit gives a Majorana mass ring <-> ring (900) and hops
  L(0) -> L(0) (450, set aside by the rule). The spectrum, as G grows:
      one ring orbit:   2 massless; 4 light falling exactly as 1/G (G x m = 4.372 x2, 12.749 x2);
                        2 at 15 (2 - sqrt2) = 8.787, NOT lowered; 17.63 x2, 23.15 x2 not lowered; the rest ~ G
      all four orbits:  2 massless; 8 light falling as 1/G (G x m = 2.935 x2, 5.045 x2, 25.00 x2, 30.72 x2);
                        2 at 15 (2 - sqrt2), NOT lowered; the rest ~ G
  The pair at 15 (2 - sqrt2) keeps its Dirac mass because its ring partners lie in the kernel of the ring's Majorana
  matrix even with all four orbits: a neutrino pair of the electron's size that the seesaw does not reach. Measured
  neutrinos have no such partner: this pair is the problem the run leaves.
- H3 HELD in part: the ring's hops do not commute with the charged lepton masses (0.067) nor the down masses (0.039):
  family mixing. With the up masses they commute (0.000): this orbit mixes no up families, so quark mixing between
  the up and the down sector would come from the down side alone.
## The rule as code, and what it rests on
The hand is E8's Z5 grading (2 sum(force) mod 5), so conjugates are opposite and the gauge roots and the ring are
self-conjugate. That a mass joins opposite hands (or two self-conjugate roots) and a hop joins one hand is put into
code as masses.is_mass; it is the Weyl-spinor rule of the textbook (psi psi is a mass only between a field and the
conjugate of another, Majorana only for a self-conjugate field) read on the roots. Counted once as a put-in.
## Next
The 15 (2 - sqrt2) pair; the light count (4 or 8 falling, 2 massless; three light neutrinos are observed); the
ring orbits' relative weights.
