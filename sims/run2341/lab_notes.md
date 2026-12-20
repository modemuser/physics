# Run 2341: E8 as the icosians in the package, and the screen as the Galois split
## Searched
registry 'icosian', '600-cell', 'binary icosahedral', 'Z[phi] quaternion', 'Galois conjugate phi', 'cut and project
window'. Found: CRY-855 (the Coxeter element's fold of the 240 roots onto two 600-cells, radii in the golden ratio),
CRY-1102 (the clocks of five of the tick W and the hub-less turn H generate SL(2,5) x C5; its derived group of 120 has
two simply transitive orbits on the roots; E8 is the icosians), CRY-1118 and CRY-1216 (the two orbits and the group of
600 in Lean), CRY-1127 (an exact associative ring over Z[phi] on E8, the form Tr((6 - 2 phi)/5 x y*), W^6 and H^6
single left-right multiplications, W itself not). None of it is in the package; the screen (modem.screen) splits the
tick's five-part as K = sqrt5 (P+ - P-) with no tie to the icosians.
## What is tested
1. The icosians as a package module (e8.icosian), built from the tick alone: H is the reflections (2,3,5,1,6,7,8) in
   the package's own convention; the group D of 120 is the derived group of <W^6, H^6>; phi is the centre of D's
   commutant; the product is x * y = L_x y, L_x the element of D's span taking the chosen unit root to x.
2. New: is the screen's split of the five-part the Galois split of the icosians?
## Predicted
I1. <W^6, H^6> has 600 elements, D 120, two orbits of 120 on the roots (reproduces CRY-1102, CRY-1216).
I2. The centre of D's commutant is Q(phi); Phi is an integer matrix with Phi^2 = Phi + 1; with a root of the first
    orbit as 1 the product closes on Z^8 and the E8 form is Tr((6 - 2 phi)/5 x y*) (reproduces CRY-1127).
I3. (New, argued before computing.) W^6 is phi-linear, so Phi keeps W^6's eigenspaces; on the five-part W^6 acts as a
    primitive fifth root of one, whose commutant over Q is the field Q(zeta5), and the only solutions of
    Phi^2 = Phi + 1 there are 1 + W^6 + W^-6 and its conjugate. So EXACTLY: Phi is phi on the screen plane V(5,1) and
    -1/phi on the window plane V(5,2) (or the reverse): the screen and the window are Galois conjugates, as in
    cut-and-project. Each Galois half is one of the two planes plus two dimensions of the four the clock of five fixes.
I4. (Guess, low confidence.) A rational direction cannot lie in a Galois half; the day's vector b and the clock of two's
    u2 split half and half between them.
## Results (out.txt; exact where said)
- I1 HELD: <W^6, H^6> 600, D 120, two orbits of 120 (H built in the package as word(2, 3, 5, 1, 6, 7, 8)).
- I2 HELD, with one slip: Phi is an integer matrix, Phi^2 = Phi + 1, symmetric in the E8 form. With a root of the first
  orbit as 1, every product of two roots is in E8, the first orbit is closed (the 120 unit icosians), norms 1 (first
  orbit) and 2 - phi = 1/phi^2 (second). Slip: I first checked the form with CRY-1127's weight (6 - 2 phi)/5 and it
  failed; this Phi is the conjugate choice (second orbit 1/phi^2, not phi^2), whose weight is the conjugate
  (4 + 2 phi)/5; with it Tr(w S(x y*)) is the Cartan form on the basis, exactly.
- I3 HELD EXACTLY (rationals): Phi P5 = (1 + W^6 + W^-6) P5; the screen plane V(5,1) lies in the phi half, the window
  plane V(5,2) in the -1/phi half; each half takes two of the four directions the clock of five fixes. So the screen
  and the window of modem.screen are Galois conjugates of one another: the swap phi -> -1/phi exchanges what is seen
  and what selects, as cut-and-project's physical and internal spaces are exchanged.
- I4 FAILED: the rational directions do not split half and half. Shares in the screen's (phi) half, in the E8 metric:
  b (the day's vector) phi^2/3 = 0.8727, u2 (5 - sqrt5)/10 = 0.2764, each direction of V3 (15 - sqrt5)/30 = 0.4255
  (to 1e-12; they add to 2). The day's vector leans into the screen's half.
- The roots' images in the screen's half: the first orbit at squared length 1 + 1/sqrt5, the second at 1 - 1/sqrt5,
  ratio phi^2: two 600-cells, as CRY-855 found for E8's Coxeter element, here for the tick's own clocks of five.
## The quantum-computing question (not computed; for the discussion)
A number a + b phi with |a|, |b| <= n comes within about 1/n of any real number in a range of size n, so a phase to
precision 2^-k needs whole numbers of about k bits, as with fractions. Z[phi] gives no free precision; what it gives is
exactness: the products stay in the ring. A published relative to check: exact synthesis of gates with Fibonacci
anyons (unitaries over Z[e^(i pi/5)], gate counts of order log(1/epsilon)); not checked here.
## Limits
The Galois half depends on the choice of Phi among the two (fixed here by the screen); which two of the four fixed
directions join the screen's half is computed, not explained. The icosian product depends on the unit root.
Ported 13 Dec: the logic now lives in physics.e8.icosian (tests in tests/test_icosian.py: I1 to I4).
