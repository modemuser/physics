# Run 2729: the screen's layers (depth, the classes of A4*, Penrose)

The owner, 16 Dec: "Penrose tiling ... it's a flat thing ... I have a feeling that our screen is not totally flat due to the
structure in many dimensions. It has some depth to it, and you see different things at different depths ... our
layers were too crude."

## Searched first (the brief's search, two sets of words)

`registry.py find penrose window layer` and `find screen depth layers`, `seen.py` the same: no record on the screen's
classes or on Penrose's vertex set beyond run 2727 (CRY-NEW-524, its expected failure "the shown holons are the
vertices of a Penrose tiling": one decagon window, stars of 3 or 4 edges). The package already has the glue
(modem.screen: e8_glue_generator, glue_class_m, glue_class_s, CRY-NEW-4, CRY-NEW-15) and the decagon window
(machine.holons.window, CRY-NEW-56). New here: the classes as the screen's depth, one window per class.

## Tested, and why

E8 contains A4 (in V_5) + A4' (in V_4) with index 5. So the screen's shadow of E8 is A4*, five classes k = 0..4,
and a holon's class is fixed by where it sits in space-time (its V_4 part). De Bruijn's Penrose vertices are A4*
points of classes 1..4, each class with its own pentagon window. The lead: the present screen shows class 0 through
one decagon (the crude layering); the depth is the class.

## Predictions (written before running)

1. E8 = A4 + A4' glued by [1, 2] (SPLAG): c5 = m c4 with m^2 = -1 mod 5 (m = 2 or 3). Expect it to hold.
2. P5(E8) = A4*, all five classes. Expect it to hold (it is CRY-NEW-4 read again).
3. Windows: the forced one per class is the hidden shadow of the Delone cell of the coset A4 + k around the origin
   (the hull of the class's least vectors): pentagons for k = 1..4, radii sqrt(2/5) and phi sqrt(2/5), W_2 = -phi W_1,
   W_3 = phi W_1, W_4 = -W_1, and a point for k = 0. Their hull is the decagon already in the package. Expect hold.
4. The layered screen is Penrose's vertex set: expect yes, BUT at the lattice's own centre the windows are singular
   (lattice points on window edges: de Bruijn's gamma = 0, the cartwheel); so the closed set will have doubled points
   along the ten singular rays. Predicted: the limit from the direction of a chronon's hidden shadow gives a regular
   Penrose set, one up to the tick's turns, and equals de Bruijn's pentagrid set for gamma -> 0 along that direction.
5. Patterns are functions of the hidden coordinate; region areas = frequencies; expect Mazac 2023's Table 1
   (tau^-2, tau^-3, ...) with the sun and the star told apart by depth (shallow vs deep).
6. The depth read from space-time: predicted (computed on the roots before writing the test) depth = 6Y mod 5 (Y the
   hypercharge the machine reads), and the V_4 class = +-(Georgi-Glashow quintality) = +-12Y mod 5.
7. (BDF 2020, added by the coordinator) the inflation is Sigma = I + w + w^-1 on A4*: det +-1, (x^2 - x - 1)^2,
   PV unit phi; it maps depth k to 3k (1 -> 3 -> 4 -> 2 -> 1).
8. Self-same: -W_{2k}/phi inside W_k, so Sigma(shown) inside shown; the count falls by phi^2.
9. Deflation local and lossless. Expect local (by window regions) and lossless (Sigma invertible); to check on a patch.

The coordinator added three targets mid-run, from Boyle, Dickens and Flicker 2020 (Phys. Rev. X 10, 011009): 7, 8, 9
above; the tests were written for them before the code ran.

## Results (physics.modem.layers; tests/machine/test_screen_layers.py: 11 ok, 0 expected failures; red first: all 11
failed on the missing module)

1. Held. det A4 = det A4' = 5, det E8 = 1: index 5. On |x|^2 <= 6, c5 = 2 c4 mod 5 for every holon (2^2 = -1 mod 5).
2. Held. <f_i, f_j> = delta_ij - 1/5 for the five chronon shadows; P_5 x = sum n_j f_j, n whole; depth = sum n mod 5 =
   the V_5 quintality up to sign; all five depths occur.
3. Held, exactly in Q(phi): W_1 = P, W_2 = -phi P, W_3 = phi P, W_4 = -P, W_0 = the origin; least vectors 5, 10, 10, 5
   of norms 4/5, 6/5, 6/5, 4/5; their hull is the package's decagon (same radii, same area).
4. Held with the refinement predicted: closed windows are singular (280 of 2031 points on edges at radius 14); the
   limit toward u_0 = P_(5,2) chi_0 gives the Penrose set: edges a = |P_(5,1) chi| = sqrt(2/5), least distance a/phi
   exactly, degrees 3..7, eight configurations; equal point for point to de Bruijn's pentagrid set
   (gamma = 1e-7 (e_0 - 1/5)) at radius 9. The ten limits +-u_j are w^j and -1 images of one set.
5. Held, and exact: cells 11, 31, 31, 11 for depths 1..4; the configuration shares equal Mazac 2023 (Acta Cryst. A 79,
   399, Table 1) exactly:
       (0,3,6) deep          2 - phi          = phi^-2
       (0,1,3,4,7) deep      2 phi - 3        = phi^-3
       (0,2,6) shallow       5 - 3 phi        = phi^-4
       (0,2,4,6) shallow     5 phi - 8        = phi^-5
       (0,1,2,4,5,6,8) deep  13 - 8 phi       = phi^-6
       (0,2,4,6,8) shallow   (18 - 11 phi)/5  = phi^-5/sqrt5
       (0,1,2,4,6,8) deep    13 phi - 21      = phi^-7
       (0,2,4,6,8) deep      (47 - 29 phi)/5  = phi^-7/sqrt5
   (edge stars in tenths of a turn; the sun and the star share an edge star and differ in depth). Every configuration
   lives at one kind of depth only, except the five-fold one.
6. Held: still roots = gluons, W, X; V_4 class = +-12 Y_textbook mod 5 on all 240 roots; depth = 6 Y_machine mod 5
   (Q, u^c, e^c at depth 1; L, d^c at 2; their opposites 4 and 3; gauge and ring 0). The tick keeps the depth.
7. Held: Sigma on n is n_j -> n_(j-1) + n_j + n_(j+1); det +-1 on A4*; (x^2 - x - 1)^2; |eigenvalues| phi, 1/phi;
   depth k -> 3k.
8. Held: -W_(2k)/phi in W_k; Sigma(closed) in closed; Sigma(limit u_0) in limit(-u_0); images 0.386 of the points
   (1/phi^2 = 0.382).
9. Held: coarse membership read off the neighbours within one edge; every point within phi a of an image; fine points
   a function of the images within 2 phi a.

## Slips

- First try of test 8 compared Sigma(limit u_0) with the limit u_0 itself: a share of 0.418 on a small disc; Sigma
  turns the hidden plane by a half turn, so the image of the limit toward u_0 is the limit toward -u_0. Fixed in the
  test's statement, not in its target.
- First try of test 9 asked locality within two edges on the mixed convention above; with the right convention one
  edge suffices.
- check_forbidden flagged a personal name in these notes; replaced by 'the owner'.

## Limits

- Frequencies are exact (areas); the counts on the patch (radius 13, about 1700 points) agree within 0.012.
- The de Bruijn comparison is on a patch of radius 9 with a numerical gamma = 1e-7 (the reference construction only).
- Run 2727's expected failure in test_bracket.py tests the decagon screen of depth 0; it stays red as it is stated.
