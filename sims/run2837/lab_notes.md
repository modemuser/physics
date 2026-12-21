# Run 2837: which pairs of halves carry the direction that reads charge

**Searched first.** `registry.py find charge direction light halves` and `find photon quadratic pairs weights
charge squared`. Found: ONE-569 (run 2836: two halves are a day of nothing; its expected failure "the map does not
say which pairs carry the direction that reads charge" is the question here); ONE-064 (6Q as five chronon pairs
and the W three times); ONE-454 (the charge vector q = T3 + Y, the W on the clock of two); ONE-566 (a neutral ring
root as two half-lights); ONE-560 (four forms: the day, the clocks of two and three, the ring); CRY-1930 and
CRY-1932 (the pair k levels apart; a met pair's share 3Q^2/8 along the charge). New relative to ONE-064: the
direction with whole weights sort by sort (which sorts hold 3q alone, the least numbers of pairs, the half-lights
alone without the W); new relative to ONE-560: the squares sort by sort and the fifth form, which appears only
when the lepton doublet is split. No record has the squares of a sort of pairs.

**Tested, and why.** The owner: light must push on electric charge alone; a pair of halves {a, -a} pushes on a
root r by <a, r>. Which sets of pairs, with which whole weights, carry the direction that reads charge? Two
counts: by squares F_K(r) = sum over the pairs of the sort K of <a, r>^2 (a pair has no sense), and as a
direction (each pair in one sense). Ten sorts: the nine kinds, the lepton doublets split into charged and
neutrino. Code: `modem/stack/halves_charge.py`; tests `tests/modem/stack/test_halves_charge.py`.

**Predicted before running.**
(a) With weights that are not negative no combination of squares is the charge squared (a sum of squares that is
    nothing on the chargeless roots needs every pair along q, and q is not a root). Held.
(b) The squares of the sorts are a few forms only, and the charge squared needs the lepton doublet split; with
    the nine kinds it is not there. Held (five forms against four).
(c) The neutrinos alone can never hold 3q (no charge). Held.
(d) The left-handed charged leptons alone hold 3q with four pairs, the right-handed ones alone with four. FAILED:
    neither holds 3q or any multiple of it, alone.
(e) The quark doublets alone need six pairs or a few more. FAILED: fifteen, and no fewer.
No prediction was made for the halves with one sign (result 3) or for the count of the half-lights (five); the
predictions were made in the head before the probes, not written down first.

**Results.** All exact, whole numbers (fractions only in the weights).
1. The squares. F_K(r) is one number on each sort of r (table in the test). All ten add to 60 on every root.
   The left-handed charged leptons' and the neutrinos' squares differ on the lepton doublets (10 and 4), the quark
   doublets (4 and 6, by charge) and the twelve (0 and 10, by charge).
2. The ten forms are five independent ones; (3Q)^2 is among them. With the doublet whole: four, and (3Q)^2 is not
   among them. No one, two or three sorts do it; eight sets of four do, each with one set of weights, each with a
   sort taken away, each holding the charged left-handed leptons or the neutrinos:
   - right, left, neutrino, W: 3/2, 1/2, -1, 7/2
   - right, left, neutrino, ring: 4/5, 6/5, -3/10, -7/10
   - right, left, W, ring: 1/2, 3/2, -3/2, -1
   - right, neutrino, W, ring: 2, -3/2, 6, 1/2
   - left, neutrino, W, ring: 2, 1/2, -4, -3/2
   - left, neutrino, gluon, twelve: 3/4, -3/4, -1, 3/2
   - left, quark doublet, up-type right, ring: 3/2, -1/5, 2/5, -9/10
   - neutrino, up-type right, gluon, W: -3/2, 3/2, -5/2, 6
   The whole family of weights has five free numbers (ten sorts, five forms). The pairs of every sort push on
   some chargeless root, so no weights that are not negative exist.
3. Directions. The half of a sort with one sign adds to: -b (right-handed charged leptons, quark doublets, the
   twelve), 2b (down-type and up-type right-handed quarks), -b + 5u (left-handed charged leptons), -b - 5u
   (neutrinos), u (the W); b the day vector, u the W's root. The charge is 6q = -b + 3u. So
   10 (3q) = 4 (left-handed charged leptons) + 1 (neutrinos), every pair of the half-lights, none singled out;
   2 (3q) = (right-handed charged leptons) + 3 (W), which is ONE-064.
4. 3q as a whole combination of roots of one sort: the twelve and the quark doublets only. Least numbers of
   pairs: three of the twelve (the one way of run 2834, the least of all); four charged leptons (three left, one
   right); five half-lights (four charged, one neutrino; 100 ways, 70 with five different pairs, ten for each of
   ten neutrinos); fifteen quark doublets (six of charge -1/3, nine of +2/3: the only counts the charge, the
   links and the corners' total allow). Right-handed charged leptons with the W hold 6q, not 3q.
5. The target. Green: sets of pairs, each pair in one sense with a whole weight, push on every root by its charge
   and on nothing else (the four sets of 3 and 4). Expected failures: (i) one pair alone (no root lies along q);
   (ii) pairs without a sense, weights not negative.

Tests: 8 ok, 2 expected failures; 7 seconds.

**Slips.** The probes were run before the tests were written, and the module before the test file; the tests
were then seen red only with the module set aside (import fails), and one more time on a misnamed variable in the
test. A first probe pruned its search by the order of the frames and could have missed sums; the module's search
does not prune. Probe files in a shared scratch folder were overwritten by another run; they were redone in a
folder of their own.

**Limits.** "In one sense" is taken as given: nothing here says what gives a pair its sense (which half is at the
lower level is the natural candidate, not tested) or which set of pairs light is. The fifteen for the quark
doublets is a lower bound by four whole numbers and one set found; the sets were not counted. The eight sets of
four sorts are the least ones; larger sets were not listed. Sorts were not split further (the quark doublets by
charge, the ring by corner).
