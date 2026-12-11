# run 1904: how many of the four chi differ (patterns), E8 only

Continues run 1903 (copied: E8 roots, W_chi = s_chi c8, f_chi(alpha) = <alpha, b_chi> over 30 ticks, labels from run 1900's sources A and B, read only). Searched first: run 1903 lab notes; no earlier run sorts frames by pattern of the four chi.
Strict split: the four whole numbers per root are E8 only (one day of 30 ticks per chi). Everything below called at rest / light-like / time-like / space-like is the OBSERVER's reading of the four numbers: e2 = sum_{i<j} f_i f_j (four null links, mutual product -1); run 1903's convention: e2 > 0 time-like, e2 = 0 and not all zero light-like, e2 < 0 space-like, all four equal = at rest (at rest is also e2 > 0), all zero = nothing read.

## By hand (checked against the enumeration)
- (a,a,a,a): e2 = 6a^2 >= 0, at rest, own time only. Never light-like or space-like.
- (a,a,a,b): e2 = 3a(a+b) = 0 iff a = 0 or b = -a. Light-like possible. Time-like when a(a+b) > 0, space-like when a(a+b) < 0.
- (a,a,b,b): e2 = a^2 + 4ab + b^2; roots of x^2+4x+1 irrational, so zero only at a=b=0. Never light-like (checked 435 + 28680 choices: 0 light-like). With b = -a: e2 = -2a^2, always space-like.
- (a,a,b,c): e2 = a^2 + 2a(b+c) + bc. a=0: e2 = bc (light-like iff b or c is 0, which is the 3+1 case). a=1: (b+2)(c+2) = 3, e.g. (1,1,-3,-5): e2 = 1 - 16 + 15 = 0, a genuine 2+1+1 light-like tuple with no zero entry.
- (a,b,c,d): e2 = 0 is one quadric; whole solutions exist (the run: |f| <= 6 gives 24 tuples of type 3+1, 8 of type 2+1+1, 6 of four different, none of 2+2 or 4-same).
- Rank of the four numbers over the roots = rank of the distinct b vectors (f_chi = <alpha,b_chi>, roots span): at most the number of distinct chi, and less when chi and -chi are both fed (b -> -b).

## Predictions and results
1. Rank goes 1, 2, 2, 3, 4: HELD with one correction: chi and -chi are different chi but give proportional b, so a 3+1 with the single the opposite of the triple has rank 1 (30 of 870; it is then (a,a,a,-a): light-like for every root with a != 0, 212 roots, 28 all zero). Rank 2 for 4 different happens 165 of 27405, rank 3 for 6360, rank 4 for 20880 (class of 30).
2. Light-like needs 3+1: FAILED. 2+1+1 (mean 23 roots light-like of 240, max 126) and 4 different (mean 10.7, max 82) also have light-like roots; for 4 different and mutually perpendicular chi the mean is 3 roots (all 240). 4-same and 2+2 never. So: light-like is impossible only for 4-same and 2+2; 3+1 is the pattern with the largest light-like class (mean 60, up to 212, never fewer than 16 in the class of 30).
3. 2+2 never light-like: HELD.
4. Four different needed for extent in all three directions: HELD (rank 4 needs four different chi; 2+1+1 has rank at most 3). Reading rank as directions is the observer's side.

## Counts (class of 30 order-30 chi, all choices; all 240 in brackets: full for first three, 5000 sample for the others)
pattern | choices | rank | rest | light | time (not rest) | space
4 same | 30 | 1 | 212 | 0 | 0 | 0   (all 240: rest 212..232)
3+1 | 870 | 1-2 | 0..112 | 16..212 (mean 60) | mean 116 | 0..60 (mean 31)   [240: light 0..232, space 0..196]
2+2 | 435 | 1-2 | 0..112 | 0 | mean 116 | 2..212 (mean 90)
2+1+1 | 12180 | 2-3 | 0..66 | 0..126 (mean 23) | mean 102 | 6..240 (mean 110)
4 different | 27405 | 2-4 | 0..38 (mean 0.8) | 0..82 (mean 10.7) | mean 71 | 18..240 (mean 158)
4 different, mutual +1 | 300 | 4 | 12..38 | 2..8 | 174..192 | 18..34 (almost all time-like, little space-like)
4 different, mutual 0 (perpendicular) | none in the class of 30; in all 240 (3000 random draws) | 4 | 0..12 | 0..18 (mean 3) | mean 93 | 24..240 (mean 144)
No pattern except 4 same makes all roots time-like (or at rest); no choice of the other patterns has zero light-like and space-like roots in the class of 30 (in all 240, 60 choices of 3+1 and 270 of 2+2 have none of either: they are time-like/at rest/zero).

## Kinds (label readings A and B, from run 1900's labels; shares are the chance that a root of that kind is in the class)
- 3+1 light-like: a mix over all kinds. A: nu^c/singlet 0.34, Q and Qbar 0.31, gluon 0.28, dbar/d^c 0.27, L 0.22; the charged leptons ebar/e^c and X are least often light-like, most often space-like (0.21, 0.19) or at rest. B: matter(d) 0.30, leptoquark 0.29, matter(nu^c) 0.28, gluon 0.28, matter(nu) 0.26. Not the neutral gauge roots alone and not the neutrinos alone. Neutrino-like roots (A: Q=0 in L, Lbar, nu^c/singlet, 40 roots; B: matter(+-nu, +-nu^c), 16 roots) are light-like with chance 0.28 / 0.27 against 0.25 for all roots: a slight lean, not singled out. Mean |e2| of neutrino-like roots is about 0.8 times that of all roots in every pattern (A 19.7 vs 24.1, B 21.8 vs 24.1 in 3+1): these roots have smaller f, so a slight lean toward nearly light-like; nothing sharp. Prediction that some pattern singles out neutrinos: NOT found.
- 2+2: at rest: Q, Qbar, nu^c/singlet, gluon about 0.15 (kinds spread); space-like 0.38 to 0.45 for every kind (W highest 0.45).
- 4 different perpendicular (all 240): space-like for 0.6 of every kind (W 0.63, charged leptons 0.61, neutrinos 0.61), at rest about never. Bodies are not singled out by kind: 'space-like' is the common case.
- opposite pairs: 3+1 with the single opposite: 212 light-like, 28 zero; 2+2 with opposite pairs: 212 space-like, 28 zero.

## Dictionary: number of different chi in a frame -> observer's reading (reading, not result)
All four the same: own time only, always at rest (e2 = 6a^2, exact), rank 1. Three the same and one different: time plus one direction (a line), the one pattern with a large light-like class (exact: a=0 or b=-a; counts: mean 60 of 240 roots, up to 212 when the single is the opposite chi). Two and two: a line also, never light-like (exact: irrational roots), often space-like (mean 90). Two the same and two different: a plane; light-like possible (exact solutions exist, count mean 23). Four different: three directions, rank 4, mostly space-like (mean 158 of 240; for perpendicular chi mean 144), light-like rarely (3 to 11 of 240). So by our sorting: all the same is time, one different is the light pattern, two different (2+2) is a line without light and with space-like roots, four different is what takes up space in all three directions. The label kinds do not separate: light-like roots, space-like roots and at-rest roots are a mix of quarks, leptons and gauge roots in both readings.

## Slips and limits
Prediction 2 (light-like needs 3+1) failed. Class of 30 has no perpendicular four (0 of 27405), so perpendicular quadruples were drawn at random from all 240 (3000 draws, not all 1.97M). 2+1+1 and 4 different in all 240 are 5000-samples. Kind tables show the 12 highest kinds only. A label's kind comes from run 1900's source (lib_batch9); not rechecked. Neutrino-like set chosen by me (Q=0 and L/Lbar/nu^c in A; +-nu, +-nu^c in B).
