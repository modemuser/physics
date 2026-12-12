"""The article as code.

Every equation of notes/core/CORE-PAPER.md is a function, every number the paper quotes is a
test (src/python/physics/tests/test_paper.py), every blank of notes/core/BLANKS.md is a function that raises
NotImplementedError (src/python/physics/blanks.py).  Plain Python, numpy for small integer matrices, exact
integers and Fractions wherever the result is rational.  No tick runs above E9, no network.

The two lines of the paper:

    W = s_0 s_1 ... s_8                 (the nine reflections of E9, once each, acting on the 240 roots of E8)
    alpha + omega = 1,   u = omega - alpha = sin(theta) = tanh(phi)      (the hinge)

Everything else is these two lines read storey by storey: e8 (the roots), tick (the machine),
labels (what a root carries), hinge (counts to clock and ruler), spacetime (E10 and above),
frame (a body as four day sums on four links), gravity (clock and ruler as a field),
config (givens, put-ins, interpretations), screen (tick eigenspaces, Sigma/Lambda/D, nine-cells, two-way Pi5 split/lift, fibres, 5-fold quasicrystal),
info (Shannon entropy in bits, Jaynes max-entropy, gravity base layer, electric BitStream modes, exchange-rate consistency),
pipeline (Machine E8 -> BitStream -> Modem E9 -> View E12, CPT flips, ViewRecognizer), atom (NIST shells and BCC net atom),
hydrogen (minimal viable hydrogen top-down carry-down audit, proton colour singlets, and lens/tick scale ratios),
boltzmann (link-walk construction ensembles, Shannon/Jaynes weights, 4-coset modem audit, and 2p candidate constraints),
fk (Feynman-Kac atom on the four links, walk Green's function, Wick rotation, signed 2p vs u2, two-walker Helium),
thread (complex time U(z) = exp(-z H) across angle 0, half turn, and quarter turn),
manybody (discrete signed BCC CT-GFMC walkers for Helium exchange splittings and three-walker Lithium),
spin (small-m Dirac fine-structure limit via parity-reduced momentum-ball Krylov and C4y full-turn R^4 audit).
"""
