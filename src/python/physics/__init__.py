"""The article as code.

Every equation of notes/core/CORE-PAPER.md is a function, every number the paper quotes is a
test (src/python/physics/tests/test_paper.py), every blank of notes/core/BLANKS.md is a function that raises
NotImplementedError (src/python/physics/observer/blanks.py).  Plain Python, numpy for small integer matrices, exact
integers and Fractions wherever the result is rational.  No tick runs above E9, no network.

The two lines of the paper:

    w = s_0 s_1 ... s_8                 (the nine reflections of E9, once each, acting on the 240 roots of E8)
    alpha + omega = 1,   u = omega - alpha = sin(theta) = tanh(phi)      (the modem's projection)

Everything else is these two lines read storey by storey, from what is counted to what is measured:
e8 (the roots) -> machine (the tick) -> particles (what a root carries, how roots meet) -> modem (modulation,
projection, screen, lens: E9) -> stack (bodies as frames) -> observer -> spacetime (E10 to E12, gravity) ->
quantum, light, matter, thermo (what is measured).  The tree is in README.md.
"""
