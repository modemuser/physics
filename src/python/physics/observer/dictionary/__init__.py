"""The dictionary: each name the observer gives with what the machine computes for it (13 Dec; one package since 18 Dec).

The machine (E8 and the tick) names nothing; the observer names what it sees, and the dictionary holds the names and
the numbers the machine computes for them, so a calculated data set stands beside the published one (the PDG's) and
can be compared entry by entry (tests/observer/test_one_dictionary.py). Two parts, by the kind of data:

    names    taken from outside: the fields' names on the roots' kinds, the hadrons' quark entries and Monte Carlo
             numbers, nuclei, atoms, the elements, the textbook's multiplets, the units, the carriers, the solids
    numbers  calculated: charges, baryon and lepton number, B - L, colour, hand, C, P, CP, the Cartan directions and the
             Weinberg angle, the families, a hadron's roots and quark content, an atom's electrons, a nucleus's
             machine output and spin, an ion, the roots of a body sent by name, the check of every name

Both are read through the package: dictionary.name(r), dictionary.charge(h). Importing it reads no setting and computes
nothing (the owner, 18 Dec: "a split inside the dictionary that just computes the numbers that you need lazily"): the
numbers import what they need when they are called, and read the settings there.
"""
from physics.observer.dictionary.names import *  # noqa: F401,F403
from physics.observer.dictionary.numbers import *  # noqa: F401,F403
from physics.observer.dictionary.numbers import _form  # noqa: F401  (E8's form on fractions, used by the tests)
