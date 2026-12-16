"""Nuclei: nucleons as E8's roots, where they sit, what pulls them, and every nuclide's binding.

From the bottom up:

    nucleus       Nucleus(Z, N): one object for a nucleus, every view of it (measured, chart, spin-isospin, few-body)
    measured      the measured bindings (IAEA ground states)
    census        the nucleus's objects in one E8 (five places, movers, changer, ten protons, ten neutrons, closed fours)
                  and light's transitions among them
    slots         where nucleons sit: the ten slots, pairs of the five places
    seesaws       the particles on the slots, each a root with its opposite; the tower of six that closes into SU(4)
    one_holon     what one holon holds: nucleon sets and quarks that bracket into one root
    day_split     a root's day split into its charge part, its neutrino part and the rest; how each spreads between holons
    force/        what pulls two nucleons: exchange (the signs of what two connected E8s exchange), day_product (the
                  product of their days, the pair's energy and channels)
    spin_isospin  Wigner's SU(4) ground states of A nucleons on the slots; the deuteron crystal
    few_body      a few nucleons walking on the raster: the light nuclei
    sweep         pin and sweep of the light nuclei
    chart         every nuclide's binding from helium-4 units: the chart of nuclides
    weizsaecker   Weizsaecker's five terms fitted to the same nuclides: a borrowed yardstick beside the chart
"""
from physics.observer.nuclei.nucleus import Nucleus  # noqa: F401  (the one object for a nucleus)
