"""The blanks of the article (notes/core/BLANKS.md), one function each.  Every one raises NotImplementedError
with its id and text: this file is the work plan as code.  Fill a blank by replacing the raise with the function."""
from __future__ import annotations

BLANKS: dict[str, str] = {
    '0.1': 'the three forms (positive, degenerate, Lorentzian) on the plane of the step (1, u), as one Lean theorem.',
    'I.1': "The labels' dictionary (colour, weak isospin, hypercharge on the nodes) as a theorem; CRY-1506 states it.",
    'I.2': 'Lean for the Weyl group order of E5 (1920).',
    'I.3': 'A reading of E5 as a storey of its own.',
    'I.4': 'Lean for the order of E6 (51840).',
    'I.5': 'Lean for the order of E7 (2903040).',
    'I.6': 'Lean for the order of E8 (696729600).',
    'I.7': "Why the tick splits as a ring of nine and one flip, and which order of the nine is the machine's.",
    'I.8': 'Which turn of four, and the order of the generations along the ladder.',
    'I.9': 'Which square makes a frame: the latch or the turn of four.',
    'I.10': 'What a class of counts is for the observer (the clock rate $N = E/Q$).',
    'I.11': 'Which labelling of the roots the frame uses.',
    'I.12': 'The count that gives the Koide phase 2/9.',
    'I.13': 'The structure for the Koide phase.',
    'II.1': 'A theorem joining the sign of 9 − n to circle, line, hyperbola; whether sin θ = tanh φ follows from the continuation θ → iη.',
    'II.2': "Lean: the forms of E8, E9, E10 restricted to the step's plane.",
    'II.3': 'Lean file: the identities of the step (1, u).',
    'II.4': 'dτ = N dt for the tick count itself.',
    'II.5': 'Area over four.',
    'II.6': 'The squared amplitude as the observed frequency, from the counts.',
    'II.7': 'The mean square of the bit to the bound σ_xσ_p ≥ 1/2.',
    'II.8': 'A state selected by the counts (temperature).',
    'II.9': 'Heat per erased count, kT ln 2.',
    'II.10': 'That N = 1 at α = ω is light speed.',
    'III.1': 'Derivation of n = 12 (today the observation, CRY-540).',
    'III.2': 'The Lie algebra of the rank-12 relative and its charge and spin assignment.',
    'III.3': 'Amplitude and angle of the quark ladder.',
    'III.4': "what makes a set of roots one body: a rule for adding the frames of several roots that is the machine's own (run 1929 added them by hand: aligned and averaged readings differ for the d-type singlets and the neutron-like set).",
    'III.5': 'Light as one rendering on one link: which objects of the machine (run 1929).',
    'III.6': 'What the order of the nine factors is for the observer.',
    'III.7': 'Lean statement of the Weyl equation as the limit.',
    'III.8': "Taylor step from the ring's spread to the ordinary one (σ_xσ_p ≥ 1/2).",
    'III.9': 'Gauss with a charge and Ampère with a current.',
    'III.10': 'Derivation of clock and ruler from the map.',
    'III.11': "A wave law of the tower's own: two tensor polarisations at light's speed (a helicity-two carrier is on file, CRY-669).",
    'III.12': 'A singularity-free theorem.',
    'III.13': 'Thermal spectrum and S = A/4.',
    'III.14': 'Strict growth of a record, hence the arrow.',
    'III.15': 'The cold start.',
    'III.16': 'Heat death.',
    'III.17': 'A measured value for where "now" sits between α = ω.',
    'III.18': 'The sky as the oldest thing over the sphere.',
    'III.19': 'Lean theorem for the count three of colours.',
    'III.20': "The fourth generation's mass.",
    'III.21': 'Which count is α (and the strong coupling).',
    'III.22': 'The running with ln E.',
    'III.23': 'g of the electron.',
    'III.24': "The record for the bit's mean square (Heisenberg 1/2).",
    'III.25': 'Which count is the lepton ladder.',
    'III.26': 'Which amplification.',
    'III.27': 'Where 2/9 enters.',
    'III.28': 'Ladder per kind for quark masses.',
    'III.29': 'Quark masses projected.',
    'III.30': 'Counts for neutrinos, Higgs over its field, strong CP.',
    'III.31': 'Proton to electron as a bound state.',
    'III.32': "Which count for gravity's weakness, Λ, baryons to photons, dark to ordinary.",
    'III.33': 'Their projection.',
    'III.34': 'The 1/4 of entropy over area.',
    'III.35': 'Record for the choice among the six turns of four.',
    'III.36': 'Derivation of B at a limit sphere.',
    'III.37': 'A measured bound on the cube side from photon arrival times.',
    'G.1': "compose the joins in Lean: the radial harmonic u with the theorem that the metric built from the shares satisfies Einstein's vacuum equations (both exist; not combined). Cheap.",
    'G.2': 'the perihelion from the motion law itself, not from first integrals taken as a hypothesis. Cheap.',
    'G.3': "that u spreads from place to place as a harmonic function, from the model's own rule (Lean has the mean-value property and the 1/rho fall-off on one axis; the rest is computed).",
    'G.4': 'the reading of the two shares as a clock and a ruler: the structure under it (computed support only).',
    'G.5': 'nothing inside the sphere where the clock stops, as a theorem.',
    'G.6': 'many bodies; anything that changes in time (waves).',
    'G.7': 'three record titles say more than their theorems (CRY-086, CRY-085, CRY-083): reword the records.',
}


def list_blanks() -> list[tuple[str, str]]:
    """All blanks as (id, text), in the paper's order."""
    return list(BLANKS.items())


def blank_0_1() -> None:
    """0.1: the three forms (positive, degenerate, Lorentzian) on the plane of the step (1, u), as one Lean theorem."""
    raise NotImplementedError('0.1' + ": " + BLANKS['0.1'])


def blank_I_1() -> None:
    """I.1: The labels' dictionary (colour, weak isospin, hypercharge on the nodes) as a theorem; CRY-1506 states it."""
    raise NotImplementedError('I.1' + ": " + BLANKS['I.1'])


def blank_I_2() -> None:
    """I.2: Lean for the Weyl group order of E5 (1920)."""
    raise NotImplementedError('I.2' + ": " + BLANKS['I.2'])


def blank_I_3() -> None:
    """I.3: A reading of E5 as a storey of its own."""
    raise NotImplementedError('I.3' + ": " + BLANKS['I.3'])


def blank_I_4() -> None:
    """I.4: Lean for the order of E6 (51840)."""
    raise NotImplementedError('I.4' + ": " + BLANKS['I.4'])


def blank_I_5() -> None:
    """I.5: Lean for the order of E7 (2903040)."""
    raise NotImplementedError('I.5' + ": " + BLANKS['I.5'])


def blank_I_6() -> None:
    """I.6: Lean for the order of E8 (696729600)."""
    raise NotImplementedError('I.6' + ": " + BLANKS['I.6'])


def blank_I_7() -> None:
    """I.7: Why the tick splits as a ring of nine and one flip, and which order of the nine is the machine's."""
    raise NotImplementedError('I.7' + ": " + BLANKS['I.7'])


def blank_I_8() -> None:
    """I.8: Which turn of four, and the order of the generations along the ladder."""
    raise NotImplementedError('I.8' + ": " + BLANKS['I.8'])


def blank_I_9() -> None:
    """I.9: Which square makes a frame: the latch or the turn of four."""
    raise NotImplementedError('I.9' + ": " + BLANKS['I.9'])


def blank_I_10() -> None:
    """I.10: What a class of counts is for the observer (the clock rate $N = E/Q$)."""
    raise NotImplementedError('I.10' + ": " + BLANKS['I.10'])


def blank_I_11() -> None:
    """I.11: Which labelling of the roots the frame uses."""
    raise NotImplementedError('I.11' + ": " + BLANKS['I.11'])


def blank_I_12() -> None:
    """I.12: The count that gives the Koide phase 2/9."""
    raise NotImplementedError('I.12' + ": " + BLANKS['I.12'])


def blank_I_13() -> None:
    """I.13: The structure for the Koide phase."""
    raise NotImplementedError('I.13' + ": " + BLANKS['I.13'])


def blank_II_1() -> None:
    """II.1: A theorem joining the sign of 9 − n to circle, line, hyperbola; whether sin θ = tanh φ follows from the continuation θ → iη."""
    raise NotImplementedError('II.1' + ": " + BLANKS['II.1'])


def blank_II_2() -> None:
    """II.2: Lean: the forms of E8, E9, E10 restricted to the step's plane."""
    raise NotImplementedError('II.2' + ": " + BLANKS['II.2'])


def blank_II_3() -> None:
    """II.3: Lean file: the identities of the step (1, u)."""
    raise NotImplementedError('II.3' + ": " + BLANKS['II.3'])


def blank_II_4() -> None:
    """II.4: dτ = N dt for the tick count itself."""
    raise NotImplementedError('II.4' + ": " + BLANKS['II.4'])


def blank_II_5() -> None:
    """II.5: Area over four."""
    raise NotImplementedError('II.5' + ": " + BLANKS['II.5'])


def blank_II_6() -> None:
    """II.6: The squared amplitude as the observed frequency, from the counts."""
    raise NotImplementedError('II.6' + ": " + BLANKS['II.6'])


def blank_II_7() -> None:
    """II.7: The mean square of the bit to the bound σ_xσ_p ≥ 1/2."""
    raise NotImplementedError('II.7' + ": " + BLANKS['II.7'])


def blank_II_8() -> None:
    """II.8: A state selected by the counts (temperature)."""
    raise NotImplementedError('II.8' + ": " + BLANKS['II.8'])


def blank_II_9() -> None:
    """II.9: Heat per erased count, kT ln 2."""
    raise NotImplementedError('II.9' + ": " + BLANKS['II.9'])


def blank_II_10() -> None:
    """II.10: That N = 1 at α = ω is light speed."""
    raise NotImplementedError('II.10' + ": " + BLANKS['II.10'])


def blank_III_1() -> None:
    """III.1: Derivation of n = 12 (today the observation, CRY-540)."""
    raise NotImplementedError('III.1' + ": " + BLANKS['III.1'])


def blank_III_2() -> None:
    """III.2: The Lie algebra of the rank-12 relative and its charge and spin assignment."""
    raise NotImplementedError('III.2' + ": " + BLANKS['III.2'])


def blank_III_3() -> None:
    """III.3: Amplitude and angle of the quark ladder."""
    raise NotImplementedError('III.3' + ": " + BLANKS['III.3'])


def blank_III_4() -> None:
    """III.4: what makes a set of roots one body: a rule for adding the frames of several roots that is the machine's own (run 1929 added them by hand: aligned and averaged readings differ for the d-type singlets and the neutron-like set)."""
    raise NotImplementedError('III.4' + ": " + BLANKS['III.4'])


def blank_III_5() -> None:
    """III.5: Light as one rendering on one link: which objects of the machine (run 1929)."""
    raise NotImplementedError('III.5' + ": " + BLANKS['III.5'])


def blank_III_6() -> None:
    """III.6: What the order of the nine factors is for the observer."""
    raise NotImplementedError('III.6' + ": " + BLANKS['III.6'])


def blank_III_7() -> None:
    """III.7: Lean statement of the Weyl equation as the limit."""
    raise NotImplementedError('III.7' + ": " + BLANKS['III.7'])


def blank_III_8() -> None:
    """III.8: Taylor step from the ring's spread to the ordinary one (σ_xσ_p ≥ 1/2)."""
    raise NotImplementedError('III.8' + ": " + BLANKS['III.8'])


def blank_III_9() -> None:
    """III.9: Gauss with a charge and Ampère with a current."""
    raise NotImplementedError('III.9' + ": " + BLANKS['III.9'])


def blank_III_10() -> None:
    """III.10: Derivation of clock and ruler from the map."""
    raise NotImplementedError('III.10' + ": " + BLANKS['III.10'])


def blank_III_11() -> None:
    """III.11: A wave law of the tower's own: two tensor polarisations at light's speed (a helicity-two carrier is on file, CRY-669)."""
    raise NotImplementedError('III.11' + ": " + BLANKS['III.11'])


def blank_III_12() -> None:
    """III.12: A singularity-free theorem."""
    raise NotImplementedError('III.12' + ": " + BLANKS['III.12'])


def blank_III_13() -> None:
    """III.13: Thermal spectrum and S = A/4."""
    raise NotImplementedError('III.13' + ": " + BLANKS['III.13'])


def blank_III_14() -> None:
    """III.14: Strict growth of a record, hence the arrow."""
    raise NotImplementedError('III.14' + ": " + BLANKS['III.14'])


def blank_III_15() -> None:
    """III.15: The cold start."""
    raise NotImplementedError('III.15' + ": " + BLANKS['III.15'])


def blank_III_16() -> None:
    """III.16: Heat death."""
    raise NotImplementedError('III.16' + ": " + BLANKS['III.16'])


def blank_III_17() -> None:
    """III.17: A measured value for where "now" sits between α = ω."""
    raise NotImplementedError('III.17' + ": " + BLANKS['III.17'])


def blank_III_18() -> None:
    """III.18: The sky as the oldest thing over the sphere."""
    raise NotImplementedError('III.18' + ": " + BLANKS['III.18'])


def blank_III_19() -> None:
    """III.19: Lean theorem for the count three of colours."""
    raise NotImplementedError('III.19' + ": " + BLANKS['III.19'])


def blank_III_20() -> None:
    """III.20: The fourth generation's mass."""
    raise NotImplementedError('III.20' + ": " + BLANKS['III.20'])


def blank_III_21() -> None:
    """III.21: Which count is α (and the strong coupling)."""
    raise NotImplementedError('III.21' + ": " + BLANKS['III.21'])


def blank_III_22() -> None:
    """III.22: The running with ln E."""
    raise NotImplementedError('III.22' + ": " + BLANKS['III.22'])


def blank_III_23() -> None:
    """III.23: g of the electron."""
    raise NotImplementedError('III.23' + ": " + BLANKS['III.23'])


def blank_III_24() -> None:
    """III.24: The record for the bit's mean square (Heisenberg 1/2)."""
    raise NotImplementedError('III.24' + ": " + BLANKS['III.24'])


def blank_III_25() -> None:
    """III.25: Which count is the lepton ladder."""
    raise NotImplementedError('III.25' + ": " + BLANKS['III.25'])


def blank_III_26() -> None:
    """III.26: Which amplification."""
    raise NotImplementedError('III.26' + ": " + BLANKS['III.26'])


def blank_III_27() -> None:
    """III.27: Where 2/9 enters."""
    raise NotImplementedError('III.27' + ": " + BLANKS['III.27'])


def blank_III_28() -> None:
    """III.28: Ladder per kind for quark masses."""
    raise NotImplementedError('III.28' + ": " + BLANKS['III.28'])


def blank_III_29() -> None:
    """III.29: Quark masses projected."""
    raise NotImplementedError('III.29' + ": " + BLANKS['III.29'])


def blank_III_30() -> None:
    """III.30: Counts for neutrinos, Higgs over its field, strong CP."""
    raise NotImplementedError('III.30' + ": " + BLANKS['III.30'])


def blank_III_31() -> None:
    """III.31: Proton to electron as a bound state."""
    raise NotImplementedError('III.31' + ": " + BLANKS['III.31'])


def blank_III_32() -> None:
    """III.32: Which count for gravity's weakness, Λ, baryons to photons, dark to ordinary."""
    raise NotImplementedError('III.32' + ": " + BLANKS['III.32'])


def blank_III_33() -> None:
    """III.33: Their projection."""
    raise NotImplementedError('III.33' + ": " + BLANKS['III.33'])


def blank_III_34() -> None:
    """III.34: The 1/4 of entropy over area."""
    raise NotImplementedError('III.34' + ": " + BLANKS['III.34'])


def blank_III_35() -> None:
    """III.35: Record for the choice among the six turns of four."""
    raise NotImplementedError('III.35' + ": " + BLANKS['III.35'])


def blank_III_36() -> None:
    """III.36: Derivation of B at a limit sphere."""
    raise NotImplementedError('III.36' + ": " + BLANKS['III.36'])


def blank_III_37() -> None:
    """III.37: A measured bound on the cube side from photon arrival times."""
    raise NotImplementedError('III.37' + ": " + BLANKS['III.37'])


def blank_G_1() -> None:
    """G.1: compose the joins in Lean: the radial harmonic u with the theorem that the metric built from the shares satisfies Einstein's vacuum equations (both exist; not combined). Cheap."""
    raise NotImplementedError('G.1' + ": " + BLANKS['G.1'])


def blank_G_2() -> None:
    """G.2: the perihelion from the motion law itself, not from first integrals taken as a hypothesis. Cheap."""
    raise NotImplementedError('G.2' + ": " + BLANKS['G.2'])


def blank_G_3() -> None:
    """G.3: that u spreads from place to place as a harmonic function, from the model's own rule (Lean has the mean-value property and the 1/rho fall-off on one axis; the rest is computed)."""
    raise NotImplementedError('G.3' + ": " + BLANKS['G.3'])


def blank_G_4() -> None:
    """G.4: the reading of the two shares as a clock and a ruler: the structure under it (computed support only)."""
    raise NotImplementedError('G.4' + ": " + BLANKS['G.4'])


def blank_G_5() -> None:
    """G.5: nothing inside the sphere where the clock stops, as a theorem."""
    raise NotImplementedError('G.5' + ": " + BLANKS['G.5'])


def blank_G_6() -> None:
    """G.6: many bodies; anything that changes in time (waves)."""
    raise NotImplementedError('G.6' + ": " + BLANKS['G.6'])


def blank_G_7() -> None:
    """G.7: three record titles say more than their theorems (CRY-086, CRY-085, CRY-083): reword the records."""
    raise NotImplementedError('G.7' + ": " + BLANKS['G.7'])
