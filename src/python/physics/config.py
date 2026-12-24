"""Single settings file for every given quantity, put-in, interpretation, numerics, borrowed law, and found law across `physics`.

Each entry is a `Setting(name, value, meaning, kind, used_by, to_find="", found_by="")` where `kind` is one of:
  - 'given': external scale or exchange rate taken as input (e.g. eps = k T ln 2, heat per Shannon bit);
  - 'put in': numerical or structural physics choice not yet derived from E8 (e.g. mass_angle, reflection_order, strong_per_day);
  - 'interpretation': physical reading of mathematical objects (e.g. electron = -chi, entropic_constraint);
  - 'numerics': discretization / solver parameters (box size L, step dtau, Krylov dimension, level counts);
  - 'borrowed': textbook law or method the code uses but the structure has not yet given (carries `to_find`);
  - 'found': previously borrowed law now shown to come out of the structure (carries `found_by` test reference);
  - 'ansatz': a step chosen, not forced, that reaches a green target (carries `reaches` and `to_find`).

Modules read from `config.get(name)` rather than duplicating constants. Use `config.override(**kwargs)`
or `config.set(name, value)` to vary any entry and watch downstream calculations move.
A whole process can start under other string settings: PHYSICS_SET="name=value;name2=value2" in the environment,
read once at import (e.g. PHYSICS_SET="tick_element=eight reflections" runs a test module with E8's Coxeter element
as the tick); DEFAULTS stay as written.
Run `python -m physics.config --ledger` for counts by kind and the borrowed-law ledger.
"""
from __future__ import annotations

import argparse
import ast
import copy
import math
from contextlib import contextmanager
from dataclasses import dataclass
from fractions import Fraction
from typing import Any


class OfTurn(float):
    """A setting given as a fraction of the full turn (run 2598): the float is its value at the given turn, 2 pi, and
    get() reads it at the current turn, so config.override(turn=...) moves it with the turn. pi/4 is OfTurn(1/8)."""

    def __new__(cls, part: Fraction | int | str) -> "OfTurn":
        part = Fraction(part)
        self = super().__new__(cls, float(part) * (2 * math.pi))
        self.part = part
        return self

    def __getnewargs__(self) -> tuple[Fraction]:
        return (self.part,)

    def __repr__(self) -> str:
        return f"OfTurn({self.part})"

    def at(self, turn: float) -> float:
        """the value at the turn `turn`"""
        return float(self.part) * float(turn)


@dataclass
class Setting:
    name: str
    value: Any
    meaning: str
    kind: str  # 'given', 'put in', 'interpretation', 'numerics', 'borrowed', 'found', 'ansatz'
    used_by: tuple[str, ...]
    to_find: str = ""
    found_by: str = ""
    reaches: tuple[str, ...] = ()   # an ansatz's target tests: the targets its chosen step reaches
    alternatives: tuple[Any, ...] = ()   # explicit alternatives for fuzzable kinds (run 2785)


_VALID_KINDS = ("given", "put in", "interpretation", "numerics", "borrowed", "found", "ansatz")
# An ansatz (16 Dec): a step in code that reaches a target but was chosen, not forced (a lead that made it into code).
# Not a result; its value is the step's choice, `reaches` the targets it turns green, `to_find` what would pull it.


def _weyl_order_e5() -> int:
    """|W(E5)| from the package's E8 (orbit of omega_5 times |W(E4)|): the ansatz universe_combinations' value."""
    from physics.math import e8
    return e8.weyl_order(5)


def _codata(quantity: str) -> float:
    """a measured constant, read from CODATA 2022 (physics.data.codata): never typed here"""
    from physics.data import codata
    return codata.value(quantity)[0]


def _iaea(Z: int, N: int) -> float:
    """a measured binding (MeV), read from the IAEA table (physics.data.iaea): never typed here"""
    from physics.data import iaea
    return iaea.binding(Z, N)


def _iaea_table(Z: int, N: int) -> float:
    """a measured binding (MeV) at the rounding of the IAEA table the chart is compared with (ground_states())"""
    from physics.data import iaea
    return iaea.ground_states()[(Z, N)]


def _zeta(k: int) -> float:
    """Riemann's zeta(k), k >= 2 (scipy)"""
    from scipy.special import zeta
    return float(zeta(k))


def _two_loop_slope() -> float:
    """m^2 F1'(0) at two loops, units (alpha/pi)^2 (Barbieri, Mignaco and Remiddi 1972)"""
    z2, z3, ln2 = _zeta(2), _zeta(3), math.log(2)
    return -4819 / 5184 - 49 / 72 * z2 + 3 * z2 * ln2 - 3 / 4 * z3


def _two_loop_moment() -> float:
    """the anomalous moment at two loops, units (alpha/pi)^2 (Petermann 1957, Sommerfield 1957)"""
    z2, z3, ln2 = _zeta(2), _zeta(3), math.log(2)
    return 197 / 144 + z2 / 2 - 3 * z2 * ln2 + 3 / 4 * z3


def _make_defaults() -> dict[str, Setting]:
    entries = [
        Setting(
            name="eps",
            value=1.0,
            meaning="Observer-side energy per Shannon bit (unit only: eps = k T ln 2; observer local bit price scales with eps, whereas machine-side alpha, omega, N, phi, and T_stream are independent of eps)",
            kind="given",
            used_by=(
                "observer.matter.thermo.information.heat",
                "observer.matter.thermo.information.first_law",
                "observer.matter.thermo.information.maxent_at_eps",
                "observer.matter.thermo.information.joint_phase_entropy",
                "observer.matter.thermo.information.entropic_potential_on_kernel",
                "observer.matter.thermo.information.entropic_force_radial",
                "observer.matter.thermo.information.consistency_table",
                "observer.matter.thermo.information.local_eps",
                "observer.matter.thermo.information.base_layer_potential",
                "observer.matter.thermo.information.base_layer_statistics",
                "observer.atoms.on_the_net.net_atom",
                "observer.atoms.targets.score",
            ),
        ),
        Setting(
            name="k_B",
            value=1.0,
            meaning="Boltzmann constant in the observer's units, where temperature is named: with eps = k_B T ln 2 (the energy "
                    "per bit; the bit is the base unit, run 2769), the implied T = eps / (k_B ln 2); the machine and modem count "
                    "bits and need no k_B",
            kind="given",
            used_by=("observer.matter.thermo.information.implied_temperature", "observer.matter.thermo.information.heat"),
        ),
        Setting(
            name="turn",
            value=2 * math.pi,
            meaning="The full turn, the modem's unit (15 Dec): the counted day S^DAY = 1 read through the modem as e^(i turn) = 1, "
                    "each tick an angle turn/DAY; i is a quarter turn. One shared object: every 2 pi of the package is to read it",
            kind="given",
            used_by=("math.alphabet.turn",),
        ),
        Setting(
            name="mass_angle",
            value=OfTurn(Fraction(1, 8)),
            meaning="Walker mass angle m in cos(omega) = cos(m) cos(phi) on the BCC net: pi/4, an eighth of the turn (moves with it)",
            kind="put in",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.atoms.targets.score", "observer.light.fock.mass"),
            alternatives=(OfTurn(Fraction(1, 12)), OfTurn(Fraction(1, 6)), OfTurn(Fraction(1, 4))),
        ),
        Setting(
            name="a_B",
            value=4.0,
            meaning="Put-in Bohr radius in net links for kernel mode (gives g = pi / (tan(m) a_B))",
            kind="numerics",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.light.fock.coupling"),
            alternatives=(2.0, 6.0, 8.0),
        ),
        Setting(
            name="g",
            value=OfTurn(Fraction(1, 8)),
            meaning="Put-in attraction strength g (stands for alpha; equals pi / (tan(m) a_B) at defaults): pi/4, an eighth of the turn",
            kind="numerics",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw"),
            alternatives=(OfTurn(Fraction(1, 12)), OfTurn(Fraction(1, 6))),
        ),
        Setting(
            name="net_box_L",
            value=64,
            meaning="Periodic BCC box side L used by atom.net_atom and atom.score",
            kind="numerics",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.atoms.targets.score"),
            alternatives=(32, 48),
        ),
        Setting(
            name="net_levels_k",
            value=8,
            meaning="Default number of lowest bound levels returned by atom.net_atom",
            kind="numerics",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw"),
            alternatives=(4, 6, 12),
        ),
        Setting(
            name="net_potential",
            value="kernel",
            meaning="Potential switch in atom.net_atom: 'kernel' (-g K(r)), 'entropic' (-eps H(r)), 'gravity' (-H_e (eps_loc - eps), alias 'base_layer'), 'electric' (g_em Q1 Q2 K(r) from BitStream signs), or 'coulomb' (textbook -alpha/r put in)",
            kind="put in",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.atoms.on_the_net.net_atom_states", "observer.atoms.targets.score"),
            alternatives=("entropic", "gravity", "electric", "coulomb"),
        ),
        Setting(
            name="chronons_meeting",
            value="annihilate",
            meaning="The meeting, the only way back from space-time into the machine (modem.screen.chronons, run 2416): two chronons alone at one place; 'annihilate' (exact opposites leave together, the raster's light rule, CRY-1824) or 'fuse' (also two whose sum is a root of one wave become one, CRY-973) or 'reflect' (also, when exactly one elastic hand-over exists, the two exchange a root and stay the particles they were: light reflected off a body, modem.screen.reflect, run 2446; and opposites radiate as two lights, run 2448) or 'recoil' (opposites radiate; and when exactly one hand-over keeps both sides of the pair's seesaw, energy and momentum, it is applied: a recoil when it moves energy between the two, run 2449). (the old chronons of run 2411, retired 14 Dec, had only 'annihilate')",
            kind="put in",
            used_by=("modem.screen.chronons.Chronons",),
            alternatives=("fuse", "reflect", "recoil"),
        ),
        Setting(
            name="meeting_rules",
            value="put in",
            meaning="Which meetings the engines run (run 2731): 'put in' (the raster's mode its caller sets: True, 'light', 'fuse', 'pass', 'pass_both', 'fuse_both'; the chronons' chronons_meeting; the modem's merge of places at one point) or 'found' (runs 2725 to 2728: two bare opposite chronons alone at one place become the two lights of modem.screen.photon.meet, the W pair in opposite phase carrying the pair's root as polarisation, e = the raster's sign; two such lights meeting give the pair back; every other two pass; nothing ends and no places merge)",
            kind="put in",
            used_by=("modem.screen.raster.Raster", "modem.screen.chronons.Chronons", "modem.screen.places.Places"),
            alternatives=("found",),
        ),
        Setting(
            name="meeting_by_demodulation",
            value="off",
            meaning="The meeting read as demodulation (run 2781, modem.demodulation.meeting): where two chronons v1, v2 meet, the modem reads their joined day g(v1) + g(v2) = g(v1 + v2) back into sets of roots with that day and sets the machine's state to every one of them, each with the weight of its ordered assignments to the two chronons (the obvious or all: no outcome chosen). 'off' (the machine closed: nothing rewritten, the state after is the state before; the engines keep meeting_rules), 'energy kept' (sets of two roots: the forced energy <v, v> = 2 a root kept, 2k = 4) or 'any count' (sets of 0 to 3 roots: the day alone, which reads only the sum). The price: the number of roots out is not in the day; 'energy kept' takes it from the forced energy, a law used as a rule",
            kind="put in",
            used_by=("modem.demodulation.meeting",),
            to_find="What fixes the number of roots a joined day demodulates into (the day reads only the sum v1 + v2), and the weights of the outcomes (count weights give the two lights 1/120 of e- e+)",
            alternatives=("energy kept", "any count"),
        ),
        Setting(
            name="meeting_weights",
            value="count",
            meaning="How the demodulated outcomes of a meeting are weighted (run 2782, modem.demodulation.meeting.outcome_weights): 'count' (every ordered outcome of the pair state e(1) e+(2) + c e+(1) e(2) gets 1 + c, run 2781), 'day overlap' (two roots out (x, y): <g(x), g(e)> <g(y), g(-e)> + c (x <-> y), squared), 'carrier kept' (the count weight where every carrier's brightness |P_d .|^2, d = 1, 2, 3, 5, summed over the outcome is the pair's) or 'wave' (the zero day's outcomes are the root part of E8's weight-nought block of g (x) g; the bracket's two-body meeting exp(i theta Omega) moves the pair on it, the weight is the share averaged over its period, one day). The price: which reading weights an outcome is chosen; none reaches the two-light branching of one",
            kind="put in",
            used_by=("modem.demodulation.meeting",),
            to_find="The weights of a meeting's outcomes that give e- e+ at rest two lights with certainty, and the third light of the C-odd pair",
            alternatives=("day overlap", "carrier kept", "wave"),
        ),
        Setting(
            name="body_one_sign",
            value="day sums of one sign",
            meaning="Ansatz (run 2788, modem.body.one_sign): four chronons, one per frame, travel together as a body when their day sums share a sign (none opposite, at least two showing). Then m^2 = 2 sum f_i f_k > 0, so every body is time-like by algebra, and the dictionary's electron (3, 6, 0, 0), proton and neutron (-1, -1, -1, 0) are bodies. Chosen, not forced: demodulation's meeting (<a, b> <= 0, run 2786) gives 35.5 per cent time-like, the joining at the modem 36.4, 'not negative' 50.5, 'never meet' (all products +1) 66.5 and holds none of the three",
            kind="ansatz",
            used_by=("modem.body.one_sign",),
            reaches=("test_target_four_of_one_sign_are_time_like_bodies",),
            to_find="What in the machine or the modem makes chronons whose day sums share a sign travel together (a meeting rule whose bodies are exactly these), and why a chronon of day sum nought may join either",
            alternatives=("not negative", "never meet"),
        ),
        Setting(
            name="body_co_moving",
            value="own frames on one ray",
            meaning="Ansatz (run 2788, modem.body.co_moving): four chronons travel together as a body when their own frames, f(C4^i a) for i = 0..3 (modem.stack.frame), lie on one ray: one velocity read from four frames. Then their day sums share a sign, so all 7,752 such quadruples of distinct roots are time-like; but the dictionary's electron, proton and neutron are not such bodies. Chosen, not forced",
            kind="ansatz",
            used_by=("modem.body.co_moving",),
            reaches=("test_target_four_that_move_together_are_time_like",),
            to_find="Why a chronon's own frame (the turn of four) would decide which chronons travel together, and a co-moving reading that holds the named particles",
            alternatives=("day sums of one sign",),
        ),
        Setting(
            name="light_heading",
            value="null at E12, weight nought",
            meaning="Ansatz (run 2783, modem.stack.headings.light_content_norm): a light is a state of E12 = E8 + the four null links that is null in E12's form G12 = <A, A> + Q(p) with a null move p on the links, so its E8 part has <A, A> = 0: weight nought (a Cartan state, C-odd under the bracket's H -> -H), not the root +-u2. No root's period move is null in E12's form (under 't mod 4' +-u2 are spacelike), so the observer's T = 0 is not E12's null. With it the C selection and the counts of positronium's lights hold: para to two, ortho never to two and to three, never one",
            kind="ansatz",
            used_by=("modem.stack.headings.light_content_norm",),
            reaches=("test_target_para_goes_to_two_lights_with_headings",
                     "test_target_ortho_never_goes_to_two_lights_with_headings",
                     "test_target_ortho_goes_to_three_lights_with_headings"),
            to_find="Why the move on the links and the E8 part add in one form for a light (the full tick T_j keeps G12 but stretches; the modem's restricted tick keeps E8 beside null links that do not pair), and how a weight-nought state rides the day the demodulation reads",
            alternatives=("root u2",),
        ),
        Setting(
            name="coupling_per_light",
            value="one per light",
            meaning="Each light out of a meeting costs one coupling alpha (run 2783, modem.demodulation.meeting.rate_ratio): n lights weigh alpha^n times their phase space (QED's alpha^n, one vertex a photon). 'off': no coupling. The price: chosen, not forced; with phase space only it gives lambda_p/lambda_o about 1/(pi alpha), not 1135",
            kind="put in",
            used_by=("modem.demodulation.meeting",),
            to_find="Where a light's coupling comes from in the meeting (the reading point's 1/128 enters as a number), and the squared amplitudes (Pirenne's, Ore and Powell's) that carry the factor 9 pi^2 / (4 (pi^2 - 9)) = 25.5 the phase space lacks",
            alternatives=("off",),
        ),
        Setting(
            name="place_merge",
            value="for ever",
            meaning="What the modem does with two places at one point that the chronons' meeting leaves as they are (run 2750): 'for ever' (they become one place for ever, moving by the summed bit; one-way: run back, the merged place never parts, so T and CPT fail on it, ONE-448) or 'splits' (forced by the reversal, symmetric in the two: two places alone at a point become one, moving by the summed bit, each keeping its own track out of sight; the merged place splits back into the two when it is alone at its point and both tracks are there with it; three or more at a point pass). Fusion is the same map on the roots (machine.meetings), so 'splits' is fusion run both ways on E12's tick",
            kind="put in",
            used_by=("modem.screen.places.Places",),
            to_find="Why the merge of the package's runs is one-way: no structure of E8, the tick or the screen found that ends a meeting for ever",
            alternatives=("splits",),
        ),
        Setting(
            name="ring_place_set_aside",
            value=0,
            meaning="The ring place k0 the families leave out (convention C1, runs 2180, 2320; the dictionary since run 2736): family j is Q(j), u^c(j), e^c(j), d^c({j, k0}), L({j, k0}); the L roots on pairs without k0 are the Higgs doublets; reading A's generations are the places after k0 in the order the tick carries them (0 -> 1 -> 2 -> 3 -> 4). Every k0 gives the same counts; which one is a choice hidden in code until now",
            kind="interpretation",
            used_by=("observer.dictionary", "modem.coincidence._lepton", "modem.interaction.charges"),
            to_find="A structure of E8, the tick or the screen that singles out one place of the ring of five (none found: the tick turns the five places into each other)",
            alternatives=(1, 2, 3, 4),
        ),
        Setting(
            name="link_order",
            value="forward then mirror",
            meaning="Which of the four null links the modem lays tick t's bit on (modem.stack.links; the machine sends bits only, run 2435): 0 1 2 3 1 0 3 2, the forward order then its mirror (since run 2436; 't mod 4', as on the raster, run 2416, until then). Among all orders of period dividing 8, nothing faster than light forces every link to take as many even ticks as odd (else weak isospin reaches space and roots move faster than light), and no link preferred forces equal shares: then every lone root moves along time only, c_j = f a year. Which of the 576 such orders is still put in; over a year they agree (run 2435)",
            kind="put in",
            used_by=("modem.screen.places.Places", "modem.modem.Modem"),
            alternatives=("t mod 4", "shifted"),
        ),
        Setting(
            name="joins_keep",
            value="baryon count",
            meaning="What a join of two frames on the stack keeps beside the vector (E8's bracket: the sum is a root) and the half turn (two frames with a hand join only into a frame without one): 'baryon count' (run 2822) also keeps the count of frames on colour links, a third a frame (modem.stack.still_five.threes), as charge's conservation is assumed; it forbids exactly the 360 joins of one of the twelve X-like roots with two quarks or two antiquarks, so no nucleon collapses into a lepton's root. 'half turn': the two rules alone; 300 of 900 proton triples then collapse.",
            kind="put in",
            used_by=("observer.particles.hand_pairing.join_allowed",),
            to_find="What keeps a frame without a hand off a colour link (the twelve X-like roots are the only such roots), from the stack's own structure",
            alternatives=("half turn",),
        ),
        Setting(
            name="modem_placement",
            value="theta",
            meaning="How modem.modem.Modem.send places a body: `apart` steps from the origin along the first link n_0 (run 2416; along theta in the walk in E8, run 2413)",
            kind="put in",
            used_by=("modem.modem.Modem",),
            alternatives=("zero", "link_0"),
        ),
        Setting(
            name="lens_plane",
            value="E12 boost plane on the screen",
            meaning="The plane in which an observer's depth y boosts the screen (observer.screen_boost): the projections onto the four null links of E_12's Coxeter boost plane (observer.boost_plane(12), nodes in order 0..11; run 2303), both time-like there; run 2414",
            kind="put in",
            used_by=("observer.Observer",),
            alternatives=("E8 Coxeter plane", "first two links"),
        ),
        Setting(
            name="alpha_em",
            value=1.0 / _codata("inverse fine-structure constant"),
            meaning="Put-in fine-structure constant alpha (1/137.036); scale is ratios only, observer ruler is a_B",
            kind="given",
            used_by=("observer.light.coupling.alpha_guide", "observer.atoms.hydrogen.MinimalAtom", "observer.atoms.hydrogen.scale_ratio_audit", "observer.atoms.field.hartree_fock.light_speed"),
        ),
        Setting(
            name="mass_ratio_mp_me",
            value=_codata("proton-electron mass ratio"),
            meaning="Proton-to-electron mass ratio m_p/m_e, measured (1836.15267343). In the machine the proton and the electron are mirror roots of equal weight, ratio 1 (ONE-178); the 1836 is binding, a scale reached by running through the modem, not yet derived. 6 pi^5 (Lenz 1951, 1.9e-5 off) withdrawn as a count match with no structure (ONE-171). Reduced mass factor mu/m_e = 1 / (1 + m_e/m_p)",
            kind="given",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_states", "observer.atoms.hydrogen.MinimalAtom", "observer.atoms.hydrogen.scale_ratio_audit"),
        ),
        Setting(
            name="coulomb_attraction",
            value={
                "form": "-alpha / r",
                "ruler": "a_B",
                "reduced_mass": True,
                "source": "the strength alpha_em put in; the 1/r shape is found (law_coulomb_1_over_r)",
            },
            meaning="Switch: the atom on the net with the reduced mass; the 1/r shape is the walk's own kernel (found, law_coulomb_1_over_r), its strength alpha_em and the ruler a_B put in",
            kind="put in",
            used_by=("observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.atoms.on_the_net.net_atom_states", "observer.atoms.on_the_net.net_hamiltonian", "observer.atoms.hydrogen.MinimalAtom"),
            alternatives=(
                {"form": "-alpha / r", "ruler": "a_B", "reduced_mass": False, "source": "no reduced mass"},
            ),
        ),
        Setting(
            name="electric_coupling",
            value=OfTurn(Fraction(1, 8)),
            meaning="Put-in electromagnetic coupling g_em for signed BitStream electric potential V_em(r) = g_em * Q1 * Q2 * K(r) (charge sign Q1*Q2 comes from BitStream signs; strength is put in)",
            kind="numerics",
            used_by=("observer.matter.thermo.information.electric_potential", "observer.atoms.on_the_net.net_atom", "observer.atoms.on_the_net.net_atom_raw", "observer.atoms.targets.score",
                     "observer.atoms.on_the_net.electric_bohr_length"),
            alternatives=(OfTurn(Fraction(1, 12)), OfTurn(Fraction(1, 4))),
        ),
        Setting(
            name="shell_drop",
            value=0.5,
            meaning="Fractional ionization-energy drop threshold defining closed shells in atom.closed_shells",
            kind="numerics",
            used_by=("data.nist.closed_shells",),
            alternatives=(0.25, 0.75),
        ),
        Setting(
            name="reflection_order",
            value=(4, 2, 3, 5, 1, 6, 7, 8, 0),
            meaning="The order of the nine reflections of affine E8 in the tick, w = s_(o_9) ... s_(o_1): out from the "
                    "hub, node 4 (the one node of E9's tree with three joins) first, the closing node 0 last. One of 256 "
                    "orders, all conjugate in E8's Weyl group (CRY-258): every count, ring and bit histogram is the same in "
                    "all; the order fixes the day vector b and so which roots carry which names (runs 2775, 2776). Kept "
                    "as chosen (16 Dec: 'note it as a put in')",
            kind="put in",
            used_by=(
                "machine.tick.order_in_use",
                "modem.screen.tick_powers",
                "modem.screen.five_chi",
                "modem.screen.nine_cells",
                "modem.screen.pi5_matrix",
                "modem.screen.cut_and_project",
            ),
            alternatives=((0, 1, 2, 3, 4, 5, 6, 7, 8), (8, 7, 6, 5, 4, 3, 2, 1, 0), (0, 8, 7, 6, 1, 5, 3, 2, 4)),
        ),
        Setting(
            name="phase_window_radius_sq",
            value=2,
            meaning="Squared E8 norm bound for the unknown-phase fibre window",
            kind="numerics",
            used_by=("modem.screen.phase_window_bits", "observer.matter.thermo.information.phase_bits"),
            alternatives=(1, 4),
        ),
        Setting(
            name="cut_and_project_window",
            value=1.0,
            meaning="6D perpendicular window radius R_perp in screen.cut_and_project",
            kind="numerics",
            used_by=("modem.screen.cut_and_project",),
            alternatives=(0.5, 2.0),
        ),
        Setting(
            name="cut_and_project_radius",
            value=6.0,
            meaning="2D screen radius R_scr in screen.cut_and_project",
            kind="numerics",
            used_by=("modem.screen.cut_and_project",),
            alternatives=(4.0, 8.0),
        ),
        Setting(
            name="alpha_reading",
            value="modem at M_Z",
            meaning="The holon's 1/128 at the hinge is the coupling the modem reads: each charged pair lighter than the scale "
                    "screens by its charge squared times its Mercator distance ln(mu^2/m^2), no process constant (MS-bar), "
                    "the W counted, read at the Z mass (run 2538)",
            kind="interpretation",
            used_by=("modem.translation.screening.inverse_alpha_at_zero_read_by_the_modem",),
            alternatives=("at zero", "at M_W", "at m_e"),
        ),
        Setting(
            name="lamb_form_factor_slope",
            value=Fraction(11, 24),
            meaning="Put in (run 2467, 2703): the electron meeting its own light, the part of Bethe's bracket beyond the "
                    "logarithm on an s level: the slope of the electron's charge form factor read with the infrared "
                    "logarithm split at the bound energies (QED, Bethe 1947 and Kroll-Lamb 1949); 11/24",
            kind="borrowed",
            to_find="the slope 11/24 of the electron's charge form factor from the electron meeting its own light in the package (Bethe 1947, Kroll and Lamb 1949 borrowed)",
            used_by=("observer.atoms.lamb.lamb_shift", "observer.atoms.lamb.lamb_shift_s"),
        ),
        Setting(
            name="lamb_anomalous_moment",
            value=Fraction(3, 8),
            meaning="Put in (run 2467, 2703): the electron's anomalous moment alpha/2 pi on the Lamb shift, 3/(8 kappa "
                    "(2l + 1)) of Bethe's bracket with a minus sign (kappa Dirac's: -(l + 1) at j = l + 1/2, l at "
                    "j = l - 1/2; +3/8 on s levels); 3/8",
            kind="borrowed",
            to_find="the electron's anomalous moment alpha/2 pi on the Lamb shift from the package (Schwinger's a_e borrowed)",
            used_by=("observer.atoms.lamb.lamb_shift", "observer.atoms.lamb.lamb_shift_s"),
        ),
        Setting(
            name="lamb_next_order",
            value=4 * (1 + Fraction(11, 128) - math.log(2) / 2) + float(Fraction(5, 48)),
            meaning="Put in (run 2703): the Lamb shift's next order on an s level, alpha (Z alpha)^5 m/n^3 times "
                    "4(1 + 11/128 - ln2/2) (the electron's own light: Karplus, Klein and Schwinger 1951; Baranger, "
                    "Bethe and Feynman 1953) + 5/48 (the screening pairs: Baranger, Dyson and Salpeter 1952); 57 MHz at "
                    "hydrogen's 1s",
            kind="borrowed",
            to_find="the Lamb shift's next order on an s level from the package (Karplus, Klein and Schwinger 1951; Baranger, Bethe and Feynman 1953; Baranger, Dyson and Salpeter 1952 borrowed)",
            used_by=("observer.atoms.lamb.next_order",),
        ),
        Setting(
            name="law_two_body_recoil",
            value="E = mu (f - 1) - mu^2 (f - 1)^2 / (2 (m + M))",
            meaning="Borrowed (run 2703; Barker and Glover 1955): two bodies bound by Dirac's levels f = sech y carry "
                    "beyond the reduced mass a recoil of order (Z alpha)^4 m^2/M, 23.8 MHz at hydrogen's 1s",
            kind="borrowed",
            used_by=("observer.atoms.lamb.recoil",),
            to_find="the recoil from the two-body walk (observer.atoms.recoil finds the reduced mass; the next term is the "
                    "same walk's relativistic part)",
        ),
        Setting(
            name="law_nucleus_recoil",
            value={"factor": Fraction(1, 2), "on_s": {"proton": 0, "deuteron": 1}},
            meaning="Borrowed (run 2709; CODATA 2022, Mohr, Newell, Taylor, Tiesinga, Rev. Mod. Phys. 97, 025002 (2025), eqs. "
                    "(30), (31)): beyond Barker and Glover a level carries c/(kappa (2l + 1)) (Z alpha)^4 m_r^3/(2 n^3 m_N^2), "
                    "c = 1 - d_l0 for the proton (spin one half), c = 1 on every l for the deuteron (spin one); "
                    "hydrogen's 2P1/2 +2.16 kHz, 2P3/2 -1.08 kHz; deuterium's 1S -13.0 kHz",
            kind="borrowed",
            used_by=("observer.atoms.lamb_orders.nucleus_recoil",),
            to_find="the two-body walk's recoil at (Z alpha)^4 m^2/M beyond Barker and Glover, with the nucleus's spin",
        ),
        Setting(
            name="law_deuteron_polarizability",
            value={"kHz": Fraction(-2178, 100)},
            meaning="Borrowed (run 2709; CODATA 2022 eqs. (53), (55), in the parametrization of Yerokhin et al. 2019): the "
                    "deuteron's two-photon polarizability on deuterium's s levels, E_pol/h = -21.78(22) d_l0/n^3 kHz",
            kind="borrowed",
            used_by=("observer.atoms.lamb_orders.polarizability",),
            to_find="the deuteron's polarizability from the package's deuteron (nuclei), read at the electron's s levels",
        ),
        Setting(
            name="lamb_two_loop_kallen_sabry",
            value=Fraction(-82, 81),
            meaning="Put in (run 2704): the screening pairs at two loops on an s level, -82/81 of the two-loop bracket "
                    "B40 (Kallen and Sabry 1955; CODATA 2010 eq. 54)",
            kind="borrowed",
            to_find="the screening pairs at two loops, -82/81 of B40, from the modem's screening (Kallen and Sabry 1955 borrowed)",
            used_by=("observer.atoms.lamb_orders.b40",),
        ),
        Setting(
            name="lamb_two_loop_slope",
            value=_two_loop_slope(),
            meaning="Put in (run 2704): the slope of the electron's charge form factor at two loops, m^2 F1'(0) in units "
                    "of (alpha/pi)^2: -4819/5184 - (49/72) zeta(2) + 3 zeta(2) ln2 - (3/4) zeta(3) (Barbieri, Mignaco "
                    "and Remiddi 1972); 4 times it in B40 on s levels",
            kind="borrowed",
            to_find="the two-loop slope of the charge form factor from the package (Barbieri, Mignaco and Remiddi 1972 borrowed)",
            used_by=("observer.atoms.lamb_orders.b40",),
        ),
        Setting(
            name="lamb_two_loop_moment",
            value=_two_loop_moment(),
            meaning="Put in (run 2704): the electron's anomalous moment at two loops in units of (alpha/pi)^2: "
                    "197/144 + zeta(2)/2 - 3 zeta(2) ln2 + (3/4) zeta(3) (Petermann 1957, Sommerfield 1957); "
                    "-a2/(kappa (2l + 1)) of B40 on every level",
            kind="borrowed",
            to_find="the two-loop anomalous moment from the package (Petermann 1957, Sommerfield 1957 borrowed)",
            used_by=("observer.atoms.lamb_orders.b40",),
        ),
        Setting(
            name="hydrogen_scale",
            value="alpha and m_e",
            meaning="Put in (run 2704): the scale of hydrogen's levels in the Lamb-shifted rows. 'alpha and m_e' (the "
                    "default): alpha^2 m_e/2 from the measured alpha and the PDG's m_e. 'Rydberg constant': CODATA's "
                    "R_inf read as one measured input for the overall scale (alpha still enters the corrections); "
                    "partly circular against NIST's hydrogen table, since CODATA fits R_inf chiefly from hydrogen and "
                    "deuterium spectroscopy",
            kind="given",
            used_by=("observer.atoms.lamb.rydberg_scale",),
        ),
        Setting(
            name="law_one_loop_binding",
            value={
                "A62_s": -1,
                "A61_s": (Fraction(28, 3), Fraction(-601, 180), Fraction(-77, 45)),   # x ln2, constant, x 1/n^2
                "A61_p": (Fraction(2, 15), Fraction(1, 3)),                            # (1 - 1/n^2)(2/15 + d_j1/2 /3)
                "A61_l": (96, -32),                                                    # (96 n^2 - 32 l(l + 1))/(...)
                "G_SE": {(0, 1): {1: -30.290240, 2: -31.185150, 3: -31.04770, 4: -30.9120, 6: -30.711, 8: -30.606},
                         (1, 1): {2: -0.97350, 4: -1.1640}, (1, 3): {2: -0.48650, 4: -0.6090}},
                "V61_s": Fraction(-2, 15),
                "G_VP": {(0, 1): {1: -0.618724, 2: -0.808872, 3: -0.814530, 4: -0.806579, 6: -0.791450,
                                  8: -0.781197},
                         (1, 1): {2: -0.064006, 4: -0.080007}, (1, 3): {2: -0.014132, 4: -0.017666}},
                "wichmann_kroll_s": (Fraction(19, 45), Fraction(-1, 27)),               # 19/45 - pi^2/27
            },
            meaning="Borrowed (run 2704; CODATA 2010, Mohr, Taylor and Newell, Rev. Mod. Phys. 84, 1527, eqs. 37-49, "
                    "Tables VI and VIII): the one-loop Lamb shift at alpha (Z alpha)^6, the electron's own light "
                    "A62 L^2 + A61 L + G_SE and the screening pairs V61 L + G_VP + Wichmann-Kroll; keys (l, 2j), n",
            kind="borrowed",
            used_by=("observer.atoms.lamb_orders.one_loop_six", "observer.atoms.lamb_orders.a61"),
            to_find="the electron meeting its own light beyond the leading order, from the walk with its light "
                    "(Bethe's logarithm is computed already; G_SE is the all-order remainder)",
        ),
        Setting(
            name="law_two_loop_binding",
            value={
                "B50_s": -21.55447,
                "B63_s": Fraction(-8, 27),
                "B62_s": (Fraction(16, 9), Fraction(71, 60)),   # (16/9)[71/60 - ln2 + H_(n-1) - ln n - 1/n + 1/(4n^2)]
                "B61_s": {1: 48.95859024, 2: 41.06216431, 3: 38.904222, 4: 37.909514, 6: 36.963391, 8: 36.504940},
                "B60_s": {1: -81.3, 2: -66.2, 3: -63.0, 4: -61.3, 6: -59.3, 8: -58.3},
            },
            meaning="Borrowed (run 2704; CODATA 2010 eqs. 52-63, Tables IX and X): the two-loop Lamb shift beyond B40 on "
                    "s levels, B50 (Z alpha) + (Z alpha)^2 (B63 L^3 + B62 L^2 + B61 L + B60); 0.30 MHz at 1s from B50",
            kind="borrowed",
            used_by=("observer.atoms.lamb_orders.two_loop",),
            to_find="the electron's two meetings with its own light, bound (the two-loop binding corrections)",
        ),
        Setting(
            name="law_salpeter_recoil",
            value={
                "bracket": (Fraction(1, 3), Fraction(-8, 3), Fraction(-1, 9), Fraction(-7, 3)),  # log, ln k0, 1, a_n
                "D60_s": Fraction(-7, 2),                                                        # 4 ln2 - 7/2
                "radiative": (Fraction(35, 36), Fraction(-448, 27), Fraction(2, 3)),
            },
            meaning="Borrowed (run 2704; Salpeter 1952, CODATA 2010 eqs. 28-33 and 79): the recoil at (Z alpha)^5 m^2/M "
                    "[(1/3) d_l0 ln (Z alpha)^-2 - (8/3) ln k0 - (1/9) d_l0 - (7/3) a_n - ...], its next order D60 "
                    "(Z alpha)^6 m^2/M, and the radiative recoil alpha (Z alpha)^5 m^2/M [6 zeta(3) - 2 pi^2 ln2 + "
                    "35 pi^2/36 - 448/27 + (2/3) pi Z alpha L^2]; 2.41 MHz at hydrogen's 1s",
            kind="borrowed",
            used_by=("observer.atoms.lamb_orders.salpeter", "observer.atoms.lamb_orders.recoil_six", "observer.atoms.lamb_orders.radiative_recoil"),
            to_find="the two-body walk's recoil beyond Barker and Glover (the proton's own walk exchanging light)",
        ),
        Setting(
            name="scoreboard_close",
            value=1e-3,
            meaning="The scoreboard's 'close' (physics.observer.scoreboard, 15 Dec): a value of the package outside the measured "
                    "error but within this relative deviation of the measured value. One part in a thousand, proposed: "
                    "past the one-loop room of the couplings read at the hinge, short of the per cent a tree-level law "
                    "leaves; a reading of 'nearly there', not physics. Every other class is set by the measurement alone",
            kind="interpretation",
            used_by=("observer.scoreboard.classify",),
            alternatives=(1e-4, 1e-2),
        ),
        Setting(
            name="spin_screening_law",
            value=(Fraction(1, 3), Fraction(1, 12)),
            meaning="One-loop screening of a U(1) generator G by a field of spin s: c(s) = -(-1)^(2s) ((2s)^2 - 1/3) Tr G^2 "
                    "(the paramagnetic (2s)^2 against the diamagnetic 1/3, the first value), per Weyl fermion, complex scalar "
                    "or gauge root; a heavy vector decoupled leaves the matching (1/12) Tr G^2 (the second value)",
            kind="borrowed",
            used_by=("modem.translation.screening.spin_weight", "observer.particles.quark_angle.strong_b0"),
            to_find="the spin's 4 and the orbit's 1/3 from the walk with two chiralities on the net",
        ),
        Setting(
            name="alpha_one_loop_budget",
            value=0.03,
            meaning="The one-loop tolerance on 1/alpha(0) from the hinge: the leptons' higher loops (0.011), the hadrons at "
                    "one place (0.015), QCD on the quarks' conversion (0.02) (runs 2538, 2544)",
            kind="numerics",
            used_by=("observer.particles.goldstones.alpha_zero_room",),
            alternatives=(0.01, 0.05),
        ),
        Setting(
            name="one_loop_running",
            value="d(1/alpha_i)/d ln mu = -b_i/(2 pi)",
            meaning="A gauge coupling runs at one loop, straight on the modem's Mercator, with the slope b_i counted on the roots",
            kind="borrowed",
            used_by=("modem.translation.unification.meeting", "observer.particles.quark_angle.inverse_alpha_s",
                     "observer.particles.quark_colour.masses_at"),
            to_find="the running from the walk's own screening on the net",
        ),
        Setting(
            name="quark_mass_running",
            value="m(mu_2)/m(mu_1) = (alpha_s(mu_2)/alpha_s(mu_1))^(gamma0/(2 b0)), gamma0 = 6 C_F",
            meaning="A quark's MS-bar mass runs at one loop with the mass anomalous dimension gamma0 = 6 C_F, the same for "
                    "every flavour (runs 2570, 2579)",
            kind="borrowed",
            used_by=("observer.particles.quark_angle.mass_exponent_numerator", "observer.particles.quark_angle.run_mass",
                     "observer.particles.quark_colour.masses_at", "observer.particles.quark_colour.one_loop_spread"),
            to_find="the mass's anomalous dimension from the walk with colour on the net: the gluon cloud a quark's "
                    "mass carries, counted on the roots",
        ),
        Setting(
            name="pole_mass_step",
            value="m(m) = M/(1 + C_F alpha_s(M)/pi)",
            meaning="A quark's pole mass M and its MS-bar mass at itself differ at one loop by the gluon's self-energy "
                    "(runs 2570, 2579: the top's direct mass taken as its pole mass; c and b taken to their pole masses)",
            kind="borrowed",
            used_by=("observer.particles.quark_angle.common_scale_masses", "observer.particles.quark_colour.own_masses",
                     "observer.particles.quark_colour.pole_masses"),
            to_find="the step between the mass the machine sets and the mass the screen measures, on the modem",
        ),
        Setting(
            name="strong_reading",
            value="m_Z",
            meaning="The package's alpha_s = strong_per_day/day is the coupling at the Z mass, where alpha_reading reads the "
                    "hinge's 1/128 (runs 2570, 2579); where the package reads alpha_s is open (ONE-180)",
            kind="interpretation",
            used_by=("observer.particles.quark_colour.strong_anchor",),
            alternatives=("m_W", "2 m_t"),
        ),
        Setting(
            name="proton_lifetime_dim6",
            value="tau ~ M_X^4 / (alpha_X^2 m_p^5)",
            meaning="The proton's lifetime from one X exchange (dimension six), order of magnitude",
            kind="borrowed",
            used_by=("modem.translation.unification.proton_lifetime_years",),
            to_find="the quark-lepton vertex on the roots and its rate (CRY-460, ONE-216)",
        ),
        Setting(
            name="textbook_law_groups",
            value="the constants in each law's dimensionless groups, as the textbooks write the law",
            meaning="Which of hbar, G, k_B (c = 1) each named law carries, with which exponents and coefficient (run 2545)",
            kind="borrowed",
            used_by=("math.cube.LAWS", "observer.sheets.views_sheet.NO_C"),
            to_find="each law's groups from the package's own derivation of the law",
        ),
        Setting(
            name="family_root_table",
            value="events",
            meaning="The families' sqrt-mass table is the sum of the three events of two round the family cycle (the event "
                    "of two, an involution, at each pair of the cycle; CRY-664), equal to the triangle's centre-and-arm table "
                    "|x| 1 + |lambda| (u P + conj(u) P^-1) (run 2609, ONE-412). Of the triangle's tables only this one has Q = 2/3; "
                    "its Gram tables give 1/2 and 5/9. 'centre_and_arm' builds the same table from the lengths",
            kind="interpretation",
            used_by=("observer.particles.koide_table.table",),
            alternatives=("centre_and_arm", "gram"),
        ),
        Setting(
            name="body_reads_own_field",
            value=False,
            meaning="A body does not read its own excess: of two bodies each rides the other's (CRY-2069; at first "
                    "post-Newtonian order GR's regularisation says the same, Infeld; Blanchet 2014). True: the excess at "
                    "the body diverges and observer.spacetime.two_bodies computes nothing",
            kind="ansatz",
            reaches=("test_eih_acceleration_in_any_direction", "test_eih_coefficients_one_by_one"),
            to_find="why a body does not read its own excess from the structure (the self part dropped by the meeting, not by GR's regularisation put in)",
            used_by=("observer.spacetime.two_bodies.acceleration", "observer.spacetime.two_bodies.family_coefficients"),
            alternatives=(True,),
        ),
        Setting(
            name="moving_source_reading",
            value="boosted rest field",
            meaning="How a moving source's excess is read (CRY-2069): 'boosted rest field', its rest excess seen boosted "
                    "((k, lam, mu) = (4, 4, 1)); or 'doppler links', weights D^k of the Doppler factor on E12's eight null "
                    "links, growing with the arrivals, read at the retarded place, k = 4 forced by a conserved momentum. "
                    "Both give the EIH law with the source factor 1 - 2u",
            kind="ansatz",
            reaches=("test_eih_acceleration_in_any_direction", "test_eih_coefficients_one_by_one"),
            to_find="which reading of a moving source the modem forces: both readings give EIH at first post-Newtonian order, so the order beyond (or a structure of the modem) must choose",
            used_by=("observer.spacetime.two_bodies.reading", "observer.spacetime.two_bodies.acceleration",
                     "observer.spacetime.two_bodies.forced_source_factor"),
            alternatives=("doppler links", "static rest field"),
        ),
        Setting(
            name="family_phase_unit",
            value="radian",
            meaning="The families' phase sigma_e sigma_o (the side product, hand_pairing) is read as an angle in "
                    "radians, not as a part of the turn: with it the leptons' table gives m_mu/m_e and m_tau/m_mu within "
                    "1e-4 (run 2609, ONE-412). 'turn' reads the same sigma_e sigma_o as sigma_e sigma_o turns",
            kind="interpretation",
            used_by=("observer.particles.koide_table.table",),
            alternatives=("turn",),
        ),
        Setting(
            name="label_reading",
            value="A",
            meaning="Root labelling reading: 'A' only (physics.math.kind, the tick's frame); the old labels' 'B' is removed. "
                    "The labels, which nodes and slabs are which forces and carriers, are CRY-027",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.particle_phases",),
            alternatives=("B",),
        ),
        Setting(
            name="electron_screen",
            value={
                "kind": "ebar",
                "chi_sign": -1,
                "m": (1, 1, 1, 0),
                "axis": "lepton",
                "causal": "time-like",
                "norm": -6,
                "charge": -1,
            },
            meaning="Electron interpretation on the screen: -chi (ebar), time-like norm -6 on the lepton axis (run 2255)",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.particle_phases", "observer.matter.thermo.information.joint_phase_entropy"),
            alternatives=(
                {"kind": "ebar", "chi_sign": 1, "m": (0, 0, 0, 0), "axis": "lepton", "causal": "time-like", "norm": -6, "charge": -1},
            ),
        ),
        Setting(
            name="proton_screen",
            value={
                "kinds": ("ubar(u)", "ubar(u)", "dbar"),
                "m": (-1, -1, -1, 0),
                "s_perp_quark": math.sqrt(8.0 / 3.0),
                "colour_singlet": True,
                "charge": 1,
                "phase_shell": "ground_5",
            },
            meaning="Proton interpretation: three colour-singlet quarks off the lepton axis at s_perp = sqrt(8/3) (run 2255)",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.particle_phases", "observer.matter.thermo.information.joint_phase_entropy"),
            alternatives=(
                {"kinds": ("ubar(u)", "ubar(u)", "dbar"), "m": (-1, -1, -1, 0), "s_perp_quark": math.sqrt(8.0 / 3.0), "colour_singlet": True, "charge": 1, "phase_shell": "all"},
            ),
        ),
        Setting(
            name="neutrino_screen",
            value={
                "kind": "nu^c/singlet",
                "m": (0, 0, 0, 0),
                "phase_only": True,
                "charge": 0,
            },
            meaning="Neutrino interpretation: phase only (m = 0, 20 A4 movers on the screen, run 2255)",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.particle_phases",),
            alternatives=(
                {"kind": "nu^c/singlet", "m": (1, 0, 0, 0), "phase_only": False, "charge": 0},
            ),
        ),
        Setting(
            name="photon_screen",
            value={
                "causal": "null",
                "single_null_link": True,
                "charge": 0,
            },
            meaning="Photon interpretation: single null link on E12 (m in {+-n_i})",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.particle_phases",),
            alternatives=(
                {"causal": "time-like", "single_null_link": False, "charge": 0},
            ),
        ),
        Setting(
            name="entropic_constraint",
            value="e8_inner_K",
            meaning="Jaynes constraint for joint electron-proton phases: 'e8_inner_K', 'phase_only_K', or 'local_fibre'",
            kind="interpretation",
            used_by=("observer.matter.thermo.information.joint_phase_entropy", "observer.matter.thermo.information.entropic_potential_on_kernel", "observer.atoms.on_the_net.net_atom", "observer.atoms.targets.score"),
            alternatives=("phase_only_K", "local_fibre"),
        ),
        Setting(
            name="gravity_base_field",
            value={
                "force": "gravity",
                "unsigned": True,
                "profile": "flat",
                "alpha": 0.5,
                "omega": 0.5,
                "source_strength": 0.2,
                "window_ticks": 30,
            },
            meaning="Gravity (base-layer shares alpha + omega = 1; attraction -H_p (eps_loc - eps) is unsigned on e-, e+, and nu alike, so it is gravity, not the atom's electric force); profiles 'flat', 'harmonic_continuum', or 'harmonic_bcc'",
            kind="interpretation",
            used_by=(
                "observer.matter.thermo.information.base_shares",
                "observer.matter.thermo.information.base_clock",
                "observer.matter.thermo.information.local_eps",
                "observer.matter.thermo.information.base_layer_potential",
                "observer.matter.thermo.information.base_layer_statistics",
                "observer.matter.thermo.information.simulate_stream_window",
                "observer.atoms.on_the_net.net_atom",
            ),
            alternatives=(
                {"force": "gravity", "unsigned": True, "profile": "harmonic_continuum", "alpha": 0.5, "omega": 0.5, "source_strength": 0.2, "window_ticks": 30},
                {"force": "gravity", "unsigned": True, "profile": "harmonic_bcc", "alpha": 0.5, "omega": 0.5, "source_strength": 0.2, "window_ticks": 30},
                {"force": "gravity", "unsigned": True, "profile": "flat", "alpha": 0.625, "omega": 0.375, "source_strength": 0.0, "window_ticks": 30},
            ),
        ),
        Setting(
            name="stream_temperature_side",
            value={
                "side": "machine",
                "definition": "1/T_stream = dh_nat/domega = ln(alpha/omega) = ln N = -2*phi",
                "flat_space_limit": "T_stream = inf (1/T_stream = 0 at alpha = omega = 1/2)",
                "near_body_sign": "negative (N < 1 implies omega > alpha, an inverted population; noted as a lead, not a result)",
            },
            meaning="Machine-side base-layer Shannon slope inverse temperature (CRY-870, CRY-1326, CRY-1397), independent of observer unit eps",
            kind="interpretation",
            used_by=(
                "observer.matter.thermo.information.stream_inv_temperature",
                "observer.matter.thermo.information.stream_temperature",
                "observer.matter.thermo.information.base_layer_statistics",
                "observer.matter.thermo.information.consistency_table",
            ),
            alternatives=(
                {"side": "observer", "definition": "1/T_stream = dh_nat/domega = ln(alpha/omega)", "flat_space_limit": "T_stream = inf", "near_body_sign": "positive"},
            ),
        ),
        Setting(
            name="observer_price_side",
            value={
                "side": "observer",
                "unit": "eps = k T ln 2",
                "local_price": "eps_loc = eps * omega / alpha = eps / N",
                "window_observable": "mean shares (alpha, omega) with per-tick spread alpha*omega",
            },
            meaning="Observer-side modem window statistics and bit price in units of eps, strictly separate from machine-side T_stream",
            kind="interpretation",
            used_by=(
                "observer.matter.thermo.information.local_eps",
                "observer.matter.thermo.information.base_layer_potential",
                "observer.matter.thermo.information.base_layer_statistics",
                "observer.matter.thermo.information.consistency_table",
            ),
            alternatives=(
                {"side": "machine", "unit": "eps = k T ln 2", "local_price": "eps_loc = eps", "window_observable": "mean shares (alpha, omega)"},
            ),
        ),
        Setting(
            name="observer_depth",
            value=math.log(2) / 2,
            meaning="The observer's depth y on the lens (the Mercator row, tanh y = u): carrier d reaches the observer "
            "with sech(y)^(2d); y = 0 sees the machine's own corner, y -> infinity only the day (run 2299). Like the "
            "energy at which a probe looks: a living room is shallow, a collider deep. Default: the thirds, u = 1/3, "
            "y = ln sqrt2 (sech^2 y = 8/9 = 4 alpha omega), a marked value, not forced",
            kind="given",
            used_by=("modem.projection.lens.observer_masses", "modem.projection.lens.focus_weight"),
            to_find="What fixes the depth, or whether it is the probe's scale (swept, run 2300)",
        ),
        Setting(
            name="boltzmann_day_period",
            value=30,
            meaning="Tick day period N = 30 used to sum discrete null-link walk constructions",
            kind="numerics",
            used_by=("observer.matter.thermo.boltzmann.link_walk_counts", "observer.matter.thermo.boltzmann.jaynes_1s_comparison"),
            alternatives=(15, 60),
        ),
        Setting(
            name="boltzmann_measure",
            value="uniform",
            meaning="Prior site measure for Jaynes max-entropy atom: 'uniform', 'walk_day_fwd', 'walk_day_sym', 'walk_30_fwd', or 'walk_30_sym'",
            kind="interpretation",
            used_by=("observer.matter.thermo.boltzmann.jaynes_1s_comparison",),
            alternatives=("walk_day_fwd", "walk_day_sym", "walk_30_fwd", "walk_30_sym"),
        ),
        Setting(
            name="jaynes_1s_target",
            value="matched_1s",
            meaning="Target <r> for Jaynes 1s distribution: 'matched_1s' (<r> of net 1s) or 'bohr_ruler' (3/2 a_B)",
            kind="numerics",
            used_by=("observer.matter.thermo.boltzmann.jaynes_1s_comparison",),
            alternatives=("bohr_ruler",),
        ),
        Setting(
            name="jaynes_2p_constraint",
            value="angular_momentum",
            meaning="Second constraint candidate tested for 2p states: 'angular_momentum', 'quadrupole', 'dipole', 'screen_phase', or 'tick_sense'",
            kind="interpretation",
            used_by=("observer.matter.thermo.boltzmann.jaynes_2p_candidates",),
            alternatives=("quadrupole", "dipole", "screen_phase", "tick_sense"),
        ),
        Setting(
            name="law_alpha_tunnelling",
            value="t = ln2 / ((v/2R) exp(-2G)), G = sqrt(2 mu Q)/(hbar c) b [arccos sqrt(R/b) - sqrt((R/b)(1 - R/b))], "
                  "b = 2 Z_d alpha hbar c / Q, v = c sqrt(2Q/mu), R = R(A_d) + R(4)",
            meaning="Gamow's tunnelling (Gamow 1928; Gurney and Condon 1928): an alpha of the package's Q_alpha knocks on "
                    "the Coulomb barrier at v/2R and gets through with exp(-2G); the radii from the IAEA's charge radii "
                    "(end_of_table.nuclear_radius), no number added (18 Dec)",
            kind="borrowed",
            to_find="the alpha's escape from the package's own nucleus: its barrier and how often it knocks, from the raster",
            used_by=("observer.nuclei.decays.alpha_half_life",),
        ),
        Setting(
            name="law_beta_fermi_integral",
            value="t = ft / f, f = int_1^W0 F(Z', W) p W (W0 - W)^2 dW, F = 2 pi eta/(1 - exp(-2 pi eta)), "
                  "eta = +-alpha Z' W/p; capture f_K = 2 pi (alpha Z)^3 q^2",
            meaning="Sargent's rule through Fermi's integral (Fermi 1934; Sargent 1933; capture from the K shell, "
                    "Konopinski 1966): the package's Q sets the phase space f, a typical ft turns it into a half-life (18 Dec)",
            kind="borrowed",
            to_find="the weak step's strength on the package (the nuclear matrix element behind ft) and the electron's "
                    "phase space from the walk",
            used_by=("observer.nuclei.decays.beta_minus_half_life", "observer.nuclei.decays.capture_half_life"),
        ),
        Setting(
            name="beta_log_ft",
            value=5.7,
            meaning="the typical log ft of allowed beta transitions (Singh, Rodriguez, Wong and Tuli 1998, Nucl. Data "
                    "Sheets 84, 487): log10 (ft / s) = 5.7 +- 1.1, one published number for every beta emitter (18 Dec)",
            kind="borrowed",
            to_find="each transition's ft from the package's nuclei (its spins, parities and overlaps)",
            used_by=("observer.nuclei.decays.beta_minus_half_life", "observer.nuclei.decays.capture_half_life"),
        ),
        Setting(
            name="helium4_binding",
            value=_iaea_table(2, 2),
            meaning="Measured binding of helium-4 in MeV: the unit of observer.nuclei.chart's cluster chart (a borrowed formula). Moved from a module constant by shake 2 (13 Dec)",
            kind="given",
            used_by=("observer.nuclei.chart.binding", "observer.nuclei.chart.terms"),
        ),
        Setting(
            name="deuteron_binding",
            value=_iaea(1, 1),
            meaning="Measured binding of the deuteron in MeV: a bit of kind in observer.nuclei.chart is 20 ln 2 of it. Moved from a module constant by shake 2 (13 Dec)",
            kind="given",
            used_by=("observer.nuclei.chart.bit",),
        ),
        Setting(
            name="chart_pair",
            value=5.2800,
            meaning="MeV for a touching pair of units in observer.nuclei.chart's cluster chart, fitted by least squares on 2457 nuclides. Moved from a module constant by shake 2 (13 Dec)",
            kind="put in",
            used_by=("observer.nuclei.chart.joining",),
            alternatives=(0.0, 5.0, 5.5),
        ),
        Setting(
            name="chart_count",
            value=1.0309,
            meaning="MeV for a count in observer.nuclei.chart's cluster chart, fitted by least squares on 2457 nuclides. Moved from a module constant by shake 2 (13 Dec)",
            kind="put in",
            used_by=("observer.nuclei.chart.binding", "observer.nuclei.chart.terms"),
            alternatives=(0.0, 1.0, 1.05),
        ),
        Setting(
            name="chart_push",
            value=1,
            meaning="Counts a unit of the protons' push in observer.nuclei.chart's cost (Z^2 S - Z); 0 drops the push. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.cost",),
            alternatives=(0, 2),
        ),
        Setting(
            name="chart_layer",
            value=0.25,
            meaning="Counts a seat of an open layer in observer.nuclei.chart's cost (1/4); 0 drops the layers and the inner seats. Moved from the chart's LAYER by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.cost",),
            alternatives=(0.0, 0.5, 0.125),
        ),
        Setting(
            name="chart_inner",
            value=1,
            meaning="How many times more a kind between the ends of chart_inner_range pays for its open layer (once more: twice the plain layer inside nickel-56); 0 drops it. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.cost",),
            alternatives=(0, 2),
        ),
        Setting(
            name="chart_inner_range",
            value=(8, 28),
            meaning="The open ends (lo, hi) of the counts of a kind that pay inner seats in observer.nuclei.chart: 8 < n < 28, up to nickel-56. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.inner",),
            alternatives=((0, 0), (2, 20), (8, 50)),
        ),
        Setting(
            name="chart_odd",
            value=1,
            meaning="Counts an odd nucleon's open light link in observer.nuclei.chart's cost (3 rim a nucleon of odd count); 0 drops it. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.cost",),
            alternatives=(0, 2),
        ),
        Setting(
            name="chart_left_out",
            value=1,
            meaning="Touching pairs of the pile left out of observer.nuclei.chart's joining (PAIR (P(u) - 1)); 0 counts every pair. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.joining",),
            alternatives=(0, 2),
        ),
        Setting(
            name="chart_closures",
            value=(0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258),
            meaning="Where a kind closes a layer in observer.nuclei.chart: 2 (T_(k-1) + k) = 2, 6, 14, 28, 50, 82, 126, 184, 258 and the full tetrahedra 8 and 20; (0,) leaves no layer open. Moved from the chart's CLOSURES by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart._seats",),
            alternatives=((0,), (0, 2, 8, 20, 28, 50, 82, 126)),
        ),
        Setting(
            name="chart_bit_positions",
            value=20,
            meaning="Positions a bit of kind is shared over in observer.nuclei.chart (the two rings of ten): BIT = this x ln 2 x B(deuteron); 0 drops the bits of kind. Moved from the chart by run 2558",
            kind="put in",
            used_by=("observer.nuclei.chart.bit",),
            alternatives=(0, 10, 24, 30),
        ),
        Setting(
            name="nucleon_spin_split",
            value=0.25,
            meaning="Share of the day's spin-isospin split that a nucleon pair feels around the seesaws' SU(4) mean (30 w a pair): pull = 30 (1 - s) + s (the day's own ground pull). s = 0 is SU(4) exact (spin-zero pair bound), s = 1 the full day (deuteron 54 w, light nuclei too loose). s = 1/4 (run 2367): t/d 3.76, He-4/d 12.61, spin-zero pair loose. Chosen from the table's need, not forced. An ansatz on 16 Dec, a put-in again the same day: the light nuclei with it miss IAEA by 4.2 per cent (He-4/d 13.25). To find: why a nucleon pair feels a quarter of the day's spin-isospin split around the SU(4) mean, the share from how two E8s join (a pair's seesaws), not from the light nuclei's table",
            kind="put in",
            used_by=("observer.nuclei.spin_isospin.pull_per_pair", "observer.nuclei.few_body.light_nuclei"),
            alternatives=(0.0, 0.5, 1.0),
        ),
        Setting(
            name="fk_alpha",
            value=0.25,
            meaning="Single put-in attraction strength alpha in V(x) = alpha * q1 * q2 * G(x) (corresponding to a_B = 1/alpha = 4.0 links)",
            kind="numerics",
            used_by=("observer.atoms.walkers.feynman_kac.coulomb_potential", "observer.atoms.walkers.feynman_kac.run_feynman_kac_1s", "observer.atoms.walkers.feynman_kac.wick_rotation_check", "observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test", "observer.atoms.walkers.feynman_kac.helium_two_walker"),
            alternatives=(0.125, 0.5),
        ),
        Setting(
            name="ecg_basis",
            value={"size": {1: 24, 2: 100, 3: 300}, "trials": 20, "widths": (0.005, 30.0), "pair_widths": (0.1, 30.0),
                   "pair_share": 0.5, "walk": 0.3, "independence": 1e-7, "seed": 2738, "sweeps": 2},
            meaning="Explicitly correlated Gaussians for H_inf (observer.atoms.correlated, run 2738): functions per electron count, random trials per function (and as many steps of the walk), the range of widths in Bohr radii from the nucleus (divided by Z) and of a pair, the share of trials with a pair term, the walk's step in log width, the least share of a new function's norm outside the basis, the seed, refinement sweeps",
            kind="numerics",
            used_by=("observer.atoms.correlated.solve",),
            alternatives=(
                {"size": {1: 12, 2: 24, 3: 48}, "trials": 8, "widths": (0.005, 30.0), "pair_widths": (0.1, 30.0),
                 "pair_share": 0.5, "walk": 0.3, "independence": 1e-7, "seed": 2738, "sweeps": 1},
            ),
        ),
        Setting(
            name="fk_dtau",
            value=0.25,
            meaning="Default imaginary-time step dtau for Feynman-Kac / thread propagation on the four null links",
            kind="numerics",
            used_by=("observer.atoms.walkers.feynman_kac.run_feynman_kac_1s", "observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test", "observer.atoms.walkers.feynman_kac.helium_two_walker"),
            alternatives=(0.125, 0.5),
        ),
        Setting(
            name="fk_box_L",
            value=40,
            meaning="Default periodic BCC box side L for single-electron Feynman-Kac / thread runs",
            kind="numerics",
            used_by=("observer.atoms.walkers.feynman_kac.run_feynman_kac_1s", "observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test"),
            alternatives=(24, 32),
        ),
        Setting(
            name="thread_krylov",
            value=30,
            meaning="Lanczos Krylov subspace dimension for U(z) = exp(-z H) in physics.observer.quantum.thread, physics.observer.atoms.walkers.feynman_kac, and physics.observer.atoms.walkers.signed",
            kind="numerics",
            used_by=(
                "observer.quantum.thread.step",
                "observer.quantum.thread.machine",
                "observer.quantum.thread.observer",
                "observer.atoms.walkers.feynman_kac.fk_propagate_exact",
                "observer.atoms.walkers.feynman_kac.wick_rotation_check",
                "observer.atoms.walkers.feynman_kac._run_signed_fk_from_seed",
                "observer.atoms.walkers.feynman_kac._propagate_2e_sector",
                "observer.atoms.walkers.signed.core_cusp_table",
            ),
            alternatives=(15, 20),
        ),
        Setting(
            name="fk_sign_source",
            value="chronon_pair",
            meaning="Source of walker sign for excited/antisymmetric states: 'chronon_pair' ({a, -a} spatial inversion) or 'u2_tick_flip' (period-2 u2 flip)",
            kind="interpretation",
            used_by=("observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test",),
            alternatives=("u2_tick_flip",),
        ),
        Setting(
            name="place_order",
            value="places counted in the machine's order, (x, y, z) -> (x mod L) L^2 + (y mod L) L + (z mod L)",
            meaning="The order in which each place's parity (its hand) is carried past the earlier places, making modes at different places anticommute (run 2323); any order gives the same amplitudes (test_fermions)",
            kind="numerics",
            used_by=("observer.quantum.fermions.machine_order",),
            alternatives=("reverse coordinate order",),
        ),
        Setting(
            name="observer_directions_continuous",
            value="a reading is not below nothing in every direction, not only on the lattice's lines",
            meaning="The observer's directions are continuous (angles are the observer's, the stage is counted); with it a reading certain on a state Psi is Psi Psi^T, the Born rule (run 2328). On the lattice's lines alone the gap narrows over shells 1 to 3 (operator norm of the departure: 1/2, 1/(2 sqrt3), 1/(2 sqrt7)) and does not close; the same premise as CRY-2030/2039",
            kind="ansatz",
            reaches=("test_every_frame_reading_is_a_quadratic_form",),
            to_find="why the observer's directions are continuous: on the lattice's lines the certainty gap narrows (1/2, 1/(2 sqrt3), 1/(2 sqrt7)) and does not close",
            used_by=("observer.quantum.born.certain_reading",),
            alternatives=("lattice lines only",),
        ),
        Setting(
            name="one_i",
            value=True,
            meaning="One i for all walkers (CRY-857, adopted 2 Dec): two chronons share the chronon's i, so the pair at a meeting is kept on (L(e_x) x 1) D = (1 x L(e_x)) D. With it the event of two's difference channel gives the singlet's -a.b on every direction (CRY-2037); without it E = -a_x b_x - a_z b_z, the direction e_y dead (CRY-2037 H)",
            kind="ansatz",
            reaches=("test_the_network_score_is_six_root_two", "test_the_singlets_correlation_is_minus_a_dot_b", "test_chsh_reaches_tsirelsons_bound_on_the_singlet"),
            to_find="why every chronon shares one i: the i of translations and of time as one scalar of the whole field, from the tick (adopted 2 Dec)",
            used_by=("observer.quantum.singlet.pair", "observer.quantum.real_vs_complex.combined"),
            alternatives=(False,),
        ),
        Setting(
            name="reading_direction_is_hopf_image",
            value="the same at both ends",
            meaning="A direction of E12's space is the Hopf image h(q) = Im(conj(q) e_x q) of the reading chronon, by the same turn of axes at both ends (CRY-2037 put-in 1); 'a mirror at the far end' gives -a_x b_x + a_y b_y - a_z b_z",
            kind="ansatz",
            reaches=("test_the_singlets_correlation_is_minus_a_dot_b", "test_chsh_reaches_tsirelsons_bound_on_the_singlet"),
            to_find="why both ends read a direction of E12's space by the same turn of axes, the Hopf image of the reading chronon (a mirror at the far end turns the sign of e_y)",
            used_by=("observer.quantum.singlet.joint",),
            alternatives=("a mirror at the far end",),
        ),
        Setting(
            name="renou_real_bound",
            value=7.6605,
            meaning="The published numerical upper bound on Renou's network score T for any real quantum model (Renou et al., "
                    "'Quantum theory based on real numbers can be experimentally falsified', Nature 600, 625 (2021), "
                    "arXiv:2101.10873, Theorem 3: T <= 7.6605, from a hierarchy of real moment matrices; tightness open); "
                    "complex quantum theory reaches 6 sqrt2. A published bound of the other theory, not a measurement",
            kind="borrowed",
            used_by=("observer.quantum.real_vs_complex.real_bound",),
            to_find="nothing in the package: the bound is real quantum theory's ceiling, which the package's score "
                    "(6 sqrt2 with one i for all walkers) is tested against; the package's own real ceiling would need "
                    "the hierarchy run on real moment matrices",
        ),
        # ---- Borrowed & Found Law Ledger ----
        Setting(
            name="law_coulomb_1_over_r",
            value="G(x) ~ 1/r from 4-link walk sum (shape intrinsic; strength alpha put in)",
            meaning="observer.atoms.on_the_net.kernel_table was always the four-link walk's Green function, so the 4e-16 match is an identity: the 1/r kernel shape is intrinsic to the walk (never borrowed), while coupling strength alpha remains put in",
            kind="found",
            used_by=(
                "observer.atoms.correlated.solve",
                "observer.atoms.many_electron.terms",
                "observer.atoms.spin_orbit.levels",
                "observer.atoms.levels.configuration_levels",
                "observer.atoms.breit.helium_2_3p",
                "observer.atoms.on_the_net.kernel_table",
                "observer.atoms.on_the_net.net_atom",
                "observer.atoms.walkers.feynman_kac.lattice_green_function",
                "observer.atoms.walkers.feynman_kac.coulomb_potential",
                "observer.atoms.hydrogen.MinimalAtom",
                "observer.matter.thermo.boltzmann.jaynes_1s_comparison",
                "observer.atoms.walkers.signed.helium_exchange_splittings",
                "observer.atoms.walkers.signed.lithium_three_walker",
                "observer.quantum.spin.run_fine_structure_sweep",
                "observer.light.fock.residual",
            ),
            to_find="The walk on the four links summed over steps (extending run 2262's day sum; atom.kernel_table was already this Green's function; strength alpha remains put in)",
            found_by="observer.atoms.test_feynman_kac.test_ONE_026_walk_green_function_matches_kernel",
        ),
        Setting(
            name="law_electric_charges",
            value="V = alpha * q1 * q2 * G",
            meaning="Found (run 2324), all but the strength alpha (put in, fk_alpha): the charges q_e = -1, q_p = +1 come from the roots (run 2260), the 1/r shape from the walk (law_coulomb_1_over_r), and the sign, like repel and unlike attract, from the rank-1 exchange on E12's four null links (observer.light.exchange: <s,s> = -3/4 for a body's source, light's coupling linear in the root, CRY-1204). The walkers (observer.atoms.walkers.signed, feynman_kac.coulomb_potential) call observer.light.exchange.interaction; the other users write the same product",
            kind="found",
            used_by=(
                "observer.atoms.correlated.solve",
                "observer.light.exchange.interaction",
                "observer.matter.thermo.information.electric_potential",
                "observer.atoms.on_the_net.net_atom",
                "observer.atoms.hydrogen.MinimalAtom",
                "observer.atoms.walkers.feynman_kac.coulomb_potential",
                "observer.atoms.walkers.feynman_kac.helium_two_walker",
                "observer.pipeline.pipeline_pair_sign_analysis",
                "observer.atoms.walkers.signed.helium_exchange_splittings",
                "observer.atoms.walkers.signed.lithium_three_walker",
                "observer.quantum.spin.run_fine_structure_sweep",
            ),
            found_by="observer.light.test_light.test_like_charges_repel_from_the_links",
        ),
        Setting(
            name="law_the_bit_is_twice_spin",
            value="g = 2m: the whole bit is theta^vee's weight, the cosine h = g/2 its spin m",
            meaning="Found (run 2784): under the su(2) of the highest root (e_theta, f_theta, theta^vee) every root is the "
                    "top or bottom of its theta-string, j = |m| (1/2 on 112 roots, 1 on +-theta, 0 on 126), and its "
                    "weight <x, theta^vee> = 2 <x, theta>/<theta, theta> is the bit g: the whole reading is the weight 2m, "
                    "the cosine the spin m. The 2 between them is the Cartan diagonal <theta, theta^vee> = 2, the "
                    "reflection's 2 (s(x) = x - 2 (<x, v>/<v, v>) v), the same for every scale of the form; the package's "
                    "norm <theta, theta> = 2 makes it equal to the raw product. The stray 2s of the laws are not this "
                    "one: they split into five sources (modem.twos.census): this 2, d - 1 (the cube's det, G at tick^2, "
                    "Smarr, the mass scale's square root), borrowed coefficients (Schwarzschild's), the full turn and the "
                    "count of two (u = 2 omega - 1, ln 2)",
            kind="found",
            used_by=("modem.stack.bit_readings.velocity", "modem.twos.census"),
            found_by="modem.test_twos.test_the_cosine_reading_is_spin_under_thetas_su2",
        ),
        Setting(
            name="law_the_thread",
            value="U(z) = exp(-z H) at theta = 0, pi/2, pi",
            meaning="One complex-time propagator U(z) = exp(-z H) on the net: Feynman-Kac count at theta = 0, Schroedinger/Wick quarter turn at theta = pi/2, carried sign at theta = pi. Found (run 2327), given the Born total (law_born_rule, found in run 2328): d/dtau |U|^2 = -2 cos(theta) <H>, so only theta = +-pi/2 keeps what the observer reads summing to the same; the machine's own lifted tick is exp(-i H) with H Hermitian (eigenvalues whole multiples of 2 pi/30), its inverse exp(+i H)",
            kind="found",
            used_by=("observer.molecules.water.hartree_fock", "observer.nuclei.spin_isospin.touching", 
                "observer.atoms.correlated.solve",
                "observer.atoms.recoil.ground",
                "observer.nuclei.few_body.gain",
                "observer.nuclei.few_body.binding",
                "observer.molecules.hydrogen.h2",
                "observer.quantum.thread.step",
                "observer.quantum.thread.machine",
                "observer.quantum.thread.observer",
                "observer.atoms.on_the_net.net_atom",
                "observer.atoms.on_the_net.net_atom_states",
                "observer.atoms.hydrogen.MinimalAtom",
                "observer.matter.thermo.boltzmann.jaynes_1s_comparison",
                "observer.matter.thermo.boltzmann.jaynes_2p_candidates",
                "observer.atoms.walkers.feynman_kac.fk_propagate_exact",
                "observer.atoms.walkers.feynman_kac.wick_rotation_check",
                "observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test",
                "observer.atoms.walkers.feynman_kac.helium_exact_grid",
                "observer.atoms.walkers.signed.helium_exchange_splittings",
                "observer.atoms.walkers.signed.lithium_three_walker",
                "observer.quantum.spin.run_fine_structure_sweep",
                "observer.light.fock.residual",
            ),
            found_by="observer.quantum.test_thread.test_only_a_quarter_turn_keeps_the_total",
        ),
        Setting(
            name="law_maxent_boltzmann",
            value="p_i propto exp(-lam E_i)",
            meaning="Maximum-entropy / Boltzmann exponential weighting of configurations",
            kind="borrowed",
            used_by=(
                "observer.matter.thermo.information.maxent_from_mean",
                "observer.matter.thermo.information.maxent_at_eps",
                "observer.matter.thermo.information.joint_phase_entropy",
                "observer.matter.thermo.boltzmann.jaynes_1s_comparison",
                "observer.matter.thermo.boltzmann.jaynes_2p_candidates",
                "observer.matter.thermo.superconductivity.alpha_minus_omega",
            ),
            to_find="Microstate counting of the 30-tick machine stream (CRY-858, CRY-870) combined with observer bit price eps",
        ),
        Setting(
            name="law_pauli_antisymmetry",
            value="Psi(x2 s2, x1 s1) = -Psi(x1 s1, x2 s2)",
            meaning="Found (run 2323): electrons put in by the sixteen's two fermion modes (CRY-766), each place's parity carried past the earlier places, have the Slater determinant as amplitude, so the swap of two electrons flips the sign for every spin (same-spin pairs included); a triplet is spatially antisymmetric, a singlet symmetric. Put in: the order of the places; read: a place's two modes as spin",
            kind="found",
            used_by=(
                "observer.atoms.correlated.solve",
                "observer.atoms.many_electron.terms",
                "observer.atoms.spin_orbit.levels",
                "observer.atoms.levels.configuration_levels",
                "observer.atoms.breit.helium_2_3p",
                "observer.quantum.fermions.amplitude",
                "observer.atoms.walkers.signed.helium_exchange_splittings",
                "observer.atoms.walkers.signed.lithium_three_walker",
                "observer.atoms.walkers.feynman_kac.signed_2p_and_u2_test",
                "observer.atoms.walkers.feynman_kac.helium_two_walker",
            ),
            found_by="observer.quantum.test_fermions.test_the_modes_give_the_slater_determinant_and_the_swap_sign",
        ),
        Setting(
            name="law_born_rule",
            value="P = |Psi|^2",
            meaning="Quadratic Born probability rule and Hilbert-space inner-product overlaps. Found (run 2328), given that the readings of a complete set of outcomes add to one and the observer's directions are continuous (observer_directions_continuous): the tick keeps only the sum of squares; every reading with the same sum over E8's 2025 bases of root lines is a quadratic form r^T M r (dimension 36; Lean CRY-096); certainty on Psi forces M = Psi Psi^T only in the continuum (gap, as the operator norm of M - Psi Psi^T: 1/2, 1/(2 sqrt3), 1/(2 sqrt7) over shells 1 to 3)",
            kind="found",
            used_by=(
                "observer.quantum.correlation",
                "observer.quantum.sorkin_I3",
                "observer.pipeline.pipeline_bell_chsh",
                "observer.quantum.net.trapping_probability",
                "observer.atoms.on_the_net.net_atom_states",
                "observer.matter.thermo.boltzmann.jaynes_1s_comparison",
                "observer.atoms.walkers.feynman_kac.wick_rotation_check",
                "observer.quantum.born.reading",
                "observer.quantum.singlet.joint",
                "observer.quantum.real_vs_complex.correlators",
            ),
            found_by="observer.quantum.test_born.test_every_frame_reading_is_a_quadratic_form",
        ),
        Setting(
            name="law_landauer_heat",
            value="dE = k_B T ln 2 dH",
            meaning="Thermodynamic energy scale eps = k_B T ln 2 per Shannon bit (the observer's: the modem counts the bits)",
            kind="borrowed",
            used_by=("observer.matter.thermo.information.heat", "observer.matter.thermo.information.first_law", "observer.matter.thermo.information.base_layer_potential", "observer.matter.thermo.bits.landauer_heat"),
            to_find="Counting half of Landauer (BOT-269) plus an E8-derived thermodynamic scale for eps (CRY-1376)",
        ),
        Setting(
            name="law_reduced_mass",
            value="mu = m_e / (1 + m_e / m_p)",
            meaning="Found (run 2325): the electron and the proton walking on one net at their own rates t = 1/(2m), meeting by observer.light.exchange, are at zero total momentum exactly one walker in their relative place with rate t_e + t_p, because the eight links come in opposite pairs; the full two-body walk's ground level equals that walker's to 1e-15. The ratio m_p/m_e stays put in (mass_ratio_mp_me)",
            kind="found",
            used_by=("observer.atoms.recoil.recoil_factor", "observer.atoms.on_the_net.net_atom", "observer.atoms.hydrogen.MinimalAtom"),
            found_by="observer.atoms.test_recoil.test_the_two_body_walk_is_one_walker_with_the_reduced_mass",
        ),
        Setting(
            name="law_geodesic_metric",
            value="ds^2 = -N^2 dt^2 + psi^4 dx^2",
            meaning="GR geodesic motion (light bending, perihelion advance, gravitational redshift) from clock/ruler fields",
            kind="borrowed",
            used_by=("observer.spacetime.gravity.light_bending", "observer.spacetime.gravity.perihelion", "modem.translation.redshift",
                     "observer.spacetime.jacobson.einstein_from_horizons", "observer.quantum.antimatter.drop"),
            to_find="Clock N = alpha/omega and ruler psi^2 = (2 omega)^2 from the E9 hinge with harmonic excess u = M/(2 rho) (CRY-188, STA-034)",
        ),
        Setting(
            name="law_clausius_local_horizon",
            value="delta Q = T dS at every local horizon",
            meaning="Jacobson 1995: the Clausius relation imposed on every local horizon, with Unruh's temperature and "
                    "S = A/4, gives Einstein's equations with Lambda as an integration constant",
            kind="borrowed",
            used_by=("observer.spacetime.jacobson.einstein_from_horizons",),
            to_find="The flux across a local horizon as a count of what crosses the net's links (run 2605: the package gives "
                    "T, eta = 1/4 and the focusing; the principle itself is put in)",
        ),
        Setting(
            name="law_nuclear_cluster_formula",
            value="B(Z, N) = u B_He4 + PAIR(P-1) - UNIT[...] - BIT*kind",
            meaning="Semi-empirical nuclear cluster binding formula with fitted PAIR and UNIT scales. Run 2329 (observer.nuclei.force.exchange): the signs and pair forms of its units, kind and push terms are found from the nucleon roots' readings (nucleon number b, kind tau, charge q = (b + tau)/2) and the links' rank rule: scalar attraction and vector repulsion alike for pp, pn, nn; kind exchange ((N - Z)^2 - A)/2, favouring N = Z; light Z(Z - 1)/2. The scales PAIR and UNIT stay fitted",
            kind="borrowed",
            used_by=("observer.nuclei.chart.binding", "observer.nuclei.chart.residual"),
            to_find="Connected E8 nuclei on the BCC raster deriving PAIR, UNIT, and closures from E8 bond counting",
        ),
        Setting(
            name="law_perfect_fluid_source",
            value="T^a_b = diag(-eps, p, p, p)",
            meaning="Borrowed (run 2713): the source of the interior equation is a perfect fluid at rest, the far view of a "
                    "crowd of counts; with the package's Einstein tensor and coupling 8 pi it gives Tolman-Oppenheimer-Volkoff",
            kind="borrowed",
            used_by=("observer.matter.star.interior_equations", "observer.matter.star.star"),
            to_find="the crowd's own stress from its counts on the net, isotropic at rest",
        ),
        Setting(
            name="law_tidal_love_number",
            value="Hinderer 2008: y = r H'/H along the interior; k2(C, y)",
            meaning="Borrowed (run 2713; Hinderer, ApJ 677, 1216 (2008), with its erratum): the tidal equation for H and the "
                    "k2 formula from the compactness and y at the surface; Lambda = (2/3) k2 / C^5",
            kind="borrowed",
            used_by=("observer.matter.star.love_k2", "observer.matter.star.end_star_tidal"),
            to_find="the static even-parity perturbation of the package's own interior",
        ),
        Setting(
            name="law_toroidal_modes",
            value="dW/dr = W/r + T/mu, dT/dr = ((l-1)(l+2) mu/r^2 - rho w^2) W - 3T/r",
            meaning="Borrowed (run 2713; Aki and Richards): Newtonian toroidal oscillations of a solid ball, read from far "
                    "through the surface clock sqrt(1 - 2M/R); checked on Lamb's uniform sphere",
            kind="borrowed",
            used_by=("observer.matter.star.end_star_torsion", "observer.matter.star.uniform_sphere_torsion"),
            to_find="the crystal's shear waves on the net in the star's clock and ruler",
        ),
        Setting(
            name="law_kramers_opacity",
            value="kappa = (4/3) sqrt(2 pi/(3 m_e k T)) Z^2 e^6 n_e n_i/(h c m_e rho) (h/kT)^3 / 196.5 + sigma_T n_e/rho",
            meaning="Borrowed (run 2748; Kramers 1923, Rosseland 1924): free-free absorption with Gaunt factor one, "
                    "averaged over the black body with Rosseland's weight, plus Thomson scattering: a white dwarf's "
                    "envelope's opacity (every layer fully ionised; no bound-free, no conduction)",
            kind="borrowed",
            used_by=("observer.matter.white_dwarf.opacity", "observer.matter.white_dwarf.free_free_coefficient_cgs"),
            to_find="light's absorption by a free electron passing an ion, from the package's own photon and charge",
        ),
        Setting(
            name="law_radiative_diffusion",
            value="d ln T / d ln P = 3 kappa L P / (64 pi sigma G M T^4); T = T_eff, P = (2/3) g / kappa at the photosphere",
            meaning="Borrowed (run 2748; Eddington): heat carried out by radiation in the diffusion limit through a thin "
                    "envelope, with the grey atmosphere's photosphere at optical depth 2/3",
            kind="borrowed",
            used_by=("observer.matter.white_dwarf.envelope",),
            to_find="the photons' random walk through the envelope's counts (the package's black body and its scattering)",
        ),
        Setting(
            name="law_schwarzschild_convection",
            value="d ln T / d ln P = min(radiative, adiabatic); adiabatic = (1 + x)/(5/2 + 4x), x = (1-b)(4+b)/b^2",
            meaning="Borrowed (run 2748; Schwarzschild 1906, Chandrasekhar 1939): where the radiative gradient is "
                    "steeper than the adiabatic one of an ideal monatomic gas with light (b the gas's share of the "
                    "pressure) the gas turns over and carries the heat at the adiabatic gradient (efficient convection; "
                    "no mixing length, no ionisation zone)",
            kind="borrowed",
            used_by=("observer.matter.white_dwarf.adiabatic_gradient", "observer.matter.white_dwarf.envelope"),
            to_find="the turning over of a gas as many walkers carrying heat (the package's gas at a temperature)",
        ),
        Setting(
            name="law_mestel_envelope",
            value="T = T_c where P_e(n_e, T = 0) >= n_e k T",
            meaning="Borrowed (run 2748; Mestel 1952, MNRAS 112, 583): degenerate electrons conduct so well that the core "
                    "below the depth where they turn degenerate is at one temperature; the radiative envelope ends there",
            kind="borrowed",
            used_by=("observer.matter.white_dwarf.envelope",),
            to_find="electron conduction through the Coulomb crystal from the package's own counted electrons and lattice",
        ),
        Setting(
            name="law_mestel_cooling",
            value="dU/dt = -L, U = (3/2) k T_c N_ions",
            meaning="Borrowed (run 2748; Mestel 1952): a white dwarf shines its ions' heat; no neutrinos, no contraction, "
                    "no crystallisation, no electrons' heat",
            kind="borrowed",
            used_by=("observer.matter.white_dwarf.cooling_age_myr",),
            to_find="the star's energy budget from the package's interior equation along its cooling",
        ),
        Setting(
            name="white_dwarf_helium_layer",
            value=Fraction(1, 100),
            meaning="The mass share of a white dwarf's helium layer above its carbon core (run 2748): the canonical size "
                    "stellar evolution leaves (the Montreal models' q_He = 1e-2), put in; no package structure sets it",
            kind="borrowed",
            to_find="a white dwarf's helium layer from the package's stellar evolution (the Montreal models' q_He = 1e-2 borrowed)",
            used_by=("observer.matter.white_dwarf.layers",),
        ),
        Setting(
            name="white_dwarf_hydrogen_layer",
            value=Fraction(1, 10000),
            meaning="The mass share of a hydrogen-atmosphere (DA) white dwarf's hydrogen layer above its helium (run "
                    "2748): the canonical thick layer (the Montreal models' q_H = 1e-4), put in; a helium atmosphere has "
                    "none",
            kind="borrowed",
            to_find="a DA white dwarf's hydrogen layer from the package's stellar evolution (the Montreal models' q_H = 1e-4 borrowed)",
            used_by=("observer.matter.white_dwarf.layers",),
        ),
        Setting(
            name="law_baryon_to_photon",
            value="eta_B = Omega_b h^2 3 H100^2/(8 pi G m_p) / [(2 zeta(3)/pi^2)(k T0/(hbar c))^3]",
            meaning="Borrowed (run 2721; Planck 2018 VI; the photon density of a black body at T0): the conversion of "
                    "Planck's Omega_b h^2 into the baryon-to-photon ratio, the mass per baryon taken as the proton's",
            kind="borrowed",
            used_by=("observer.cosmos.baryon_to_photon",),
            to_find="the photons' number density from the package's own black body (H-179) and the baryon's mass",
        ),
        Setting(
            name="law_r_ratio_series",
            value="R = N_c sum Q^2 [1 + a + c2 a^2 + c3 a^3] + (sum Q)^2 c3_SI a^3, a = alpha_s/pi",
            meaning="Borrowed (run 2717; Baikov, Chetyrkin, Kuehn and Rittinger 2012, eq. 13; PDG QCD review eq. 9.7-9.9): "
                    "the known perturbative series of e+e- -> hadrons over mu+mu- to the third order",
            kind="borrowed",
            used_by=("observer.particles.r_series.coefficients", "observer.particles.r_series.r_ratio"),
            to_find="the series' coefficients from the colour clock's own counting",
        ),
        Setting(
            name="law_multi_loop_running",
            value="b1 = (17 C_A^2 - n_f T_R (10 C_A + 6 C_F))/(24 pi^2), b2 = (2857 - 5033 n_f/9 + 325 n_f^2/27)/(128 pi^3)",
            meaning="Borrowed (run 2717; PDG QCD review eq. 9.3): the two- and three-loop coefficients of the running of "
                    "alpha_s; the one-loop b0 is the package's own",
            kind="borrowed",
            used_by=("observer.particles.r_series.beta", "observer.particles.r_series.alpha_s"),
            to_find="the higher loops from the colour clock's counting, as b0 is",
        ),
        Setting(
            name="law_bcs_reduced_pairing",
            value="H = sum xi n - V sum b+_k b_k' on |xi| < omega; 1/lambda = int_0^omega dxi tanh(E/2T)/E, lambda = N(0) V",
            meaning="Borrowed (run 2749; Cooper 1956, Bardeen, Cooper and Schrieffer 1957): a constant attraction -V between "
                    "pairs (k up, -k down) within omega of the sea, treated in mean field; its universal numbers (2 Delta/k T_c = "
                    "3.528, Delta C/gamma T_c = 1.426, 3.06 sqrt(1 - t)) are computed with the cutoff removed, so lambda and omega "
                    "set nothing the tests compare",
            kind="borrowed",
            used_by=("observer.matter.thermo.superconductivity.cooper_binding", "observer.matter.thermo.superconductivity.gap",
                     "observer.matter.thermo.superconductivity.critical_temperature", "observer.matter.thermo.superconductivity.universal_gap"),
            to_find="the attraction and its shell from the package: the ions' response (law_jellium_overscreening) and the "
                    "net's sound; the mean field from the many-electron modes (observer.quantum.fermions)",
        ),
        Setting(
            name="law_jellium_overscreening",
            value="eps(q, w) = 1 + k_s^2/q^2 - Omega_p^2/w^2; V = 4 pi e^2/(q^2 + k_s^2) w^2/(w^2 - Omega_q^2)",
            meaning="Borrowed (run 2749; Froehlich 1950, Bardeen and Pines 1955, Bohm and Staver 1951): Thomas-Fermi "
                    "screening of the electrons and the free response of heavy ions; with light's rank-1 exchange "
                    "(observer.light.exchange) it makes two like charges attract below the ions' frequency",
            kind="borrowed",
            used_by=("observer.matter.thermo.superconductivity.pair_interaction", "observer.matter.thermo.superconductivity.bohm_staver_speed"),
            to_find="the ions and their lattice from the package (no ion lattice or phonon spectrum in it yet)",
        ),
        Setting(
            name="law_slow_pair_annihilation",
            value="sigma v = pi alpha^2 / m^2 (an e+e- pair at rest to two lights)",
            meaning="Borrowed (run 2789; Dirac 1930): the slow annihilation rate of a pair, the s-wave sigma_0 of its "
                    "freeze-out; the package gives the threshold s >= (2 m)^2 and the meeting's kinematics "
                    "(modem.interaction), not the amplitude's strength",
            kind="borrowed",
            used_by=("observer.spacetime.pair_freeze_out.annihilation_rate",),
            to_find="the light-body vertex with its strength from the meeting (the same missing normalisation as "
                    "Thomson's sigma_T, tests/modem/test_interaction.py)",
        ),
        Setting(
            name="law_boltzmann_freeze_out",
            value="dY/dx = -(s <sigma v> / (x H)) (Y^2 - Y_eq^2), Y = n / s, x = m / T",
            meaning="Borrowed (run 2789; Lee and Weinberg 1977, Kolb and Turner 1990 ch. 5): the number of pairs per "
                    "entropy as the bath cools, with Friedmann's H in radiation (observer.spacetime.freeze_out) and the "
                    "equilibrium number from the creation threshold; freeze-out where Y = (1 + c) Y_eq, c (c + 2) = 1",
            kind="borrowed",
            used_by=("observer.spacetime.pair_freeze_out.pair_freeze_out",),
            to_find="the meeting rate and the expansion from the package's own counts (meetings per place per tick "
                    "against the places made per tick)",
        ),
        Setting(
            name="chronon_placement",
            value="day sum",
            meaning="Ansatz (run 2789, modem.interaction.chronon_at): a chronon a of frame i sits at E12 as the root "
                    "(a, f(a) n_i), its link part run 2786's projection, its E8 part the charges; two chronons of "
                    "different frames then have the product <a, a'> - f f', closeness its negative. 'unit': (a, n_i), "
                    "CRY-1619's four. With the day sum every all-meeting four reads time-like, m^2 = |s|^2 + 4",
            kind="ansatz",
            used_by=("modem.interaction.chronon_at",),
            reaches=("test_target_every_all_meeting_four_is_a_body",),
            to_find="why a chronon's link coefficient is its day sum at E12 (the modem's restricted tick lays the "
                    "bit g on link j, so a frame of thirty ticks lays f; the full tick T_j keeps G12 but stretches)",
            alternatives=("unit",),
        ),
        Setting(
            name="antibody_reading",
            value="forward",
            meaning="Ansatz (run 2789, modem.interaction.threshold_census): the antibody of a four (the four of opposite "
                    "roots, the bracket's C) has four-vector -d, its own time T running back, since the day sum is "
                    "linear; the observer reads it forward, charges -s and momentum +d (Stueckelberg 1941, Feynman "
                    "1949). 'strict': E12's sum kept as it stands; then lights (E8 part nought, T > 0) never make "
                    "bodies, whose total T is f(0) = 0",
            kind="ansatz",
            used_by=("modem.interaction.threshold_census",),
            reaches=("test_target_breit_wheeler_threshold",),
            to_find="why the observer reads a four running back in T forward: T is the day sum, a charge (Y = -f/6 in "
                    "the tick's frame), so energy and a charge are one number for a four; what separates them",
            alternatives=("strict",),
        ),
        Setting(
            name="one_exchange_amplitude",
            value="net propagator",
            meaning="Ansatz (run 2789, modem.interaction.one_exchange_cross_section): one exchange between two bodies "
                    "has the amplitude of the exchanged light's propagator at the transfer q, the net's Green function "
                    "(pi/2) / (1 - cx cy cz) (observer.spacetime.net.green_table), its square the cross-section up to "
                    "the strength put in (Born's first order)",
            kind="ansatz",
            used_by=("modem.interaction.one_exchange_cross_section",),
            reaches=("test_target_rutherford_angular_law",),
            to_find="the exchange as a meeting: a chronon and its opposite on two links (CRY-1703, space-like, no "
                    "charge) carried between the bodies, and its weight from the tick",
            alternatives=("contact",),
        ),
        Setting(
            name="law_poisson_coincidence",
            value="P(k) = lambda^k e^-lambda / k!",
            meaning="Borrowed (run 2790; Poisson 1837): at lambda chronons per place per tick, independently placed, a "
                    "place holds k of them with Poisson's chance; times p_k, the chance that k states of the soup all "
                    "meet (counted exactly on the 240 x 4 placed chronons), it is the rate of k-fold coincidences "
                    "that make an outcome (modem.coincidence)",
            kind="borrowed",
            used_by=("modem.coincidence.coincidence_rate",),
            to_find="the chronons' places from the tick and the frames: whether the machine scatters them "
                    "independently (Poisson) or correlates them (bunched or spread), counted on the stack",
        ),
        Setting(
            name="first_creation_reading",
            value="forward only",
            meaning="Ansatz (run 2790, modem.coincidence.first_creation; the owner, 17 Dec: 'the first creation, where "
                    "4 chronons meet, and it just creates a body'): in the first creation four soup chronons that all "
                    "meet make a body alone, E12's sum kept, only when the set runs forward in its own time "
                    "(T = f(s) > 0); a set running back passes as chronons. 'both': every set is made, and the "
                    "C-symmetric soup gives as many antibodies as bodies. This is where C and CP are broken: the "
                    "package's census is C-symmetric",
            kind="ansatz",
            used_by=("modem.coincidence.first_creation",),
            reaches=("test_target_first_creation_makes_bodies_alone",),
            to_find="why a set running back in T is not made in the first creation while today's antibody is read "
                    "forward (modem.interaction's antibody_reading); a breaking of C and CP by the structure in a "
                    "four-fold coincidence (the census's products are C- and frame-symmetric)",
            alternatives=("both",),
        ),
        Setting(
            name="meeting_adds_place",
            value="one place",
            meaning="Ansatz (run 2790, modem.coincidence.density_rate; the owner: 'the chronons fill it, thereby "
                    "creating space in the process'): every two-fold meeting makes one place, P' = P pi_2, so the "
                    "density lambda = N/P falls as lambda' = -(p_2/2) lambda^3 e^-lambda and creation freezes out; "
                    "'none': no place made, lambda fixed, bodies made for ever",
            kind="ansatz",
            used_by=("modem.coincidence.density_rate", "modem.cold_start.density_after"),
            reaches=("test_target_creation_freezes_out_as_space_grows",),
            to_find="places from meetings in the package: which outcome of a two-fold meeting (the root of E12 it sums "
                    "to, on one link or across two) is a new place of the net, and whether one or more",
            alternatives=("none",),
        ),
        Setting(
            name="density_to_shares",
            value="a bit at a place",
            meaning="Ansatz (run 2791, modem.cold_start.shares; the owner, 17 Dec: 'If you have nothing, you can't have "
                    "temperature'): how lambda chronons a place a tick set the place's tick shares, and so the package's "
                    "temperature 1/T = ln(alpha/omega). 'a bit at a place': a place's tick carries a bit when a chronon "
                    "there carries one, the bits Poisson of mean w lambda with w = 19/40 the soup's bit share, so "
                    "alpha = e^(-w lambda) and 1/T = -ln(e^(w lambda) - 1); 'ratio': omega/alpha = lambda, 1/T = -ln "
                    "lambda. Both give T = 0 at lambda = 0 (the cold start) and a hotness -1/T rising with lambda",
            kind="ansatz",
            used_by=("modem.cold_start.shares", "modem.cold_start.inverse_temperature",
                     "modem.cold_start.inverse_temperature_of_log_density",
                     "modem.cold_start.log_density_of_inverse_temperature", "modem.cold_start.equator_density",
                     "modem.cold_start.inverse_temperature_drop", "observer.spacetime.reheating.crowd_kelvin"),
            reaches=("test_target_the_start_is_cold", "test_target_the_temperature_rises_as_chronons_fill_the_places",
                     "test_target_reheating_ends_above_the_bbn_floor", "test_target_the_pairs_freeze_out_after_creation",
                     "test_target_the_vacuum_today_makes_no_bodies"),
            to_find="a place's tick shares from the chronons there, counted on the stack: which ticks of a place carry "
                    "a bit when several chronons share it (one bit if any carries one, or their sum, or the mediant "
                    "of their counts, run 2500)",
            alternatives=("ratio",),
        ),
        Setting(
            name="law_light_count_cubed",
            value="n = (2 zeta(3)/pi^2) (k T/hbar c)^3",
            meaning="Borrowed (run 2791; Planck 1900, the black body's count of lights): the lights of a bath at "
                    "temperature T number n per volume, so T goes as the cube root of the lights' density and "
                    "T = T_0 (1 + z) as places are made (CRY-1570's ruler); per place of one link cubed, "
                    "(2 zeta(3)/pi^2)(T/T_P)^3",
            kind="borrowed",
            used_by=("observer.spacetime.reheating.ruler_kelvin", "observer.spacetime.reheating.lights_per_place"),
            to_find="the lights' temperature from the package's own count: a bath of chronons at a place read as "
                    "a black body (the walk's modes occupied by Bose's count at the crowd's temperature)",
        ),
        Setting(
            name="weak_per_day",
            value=1,
            meaning="alpha_W = weak_per_day/day: one per tick of a day, 1/30 (run 2372, a count match, not forced; an ansatz since 16 Dec)",
            kind="ansatz",
            used_by=("modem.modulation.tick_laws.weak_coupling", "modem.projection.weak_coupling",
                     "modem.modulation.tick_laws.weak_count_halved"),
            reaches=("test_alpha_W_and_alpha_s_in_quantum_is_alpha_over_sin_squared_theta",
                     "test_alpha_W_in_einstein_is_fermis_constant_over_the_w_mass"),
            to_find="alpha_W from the structure the way the reading point's 3/8 comes from E8's roots (a share of the "
                    "structure set equal to an angle of E8); 1/alpha_2(M_Z) = 29.585 asks for more than one per tick "
                    "(test_alpha_w_at_mz_is_the_pdgs, an expected failure). One constraint with gravity_halvings "
                    "(run 2796, ONE-511, found by a scan, in code as tick_laws.weak_count_halved): "
                    "weak_per_day 2^-gravity_halvings = 2^-120; to find: why gravity reads the weak count halved "
                    "once per tick of the year, so that the relation is derived and one of the two settings goes",
            alternatives=(0, 2, 3),
        ),
        Setting(
            name="strong_per_day",
            value=3,
            meaning="alpha_s = strong_per_day/day = 3/30 = 1/10, a third of a day, the hour (ONE-182, a working assumption)",
            kind="put in",
            used_by=("modem.modulation.tick_laws.strong_coupling", "modem.projection.strong_coupling"),
            alternatives=(1, 2, 4, 5),
        ),
        Setting(
            name="gravity_halvings",
            value=120,
            meaning="alpha_G = alpha(u) 2^-gravity_halvings: the charge's coupling halved once per tick of the body (120); 2^-127 at the hinge (run 2530, ONE-331; a count match on CODATA's alpha_G, no mechanism yet; an ansatz since 16 Dec, the other half of gravity with gravity_full_turn)",
            kind="ansatz",
            used_by=("modem.modulation.tick_laws.gravitational_coupling", "modem.projection.gravitational_coupling",
                     "modem.modulation.mass_scale.halvings_exponent",
                     "modem.modulation.mass_scale.reading_for_coupling",
                     "modem.modulation.tick_laws.weak_count_halved"),
            reaches=("test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty",
                     "test_target_the_hubble_constant_from_the_package_is_plancks",
                     "test_alpha_G_in_einstein_is_half_the_schwarzschild_radius_over_the_compton_wavelength",
                     "test_alpha_G_in_statistical_is_the_entropy_per_squared_proton_count",
                     "test_alpha_G_in_newton_is_the_gravitational_force_in_units_of_hbar_c_over_r_squared",
                     "test_information_in_einstein_is_the_bekenstein_bound",
                     "test_the_proton_mass_is_the_planck_mass_times_the_root_of_the_coupling_the_proton_reads"),
            to_find="why the charge's coupling is halved once per tick of the body, 120 times, to give gravity's: a "
                    "mechanism from the stack (one halving a tick of the year), not the count match on CODATA's alpha_G. "
                    "One constraint with weak_per_day (run 2796, ONE-511, found by a scan, in code as "
                    "tick_laws.weak_count_halved): weak_per_day 2^-gravity_halvings = 2^-120, the bare alpha_G the "
                    "same on the line (120 + k, 2^k); to find: why the halvings are 120 = 4 x 30, the year's ticks "
                    "(four frames of a day of thirty), and why they halve the weak count, which would turn the "
                    "relation from found into derived and leave gravity no setting of its own",
            alternatives=(60, 119, 121, 240),
        ),
        Setting(
            name="reading_share",
            value="unified weak angle",
            meaning="Ansatz (run 2753, ONE-482; a put-in until 16 Dec): the modem reads the couplings at the point of the projection where "
                    "the bit share omega equals sin^2 theta_W at full symmetry, 3/8 (computed on E8's roots, "
                    "modem.projection.reading_point.unified_weak_angle), so u = 2 omega - 1 = -1/4: alpha_em = 1/128, sin^2 = 15/64, "
                    "alpha_G = 2^-127. The angle is derived; that a share of the projection equals it is not. A Fraction "
                    "here reads at that omega instead",
            kind="ansatz",
            used_by=("modem.projection.reading_point.reading_share", "modem.projection.reading_point.reading_point"),
            reaches=("test_the_reading_point_is_the_only_simple_point_that_gives_alpha_at_zero",
                     "test_read_at_the_point_and_carried_down_by_qed_u_lands_on_codatas"),
            to_find="why the share of bits where the modem reads equals the full-symmetry weak angle (a lead: run 2742's "
                    "W3 has shares 3/8 photon, 5/8 Z, the same pair)",
            alternatives=("1/3", "1/4", "1/2", "3/10"),
        ),
        Setting(
            name="universe_combinations",
            value=_weyl_order_e5(),
            meaning="Ansatz (16 Dec; a put-in until then): N alpha_G^2, the universe's count over Dirac's machine count, "
                    "is |W(E5)| = 16 x beth = 1920, built from E8 (math.e8.weyl_order(5): the W(E5)-orbit of omega_5, "
                    "the units hypercube's 16 corners, times |W(E4)| = 5! = beth, a year). The same D5 reflection group "
                    "as the tick's mixed clocks <w^15, H^6> (run 2762), so one fact, not two. The count was chosen "
                    "because Planck's H0 gives N alpha_G^2 = 1919.8 +- 11.9 (run 2532, ONE-337): H0 is reached "
                    "with it, not independently predicted. Other readings of 1920: 4^3 daleth (E8's Coxeter element "
                    "cuts E12's light roots into 64 free days), and E12's light roots 2 (n - 8) 240; none forced "
                    "(tests/math/test_universe_count.py, tests/machine/test_universe_count_machine.py, "
                    "tests/observer/test_universe_count_observer.py)",
            kind="ansatz",
            used_by=("modem.modulation.tick_laws.universe_count", "observer.cosmos.count", "observer.cosmos.hubble"),
            reaches=("test_target_the_hubble_constant_from_the_package_is_plancks",
                     "test_N_alpha_G_squared_in_newton_is_the_mass_of_the_hubble_sphere"),
            to_find="why the Hubble sphere counts |W(E5)| times Dirac's count (1/alpha_G)^2: a step that derives N "
                    "from the structure (run 2762's expected failure test_target_the_universe_count_is_a_count_of_the_"
                    "structure; best lead E12's light roots, one proton mass per light root times Dirac's count)",
            alternatives=(120, 240, 1440, 3840),
        ),
        Setting(
            name="walk_turn_in_clock",
            value="m N",
            meaning="How a walker's coin turns in a clock N: theta = m N, the mass angle turns with the local clock, so a "
                    "body at rest turns by m N a tick (BOD-014, QUA-004; the rest-frame phase of the COW test). The "
                    "hops keep one link a step: the walk carries the clock, not the ruler (run 2594)",
            kind="ansatz",
            reaches=("test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase",),
            to_find="why the coin's mass angle turns with the local clock, theta = m N, from the walk on the stack rather than chosen",
            used_by=("observer.quantum.gravity_entangles.turn_in_clock",),
            alternatives=("m t", "0"),
        ),
        Setting(
            name="bit_reading",
            value="whole",
            meaning="How the bit g_t = <w^t alpha, theta> is read as a step on the links (run 2768, ONE-489; a setting since "
                    "run 2770): 'whole', v = g (tau^2 = 1 - g^2 = -3 on the 60's size-two tick; one link a step red on the 60, "
                    "run 2767); 'cosine', the cosine of the angle between the chronon and the reader theta, h = <w^t alpha, "
                    "theta>/<theta, theta> = g/2 in {0, +-1/2, +-1} (every root has norm 2), so 1 = <alpha, alpha>/2 = h^2 + "
                    "tau^2 on every tick, tau^2 in {1, 3/4, 0}, and one link a step holds per tick and over every window; "
                    "'sign', v = sgn g. The cosine is a candidate ansatz, not taken (run 2770): as the default it turns at least 22 "
                    "tests red in 14 modules, among them the CPT targets of the places and of radiation, the four holons "
                    "at rest and the places' meetings, whose set-ups are in whole links; its cost: alpha is no longer the "
                    "share of own time, sum_t tau_t = E + (sqrt3/2)(Q - s)",
            kind="interpretation",
            to_find="what forces the bit's unit: whole (the reflection's integer, the stack's level jump; theta^vee's "
                    "weight 2m) or the reader's half-norm <theta, theta>/2 (the cosine, theta's su(2) spin m, which reaches "
                    "one link a step; the 2 between them is the Cartan diagonal, law_the_bit_is_twice_spin, run 2784); and "
                    "whether the places' laws (CPT, meetings, the holons at rest) hold under the cosine with their set-ups "
                    "at twice the links",
            used_by=("modem.screen.places.Places", "modem.stack.bit_readings.velocity",
                     "modem.stack.size_two.link_path", "modem.stack.size_two.line_excess"),
            alternatives=("cosine", "sign"),
        ),
        Setting(
            name="turn_inside_each_possibility",
            value="each possibility",
            meaning="QUA-038 (old map): a body's turn follows the clock inside each possibility of the grid, the table of "
                    "joint places: each possibility carries its own counts, and the modem shows one amount for each "
                    "possibility ('each possibility'); or the modem shows one amount for all, the other body's counts "
                    "summed over its places and read once ('as read', the semiclassical reading). The first shares two "
                    "bodies at Newton's rate, the second keeps a product: the yes or no the two-mass experiment decides "
                    "(run 2594)",
            kind="interpretation",
            used_by=("observer.quantum.gravity_entangles.walk_pair", "observer.quantum.gravity_entangles.turns_at_rest"),
            alternatives=("as read",),
        ),
        Setting(
            name="tick_element",
            value="nine reflections",
            meaning="Which element of order thirty is the tick: 'nine reflections', w = s_0 s_1 ... s_8, E9's Coxeter "
                    "element (the steady part and the clocks of 2, 3, 5 side by side); or 'eight reflections', E9's node "
                    "taken back, c' = s_theta W, E8's own Coxeter element (the same three clocks multiplied, no steady "
                    "part; run 2597, tests/machine/test_two_coxeter_elements)",
            kind="interpretation",
            used_by=("machine.tick.tick_matrix", "modem.stack.levels.stack_level_after"),
            alternatives=("eight reflections",),
        ),
        Setting(
            name="echo_surface",
            value="none",
            meaning="Is there a reflecting last place outside the dark sphere's clock stop? 'none': a wave freezes at "
                    "the stop, neither passing nor coming back (observer.spacetime.freeze, runs 2706, 2710), no echoes; 'one link': "
                    "a last place echo_surface_links links (a link the Planck length) outside the stop sends a share R "
                    "back (run 2705)",
            kind="interpretation",
            used_by=("observer.spacetime.echoes.echo_amplitudes", "observer.spacetime.echoes.echo_delay_seconds"),
            alternatives=("one link",),
        ),
        Setting(
            name="echo_surface_links",
            value=1,
            meaning="the proper distance of the last place from the clock's stop, in links (a link the Planck length; "
                    "old map STA-065 has a cell at 1.311 Planck lengths); used when echo_surface = 'one link' (run 2705)",
            kind="put in",
            used_by=("observer.spacetime.echoes.echo_delay_seconds",),
            alternatives=(0, 2, 3),
        ),
        Setting(
            name="spinning_exterior",
            value="kerr",
            meaning="the spinning dark sphere's outside at all strengths: 'kerr', Kerr's form in Boyer-Lindquist "
                    "coordinates, put in; the package derives only its far part, g_t phi = -2J sin^2(theta)/r, from "
                    "the boosted rest field of a turning ring (run 2706)",
            kind="borrowed",
            to_find="Kerr's exterior at all strengths from the boosted rest field of a turning ring (the package has only its far part, g_t phi = -2J sin^2(theta)/r)",
            used_by=("observer.spacetime.spinning.kerr_ringdown", "observer.spacetime.spinning.clock_stop"),
        ),
        Setting(
            name="echo_reflectivity",
            value="thermal",
            meaning="the put-in surface's amplitude reflectivity: 'thermal', R = exp(-TURN omega/(2 kappa)), the square "
                    "root of the outside reader's weight between the pitches -omega and +omega (horizons.reader_weight, "
                    "read outside only, run 2710; Oshita, Wang, Afshordi 2020); or 'full', R = 1 (run 2705)",
            kind="interpretation",
            used_by=("observer.spacetime.echoes.echo_amplitudes",),
            alternatives=("full",),
        ),
        Setting(
            name="gravity_full_turn",
            value=OfTurn(1),
            meaning="Ansatz (run 2760): gravity's coupling is read through one more pair of unit charge screening over "
                    "one full turn of the Mercator, ln(mu'^2/m^2) = one turn, so S = (1/3 pi) 2 pi = 2/3 and "
                    "1/alpha(0) -> 1/alpha(0) - 2/3; chosen with 1 + 2 alpha/3 as a guide",
            kind="ansatz",
            used_by=("modem.translation.screening.gravitational_coupling_read_by_the_proton",
                     "observer.particles.anomalous_moment.full_turn_shift"),     # the second: run 2763, a miss
            reaches=("test_target_the_machines_alpha_G_is_codatas_within_Gs_uncertainty",
                     "test_target_the_hubble_constant_from_the_package_is_plancks"),     # the second: run 2761
            to_find="why the proton reads gravity one full turn further along the projection than the charge, with "
                    "unit charge: the full turn from the modem's projection itself; G cannot yet tell the resummed "
                    "form (+0.38 sigma) from the first order (-0.68 sigma); the Hubble constant (run 2761, -0.01 "
                    "sigma) is not an independent second hit, since 1920 was read from Planck's H0 with CODATA's "
                    "alpha_G; on the electron's line the same turn misses (run 2763: it adds pi/3 to the coefficient "
                    "of (alpha/pi)^2 against Petermann's -0.328, and moves a_e up 0.49 per cent)",
            alternatives=(OfTurn(0), OfTurn(Fraction(1, 2)), OfTurn(2)),
        ),
        Setting(
            name="law_mass_joins_hands",
            value='m psi_R^dagger psi_L + h.c.',
            meaning='Borrowed (Dirac 1928, Majorana 1937): a mass joins the two halves of opposite hand, so a mirror that gives a mass takes a left half to its own right half',
            kind="borrowed",
            used_by=("observer.particles.each_way_half.weight_that_keeps_a_state", "observer.particles.fewer_put_ins.dimension", "observer.particles.half_loop.left_still_by_the_step", "observer.particles.least_moved.day_mirrors", "observer.particles.mirror_both_ways.day_backwards_has_the_same_ticks", "observer.particles.still_turns.turns", "observer.particles.two_in_one_go.up_join_is_a_cross_product", "observer.particles.one_formula.higgs_squared",),
            to_find='the mass of a body as the swap of its two halves along the walk, with no law of mass beside it (flight, run 2937, has the walk from the swap)',
        ),
        Setting(
            name="law_mass_joins_one_spin",
            value='<J> alike on both states of a join',
            meaning='Borrowed (Wigner 1939): a mass joins two states of one spin, so a turn that mixes spins gives matter no mass',
            kind="borrowed",
            used_by=("observer.particles.one_formula.carrier_masses", "observer.particles.one_spin.landings",),
            to_find='spin one half of a chronon from the machine itself (test_switch_spin holds the targets not reached)',
        ),
        Setting(
            name="law_anomalies_cancel",
            value='sum Y = sum Y^3 = 0, and with each force',
            meaning='Borrowed (Adler 1969; Bell and Jackiw 1969; Bouchiat, Iliopoulos and Meyer 1972; Witten 1982): the anomalies of a chiral theory add up to nought; with it, places alike are three',
            kind="borrowed",
            used_by=("observer.particles.one_formula.turn", "observer.particles.three_places.all_places",),
            to_find='why the places in use must add up to nought by themselves, from the count of E8, whose 248 states always do',
        ),
        Setting(
            name="law_colourless_whole",
            value='3 x 3 x 3 and 3 x 3bar hold a colourless whole',
            meaning='Borrowed (Gell-Mann 1964): colour is never seen, so a quark is counted with a colourless whole',
            kind="borrowed",
            used_by=("observer.particles.one_formula.counted",),
            to_find='confinement from the walk with colour',
        ),
        Setting(
            name="law_second_order_join",
            value='Y_d (1 + s Y_u^dagger Y_u)',
            meaning="Borrowed: a second-order correction multiplies the join, the down quarks' by the trip through the up quarks and back; a probe of run 2895, not in the central equation",
            kind="borrowed",
            used_by=("observer.particles.round_trip.is_unit",),
            to_find='the size and the sign of the trip through the up quarks from the mirrors',
        ),
        Setting(
            name="law_koide_form",
            value='sqrt m_k = a (1 + sqrt2 cos(delta + k turn/3))',
            meaning="Koide's form (Koide 1982, in Brannen's writing of 2006). The earlier routes took it over; the central equation gives it from a stay, half a mirror there and back, and a step of the generations there and back, given that the four ways count alike (stay_and_step_alike)",
            kind="found",
            used_by=("observer.particles.compound_masses.electrons", "observer.particles.phase_power.square_phase", "observer.particles.polynomial_phase.wheel_of", "observer.particles.quark_wheel.right_downs", "observer.particles.square_and_cube.triality_squares", "observer.particles.two_phases.joining", "observer.particles.up_construction.phase",),
            found_by='observer.particles.test_nested_polynomial.test_target_koides_two_thirds_from_the_coefficients',
        ),
        Setting(
            name="nothing_told_apart",
            value="nothing is told from another that the machine does not tell apart: no place in use, no mirror, no way, no sense of a turn, no tick, neither of a body's two halves",
            meaning='Ansatz (runs 2938, 2943, 2958; ONE-697), the first sentence of the mass formula: what the mirrors do not tell apart reads alike. It leaves three places of the ring of five to matter, shares a turn evenly between the halves and lets every wait count',
            kind="ansatz",
            reaches=('test_target_like_places_are_three', 'test_target_a_bracket_is_the_nearest_that_reads_the_same_both_ways'),
            to_find='that nothing in the machine could tell them apart, as a theorem on the tick and its mirrors',
            used_by=("observer.particles.three_places.consistent_and_alike", "observer.particles.one_formula.turn"),
            alternatives=("a turn round the places only",),
        ),
        Setting(
            name="least_moved",
            value="the least is moved, by the square of the distance in E9's own form",
            meaning="Ansatz (runs 2958, 2959; ONE-697), the second sentence of the mass formula: of all that reads alike the nearest is taken. It picks the tick's nine mirrors, the mirror between the halves and the step of the generations",
            kind="ansatz",
            reaches=('test_target_the_least_moved_leaves_photon_and_gluons', 'test_target_the_equations_twenty_mirrors_and_five_eighths'),
            to_find='the least distance from a sum over all ways, as the least action comes from the sum over histories',
            used_by=("observer.particles.least_moved.picked_kind", "observer.particles.one_formula.higgs_squared"),
            alternatives=("the fewest ticks",),
        ),
        Setting(
            name="stay_and_step_alike",
            value='the four ways count alike, not the three neighbours',
            meaning="Ansatz (run 2956, beside_the_mirror): staying and stepping, each there and back, count a quarter each. With it Koide's number is 2/3 at every angle; with the three neighbours alike it is not",
            kind="ansatz",
            reaches=('test_target_koide_from_four_ways_alike',),
            to_find='the weight of staying against stepping from the two sentences',
            used_by=("observer.particles.beside_the_mirror.koide", "observer.particles.one_formula.bracket"),
            alternatives=("the three neighbours alike",),
        ),
        Setting(
            name="three_steps_plus",
            value='round the three generations the step comes back to 1 and not to -1',
            meaning='Ansatz (runs 2956, 2961): three steps of the generations come back with a plus sign. The minus sign moves the angle by half a step and loses the charged leptons',
            kind="ansatz",
            reaches=('test_target_the_charged_leptons',),
            to_find='the sign of the lifted generation cycle on matter from the machine',
            used_by=("observer.particles.shift_order._generation_step", "observer.particles.row_of_brackets._half_a_step", "observer.particles.one_formula.bracket"),
            alternatives=("to minus one",),
        ),
        Setting(
            name="ticks_gathered",
            value='a side of the step is taken tick by tick first and as one for all ticks second',
            meaning="Ansatz (run 2927, shift_order; ONE-666): the even ticks of a frame are gathered together and the odd ones together before the shifts are taken against each other. Then what two shifts leave is the turn delta = p_+ p_-/E^2; in the ticks' own order they leave 10/243 and 2/243",
            kind="ansatz",
            reaches=('test_target_weyls_relation', 'test_target_the_charged_leptons'),
            to_find="delta from the shifts in the ticks' own order",
            used_by=("observer.particles.one_formula.phase", "observer.particles.shift_order.step_angle", "observer.particles.day_and_height.angle"),
            alternatives=("in their own order",),
        ),
        Setting(
            name="down_quark_in_its_proton",
            value='the proton',
            meaning='Ansatz (run 2963; ONE-705), chosen with the measured masses in view: a down quark is counted with the proton it is in and not by itself (650/2601). Of the wholes of up to three quarks only the proton and a charged meson give its three generations one angle',
            kind="ansatz",
            reaches=('test_target_a_down_quark_has_one_angle_for_its_generations_in_two_wholes_alone',),
            to_find='why the day counts a down quark in a whole and an up quark by itself',
            used_by=('observer.particles.one_formula.counted',),
            alternatives=("itself",),
        ),
        Setting(
            name="quark_stretch_by_charge",
            value="the electron's charge over the quark's",
            meaning="Ansatz (runs 2964, 2970; ONE-714): the stretch along the one direction no part of the formula sees is the electron's charge over the quark's, 3 for the down quarks and 3/2 for the up quarks. The measured ratios ask for a few per cent more",
            kind="ansatz",
            reaches=('test_target_down_quarks_and_leptons_are_balanced',),
            to_find='the size of the stretch from the machine, and the few per cent that are missing',
            used_by=('observer.particles.day_and_height.height',),
            alternatives=("none",),
        ),
    ]
    for e in entries:
        assert e.kind in _VALID_KINDS, e
        assert len(e.used_by) >= 1, e
        if e.kind == "borrowed":
            assert bool(e.to_find.strip()), f"borrowed entry {e.name!r} must set to_find"
        if e.kind == "found":
            assert bool(e.found_by.strip()), f"found entry {e.name!r} must set found_by"
        if e.kind == "ansatz":
            assert isinstance(e.reaches, tuple) and all(r.strip() for r in e.reaches) and e.reaches \
                and e.to_find.strip(), f"ansatz {e.name!r} must set reaches (a tuple of target tests) and to_find"
    return {e.name: e for e in entries}


DEFAULTS: dict[str, Setting] = _make_defaults()
SETTINGS: dict[str, Setting] = copy.deepcopy(DEFAULTS)
_ALIASES: dict[str, str] = {"base_field": "gravity_base_field"}


def format_setting_value(value: Any) -> str:
    """Format a Setting value as a string suitable for PHYSICS_SET='name=value'."""
    if isinstance(value, OfTurn):
        return f"OfTurn({value.part})"
    if isinstance(value, Fraction):
        return f"{value.numerator}/{value.denominator}"
    if isinstance(value, str):
        return value
    return repr(value)


def parse_setting_value(name: str, raw: str) -> Any:
    """Parse a string from PHYSICS_SET into the typed value expected by Setting `name`."""
    canon = _ALIASES.get(name.strip(), name.strip())
    default = DEFAULTS[canon].value
    text = raw.strip()
    if isinstance(default, bool):
        low = text.lower()
        if low in ("true", "1"):
            return True
        if low in ("false", "0"):
            return False
        raise ValueError(f"Setting {canon!r} expects bool, got {raw!r}")
    if isinstance(default, OfTurn):
        inner = text[7:-1].strip() if text.startswith("OfTurn(") and text.endswith(")") else text
        return OfTurn(inner)
    if isinstance(default, Fraction):
        return Fraction(text)
    if isinstance(default, int):
        return int(text)
    if isinstance(default, float):
        return float(Fraction(text)) if "/" in text else float(text)
    if isinstance(default, tuple):
        val = ast.literal_eval(text)
        if not isinstance(val, (tuple, list)):
            raise ValueError(f"Setting {canon!r} expects tuple, got {raw!r}")
        return tuple(val)
    if isinstance(default, dict):
        val = ast.literal_eval(text)
        if not isinstance(val, dict):
            raise ValueError(f"Setting {canon!r} expects dict, got {raw!r}")
        return val
    return text


def _set_from_environment() -> None:
    """PHYSICS_SET="name=value;name2=value2" sets settings at import (run 2597: a whole test module run under another
    switch, e.g. PHYSICS_SET="tick_element=eight reflections"; run 2785: typed parsing). DEFAULTS are untouched, so
    reset() returns to them."""
    import os
    for item in filter(None, (s.strip() for s in os.environ.get("PHYSICS_SET", "").split(";"))):
        name, _, value = item.partition("=")
        canon = _ALIASES.get(name.strip(), name.strip())
        SETTINGS[canon].value = parse_setting_value(canon, value)


_set_from_environment()


# ---- the price list of numbers by storey (13 Dec) -------------------------------------------------------------------
# A number's class says the lowest storey where it may be used:
#   whole, rational  the machine (E8's roots carry whole numbers and halves; shares in the machine are rationals)
#   algebraic        the machine too (sqrt5, hence phi, sits inside E8: the icosians)
#   modem            E9: pi and e (full turns, Mercator's logarithms)
#   measured         the screen only: a bare measured real, not allowed as an input; each is listed with the machine
#                    number it is read as and the modem's gap. Their count is the score to drive to zero.
#   switch           a choice of form, not a number
NUMBER_CLASSES = ("whole", "rational", "algebraic", "modem", "measured", "switch")
STOREY_OF_CLASS = {"whole": "machine", "rational": "machine", "algebraic": "machine", "modem": "modem",
                   "measured": "screen", "switch": "-"}
MACHINE_MODULES = ("math.e8", "machine")  # modules that may receive machine numbers only


@dataclass(frozen=True)
class NumberClass:
    number: str              # one of NUMBER_CLASSES
    exact: Any = None        # the closed form: an int or Fraction (whole, rational), a float expression (algebraic,
                             # modem: checked numerically against the setting's value)
    form: str = ""           # the closed form as written
    machine: Any = None      # measured only: the machine number it is read as
    record: str = ""         # measured only: where the modem's gap is worked out


def _prices() -> dict[str, NumberClass]:
    from fractions import Fraction as Fr
    return {
        "eps": NumberClass("whole", 1, "1 (the unit)"),
        "k_B": NumberClass("whole", 1, "1 (the unit)"),
        "turn": NumberClass("modem", 2 * math.pi, "2 pi (one full turn)"),
        "mass_angle": NumberClass("modem", math.pi / 4, "pi/4 = turn/8"),
        "a_B": NumberClass("whole", 4, "4"),
        "g": NumberClass("modem", math.pi / 4, "pi/4 = turn/8"),
        "alpha_em": NumberClass("measured", machine=Fr(1, 128), form="the fine-structure constant (CODATA 2022)",
                                record="ONE-158, ONE-159 (1/128 = alpha*omega/30 at the hinge; the modem's 9.036)"),
        "helium4_binding": NumberClass("measured", form="the He-4 binding energy (IAEA)", record="ONE-176 (the light nuclei: He-4 28.38 at kappa = m c^2/ℸ)"),
        "deuteron_binding": NumberClass("measured", form="the deuteron binding energy (IAEA)", record="ONE-175 (sets x_d at kappa = m c^2/ℸ)"),
        "chart_pair": NumberClass("measured", form="5.2800 MeV, fitted", record="observer.nuclei.chart (cluster chart, 2457 nuclides)"),
        "chart_count": NumberClass("measured", form="1.0309 MeV, fitted", record="observer.nuclei.chart (cluster chart, 2457 nuclides)"),
        "chart_push": NumberClass("whole", 1, "1"),
        "chart_layer": NumberClass("rational", Fr(1, 4), "1/4"),
        "chart_inner": NumberClass("whole", 1, "1"),
        "chart_inner_range": NumberClass("whole", (8, 28), "(8, 28): the tetrahedron of 8 to nickel-56's 28"),
        "chart_odd": NumberClass("whole", 1, "1"),
        "chart_left_out": NumberClass("whole", 1, "1 pair"),
        "chart_closures": NumberClass("whole", (0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258),
                                      "2 (T_(k-1) + k) and the tetrahedra 8, 20"),
        "chart_bit_positions": NumberClass("whole", 20, "20 = two rings of ten"),
        "mass_ratio_mp_me": NumberClass("measured", machine=1, form="1836.152673426 (CODATA 2022); machine: mirror roots of equal weight",
                                        record="ONE-178"),
        "electric_coupling": NumberClass("modem", math.pi / 4, "pi/4 = turn/8"),
        "shell_drop": NumberClass("rational", Fr(1, 2), "1/2"),
        "reflection_order": NumberClass("whole", (4, 2, 3, 5, 1, 6, 7, 8, 0), "the nine reflections' order"),
        "phase_window_radius_sq": NumberClass("whole", 2, "2"),
        "cut_and_project_window": NumberClass("whole", 1, "1"),
        "cut_and_project_radius": NumberClass("whole", 6, "6"),
        "observer_depth": NumberClass("modem", math.log(2) / 2, "ln2/2"),
        "boltzmann_day_period": NumberClass("whole", 30, "30"),
        "nucleon_spin_split": NumberClass("rational", Fr(1, 4), "1/4"),
        "fk_alpha": NumberClass("rational", Fr(1, 4), "1/4"),
        "weak_per_day": NumberClass("whole", 1, "1"),
        "strong_per_day": NumberClass("whole", 3, "3"),
        "gravity_halvings": NumberClass("whole", 120, "120 = the body"),
        "universe_combinations": NumberClass("whole", 1920, "1920"),
        "reading_share": NumberClass("switch"),
        "scoreboard_close": NumberClass("rational", Fr(1, 1000), "1/1000: one part in a thousand"),
        "echo_surface_links": NumberClass("whole", 1, "1 link"),
        "white_dwarf_helium_layer": NumberClass("rational", Fr(1, 100), "1/100"),
        "white_dwarf_hydrogen_layer": NumberClass("rational", Fr(1, 10000), "1/10000"),
        "lamb_form_factor_slope": NumberClass("rational", Fr(11, 24), "11/24"),
        "lamb_anomalous_moment": NumberClass("rational", Fr(3, 8), "3/8"),
        "lamb_next_order": NumberClass("modem", 4 * (1 + 11 / 128 - math.log(2) / 2) + 5 / 48,
                                       "4(1 + 11/128 - ln2/2) + 5/48"),
        "lamb_two_loop_kallen_sabry": NumberClass("rational", Fr(-82, 81), "-82/81"),
        "lamb_two_loop_slope": NumberClass("modem", -4819 / 5184 - 49 / 72 * _zeta(2) + 3 * _zeta(2) * math.log(2)
                                           - 3 / 4 * _zeta(3),
                                           "-4819/5184 - (49/72) zeta(2) + 3 zeta(2) ln2 - (3/4) zeta(3)"),
        "lamb_two_loop_moment": NumberClass("modem", 197 / 144 + _zeta(2) / 2 - 3 * _zeta(2) * math.log(2)
                                            + 3 / 4 * _zeta(3),
                                            "197/144 + zeta(2)/2 - 3 zeta(2) ln2 + (3/4) zeta(3)"),
        "hydrogen_scale": NumberClass("switch"),
        "gravity_full_turn": NumberClass("modem", 2 * math.pi, "2 pi (one full turn)"),
        "ring_place_set_aside": NumberClass("whole", 0, "0: one of the ring's five places"),
        **{n: NumberClass("switch") for n in ("nothing_told_apart", "least_moved", "stay_and_step_alike", "three_steps_plus", "ticks_gathered", "down_quark_in_its_proton",
                                               "quark_stretch_by_charge", "body_reads_own_field", "moving_source_reading", "lens_plane", "link_order", "joins_keep", "chronons_meeting", "meeting_rules", "meeting_by_demodulation", "meeting_weights", "coupling_per_light", "light_heading", "chronon_placement", "antibody_reading", "one_exchange_amplitude", "body_one_sign", "body_co_moving", "place_merge", "modem_placement", "net_potential", "coulomb_attraction", "jaynes_1s_target", "place_order", "meeting_adds_place", "first_creation_reading", "density_to_shares",
                                               "observer_directions_continuous", "walk_turn_in_clock",
                                               "turn_inside_each_possibility", "tick_element", "one_i", "echo_surface", "echo_reflectivity", "spinning_exterior",
                                               "reading_direction_is_hopf_image")},
    }


PRICES: dict[str, NumberClass] = _prices()



def number_class(name: str) -> NumberClass:
    """The price of a put-in or given setting: its number class and closed form (KeyError if it has none)."""
    return PRICES[_canonical_name(name)]


def measured_reals() -> list[str]:
    """The bare measured reals still put in: the score to drive to zero."""
    return [n for n, c in PRICES.items() if c.number == "measured"]


@dataclass(frozen=True)
class ReadingLabel:
    """a measured real of the ledger as a label on its machine number (moved here from the dictionary on 18 Dec: a view
    of the ledger, not a name with what the machine computes for it)"""
    name: str          # the setting
    machine: Any       # the machine number it is read as
    measured: Any      # the value people measured
    record: str        # where the modem's gap is worked out


def readings() -> list[ReadingLabel]:
    """every measured real of the settings, as a label on its machine number"""
    return [ReadingLabel(n, number_class(n).machine, get(n), number_class(n).record) for n in measured_reals()]


def _canonical_name(name: str) -> str:
    return _ALIASES.get(name, name)


def setting(name: str) -> Setting:
    """Return the live Setting object for `name`."""
    canon = _canonical_name(name)
    if canon not in SETTINGS:
        raise KeyError(f"Unknown setting: {name!r}")
    return SETTINGS[canon]


def get(name: str) -> Any:
    """Return the current value of setting `name`; a fraction of the turn (OfTurn) is read at the current turn."""
    v = setting(name).value
    if isinstance(v, OfTurn):
        return v.at(setting("turn").value)
    return v


def set(name: str, value: Any) -> Any:
    """Set `name` to `value` in live SETTINGS and return the new value."""
    s = setting(name)
    s.value = value
    return value


def reset(name: str | None = None) -> None:
    """Reset one setting (or all settings when name is None) back to DEFAULTS."""
    if name is None:
        for k, d in DEFAULTS.items():
            SETTINGS[k].value = copy.deepcopy(d.value)
        return
    canon = _canonical_name(name)
    if canon not in DEFAULTS:
        raise KeyError(f"Unknown setting: {name!r}")
    SETTINGS[canon].value = copy.deepcopy(DEFAULTS[canon].value)


@contextmanager
def override(**kwargs: Any):
    """Temporarily override settings in `SETTINGS` and restore previous values on exit: the values themselves, so a
    fraction of the turn (OfTurn) comes back as one and not as the float read at the turn of the moment."""
    prev = {k: copy.deepcopy(setting(k).value) for k in kwargs}
    try:
        for k, v in kwargs.items():
            set(k, v)
        yield
    finally:
        for k, v in prev.items():
            set(k, v)


def snapshot() -> dict[str, Any]:
    """The live value of every setting, copied: what `changed_since` compares with and `restore` puts back."""
    return {k: copy.deepcopy(s.value) for k, s in SETTINGS.items()}


def changed_since(before: dict[str, Any]) -> list[str]:
    """The settings whose live value differs, in type or in value, from a snapshot's (sorted)."""
    return sorted(k for k, v in before.items()
                  if type(SETTINGS[k].value) is not type(v) or SETTINGS[k].value != v)


def restore(before: dict[str, Any]) -> None:
    """Put every setting back to a snapshot's value."""
    for k, v in before.items():
        SETTINGS[k].value = copy.deepcopy(v)


def by_kind(kind: str) -> list[Setting]:
    """List all settings of a given kind ('given', 'put in', 'interpretation', 'borrowed', or 'found')."""
    if kind not in _VALID_KINDS:
        raise ValueError(f"kind must be one of {_VALID_KINDS}, got {kind!r}")
    return [s for s in SETTINGS.values() if s.kind == kind]


def counts_by_kind() -> dict[str, int]:
    """Return {kind: count} across all five config kinds."""
    return {k: len(by_kind(k)) for k in _VALID_KINDS}


def borrowed_laws() -> list[Setting]:
    """Return all entries currently marked 'borrowed'."""
    return by_kind("borrowed")


def found_laws() -> list[Setting]:
    """Return all entries marked 'found' (derived from the structure and verified by test)."""
    return by_kind("found")


def ledger() -> str:
    """Return counts by kind and the list of borrowed (plus found) laws with to_find / found_by."""
    counts = counts_by_kind()
    lines: list[str] = ["=== PHYSICS.CONFIG LEDGER ===", "Counts by kind:"]
    for k in _VALID_KINDS:
        lines.append(f"  {k:16s}: {counts[k]}")
    lines.append(f"  {'total':16s}: {sum(counts.values())}")
    lines.append("")
    lines.append(f"Borrowed laws ({counts['borrowed']}):")
    for s in borrowed_laws():
        lines.append(f"  - {s.name} ({s.value})")
        lines.append(f"      to_find : {s.to_find}")
        lines.append(f"      used_by : {', '.join(s.used_by)}")
    lines.append("")
    lines.append(f"Found laws ({counts['found']}):")
    for s in found_laws():
        lines.append(f"  - {s.name} ({s.value})")
        lines.append(f"      found_by: {s.found_by}")
        lines.append(f"      used_by : {', '.join(s.used_by)}")
    lines.append("")
    lines.append("Price list of put-in numbers (by class):")
    for cls in NUMBER_CLASSES:
        names = [n for n, c in PRICES.items() if c.number == cls]
        lines.append(f"  {cls:10s} ({STOREY_OF_CLASS[cls]:7s}): {len(names):2d}  {', '.join(names)}")
    for n in measured_reals():
        c = PRICES[n]
        lines.append(f"  measured {n}: read as {c.machine} through the modem ({c.record})")
    lines.append(f"Score (measured reals put in): {len(measured_reals())}")
    return "\n".join(lines)


def summary() -> str:
    """Human-readable summary table of all settings grouped by kind."""
    lines: list[str] = []
    for k in _VALID_KINDS:
        lines.append(f"[{k}]")
        for s in by_kind(k):
            extra = f" | to_find: {s.to_find}" if s.to_find else ""
            if s.found_by:
                extra += f" | found_by: {s.found_by}"
            lines.append(f"  {s.name:28s} = {s.value!r}   # {s.meaning} ({', '.join(s.used_by)}){extra}")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Inspect physics.config settings and borrowed-law ledger.")
    parser.add_argument("--ledger", action="store_true", help="Print counts by kind and borrowed laws with to_find.")
    args = parser.parse_args(argv)
    if args.ledger:
        print(ledger())
    else:
        print(summary())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
