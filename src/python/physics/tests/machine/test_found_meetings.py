"""The found meetings wired into the raster, the chronons and the modem, and every target swept both ways (run 2731).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Runs 2725 to 2728 found the meeting instead of putting it in (modem.screen.photon, math.e8.bracket, modem.screen.meetings): two
opposite chronons (a, -a), the bracket's annihilation case, become two lights, the W pair travelling apart with the
pair's root carried as the polarisation,

    (a, -a)  ->  (L(a, e), L(-a, -e)),    L(H, e): polarisation H riding on e u2,  e = sign(a) (modem.stack.signs),

and two such lights meeting give the pair back; every other two pass (the one rule: a meeting is only read). The
raster, the chronons and the modem still met by the put-in modes (the raster's True, 'light', 'fuse', 'pass', the chronons'
'annihilate', 'fuse', 'reflect', 'recoil', the modem's merge). The switch `meeting_rules` ('put in' or 'found', config)
makes all three meet by the found rule instead. The targets, each with its source:

    1. Dirac 1930: e- e+ alone at one place go to two lights, back to back at light's speed, 511 keV each (PDG m_e).
    2. Breit and Wheeler 1934: two lights meeting make the pair back; and the run is undone exactly (a step back).
    3. Charge is kept at every meeting (Franklin; every textbook), on a gas under the found rule.
    4. Lueders 1954, Pauli 1955: CPT whole, the raster's reversal carries the run back into a run forward.
    5. The chronons and the modem: Dirac's two lights in E12, at light's speed (null for E12's form), nothing ended.
    6. One set of labels (rule 22b): every module names a root as physics.observer.dictionary does; +-u2 are the W pair.
    7. Light meets the measured tables (queue L3): Bohr 1913, a light emitted or absorbed between two levels carries
       their difference, h nu = E_2 - E_1, for every CODATA 2022 hydrogen interval (Table XI, physics.data) and NIST's
       Lyman alpha; the Lamb shift (CODATA A29); hydrogen's 21 cm line (Fermi 1930, from CODATA's constants); a light
       is absorbed by a body it meets.

The sweep (`sweep`, slow): every module that reads a meeting (test_knock_sweeps.KNOCK_MODULES) run with the put-in modes
and with the found rule, each in a subprocess (PHYSICS_SET="meeting_rules=found"); the table says which expected
failures are reached and which passing tests go red.

Run:  PYTHONPATH=src/python python -m physics.tests.machine.test_found_meetings
"""
from __future__ import annotations

import os
import subprocess
import sys
from fractions import Fraction as F
from typing import Any

import numpy as np

from physics import config
from physics.math import e8
from physics.math.counts import DAY, ROOT_COUNT
from physics.data import codata, codata_transitions as CT, nist, pdg
from physics.modem.screen import meetings as M
from physics.modem.screen import meeting_rule as P
from physics.modem.screen import raster as E
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import raster_meetings as MP
from physics.modem.screen import photon as P0

SLOW: list[str] = []
RULES = ('put in', 'found')


def _found() -> Any:
    return config.override(meeting_rules='found')


def _pair_raster(L: int = 64) -> tuple[MP.Raster, int]:
    """An electron and a positron alone on one pixel, the raster's put-in mode True (the switch replaces it)."""
    p = MP.Raster(L, 'ii')
    p.meet = True
    e = int(E.roots_of('e', (0,))[0])
    p.add([(L // 2, L // 2), (L // 2, L // 2)], [e, int(E.NEG[e])])
    return p, e


# ------------------------------------------------------------------------------------------------ the switch
def test_the_switch_is_one_setting() -> None:
    """`meeting_rules` is one Setting of config: 'put in' (the modes the callers set) or 'found' (the found rule for the
    raster, the chronons and the modem), read by the three engines."""
    s = config.SETTINGS['meeting_rules']
    assert s.value in RULES and s.kind == 'put in'
    assert set(s.used_by) == {'modem.screen.raster.Raster', 'modem.screen.chronons.Chronons', 'modem.screen.places.Places'}
    for rule in RULES:
        with config.override(meeting_rules=rule):
            assert config.get('meeting_rules') == rule


def test_the_rasters_found_meeting_is_the_photon_meeting() -> None:
    """A guard: under the switch every opposite pair alone on a pixel, at every phase of the day, leaves the raster's
    meeting as modem.screen.meeting_rule.meet makes it: the shown roots are the lights' moves (w^t of e u2), the hidden ones their
    polarisations (tick-0 frame); and meeting again gives the pair back."""
    with _found():
        for a in M.mirrors():
            for t in (0, 1, 7):
                p = MP.Raster(16, 'ii')
                p.meet = 'fuse'
                p.t = t
                at = int(E.TICK_POW[t][a])
                p.add([(8, 8), (8, 8)], [at, int(E.NEG[at])])
                p._meeting()
                L1, L2 = P.meet(M.root_state(at), M.root_state(int(E.NEG[at])), t)
                assert [int(x) for x in p.root] == [P.shown_root(L1, t), P.shown_root(L2, t)], (a, t)
                assert p.hid is not None                   # hidden in the tick-0 frame, the light's pol in the tick's
                assert [tuple(int(v) for v in E.R[E.TICK_POW[t][h]]) for h in p.hid] == [L1.pol, L2.pol]
                p._meeting()
                assert [int(x) for x in p.root] == [at, int(E.NEG[at])]


# ------------------------------------------------------------------------------------------------ targets on the raster
def test_target_dirac_on_the_raster_two_lights_back_to_back_at_511_kev() -> None:
    """Dirac 1930 on the raster: an electron and a positron alone on one pixel go to two lights at their first tick; each
    shows +-u2 (|sigma| = 2), the two move opposite with proper time nought (T = links forward minus back = 0, null for
    E12's form) and space moved, and each carries in the forced form the energy of one electron, m_e c^2 = 511 keV."""
    m_e_kev = pdg.mass("S003").value * 1000
    with _found():
        p, e = _pair_raster()
        p.step()
        assert sorted(int(abs(s)) for s in E.SIGMA[p.root]) == [2, 2]
        c0 = p.c.copy()
        p.step(4)
        d = (p.c - c0).astype(np.int64)
        assert (d[0] == -d[1]).all() and d[0].any()
        for k in range(2):
            T, x = P0.lifted(d[k])
            assert T == 0 and (x != 0).any()
            assert p.hid is not None
            kev = float(P.energy(E.R[int(p.hid[k])]) / P.energy(E.R[e])) * m_e_kev
            assert abs(kev - m_e_kev) < 1e-9 and abs(kev - 511) < 0.01


def test_target_breit_wheeler_on_the_raster_two_lights_make_the_pair_back() -> None:
    """Breit and Wheeler 1934 (STAR 2021): two lights make the pair. On a 64 x 64 raster a line of electron-positron
    pairs goes to lights; the lights come round the raster, meet head on and give the pairs back; and a step back to
    the start undoes everything exactly."""
    with _found():
        p = MP.Raster(64, 'ii')
        p.meet = True
        e = int(E.roots_of('e', (0,))[0])
        for root in (e, int(E.NEG[e])):
            for k in range(-6, 7):
                p.add((32 + k, 32 - k), root)
        c0, r0 = p.c.copy(), p.root.copy()
        p.step()
        assert int((np.abs(E.SIGMA[p.root]) == 2).sum()) == len(r0)
        back = False
        for _ in range(240):
            p.step()
            back = back or set(E.at_tick_zero(p.root, p.t).tolist()) == {e, int(E.NEG[e])}
        assert back
        p.unstep(p.t)
        assert (p.c == c0).all() and (p.root == r0).all()


def test_target_charge_is_kept_at_every_meeting_on_a_gas() -> None:
    """Charge conservation: a gas of 3000 chronons on a 32 x 32 raster under the found rule for sixty ticks keeps the sum
    of the shown charges at every tick, the found rule acts (some pairs meet), and the run comes back exactly. A chronon
    held in a fusion (run 2743: the bracket's fusion shows a + b on the other) is not shown."""
    with _found():
        p = MP.Raster(32, 'ii')
        p.meet = 'light'
        p.add_gas(3000, seed=5)
        q0 = float(E.CHARGE[E.at_tick_zero_arr(p.root, p.t)][MP._shown(p)].sum())
        r0, c0 = p.root.copy(), p.c.copy()
        met = 0
        for _ in range(60):
            p.step()
            met += p.met[0]
            assert abs(float(E.CHARGE[E.at_tick_zero_arr(p.root, p.t)][MP._shown(p)].sum()) - q0) < 1e-9
        assert met > 0
        p.unstep(60)
        assert (p.root == r0).all() and (p.c == c0).all()


@expected_failure("the conjugated meeting is not the meeting: c0 keeps u2 (a light's move) but not the raster's sign "
                  "(sign(c0 a) != sign(a) on 148 of 240 roots, run 2728); -c0 keeps those signs but negates u2, the "
                  "move; either way the reversed run puts the lights on the opposite moves: the pair alone runs back, a "
                  "gas of 3000 does not (10 chronons, 5 of its 16 meetings in 24 ticks, differ for each sign)")
def test_target_cpt_the_rasters_reversal_runs_the_found_meeting_back() -> None:
    """Lueders 1954, Pauli 1955: CPT whole. Under the found rule the raster's reversal Theta (raster.reverse, either sign
    of c0) carries the run back into a run forward, theta(unstep^n S) = step^n theta(S), for an electron and a positron
    on one pixel and for a gas of 3000."""
    def seen(p: MP.Raster) -> tuple[Any, ...]:
        return (p.pixels().tolist(), p.root.tolist(), None if p.hid is None else p.hid.tolist())

    with _found():
        starts = []
        q, _ = _pair_raster(32)
        starts.append(q)
        g = MP.Raster(32, 'ii')
        g.meet = 'light'
        g.add_gas(3000, seed=5)
        starts.append(g)
        for s in starts:
            s.step(24)
            ok = False
            for sign in (1, -1):
                back = E.copy_raster(s)
                back.unstep(24)
                fwd = MP.reverse(s, sign)
                fwd.step(24)
                ok = ok or seen(MP.reverse(back, sign)) == seen(fwd)
            assert ok


# ------------------------------------------------------------------------------------------------ the chronons and the modem
def _chronons_pair() -> Any:
    """An electron (the raster's first 'e' root) and its positron placed so that the modem brings them to one point at
    tick 7, as test_chronons places every pair (the opposite one 2 sum_(s<7) g_s n_L(s) away)."""
    from physics.math.e8 import Root
    from physics.modem.screen import chronons as chronons
    from physics.modem.stack import links as Lk
    from physics.modem.screen.places import Places
    a = Root(e8.ROOTS[int(E.roots_of('e', (0,))[0])])
    wd = chronons.Chronons()
    d = [0, 0, 0, 0]
    for s in range(7):
        d[Lk.link(s)] += 2 * wd.bit(Root(int(v) for v in np.linalg.matrix_power(wd.w, s) @ np.array(a, dtype=np.int64)))
    pl = Places(chronons.Chronons())
    pl.add([a], tag='e')
    pl.add([-a], at=tuple(d), tag='e+')
    return pl


def test_target_dirac_in_the_chronons_two_lights_nothing_ended() -> None:
    """Dirac 1930 in E12 (modem.screen.chronons with modem.screen.places): the electron and the positron the modem brings to one point
    meet once; under the found rule nothing ends, both go on as the two lights (their roots +-u2 in opposite phase,
    the pair's roots carried as polarisations), the charge is kept, and a step back to the start undoes it exactly."""
    with _found():
        pl = _chronons_pair()
        roots0 = [c.root for c in pl.chronons.chronons]
        pl.step(10)
        w = pl.chronons
        assert len(w.events) == 1 and w.events[0][1] == 'light'
        assert len(w.alive) == 2 and not pl.ended
        idx = [e8.INDEX[c.root] for c in w.alive]
        assert sorted(int(E.at_tick_zero(int(i), w.t)) for i in idx) == sorted([E.U2POS, E.U2NEG])
        assert [c.pol for c in w.alive] == [roots0[0], roots0[1]]
        assert sum(float(E.CHARGE[int(i)]) for i in idx) == 0
        pl.unstep(10)
        assert [c.root for c in w.chronons] == roots0 and not w.events and all(c.pol is None for c in w.chronons)


def test_the_chronons_under_the_found_rule_runs_back_exactly() -> None:
    """A guard (rule 21): the gas of 200 pairs aimed to meet (test_conservation._gas) under the found rule, a year forward
    and a year back: every root, polarisation, death and place comes back and the observer's log empties. On the modem's
    link order the lights the pairs make stay near and meet again: over the year 52 pairs become lights and 52 pairs of
    lights become the pairs again; 4 pairs fuse by the bracket (run 2743: [E_a, E_b] = N E_(a+b) where a + b is a
    root) and are given back on the way back."""
    from collections import Counter
    from physics.modem.modulation import loop as Lp
    from physics.tests.machine.test_conservation import _gas
    with _found():
        w = _gas("fuse")
        start = [(c.root, c.died, c.pol) for c in w.chronons.chronons], [(tuple(p.c), p.merged_into) for p in w.places]
        w.step(Lp.YEAR)
        assert Counter(e[1] for e in w.chronons.events) == Counter({'light': 52, 'pair': 52, 'fuse': 4})
        w.unstep(Lp.YEAR)
        assert ([(c.root, c.died, c.pol) for c in w.chronons.chronons], [(tuple(p.c), p.merged_into) for p in w.places]) == start
        assert not w.chronons.events


@expected_failure("on the modem's link order (link_order, 0 1 2 3 1 0 3 2) a lone u2 moves (-1, 1, -1, 1) a period, "
                  "T = 0 but 4 units of space in 60 ticks (60 on the raster's order t mod 4): the two lights stay near, "
                  "meet 8 ticks later and make the pair back, light and pair alternating (events at ticks 3, 11, 12, 20, "
                  "21, ...); over ticks 8 to 16 each light moves (0, 0, 0, +-1), T = +-1. On 't mod 4' they part at once")
def test_target_the_chronons_lights_move_at_light_speed() -> None:
    """The photon is massless (E = |p| c), on the modem's places too: after the meeting the two lights' places move
    apart with proper time nought over eight ticks (T = sum of the link moves = 0, null for E12's form), space moved."""
    with _found():
        pl = _chronons_pair()
        pl.step(8)
        a, b = (list(p.c) for p in pl.places)
        pl.step(8)
        for p, c0 in zip(pl.places, (a, b)):
            d = np.array([int(x - y) for x, y in zip(p.c, c0)], dtype=np.int64)
            T, x = P0.lifted(d)
            assert T == 0 and (x != 0).any()


# ------------------------------------------------------------------------------------------------ one set of labels
# Machine modules that still read a root's name (particles.particle(r).name), each with why: the guard fails on a new
# one and on one paid but still listed. Names are the observer's (physics.observer.dictionary); the machine runs on roots.
NAMING_DEBTS: dict[str, str] = {
}


def _machine_name_readers() -> dict[str, list[str]]:
    """Machine module -> what in it names a root: a particle's .name read, a table named KIND, an import of labels."""
    import ast
    import pathlib
    out: dict[str, list[str]] = {}
    for f in sorted((pathlib.Path(E.__file__).parents[2] / "machine").glob('*.py')):
        tree = ast.parse(f.read_text())
        found = []
        for node in ast.walk(tree):
            if (isinstance(node, ast.Attribute) and node.attr == 'name' and isinstance(node.value, ast.Call)
                    and getattr(node.value.func, 'attr', getattr(node.value.func, 'id', '')) == 'particle'):
                found.append(f'particle().name, line {node.lineno}')
            elif isinstance(node, ast.Name) and node.id == 'KIND' and isinstance(node.ctx, ast.Store):
                found.append(f'KIND, line {node.lineno}')
            elif isinstance(node, (ast.Import, ast.ImportFrom)):
                mods = [a.name for a in node.names] + ([node.module] if isinstance(node, ast.ImportFrom) and node.module else [])
                if any(m == 'physics.observer.dictionary' or m.startswith('physics.observer.dictionary.') for m in mods) or (isinstance(node, ast.ImportFrom) and node.module == 'physics.observer'
                                                and any(a.name == 'dictionary' for a in node.names)):
                    found.append(f'imports dictionary, line {node.lineno}')
        if found:
            out[f.stem] = found
    return out


def test_no_machine_module_names_a_root_and_every_name_lives_in_the_dictionary() -> None:
    """Rule 22b, one set of labels (the coordinator, 16 Dec: the machine side may not read the labels; names are the
    observer's): the raster carries no names (no KIND), no machine module reads physics.observer.dictionary or a root's name beyond
    the listed debts, and the observer names every root through physics.observer.dictionary (root_name, root_label): +-u2 are the W
    pair, not 'light' (light is the reading of two W in opposite phase, modem.screen.photon); a raster's vertex rows carry
    roots, named by dictionary.vertex_names."""
    from physics.observer import dictionary
    assert not hasattr(E, 'KIND')
    readers = _machine_name_readers()
    assert set(readers) == set(NAMING_DEBTS), (readers, sorted(NAMING_DEBTS))
    assert all(not any('dictionary' in x or 'KIND' in x for x in v) for v in readers.values()), readers
    for i, r in enumerate(e8.ROOTS):
        assert dictionary.root_label(i).split(' ')[0] == dictionary.root_name(r)
    assert dictionary.root_label(E.U2POS) == dictionary.root_label(E.U2NEG) == 'W'
    row = {'n': 1, 'a': int(E.roots_of('e', (0,))[0]), 'b': int(E.NEG[E.roots_of('e', (0,))[0]]), 'c': E.U2POS,
           'd': E.U2NEG, 'period': int(E.PURE[E.U2POS])}
    named = dictionary.vertex_names(row)
    assert named['a'] == 'e 0' and named['c'].startswith('W') and named['d'] == 'W'


# ------------------------------------------------------------------------------------------------ the ledger of light
def test_the_ledger_retires_what_the_found_rules_make_unneeded() -> None:
    """photon.RETIRED: the ledger's entries the found rules make unneeded, each with why; none stays in the LEDGER, and
    none of them is left in config."""
    names = {x.name for x in P.LEDGER}
    assert P.RETIRED
    for name, why in P.RETIRED.items():
        assert name not in names and len(why) > 20, name
        assert name not in config.SETTINGS, name


# ------------------------------------------------------------------------------------------------ light meets the tables
def _found_light_energies_ev() -> set[float]:
    return {round(v * 1e3, 3) for v in P.light_energies_kev()}


def test_the_found_light_has_one_energy_the_electrons() -> None:
    """What the found light gives: every light the found rule makes, from every opposite pair at every phase, carries
    one energy in the forced form, that of one root, m_e c^2 (PDG S003) in the electron's unit."""
    assert P.light_energies_kev() == {pdg.mass("S003").value * 1000}


@expected_failure("every light the found rule makes carries one energy, m_e c^2 = 511 keV (one frequency, 1/2 a tick): "
                  "hydrogen's intervals are 1e-6 to 10 eV; the found rule has no levels to emit between")
def test_target_bohr_every_codata_hydrogen_interval_is_a_found_light() -> None:
    """Bohr 1913, h nu = E_2 - E_1: each measured hydrogen interval of CODATA 2022 (Table XI; physics.data) is the energy
    of a light the found rule makes, within its uncertainty."""
    h, _, _ = codata.value("Planck constant in eV/Hz")
    lights = P.light_energies_kev()
    for r in CT.rows():
        if r.isotope != 'H' or r.less is not None:
            continue
        ev = h * r.value * 1e3
        assert any(abs(k * 1e3 - ev) <= h * r.uncertainty * 1e3 for k in lights), r.label


@expected_failure("every light the found rule makes carries 511 keV; Lyman alpha is 10.2 eV")
def test_target_nist_lyman_alpha_is_a_found_light() -> None:
    """NIST ASD (H I): the light emitted from 2p 1/2 to the ground carries its level's energy, h c / lambda, within NIST's
    uncertainty."""
    hc, _, _ = codata.value("inverse meter-electron volt relationship")
    lv = nist.level('H I', '2p', '1/2')
    ev, dev = lv.x * 100 * hc, lv.s * 100 * hc
    assert any(abs(k * 1e3 - ev) <= max(dev, 1e-12) for k in P.light_energies_kev())


@expected_failure("every light the found rule makes carries 511 keV; the Lamb shift is 4.4e-6 eV; and the found rule has "
                  "no meeting of an electron with its own light (a light meeting a root passes), so Bethe's bracket "
                  "stays borrowed (lamb_form_factor_slope)")
def test_target_the_lamb_shift_is_a_found_light() -> None:
    """Lamb and Retherford 1947 (CODATA 2022 A29, Bezginov 2019): the 2S1/2 - 2P1/2 interval is the energy of a light
    the found rule makes, within its uncertainty."""
    h, _, _ = codata.value("Planck constant in eV/Hz")
    r = CT.row('A29')
    ev, dev = h * r.value * 1e3, h * r.uncertainty * 1e3
    assert any(abs(k * 1e3 - ev) <= dev for k in P.light_energies_kev())


@expected_failure("every light the found rule makes carries 511 keV; the 21 cm line is 5.9e-6 eV; no spin-spin coupling")
def test_target_the_21_cm_line_is_a_found_light() -> None:
    """Fermi 1930 (Essen 1971): hydrogen's ground-state hyperfine light, (8/3) alpha^4 m_e c^2 (m_p/(m_p + m_e))^3
    mu_p/mu_B (CODATA's constants), is the energy of a light the found rule makes, within one per cent."""
    alpha, _, _ = codata.value("fine-structure constant")
    mec2, _, _ = codata.value("electron mass energy equivalent in MeV")
    mp_me, _, _ = codata.value("proton-electron mass ratio")
    mu, _, _ = codata.value("proton mag. mom. to Bohr magneton ratio")
    ev = F(8, 3) * alpha ** 4 * mec2 * 1e6 * (mp_me / (mp_me + 1)) ** 3 * mu
    assert any(abs(k * 1e3 / float(ev) - 1) < 1e-2 for k in P.light_energies_kev())


@expected_failure("under the found rule a light meeting a body's chronon passes (photon.meet acts on two roots or on two "
                  "lights only): nothing absorbs a light")
def test_target_a_light_is_absorbed_by_a_body_it_meets() -> None:
    """Absorption (Kirchhoff 1859, Bohr 1913): a light that meets a body is taken in. On the raster, a light made by a pair
    and a proton's chronon brought to one pixel: after their meeting the light is no longer shown."""
    with _found():
        p, _ = _pair_raster(64)
        p.step()                                              # the pair is two lights now
        assert p.hid is not None
        quark = int(E.roots_of('u', (0,))[0])                 # a proton's up quark, in the tick-0 frame
        q = MP.Raster(64, 'ii')
        q.meet = True
        q.t = p.t
        q.add([(10, 10), (10, 10)], [int(p.root[0]), int(E.TICK_POW[p.t % DAY][quark])])
        q.hid = np.array([int(p.hid[0]), quark], dtype=np.int16)    # the light's polarisation; the quark hides nothing
        q._meeting()
        assert not (np.abs(E.SIGMA[E.at_tick_zero_arr(q.root, q.t)]) == 2).any()


# ------------------------------------------------------------------------------------------------ the sweep
def run_module_with(module: str, rules: str) -> dict[str, str]:
    """One test module in a subprocess under `rules` ('put in' or 'found'): {test: 'ok' | 'xfail' | 'FAIL' | 'reached'};
    the disk cache off, so nothing computed under the other rule is read back."""
    from physics.tests.machine import test_light_lead as LL
    env = dict(os.environ, PHYSICS_NO_DISK_CACHE='1')
    env.pop('PHYSICS_SET', None)
    if rules != 'put in':
        env['PHYSICS_SET'] = f'meeting_rules={rules}'
    src = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
    env['PYTHONPATH'] = os.pathsep.join(p for p in (src, env.get('PYTHONPATH', '')) if p)
    args = [sys.executable, '-m', 'physics.tests.machine.test_light_lead', '--knock', 'none', 'physics.tests.' + module]
    return LL.run_child(args, env, module, rules)


def sweep(modules: tuple[str, ...] | None = None) -> dict[str, dict[str, list[str]]]:
    """Module by module, the tests whose mark changes from the put-in modes to the found rule: 'reached' (an expected
    failure whose target the found rule reaches), 'red' (ok or xfail before, FAIL after), 'stopped' (no mark after: the
    module stopped at a failure before or at it, its own main not reaching it), 'other'."""
    if modules is None:
        from physics.tests.machine.test_knock_sweeps import KNOCK_MODULES as modules
    out: dict[str, dict[str, list[str]]] = {}
    for mod in modules:
        base, after = run_module_with(mod, 'put in'), run_module_with(mod, 'found')
        rows: dict[str, list[str]] = {'reached': [], 'red': [], 'stopped': [], 'other': []}
        for k in sorted(set(base) | set(after)):
            b, a = base.get(k), after.get(k)
            if a == b:
                continue
            kind = 'reached' if a == 'reached' else 'red' if a == 'FAIL' else 'stopped' if a is None else 'other'
            rows[kind].append(f"{k}: {b} -> {a}")
        out[mod] = rows
        print(mod, rows, flush=True)
    return out


def check_sweep(table: dict[str, dict[str, list[str]]]) -> None:
    """What the sweep claims: the switch changes some test's mark (the found rule is read) and leaves some module
    unchanged. No child was stopped at its timeout."""
    from physics.tests.machine import test_light_lead as LL
    assert not LL.timed_out(table), LL.timed_out(table)
    assert any(r['reached'] or r['red'] or r['stopped'] for r in table.values()), table
    assert any(not any(r.values()) for r in table.values()), table


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
