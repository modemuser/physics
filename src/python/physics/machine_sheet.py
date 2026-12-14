"""The machine sheet (run 2559): the storeys E0..E16 as columns, what each first builds as rows, no units anywhere.

One of the three sheets that replace the big sheet (cheatsheet.render_big), unskewed by the audit of run 2557
(physics.unskew). With c = hbar = G = k_B = 1 every quantity is a pure number; the machine sits at the centre of the
cube of views (physics.cube), where every rate is 1, and units are only a distance from that centre. So this sheet
carries no unit.

- Columns: the storeys E0..E16 (labels.STOREYS); E8 the holon, E9 the projection (the modem), E12 the screen.
- Rows, in five groups: the storey itself (form, roots, |W|, clocks, links); the numbers born (whole, fraction, surds,
  phi, the transcendentals at E9); the counts (the alphabet tick, hour, day, year, and bits); the shares and couplings
  (the holon's fractions at E8 once, the logarithms and the hinge's values at E9); the laws in counts.
- Each thing stands once, in the column of the storey that first builds it from whole numbers (the Cartan entries
  2, -1, 0) and reflections, the storeys below counting as parts (physics.e8.first_numbers). The holon's numbers that
  the big sheet drew at E1..E7 stand at E8; the logarithms (1/T = ln(E_o/E_e)) at E9.
- A number is marked in the LaTeX: \\born{x} where the sheet shows it first (blue), \\again{x} where it comes back
  higher up (black). Each number is born once on the whole sheet.
- Every entry is (storey, group, label, LaTeX, pointer), the pointer a test of the suite, test:<file>::<function>.
  What has only a function behind it is left off and listed in NO_TEST. The numbers of the big sheet with no anchor
  in their storey stay off; the footer counts them by row (left_off()).

The sheet holds no physics: every fact lives in its module and the test it points at.
"""
from __future__ import annotations

import re
from functools import lru_cache
from math import gcd

import sympy as sp

from physics.e8 import first_numbers as F
from physics.e8 import series as S

STOREYS: tuple[int, ...] = tuple(range(17))
GROUPS: tuple[str, ...] = ("the storey", "the numbers born", "the counts", "the shares and couplings",
                           "the laws in counts")
NAMES: dict[int, str] = {0: "the One", 1: "the chronon", 2: "the latch", 3: "the triangle", 4: "the hub",
                         5: "the four", 6: "the sixteen", 7: "the families", 8: "the holon",
                         9: "the modem: the projection", 10: "the web", 12: "space-time: the screen"}

# ---- pointers ------------------------------------------------------------------------------------------------------
T = "test:"
_SO = T + "e8/test_series_overview.py::"
FORM = _SO + "test_the_form_is_positive_then_degenerate_then_lorentzian"
ROOTS = _SO + "test_roots_finite_to_e8_then_infinite_and_imaginary"
COX = _SO + "test_the_coxeter_element_turns_then_shears_then_stretches"
CLOCKS = _SO + "test_the_clocks_bring_their_numbers"
HOLON = _SO + "test_the_holon_gives_each_quantity_its_numbers"
PROJ = _SO + "test_the_projection_brings_pi_and_logarithms"
E12 = _SO + "test_what_lives_at_e12"
ONE = _SO + "test_the_one_gives_every_quantity_one"
BORN = _SO + "test_the_constants_are_born_below_the_holon"
ALPHA = _SO + "test_the_alphabet_is_born_on_the_storeys"
SHARES = _SO + "test_the_shares_build_up_to_the_chronon"
LAWS = _SO + "test_the_laws_carry_the_ticks"
SIDES = _SO + "test_the_sides_are_born_storey_by_storey"
_FN = T + "e8/test_first_numbers.py::"
PAIRS = _FN + "test_two_reflections_turn_by_halves_and_thirds_only"
SQRT = _FN + "test_where_each_square_root_is_first_built"
DIAGRAM = _FN + "test_the_diagram_with_ones_on_its_links"
PARTS = _FN + "test_the_clocks_with_their_parts"
TRANS = _FN + "test_the_transcendentals_enter_at_the_projection"
_PA = T + "test_paper.py::"
WEYL = _PA + "test_storeys_roots_and_weyl_orders_CRY_1471"
TICK = _PA + "test_W_has_order_30_in_all_256_orders_CRY_246"
FRAME = _PA + "test_frame_is_four_days_120_is_four_times_30_CRY_1475"
FAMILY = _PA + "test_charges_anomalies_and_weak_mixing_on_a_family_CRY_012_109_010"
KOIDE = _PA + "test_koide_two_thirds_for_every_phase_CRY_664"
TURNS = _PA + "test_turns_available_0_1_0_3_0_1_0_7_CRY_1516_908"
SCHWARZSCHILD = _PA + "test_gravity_clock_ruler_and_schwarzschild_CRY_188"
DICTIONARY = _PA + "test_dictionary_redshift_velocity_heat_walk_bell"
_SE = T + "modem/test_seesaw.py::"
SEESAW_PROJ = _SE + "test_energy_momentum_and_mass_in_one_place_the_modems_projection"
PUSH = _SE + "test_inertia_a_push_changes_the_lighter_ones_velocity_more"
PAIR = _SE + "test_a_meeting_is_a_point_in_a_tetrahedron_of_four_corners"
BACK_TO_BACK = _SE + "test_a_body_is_two_lights_back_to_back"
VIEWS = T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"
WAVES = T + "modem/test_light.py::test_energy_is_the_squared_bits_c_even_with_each_clock_weighted_by_its_turns"
PARITY = T + "modem/test_light.py::test_parity_keeps_time_and_negates_momentum"
TWO_CLOCKS = T + "modem/test_modem.py::test_CRY_NEW_322_time_of_two_holons"
FINE = T + "modem/test_modem.py::test_the_fine_structure_constant_through_the_modem"
HALVED = T + "modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_body"
HORIZON = T + "spacetime/test_gravity.py::test_the_horizon_is_where_the_inversion_meets_itself"
PULL = T + "spacetime/test_gravity.py::test_CRY_NEW_280_gravity_in_the_holon"
BITS = T + "test_universe.py::test_a_chronon_is_known_from_eight_ticks_of_its_bits"
_MS = T + "test_machine_sheet.py::"
ROOT_VALUES = _MS + "test_the_holon_shares_on_the_sheet_are_its_roots_values"


def born(x: str) -> str:
    return r"\born{" + x + "}"


def again(x: str) -> str:
    return r"\again{" + x + "}"


B, A = born, again

# Left off: on the machine's storeys, but only a function of the package behind it, no test (storey, label, LaTeX,
# pointer). A test that asserts it puts it on the sheet.
NO_TEST: tuple[tuple[int, str, str, str], ...] = (
    (9, "Koide", r"$\sqrt{m_k}$ at $\delta=\frac29$", "fn:modem.projection.koide_sqrt_masses"),
    (12, "charge", r"$Y(-1,-1,-1,0)+T_3(1,1,1,-2)$ on the four links", "fn:modem.screen.charge_image"),
    (12, "time", r"tick $t$ onto link $\ell(t)$", "fn:modem.links.link"),
    (12, "entropy", r"the phase bits of a fibre", "fn:thermo.information.phase_bits"),
)


def _clocks(n: int) -> str:
    """E_n's clocks as a product of cyclotomic factors, from series.clocks"""
    c = S.clocks(n)
    return "".join(rf"\Phi_{{{d}}}" + (f"^{m}" if m > 1 else "") for d, m in sorted(c.items()) if d > 1)


@lru_cache(maxsize=1)
def entries() -> tuple[tuple[int, str, str, str, str], ...]:
    """(storey, row group, label, LaTeX, test pointer), each thing once at the storey that first builds it"""
    g1, g2, g3, g4, g5 = GROUPS
    RW, FS, TC, HD = r"roots, $|W|$", "fractions, surds", r"$\aleph$ tick, $\chi$ chronon", r"$\gimel$ hour, $\daleth$ day"
    CRD = "clock, ruler, depth"
    out: list[tuple[int, str, str, str, str]] = []

    def e(n: int, g: str, label: str, tex: str, src: str) -> None:
        out.append((n, g, label, tex, src))

    # 1. the storey itself: form (det first), roots, |W|, clocks (the Coxeter number h first), links
    e(0, g1, "form", rf"empty: $\det={A('1')}$", FORM)
    e(0, g1, RW, rf"none: ${A('0')}$; $|W|={A('1')}$", ONE)
    e(1, g1, "form", rf"$A_1$: $\det={A('2')}$", FORM)
    e(1, g1, RW, rf"$\pm a$: ${A('2')}$; $|W|={A('2')}$", WEYL)
    e(1, g1, "clocks", rf"$\Phi_2$: $s={A('-1')}$", COX)
    e(2, g1, "form", rf"$A_1^2$: $\det={B('4')}$", FORM)
    e(2, g1, RW, rf"${A('4')}$; $|W|={A('4')}$", WEYL)
    e(2, g1, "clocks", rf"${_clocks(2)}$", COX)
    e(3, g1, "form", rf"$A_2A_1$: $\det={B('6')}$; from here $\det=9-n$", FORM)
    e(3, g1, RW, rf"${B('8')}$; $|W|={B('12')}$", WEYL)
    e(3, g1, "clocks", rf"$h={A('6')}$: ${_clocks(3)}$", COX)
    e(4, g1, "form", rf"$A_4$: $\det={B('5')}$", FORM)
    e(4, g1, RW, rf"${B('20')}$; $|W|={B('120')}=5!$", WEYL)
    e(4, g1, "clocks", rf"$h={A('5')}$: ${_clocks(4)}$", COX)
    e(5, g1, "form", rf"$D_5$: $\det={A('4')}$", FORM)
    e(5, g1, RW, rf"${B('40')}$; $|W|={B('1920')}$", WEYL)
    e(5, g1, "clocks", rf"$h={A('8')}$: ${_clocks(5)}$", COX)
    e(6, g1, "form", rf"$E_6$: $\det={A('3')}$", FORM)
    e(6, g1, RW, rf"${B('72')}$; $|W|={B('51840')}$", WEYL)
    e(6, g1, "clocks", rf"$h={A('12')}$: ${_clocks(6)}$", COX)
    e(7, g1, "form", rf"$E_7$: $\det={A('2')}$", FORM)
    e(7, g1, RW, rf"${B('126')}$; $|W|={B('2903040')}$", WEYL)
    e(7, g1, "clocks", rf"$h={B('18')}$: ${_clocks(7)}$", COX)
    e(8, g1, "form", rf"$E_8$: $\det={A('1')}$, unimodular", FORM)
    e(8, g1, RW, rf"${B('240')}$; $|W|={B('696729600')}$", WEYL)
    e(8, g1, "clocks", rf"$h={B('30')}$: ${_clocks(8)}$", COX)
    e(9, g1, "form", rf"$\det={A('0')}$: degenerate $(8,0,1)$, $\delta^2=0$", FORM)
    e(9, g1, RW, r"infinite: $\delta=\theta+a_9$ imaginary; $|W|$ infinite", ROOTS)
    e(9, g1, "clocks", r"a shear: $(x-1)^2\Phi_2\Phi_3\Phi_5$", COX)
    e(9, g1, "links", r"the waves: steady and the clocks $2,3,5$ of ranks $1,2,4$", COX)
    e(10, g1, "form", rf"$\det={A('-1')}$: unimodular, Lorentzian $(9,1)$", FORM)
    e(10, g1, RW, rf"$2\delta+a_{{10}}$ imaginary, norm ${B('-2')}$", ROOTS)
    for n in range(11, 17):
        det = S.det_exact(n)
        mark = A if det == -2 else B
        e(n, g1, "form", rf"$\det={mark(str(det))}$: $({n - 1},1)$" + (r"; beside $E_8$: $(3,1)$" if n == 12 else ""),
          FORM)
    for n in range(10, 17):
        lam = f"{S.stretch_exact(n):.5f}"
        clk = _clocks(n)
        tail = {10: ": Lehmer's", 16: r"; toward the root of $x^3=x+1$"}.get(n, "")
        e(n, g1, "clocks", rf"${B(rf'\lambda_{{{n}}}')}={lam}$" + (rf"; ${clk}$" if clk else "") + tail, COX)
    e(12, g1, "links", r"four null links span $(3,1)$: the screen", E12)
    e(16, g1, "links", rf"eight null links; ${B('7')}$ turns, each squaring to $-1$, anticommuting", TURNS)

    # 2. the numbers born
    e(0, g2, "whole", rf"${B('0')}$, ${B('1')}$: the empty diagram, $\det=|W|$", ONE)
    e(1, g2, "whole", rf"opposites: a reflection $s$, $s^2=1$, $s={B('-1')}$; ${B('2')}$", PAIRS)
    e(2, g2, "whole", rf"two unlinked reflections turn by ${A('2')}$", PAIRS)
    e(3, g2, "whole", rf"two linked reflections turn by ${B('3')}$", PAIRS)
    e(3, g2, FS, rf"the first fraction: $\cos\frac{{2\pi}}3=-{B(r'\frac12')}$; "
                 rf"$2\cos\frac{{2\pi}}3+1={B(r'\sqrt{-3}')}$", CLOCKS)
    e(4, g2, FS, rf"$2\cos\frac\pi5={B(r'\varphi')}$, $2\cos\frac{{2\pi}}5=\varphi-1$, "
                      rf"$2\varphi-1={B(r'\sqrt5')}$", DIAGRAM)
    e(5, g2, FS, rf"clock $8$: ${B('i')}=\zeta_8^2$, ${B(r'\sqrt2')}$; with the parts ${B(r'\sqrt3')}$, "
                      rf"${B(r'\sqrt6')}$, ${B(r'\sqrt{10}')}$, ${B(r'\sqrt{15}')}$", SQRT)
    e(6, g2, FS, rf"its own clock: $2\cos\frac{{2\pi}}{{12}}={A(r'\sqrt3')}$; the diagram: "
                      rf"${B(r'\frac{\sqrt2+\sqrt6}2')}$", DIAGRAM)
    e(7, g2, FS, rf"a cubic: ${B(r'2\cos\frac\pi9')}$, of degree ${A('3')}$", CLOCKS)
    e(8, g2, FS, r"nothing new: $\mathbb{Q}(\zeta_{30})$ is the hub's field with its parts", PARTS)
    e(9, g2, "beyond", rf"light at $\theta=\arcsin1={B(r'\frac\pi2')}$; $2\operatorname{{artanh}}\frac13={B(r'\ln2')}$; "
                               rf"the base ${B('e')}$: $e^{{2\varphi}}=\frac{{1+u}}{{1-u}}$", TRANS)
    e(10, g2, "beyond", r"Salem numbers: one root $>1$, the rest $|z|\le1$", COX)

    # 3. the counts: the alphabet at its storeys, and bits
    e(0, g3, TC, rf"$\aleph={A('1')}$", ALPHA)
    e(1, g3, TC, r"$\chi=\pm a$: one root and its opposite; $\alpha+\omega=\aleph$", ALPHA)
    e(4, g3, HD, rf"$\gimel={B('10')}$: $A_4$'s positive roots", ALPHA)
    e(4, g3, r"$\beth$ year", rf"$\beth=|W(A_4)|={A('120')}$", ALPHA)
    e(8, g3, HD, rf"$\daleth=h={A('30')}$, E8's one clock; $\gimel=\daleth/3$; $\beth=4\daleth$, "
                               r"E8's positive roots", ALPHA)
    e(8, g3, TC, rf"the tick $W$: $W^\daleth=1$ in all ${B('256')}$ orders", TICK)
    e(8, g3, "bits", rf"one bit a tick; a chronon is ${A('8')}$ bits: eight ticks tell the roots apart", BITS)
    e(9, g3, r"$\beth$ year", r"a frame of four days: $\sum\delta_i=\daleth$, $\sum\delta_i^2=\beth$ on the null root",
      ALPHA)

    # 4. the shares and couplings: the holon's fractions at E8, the logarithms and the hinge at E9
    e(8, g4, "sides $E,p$", rf"$E=E_e+E_o$: ${A('6')},{A('12')},{B('14')},{B('15')},{B('19')},{A('20')},{A('30')}$; "
                            rf"$p=E_e-E_o$: ${A('0')},\pm{A('1')},\pm{A('3')},\pm{A('5')}$", HOLON)
    e(8, g4, "speed $u$", rf"$u=p/E$: ${A('0')},\pm{B(r'\frac1{19}')},\pm{B(r'\frac15')},\pm{B(r'\frac13')}$", HOLON)
    e(8, g4, "clock $N$", rf"$N=E_o/E_e$: ${A('1')},{B(r'\frac32')},{B(r'\frac23')},{B(r'\frac{10}9')},"
                          rf"{B(r'\frac9{10}')},{A('2')},{A(r'\frac12')}$", SIDES)
    e(8, g4, r"shares $\alpha,\omega$", rf"$\alpha=E_o/B$, $\omega=E_e/B$: ${A(r'\frac12')},{B(r'\frac25')},"
                                        rf"{B(r'\frac35')},{B(r'\frac9{19}')},{B(r'\frac{10}{19}')},{A(r'\frac13')},"
                                        rf"{A(r'\frac23')}$", ROOT_VALUES)
    e(8, g4, r"ruler $\psi$", rf"$\psi=2\omega$: ${A('1')},{B(r'\frac45')},{B(r'\frac65')},{B(r'\frac{18}{19}')},"
                              rf"{B(r'\frac{20}{19}')},{A(r'\frac23')},{B(r'\frac43')}$", ROOT_VALUES)
    e(8, g4, r"$\alpha\omega$", rf"$\alpha\omega=\frac{{1-u^2}}4$: ${B(r'\frac14')},{B(r'\frac6{25}')},"
                                rf"{B(r'\frac{90}{361}')},{B(r'\frac29')}$", SHARES)
    e(8, g4, "mass $m$", rf"$m=2\sqrt{{E_eE_o}}$: ${A('6')},{A('12')},{A('14')},{A('20')},{A('30')}$; "
                         rf"${B(r'10\sqrt2')},{B(r'6\sqrt6')},{B(r'6\sqrt{10}')}$", HOLON)
    e(8, g4, r"charge $\alpha_{em}$", rf"$\alpha_{{em}}=1/\beth={B(r'\frac1{120}')}$ at $u=0$", LAWS)
    e(8, g4, "couplings", rf"$\alpha_W=1/\daleth={B(r'\frac1{30}')}$, $\alpha_s=1/\gimel={B(r'\frac1{10}')}$", LAWS)
    e(8, g4, r"mixing $\sin^2\theta_W$", rf"$\mathrm{{Tr}}\,T_3^2/\mathrm{{Tr}}\,Q^2={B(r'\frac38')}$ on a family", FAMILY)
    e(9, g4, "clock $N$", rf"$1/T=\ln N=-2\varphi$: ${A('0')},\pm{B(r'\ln\frac32')},\pm{B(r'\ln\frac{10}9')},"
                                  rf"\pm{A(r'\ln2')}$", SIDES)
    e(9, g4, r"charge $\alpha_{em}$", rf"$\alpha_{{em}}=\frac{{1-u^2}}\beth=\frac{{\alpha\omega}}\daleth$: "
                                      rf"${B(r'\frac1{128}')}$ at the hinge $u=-{A(r'\frac14')}$", LAWS)
    e(9, g4, r"mixing $\sin^2\theta_W$", rf"$\alpha\omega$ at the hinge: ${B(r'\frac{15}{64}')}$", FINE)
    e(9, g4, "couplings", rf"$\alpha_G=\alpha_{{em}}2^{{-\beth}}={B('2^{-127}')}$, put in$^\dagger$", HALVED)

    # 5. the laws in counts
    e(8, g5, "energy, momentum, mass", r"$E^2-p^2=m^2=4E_eE_o$; $u=p/E$", SHARES)
    e(8, g5, "two holons: one clock", r"one clock again after $\mathrm{lcm}(n_a,n_b)\mid\daleth$ ticks", TWO_CLOCKS)
    e(8, g5, "two holons: a push", r"$E_a\Delta u_a=-E_b\Delta u_b$", PUSH)
    e(8, g5, "two holons: a pair", r"$m^2=m_a^2+m_b^2+4(E_e^aE_o^b+E_o^aE_e^b)$", PAIR)
    e(8, g5, "entropy", r"$W=\binom BQ$ ways to place $Q$ bits in $B$ ticks; most at $Q=B/2$", DICTIONARY)
    e(9, g5, CRD, r"$u=\omega-\alpha=\sin\theta=\tanh\varphi$, $N=e^{-2\varphi}$, $\psi^2=(2\omega)^2$",
      VIEWS)
    e(9, g5, "energy, momentum, mass", r"$B=E_e+E_o$, $Bu=E_e-E_o$, $m^2=B^2(1-u^2)=4B^2\alpha\omega$", SEESAW_PROJ)
    e(9, g5, "the waves", r"$E=b_1+15b_2+10b_3+6b_5$: each clock by its turns a day", WAVES)
    e(9, g5, "scales", r"$E_k=m\daleth/k$: $E_\gimel=3E_\daleth$, $E_\aleph=\daleth E_\daleth$, "
                              r"$E_\beth=E_\daleth/4$", LAWS)
    e(9, g5, "Koide", rf"$Q={A(r'\frac23')}$ for every phase $\delta$", KOIDE)
    e(9, g5, "universe", rf"$N\alpha_G^2=16\beth=|W(D_5)|={A('1920')}$, put in$^\dagger$", LAWS)
    e(9, g5, "gravity", r"$\alpha/\omega=N$, $\psi^2=(2\omega)^2$, $N^2=1-2M/R$; light at $N/\psi^2$; "
                        rf"light circles at $R={A('3')}M$, the last stable at ${A('6')}M$", SCHWARZSCHILD)
    e(9, g5, "entropy", rf"$\rho\to M^2/4\rho$ meets itself at $\rho=M/2$: $R=2M$, $A={B(r'16\pi')}M^2$, $S=A/4$", HORIZON)
    e(12, g5, "light", r"one link a step; parity keeps time and turns momentum over", PARITY)
    e(12, g5, "energy, momentum, mass", r"$m^2=(\sum c)^2-|c|^2$: a body is two lights back to back", BACK_TO_BACK)
    e(12, g5, "gravity", rf"$E$ a rank-2 charge; on four null links the factor ${B(r'-\frac98')}$: every pair attracts",
      PULL)
    e(12, g5, "scales", rf"$\kappa=m/\daleth$; the unit $\sqrt{{3\daleth/2}}/m={B(r'3\sqrt5')}/m$", LAWS)
    e(12, g5, CRD, r"depth $y=k\ln\lambda_{12}$ after $k$ turns; $u=\tanh y$, $N=e^{-2y}$", E12)
    return tuple(out)


# ---- the marked numbers -------------------------------------------------------------------------------------------

def _close(t: str, i: int) -> int:
    """the index after the brace group that opens at t[i]"""
    depth = 0
    for j in range(i, len(t)):
        depth += {"{": 1, "}": -1}.get(t[j], 0)
        if depth == 0:
            return j + 1
    raise ValueError(f"unbalanced: {t}")


def _marks(tex: str) -> list[tuple[str, str, str]]:
    """(role, inner LaTeX, what stands just before the mark: '\\pm', '-' or '') for every \\born and \\again"""
    out = []
    for m in re.finditer(r"\\(born|again)\{", tex):
        end = _close(tex, m.end() - 1)
        before = tex[:m.start()]
        sign = r"\pm" if before.endswith(r"\pm") else ("-" if before.endswith("-") else "")
        out.append((m.group(1), tex[m.end():end - 1], sign))
    return out


def marked(tex: str) -> list[tuple[str, str]]:
    """(role, LaTeX) of the numbers an entry shows: role 'born' (shown first here) or 'again'"""
    return [(r, t) for r, t, _ in _marks(tex)]


def values_with_signs(tex: str) -> set:
    """the values an entry shows, with the sign or the plus-minus written before each mark"""
    out = set()
    for _, t, sign in _marks(tex):
        v = value(t)
        out |= {v, -v} if sign == r"\pm" else {-v if sign == "-" else v}
    return out


def _arg(t: str, i: int) -> tuple[str, int]:
    """a macro's argument: a brace group, one digit, or one atom"""
    if t[i] == "{":
        j = _close(t, i)
        return _expr(t[i + 1:j - 1]), j
    if t[i].isdigit():
        return t[i], i + 1
    return _atom(t, i)


def _atom(t: str, i: int) -> tuple[str, int]:
    for macro, fn in ((r"\frac", None), (r"\sqrt", "sqrt"), (r"\ln", "log"), (r"\cos", "cos")):
        if t.startswith(macro, i):
            a, k = (_arg if macro in (r"\frac", r"\sqrt") else _atom)(t, i + len(macro))
            if fn is None:
                b, k = _arg(t, k)
                return f"(({a})/({b}))", k
            return f"{fn}({a})", k
    for macro, name in ((r"\pi", "pi"), (r"\varphi", "((1+sqrt(5))/2)")):
        if t.startswith(macro, i):
            return name, i + len(macro)
    if t[i] == "{":
        j = _close(t, i)
        return f"({_expr(t[i + 1:j - 1])})", j
    if t[i].isdigit():
        j = i
        while j < len(t) and t[j].isdigit():
            j += 1
        return t[i:j], j
    if t[i] in "ie":
        return {"i": "I", "e": "E"}[t[i]], i + 1
    raise ValueError(f"cannot read {t[i:]!r}")


def _expr(t: str) -> str:
    out, i, prev_atom = [], 0, False
    while i < len(t):
        c = t[i]
        if c in "+-/":
            out.append(c)
            i, prev_atom = i + 1, False
        elif c == "^":
            if t[i + 1] == "{":
                j = _close(t, i + 1)
                out.append(f"**({_expr(t[i + 2:j - 1])})")
                i = j
            else:
                a, i = _arg(t, i + 1)
                out.append(f"**({a})")
        elif c == " ":
            i += 1
        else:
            a, i = _atom(t, i)
            out.append(("*" if prev_atom else "") + a)
            prev_atom = True
    return "".join(out)


def value(t: str) -> sp.Expr:
    """the exact value of a marked number's LaTeX (\\frac, \\sqrt, ^, \\pi, \\varphi, \\ln, \\cos, i, e); the stretch
    lambda_n as its digits from series.stretch_exact"""
    m = re.fullmatch(r"\\lambda_\{(\d+)\}", t)
    if m:
        return sp.Float(S.stretch_exact(int(m.group(1))), 30)
    return sp.sympify(_expr(t), locals={"I": sp.I, "E": sp.E})


def key(t: str) -> tuple:
    """a number's identity on the sheet: a fraction exactly, any other number by fifteen significant digits (a stretch
    by its storey)"""
    m = re.fullmatch(r"\\lambda_\{(\d+)\}", t)
    if m:
        return ("lambda", int(m.group(1)))
    try:
        v = value(t)
        z = complex(sp.N(v, 30))
    except (ValueError, TypeError, sp.SympifyError):
        return ("text", t)
    if v.is_Rational:
        return (sp.Rational(v),)
    return (f"{z.real:.15g}", f"{z.imag:.15g}")


def _squarefree(n: int) -> int:
    f = sp.factorint(abs(n))
    return (1 if n > 0 else -1) * int(sp.prod([q for q, e in f.items() if e % 2]))


def conductor(v: sp.Expr) -> int:
    """the least m with v in Q(zeta_m), for the numbers the sheet shows: a quadratic by its discriminant
    (first_numbers.conductor), otherwise the lcm over its square roots, i and the clocks of its cosines"""
    x = sp.Symbol("x")
    p = sp.Poly(sp.minimal_polynomial(v, x), x)
    if p.degree() == 1:
        return 1
    if p.degree() == 2:
        a, b, c = p.all_coeffs()
        return F.conductor(_squarefree(int(b * b - 4 * a * c)))
    out = 1
    for a in v.atoms(sp.Pow):
        if a.exp == sp.Rational(1, 2) and a.base.is_Rational:
            q = _squarefree(int(a.base.p * a.base.q))
            out = out * F.conductor(q) // gcd(out, F.conductor(q))
    for a in v.atoms(sp.cos):
        d = sp.Rational(a.args[0] / (2 * sp.pi)).q
        out = out * d // gcd(out, d)
    if v.has(sp.I):
        out = out * 4 // gcd(out, 4)
    return out


TRANSCENDENTAL_AT = int(F.NUMBERS["pi"][0][1:])


def transcendental(v: sp.Expr) -> bool:
    """pi outside a cosine (a cosine of a rational turn is algebraic), a logarithm or e"""
    bare = v.subs({a: sp.Dummy() for a in v.atoms(sp.cos)})
    return bare.has(sp.pi) or v.has(sp.log) or v.has(sp.E)


def birth(t: str) -> int:
    """the storey where a marked number is first built (first_numbers): 0 and 1 at E0, other whole numbers at E1, a
    fraction at the first fraction (E3), an algebraic number at the first E_n whose clocks with the parts hold it
    (L(n) divisible by its conductor), pi, logarithms and e at the projection (E9), the stretch lambda_n at E_n"""
    m = re.fullmatch(r"\\lambda_\{(\d+)\}", t)
    if m:
        return int(m.group(1))
    v = value(t)
    if transcendental(v):
        return TRANSCENDENTAL_AT
    if v.is_Integer:
        return 0 if v in (0, 1) else 1
    if v.is_Rational:
        return S.first_fraction()
    c = conductor(v)
    return next(n for n in range(1, 17) if F.clock_lcm(n) % c == 0)


# ---- units --------------------------------------------------------------------------------------------------------
_UNIT = r"(?:[kMGT]?eV|kg|m|s|K|J)"


def has_unit(text: str) -> bool:
    """a unit in a text: MeV, GeV, eV or kg anywhere; m, s, K or J upright or set apart after a number"""
    if re.search(r"(?<![A-Za-z])(?:[kMGT]?eV|kg)(?![A-Za-z])", text):
        return True
    if re.search(r"\\(?:mathrm|text|textrm|rm|mbox)\s*\{\s*" + _UNIT + r"\s*\}", text):
        return True
    return re.search(r"\d\s*(?:\\[,;:! ]|~|\s)+" + _UNIT + r"(?![A-Za-z])", text) is not None


# ---- what stays off -----------------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def left_off() -> dict[str, list[tuple[str, int, list[tuple[str, str]]]]]:
    """the big sheet's numbers that stay off this sheet, by row (unskew.audit): those with no anchor in their storey,
    and those no storey up to E16 builds; each row as (row's label, count, [(number, column)])"""
    from physics import cheatsheet as C
    from physics import unskew
    a = unskew.audit()

    def by_row(items) -> list[tuple[str, int, list[tuple[str, str]]]]:
        rows: dict[str, list[tuple[str, str]]] = {}
        for x in items:
            rows.setdefault(x.row, []).append((x.text, x.column))
        return [(C.BIG_LABEL.get(r, r), len(v), v) for r, v in rows.items()]
    return {"no anchor": by_row(a.no_anchor),
            "built by no storey": by_row([x for x in a.out_of_order if x.birth is None])}


# ---- the page -----------------------------------------------------------------------------------------------------


def _visible(tex: str) -> int:
    return len(re.sub(r"\\(?:born|again)|\\[A-Za-z]+|[{}$^_]", "", tex))


LABEL_CM, TEXT_CM, MIN_CM = 2.7, 41.0, 1.9        # the label column; what A3 landscape leaves for the storeys


def _widths(es) -> dict[int, float]:
    """each storey's column width: a share of the page by the amount of text it holds (to the power 0.45), at least
    MIN_CM, summing to TEXT_CM"""
    amount = {n: sum(_visible(e[3]) for e in es if e[0] == n) ** 0.45 for n in STOREYS}
    lo, hi = 0.0, 10.0
    for _ in range(60):
        c = (lo + hi) / 2
        lo, hi = (c, hi) if sum(max(MIN_CM, c * a) for a in amount.values()) < TEXT_CM else (lo, c)
    return {n: max(MIN_CM, lo * a) for n, a in amount.items()}


def render() -> str:
    """the machine sheet: a standalone LaTeX document, one A3 landscape page"""
    es = entries()
    head = [r"\documentclass{article}",
            r"\usepackage[a3paper,landscape,margin=0.8cm]{geometry}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl,adjustbox}",
            r"\definecolor{band}{rgb}{0.93,0.95,1}\definecolor{val}{rgb}{0.1,0.3,0.6}",
            r"\newcommand{\born}[1]{{\color{val}#1}}\newcommand{\again}[1]{#1}",
            r"\renewcommand{\arraystretch}{1.3}\setlength{\extrarowheight}{1.5pt}\setlength{\tabcolsep}{2.5pt}",
            r"\pagestyle{empty}\begin{document}\footnotesize\noindent"]
    width = {n: f"{w:.2f}cm" for n, w in _widths(es).items()}
    spec = rf">{{\bfseries\raggedright\arraybackslash}}p{{{LABEL_CM}cm}}|" + "|".join(rf">{{\raggedright\arraybackslash}}p{{{width[n]}}}"
                                                          for n in STOREYS)
    top = " & ".join(rf"$\boldsymbol{{E_{{{n}}}}}$\newline{{\scriptsize\itshape {NAMES.get(n, '')}}}" for n in STOREYS)
    out = [r"{\Large\bfseries The machine sheet}\quad the storeys $E_0$ to $E_{16}$; $c=\hbar=G=k_B=1$: every "
           r"entry a pure number. Each thing stands once, at the storey that first builds it from whole numbers and "
           r"reflections, the storeys below counting as parts.\par\medskip",
           r"\begin{adjustbox}{max width=\linewidth,max totalheight=0.9\textheight,center}",
           r"\begin{tabular}{" + spec + "}", " & " + top + r"\\ \hline\hline"]
    for g in GROUPS:
        out.append(rf"\multicolumn{{{len(STOREYS) + 1}}}{{l}}{{\cellcolor{{band}}\itshape {g}}}\\ \hline")
        labels = list(dict.fromkeys(e[2] for e in es if e[1] == g))
        for lab in labels:
            row = {e[0]: e[3] for e in es if e[1] == g and e[2] == lab}
            out.append(lab + " & " + " & ".join(row.get(n, "") for n in STOREYS) + r"\\ \hline")
    out += [r"\end{tabular}", r"\end{adjustbox}", r"\par\medskip\scriptsize"]
    out.append(r"{\color{val}Blue}: a number shown for the first time on the sheet; black: one shown at a lower storey, "
               r"back. $^\dagger$ put in. Every entry points at a test of the suite (\texttt{physics.machine\_sheet}).")
    off = left_off()
    na = off["no anchor"]
    shown = {key(t) for e in es for _, t in marked(e[3])}
    here = sum(1 for _, _, v in na for t, _ in v if key(t) in shown)
    out.append(r"\par\smallskip\textbf{Off the sheet.} The big sheet's numbers with no anchor in their storey, "
               rf"{sum(n for _, n, _ in na)} in all, by row: "
               + "; ".join(rf"{lab} {n}" for lab, n, _ in na)
               + rf". Of these values {here} stand on this sheet once, at the storey that first builds them.")
    nb = off["built by no storey"]
    if nb:
        out.append(rf" Built by no storey up to $E_{{16}}$, {sum(n for _, n, _ in nb)}: "
                   + "; ".join(lab + " (" + ", ".join(rf"${t}$ at {c}" for t, c in v) + ")" for lab, n, v in nb) + ".")
    out.append(rf" Only a function behind them, no test, {len(NO_TEST)}: "
               + "; ".join(rf"{lab} at $E_{{{n}}}$" for n, lab, _, _ in NO_TEST) + ".")
    return "\n".join(head + out + [r"\end{document}"]) + "\n"
