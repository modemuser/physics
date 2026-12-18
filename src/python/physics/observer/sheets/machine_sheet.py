"""The machine sheet (run 2563, after run 2559): the concepts in the order they are built, against the storeys; no units.

With c = hbar = G = k_B = 1 every quantity is a pure number; the machine sits at the centre of the cube of views
(physics.math.cube), where every rate is 1, and units are only a distance from that centre. So this sheet carries no unit.

- Columns: the core E0..E9 on one A3 page, the extended storeys E10..E16 on a second (like the periodic table's
  extended rows). Three storeys carry a name: the chronon (E1), the holon (E8), the modem (E9); the others are E_n.
- Rows: the concepts in the order they are built (CONCEPTS, each with its birth storey): the one; the pair and its
  shares alpha + omega = 1; the turn and its order; the clocks; the roots and their form; the speed u, the clock N,
  the ruler psi and the mass, which the shares make at E1; phi and the numbers of the clocks; the hour and the year;
  the day; the bits; charge; the couplings; two holons; gravity; space-time. A concept stands first at its birth
  storey, as the formula that builds it; a storey above shows only what changes there (the holon gives the shares
  their values from the day's two sides, the modem projects them).
- Numbers (rule 10 of the procedure): a number appears only as the output of a tested law, in its formula, marked
  \\val{x} (blue), once on the whole sheet, at or above the storey that first builds it (physics.math.e8.first_numbers);
  at most two in an entry; no lists of values.
- Every entry is (storey, concept, LaTeX, pointers), each pointer a test of the suite, test:<file>::<function>.
  What has only a function behind it is left off and listed in NO_TEST; the big sheet's numbers with no anchor in
  their storey stay off and are counted in the footer (left_off()).

The sheet holds no physics: every fact lives in its module and the test it points at.
"""
from __future__ import annotations

import re
from functools import lru_cache
from math import gcd

import sympy as sp

from physics.math import alphabet
from physics.observer.sheets.cheatsheet import fill
from physics.math.e8 import first_numbers as F
from physics.math.e8 import series as S
from physics.cache import tick_cache

CORE: tuple[int, ...] = tuple(range(10))
EXTENDED: tuple[int, ...] = tuple(range(10, 17))
STOREYS: tuple[int, ...] = CORE + EXTENDED
NAMES: dict[int, str] = {1: "chronon", 8: "holon", 9: "the modem"}

PAIR_ROW = r"the pair: $\alpha$, $\omega$"
U_ROW, N_ROW, PSI_ROW = r"speed $u$", r"clock $N$", r"ruler $\psi$"
PHI_ROW = r"$\varphi$ and the clocks' numbers"
MIRRORS_ROW = "mirrors and the arrow"
# the concepts in the order they are built: (row, birth storey)
CONCEPTS: tuple[tuple[str, int], ...] = (
    ("the one", 0),
    (PAIR_ROW, 1), ("the turn", 1), ("the clocks", 1), ("the roots and the form", 1),
    (U_ROW, 1), (N_ROW, 1), (PSI_ROW, 1), ("mass", 1),
    (PHI_ROW, 4), ("the hour and the year", 4),
    ("the day", 8), ("the bits", 8), ("charge", 8), ("couplings", 8), ("two holons", 8), ("gravity", 8),
    (MIRRORS_ROW, 8),
    ("space-time", 10),
)

# ---- pointers ------------------------------------------------------------------------------------------------------
T = "test:"
_SO = T + "math/e8/test_series_overview.py::"
_SO_MACHINE = T + "machine/test_series_overview_machine.py::"
_SO_MODEM = T + "modem/test_series_overview_modem.py::"
_SO_OBSERVER = T + "observer/test_series_overview_observer.py::"
FORM = _SO_OBSERVER + "test_the_form_is_positive_then_degenerate_then_lorentzian"
ROOTS = _SO + "test_roots_finite_to_e8_then_infinite_and_imaginary"
COX = _SO_MODEM + "test_the_coxeter_element_turns_then_shears_then_stretches"
CLOCKS = _SO + "test_the_clocks_bring_their_numbers"
HOLON = _SO_OBSERVER + "test_the_holon_gives_each_quantity_its_numbers"
PROJ = _SO_MODEM + "test_the_projection_brings_pi_and_logarithms"
E12 = _SO_OBSERVER + "test_what_lives_at_e12"
ONE = _SO + "test_the_one_gives_every_quantity_one"
BORN = _SO_MACHINE + "test_the_constants_are_born_below_the_holon"
ALPHA = _SO_OBSERVER + "test_the_alphabet_is_born_on_the_storeys"
SHARES = _SO_OBSERVER + "test_the_shares_build_up_to_the_chronon"
LAWS = _SO_OBSERVER + "test_the_laws_carry_the_ticks"
SIDES = _SO_OBSERVER + "test_the_sides_are_born_storey_by_storey"
_FN = T + "math/e8/test_first_numbers.py::"
_FN_MODEM = T + "modem/test_first_numbers_modem.py::"
PAIRS = _FN + "test_two_reflections_turn_by_halves_and_thirds_only"
SQRT = _FN + "test_where_each_square_root_is_first_built"
DIAGRAM = _FN + "test_the_diagram_with_ones_on_its_links"
PARTS = _FN + "test_the_clocks_with_their_parts"
TRANS = _FN_MODEM + "test_the_transcendentals_enter_at_the_projection"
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
HALVED = T + "modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_year"
HORIZON = T + "observer/spacetime/test_gravity.py::test_the_horizon_is_where_the_inversion_meets_itself"
PULL = T + "observer/spacetime/test_gravity.py::test_CRY_NEW_280_gravity_in_the_holon"
BITS = T + "observer/test_universe.py::test_a_chronon_is_known_from_eight_ticks_of_its_bits"
_CPT = T + "machine/test_cpt.py::"
INVERTERS = _CPT + "test_only_two_inverters_meet_the_hop"
RASTER_REVERSAL = _CPT + "test_the_rasters_own_reversal"
RASTER_CP = _CPT + "test_cp_is_a_symmetry_of_every_meeting"
WALK_ARROW = _CPT + "test_on_the_walk_the_arrow_is_the_hand"
_SW = T + "machine/test_cpt_sweep.py::"
SWEEP_TICK = _SW + "test_tick_mirrors"
SWEEP_PLACES = _SW + "test_places_free_mirrors"
SWEEP_TABLE = _SW + "test_the_table_has_every_rule_and_every_mirror"

DET9 = _SO + "test_det_of_the_form_is_nine_minus_n_from_e3"


def val(x: str) -> str:
    """a number on the sheet: the output of the law it stands in"""
    return r"\val{" + x + "}"


V = val

# Left off: on the machine's storeys, but only a function of the package behind it, no test (storey, label, LaTeX,
# pointer). A test that asserts it puts it on the sheet.
NO_TEST: tuple[tuple[int, str, str, str], ...] = (
    (9, "Koide's roots of the masses", r"$\sqrt{m_k}$ at the phase of the shares", "fn:modem.projection.koide_sqrt_masses"),
    (12, "the charge on four links", r"$Y$ and $T_3$ on four links", "fn:modem.screen.charge_image"),
    (12, "the tick onto a link", r"tick $t$ onto link $\ell(t)$", "fn:modem.stack.links.link"),
    (12, "the phase bits of a fibre", r"the phase bits of a fibre", "fn:observer.matter.thermo.information.phase_bits"),
)


def _clocks(n: int) -> str:
    """E_n's clocks as a product of cyclotomic factors, from series.clocks"""
    c = S.clocks(n)
    return "".join(rf"\Phi_{{{d}}}" + (f"^{m}" if m > 1 else "") for d, m in sorted(c.items()) if d > 1)


@lru_cache(maxsize=1)
def entries() -> tuple[tuple[int, str, str, tuple[str, ...]], ...]:
    """(storey, concept, LaTeX, test pointers): each concept first at its birth storey, then where it changes"""
    out: list[tuple[int, str, str, tuple[str, ...]]] = []

    def e(n: int, concept: str, tex: str, *src: str) -> None:
        out.append((n, concept, fill(tex), src))                 # a pointer \fn{...} written from the package

    # the one
    e(0, "the one", rf"no root: $\det=|W|=\aleph={V('1')}$, the tick; every quantity starts as one", ONE, ALPHA)
    # the pair and its shares
    e(1, PAIR_ROW, r"$\chi=\pm a$, a root and its opposite: two sides, their shares $\alpha+\omega=1$", SHARES, ALPHA)
    e(8, PAIR_ROW, r"the day's two sides on each root: $\alpha=E_o/B$, $\omega=E_e/B$, $B=E_e+E_o$", SHARES)
    # the turn and its order
    e(1, "the turn", r"$s_ax=x-(x,a)\,a$: $s_aa=-a$, $s_a^2=1$", COX)
    e(2, "the turn", r"two unlinked turns commute: $(s_as_b)^2=1$", PAIRS)
    e(3, "the turn", rf"two linked turns: $(s_as_b)^3=1$, $\cos\frac{{2\pi}}3=-{V(r'\frac12')}$, the first fraction",
      PAIRS, CLOCKS)
    e(9, "the turn", r"$s_0$ about $\delta$: $|W|=\infty$, turns without end", ROOTS)
    # the clocks: the Coxeter element w and its characteristic polynomial
    e(1, "the clocks", rf"$w=s_1\cdots s_n$; here $w=s$, $\det(x-w)={_clocks(1)}$: the prime two", COX, BORN)
    e(3, "the clocks", rf"$\det(x-w)={_clocks(3)}$: the prime three; from here "
                       r"$(x-1)P_n=x^{n-2}(x^3-x-1)+x^3+x^2-1$", COX, BORN)
    e(4, "the clocks", rf"$\det(x-w)={_clocks(4)}$: the prime five, a five-fold turn", COX, BORN)
    e(9, "the clocks", rf"a shear, $\det(x-w)=(x-1)^2{_clocks(9)}$: the waves, steady and three carriers; "
                       r"$E=b_1+15b_2+10b_3+6b_5$", COX, WAVES)
    for n in EXTENDED:
        tail = {10: ", Lehmer's", 16: r"; $\lambda_n\to$ the root of $x^3=x+1$"}.get(n, "")
        e(n, "the clocks", rf"a stretch: ${V(rf'\lambda_{{{n}}}')}={S.stretch_exact(n):.5f}$" + tail, COX)
    # the roots and their form
    e(1, "the roots and the form", rf"$A_1$: $(a,a)=\det={V('2')}$", FORM, WEYL)
    e(3, "the roots and the form", r"$\det=9-n$ from here: the diagram a T", DET9)
    e(8, "the roots and the form", rf"$|\Phi|={V(r'\fn{math.counts.ROOT_COUNT}')}$, one orbit: every root a turned $\chi$; $\det=1$, even",
      WEYL, FORM)
    e(9, "the roots and the form", r"$\det=0$: the null root $\delta=\theta+a_9$, $\delta^2=0$", FORM, ROOTS)
    e(10, "the roots and the form", rf"$\det=-1$; $(2\delta+a_{{10}})^2={V('-2')}$", FORM, ROOTS)
    # what the shares make: the speed, the clock, the ruler, the mass
    e(1, U_ROW, r"$u=\omega-\alpha$; the chronon at rest: $\alpha=\omega$", SHARES)
    e(8, U_ROW, r"$u=p/E$: $|u|<1$ on every root, light is no single holon's", HOLON)
    e(9, U_ROW, rf"$u=\sin\theta=\tanh y$; light at $\theta={V(r'\frac\pi2')}$", VIEWS, PROJ, TRANS)
    e(12, U_ROW, r"light: one link a step, $|u|=1$; parity keeps time and turns momentum over", PARITY)
    e(1, N_ROW, r"$N=\alpha/\omega$", SHARES)
    e(8, N_ROW, r"$N=E_o/E_e$ on each root", SIDES)
    e(9, N_ROW, r"$N=e^{-2y}$; the temperature $1/T=\ln N$", SIDES, VIEWS)
    e(1, PSI_ROW, r"$\psi=2\omega$", SHARES)
    e(9, PSI_ROW, r"$\psi^2=(2\omega)^2$; light at $N/\psi^2$", SCHWARZSCHILD, VIEWS)
    e(1, "mass", r"$4\alpha\omega=1-u^2$", SHARES)
    e(8, "mass", rf"$E=E_e+E_o$, $p=E_e-E_o$, $m^2=E^2-p^2=4E_eE_o$; the fastest root: $u={V(r'\frac13')}$, "
                 rf"$\alpha\omega={V(r'\frac29')}$", SHARES, HOLON)
    e(9, "mass", rf"$m^2=B^2(1-u^2)$; three masses on one phase: Koide's $Q={V(r'\frac23')}$", SEESAW_PROJ, KOIDE)
    e(12, "mass", r"$m^2=(\sum c)^2-|c|^2$: a body is two lights back to back", BACK_TO_BACK)
    # phi and the numbers of the clocks
    e(4, PHI_ROW, rf"$2\cos\frac\pi5={V(r'\varphi')}$, the diagram's largest eigenvalue; $2\varphi-1={V(r'\sqrt5')}$",
      DIAGRAM, SQRT)
    e(5, PHI_ROW, rf"clock eight: $\zeta_8^2={V('i')}$, $2\cos\frac\pi4={V(r'\sqrt2')}$", SQRT, CLOCKS)
    e(7, PHI_ROW, rf"clock eighteen: $[\mathbb{{Q}}(2\cos\frac\pi9):\mathbb{{Q}}]={V('3')}$, the first cubic", CLOCKS)
    # the hour and the year, the day
    e(4, "the hour and the year", rf"$\gimel=|\Phi^+(A_4)|={V('10')}$, $\beth=|W(A_4)|=5!={V(r'\fn{math.e8.series.group_order(4)}')}$", ALPHA, BORN)
    e(8, "the hour and the year", r"$\beth=|\Phi^+(E_8)|=4\daleth$, $\gimel=\daleth/3$", ALPHA)
    e(9, "the hour and the year", r"the null root: $\sum\delta_i=\daleth$, $\sum\delta_i^2=\beth$, a frame of four days",
      ALPHA, FRAME)
    e(8, "the day", rf"$\daleth=h(E_8)=2\cdot3\cdot5={V(r'\fn{math.counts.DAY}')}$, one clock $\Phi_\daleth$; the tick $w^\daleth=1$ in "
                    r"all $2^{\fn{math.counts.RANK}}$ orders", ALPHA, BORN, TICK)
    e(9, "the day", r"a window of $k$ ticks reads $E_k=m\daleth/k$: $E_\gimel=3E_\daleth$", LAWS)
    e(12, "the day", rf"the walk's scale $\kappa=m/\daleth$, its unit $\sqrt{{3\daleth/2}}/m={V(r'3\sqrt5')}/m$", LAWS)
    # what the holon counts with the day
    e(8, "the bits", r"one bit a tick: eight ticks tell a chronon from every root; $\Omega=\binom BQ$ ways, most at $Q=B/2$",
      BITS, DICTIONARY)
    e(9, "the bits", r"a horizon holds $S=A/4$: $\rho\to M^2/4\rho$ meets itself at $R=2M$", HORIZON)
    e(8, "charge", rf"a family: anomalies cancel, $\mathrm{{Tr}}\,T_3^2/\mathrm{{Tr}}\,Q^2={V(r'\frac38')}$", FAMILY)
    e(9, "charge", rf"the weak angle $\sin^2\theta_W=\alpha\omega={V(r'\fn{modem.projection.weak_mixing(observer.matter.thermo.modem_information.HINGE_U)}')}$ at the hinge", FINE)
    e(8, "couplings", r"$\alpha_{em}=1/\beth$ at rest, $\alpha_W=1/\daleth$, $\alpha_s=1/\gimel$", LAWS)
    e(9, "couplings", rf"$\alpha_{{em}}=(1-u^2)/\beth={V(r'\fn{modem.modulation.tick_laws.fine_structure(observer.matter.thermo.modem_information.HINGE_U)}')}$ at the hinge $u=-{V(r'\frac14')}$; "
                      r"$\alpha_G=\alpha_{em}2^{-\beth}$, put in$^\dagger$", LAWS, FINE, HALVED)
    e(8, "two holons", r"one clock again after $\mathrm{lcm}(n_a,n_b)\mid\daleth$ ticks; a push "
                       r"$E_a\Delta u_a=-E_b\Delta u_b$; a pair $m^2=m_a^2+m_b^2+4(E_e^aE_o^b+E_o^aE_e^b)$",
      TWO_CLOCKS, PUSH, PAIR)
    e(8, "gravity", r"its charge is $E=E_e+E_o$: rank two, even, $E(a)=E(-a)$", PULL)
    e(9, "gravity", r"$\alpha/\omega=N$, $N^2=1-2M/R$: Schwarzschild; far out the pull $M/\rho^2$, Newton", SCHWARZSCHILD)
    e(12, "gravity", rf"the exchange on four null links, $\epsilon_2={V(r'-\frac98')}<0$: every pair attracts", PULL)
    # mirrors and the arrow (runs 2718, 2720): the tick's inverters where the tick lives, CP and the reversal on four links
    e(8, MIRRORS_ROW, r"$C:a\to-a$ keeps the tick; every inverter $cwc=w^{-1}$ reverses it; the hop's own: "
                      r"$wc_0\theta=-\theta$", INVERTERS, SWEEP_TICK)
    e(12, MIRRORS_ROW, r"$CP$ keeps every rule; $\Theta=(c_0,\ \ell\to\bar\ell,\ t\to-t)$ reverses the hop, turning, "
                       r"light; on the walk $P$ is the reversal; fusion, passing, annihilation, a merge break $CPT$",
       RASTER_REVERSAL, RASTER_CP, WALK_ARROW, SWEEP_PLACES, SWEEP_TABLE)
    # space-time beside the holon
    e(10, "space-time", r"beside $E_8$: signature $(n-9,1)$, one time", FORM)
    e(12, "space-time", r"$(3,1)$, spanned by four null links; the lens: depth $y=k\ln\lambda_{12}$ after $k$ turns", E12)
    e(16, "space-time", r"eight null links; seven turns, $e_i^2=-1$, anticommuting", TURNS)
    order = {c: i for i, (c, _) in enumerate(CONCEPTS)}
    return tuple(sorted(out, key=lambda x: (order[x[1]], x[0])))


# ---- the numbers --------------------------------------------------------------------------------------------------

def _close(t: str, i: int) -> int:
    """the index after the brace group that opens at t[i]"""
    depth = 0
    for j in range(i, len(t)):
        depth += {"{": 1, "}": -1}.get(t[j], 0)
        if depth == 0:
            return j + 1
    raise ValueError(f"unbalanced: {t}")




def values(tex: str) -> list[str]:
    """the LaTeX of every number an entry shows (\\val{...})"""
    out = []
    for m in re.finditer(r"\\val\{", tex):
        out.append(tex[m.end():_close(tex, m.end() - 1) - 1])
    return out


_NUM = r"\{?\s*(?:-|\\pm)?\s*(?:\d+(?:\.\d+)?|\\frac\s*(?:\{[^{}]*\}|\d)\s*(?:\{[^{}]*\}|\d)|\\sqrt\s*(?:\{[^{}]*\}|\d))\s*\}?"
_RELATION = re.compile(r"=|\\mid|<|>|\\le|\\ge|\\to|\\ne|\\approx")


def value_list(tex: str) -> bool:
    """three or more numbers separated by commas: a list of values"""
    t = tex.replace(r"\val", "")
    return re.search(rf"(?:{_NUM}\s*,\s*){{2,}}{_NUM}", t) is not None


def loose_numerals(tex: str) -> int:
    """the numerals of an entry outside its formulas (a piece of mathematics with a relation); a storey's name E_n is
    a name, not a numeral"""
    t = re.sub(r"E_\{?\d+\}?", "E", tex.replace(r"\val", ""))
    parts = t.split("$")
    n = 0
    for i, p in enumerate(parts):
        if i % 2 == 1 and _RELATION.search(p):
            continue
        n += len(re.findall(r"\d+(?:\.\d+)?", p))
    return n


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
    for macro, name in ((r"\pi", "PI"), (r"\varphi", "PHI")):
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
        return sp.Float(S.stretch_exact(int(m.group(1))), 30)  # number: 30 digits for sympy's Float
    return sp.sympify(_expr(t), locals={"I": alphabet.i_exact(), "E": alphabet.e_exact(), "PI": alphabet.half_turn_exact(),
                                        "PHI": alphabet.phi_exact()})


def key(t: str) -> tuple:
    """a number's identity on the sheet: a fraction exactly, any other number by fifteen significant digits (a stretch
    by its storey)"""
    m = re.fullmatch(r"\\lambda_\{(\d+)\}", t)
    if m:
        return ("lambda", int(m.group(1)))
    try:
        v = value(t)
        z = complex(sp.N(v, 30))  # number: 30 digits for sympy's N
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
    turn = alphabet.turn_exact()
    for a in v.atoms(sp.cos):
        d = sp.Rational(a.args[0] / turn).q
        out = out * d // gcd(out, d)
    if v.has(alphabet.i_exact()):
        out = out * 4 // gcd(out, 4)
    return out


TRANSCENDENTAL_AT = int(F.NUMBERS["pi"][0][1:])


def transcendental(v: sp.Expr) -> bool:
    """a turn (pi, the half turn) outside a cosine (a cosine of a rational turn is algebraic), a logarithm or e"""
    bare = v.subs({a: sp.Dummy() for a in v.atoms(sp.cos)})
    return bare.has(*alphabet.turn_atoms()) or v.has(sp.log) or v.has(alphabet.e_exact())


def birth(t: str) -> int | None:
    """the storey where a marked number is born (first_numbers): 0 and 1 at E0, other whole numbers at E1, a fraction
    at the first fraction (E3), an algebraic number at the first E_n that holds it alone, its own clocks and diagram
    (first_numbers.birth_of_conductor; None where no storey alone does), pi, logarithms and e at the projection (E9),
    the stretch lambda_n at E_n"""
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
    return F.birth_of_conductor(c)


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
    from physics.observer.sheets import cheatsheet as C
    from physics.observer.sheets import unskew
    a = unskew.audit()

    def by_row(items) -> list[tuple[str, int, list[tuple[str, str]]]]:
        rows: dict[str, list[tuple[str, str]]] = {}
        for x in items:
            rows.setdefault(x.row, []).append((x.text, x.column))
        return [(C.BIG_LABEL.get(r, r), len(v), v) for r, v in rows.items()]
    return {"no anchor": by_row(a.no_anchor),
            "built by no storey": by_row([x for x in a.out_of_order if x.birth is None])}




# ---- the pages ----------------------------------------------------------------------------------------------------


def _visible(tex: str) -> int:
    return len(re.sub(r"\\val|\\[A-Za-z]+|[{}$^_]", "", tex))


LABEL_CM, TEXT_CM, MIN_CM, EMPTY_CM = 3.4, 37.5, 2.6, 1.2   # the label column; what A3 landscape leaves for the storeys


def _widths(es, storeys) -> dict[int, float]:
    """each storey's column width: a share of the page by the amount of text it holds (to the power 0.5), at least
    MIN_CM, summing to TEXT_CM; a storey with nothing new on these rows gets EMPTY_CM"""
    amount = {n: sum(_visible(e[2]) for e in es if e[0] == n) ** 0.5 for n in storeys}

    def width(c: float, a: float) -> float:
        return max(MIN_CM, c * a) if a else EMPTY_CM
    lo, hi = 0.0, 10.0
    for _ in range(60):
        c = (lo + hi) / 2
        lo, hi = (c, hi) if sum(width(c, a) for a in amount.values()) < TEXT_CM else (lo, c)
    return {n: width(lo, a) for n, a in amount.items()}


def _table(storeys: tuple[int, ...]) -> list[str]:
    """one part of the sheet: the concepts with an entry on these storeys, in the order they are built"""
    es = [e for e in entries() if e[0] in storeys]
    width = {n: f"{w:.2f}cm" for n, w in _widths(es, storeys).items()}
    spec = (rf">{{\bfseries\raggedright\arraybackslash}}p{{{LABEL_CM}cm}}|"
            + "|".join(rf">{{\raggedright\arraybackslash}}p{{{width[n]}}}" for n in storeys))
    top = " & ".join(rf"$\boldsymbol{{E_{{{n}}}}}$" + (rf"\newline{{\itshape {NAMES[n]}}}" if n in NAMES else "")
                     for n in storeys)
    out = [r"\begin{adjustbox}{max width=\linewidth,max totalheight=0.86\textheight,center}",
           r"\begin{tabular}{" + spec + "}", r"\rowcolor{band} & " + top + r"\\ \hline\hline"]
    for concept, birth in CONCEPTS:
        row = {e[0]: e[2] for e in es if e[1] == concept}
        if not row:
            continue
        cells = [(r"\cellcolor{birth}" if n == birth else "") + row.get(n, "") for n in storeys]
        out.append(concept + " & " + " & ".join(cells) + r"\\ \hline")
    return out + [r"\end{tabular}", r"\end{adjustbox}"]


def render() -> str:
    """the machine sheet: a standalone LaTeX document, the core E0..E9 on one A3 landscape page, the extended storeys
    E10..E16 on a second"""
    head = [r"\documentclass{article}",
            r"\usepackage[a3paper,landscape,margin=1cm]{geometry}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl,adjustbox}",
            r"\definecolor{band}{rgb}{0.93,0.95,1}\definecolor{birth}{rgb}{0.97,0.97,0.9}"
            r"\definecolor{num}{rgb}{0.1,0.3,0.6}",
            r"\newcommand{\val}[1]{{\color{num}#1}}",
            r"\renewcommand{\arraystretch}{1.5}\setlength{\extrarowheight}{2pt}\setlength{\tabcolsep}{4pt}",
            r"\pagestyle{empty}\begin{document}\small\noindent"]
    off = left_off()
    na, nb = off["no anchor"], off["built by no storey"]
    core = [r"{\Large\bfseries The machine sheet}\quad the core, $E_0$ to $E_9$. $c=\hbar=G=k_B=1$: every entry a pure "
            r"number. A row is a concept, in the order they are built; it stands first, shaded, at the storey that "
            r"builds it, as a formula; a storey above shows only what changes there.\par\medskip"]
    core += _table(CORE)
    core += [r"\par\medskip\footnotesize",
             r"{\color{num}Blue}: a number, the output of the law it stands in, shown once on the sheet, at or above the "
             r"storey that first builds it. $^\dagger$ put in. Every entry points at tests of the suite "
             r"(\texttt{physics.machine\_sheet}); the extended storeys $E_{10}$ to $E_{16}$ are on the next page.",
             r"\par\smallskip\textbf{Off the sheet.} Lists of values (the holon's fractions over its roots, the root "
             r"counts and group orders storey by storey, the numbers listed by birth in run 2559); the big sheet's "
             rf"{sum(n for _, n, _ in na)} numbers with no anchor in their storey; "
             + ", ".join(sorted({rf"${t}$" for _, _, v in nb for t, _ in v}))
             + rf", built by no storey up to $E_{{16}}$ ({sum(n for _, n, _ in nb)} cells); with only a function "
             r"behind them, no test: " + "; ".join(rf"{lab} ($E_{{{n}}}$)" for n, lab, _, _ in NO_TEST) + "."]
    ext = [r"\clearpage\noindent",
           r"{\Large\bfseries The machine sheet}\quad the extended storeys, $E_{10}$ to $E_{16}$: the concepts that "
           r"change there. $c=\hbar=G=k_B=1$.\par\medskip"]
    ext += _table(EXTENDED)
    ext += _mirror_grid()
    return "\n".join(head + core + ext + [r"\end{document}"]) + "\n"


# ---- the debugger's grid (run 2720) ---------------------------------------------------------------------------------

MIRRORS: tuple[str, ...] = ("C", "P", "T", "CP", "CT", "PT", "CPT")


@tick_cache()
def mirror_grid() -> tuple[tuple[str, tuple[tuple[str, str], ...]], ...]:
    """Every rule of motion x (C, P, T, CP, CT, PT, CPT), from the sweep's own checks (tests/machine/test_cpt_sweep:
    mirror_table): each cell (held, broken or none; the pointer of its test)."""
    from physics.tests.machine import test_cpt_sweep as SW
    t = SW.mirror_table()
    return tuple((row, tuple((t[row][op].status, SW.cell_test(row, op)) for op in MIRRORS)) for row in t)


def _mirror_grid() -> list[str]:
    """the grid under the extended page: + held, a bold minus broken, a dot no such map (a dissipative rule)"""
    mark = {"held": r"+", "broken": r"\boldsymbol{-}", "none": r"\cdot"}
    lines = [r"\par\medskip\footnotesize\textbf{Mirrors and the arrow: the debugger}. Each rule of "
             r"motion against charge conjugation $C$, parity $P$, the reversal $T$ and their products; $+$ held, "
             r"$\boldsymbol{-}$ broken, $\cdot$ no reversal (dissipative). Where $CPT$ breaks, a rule is wrong or put in."
             r"\par\smallskip",
             r"$\begin{array}{l|" + "c" * len(MIRRORS) + "}", r"\text{rule} & " + " & ".join(MIRRORS) + r"\\ \hline"]
    for row, cells in mirror_grid():
        lines.append(r"\text{" + row + "} & " + " & ".join(mark[st] for st, _ in cells) + r"\\")
    return lines + [r"\end{array}$"]
