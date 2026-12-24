"""The cheat sheet of holon theory: concepts by layers (run 2452).

Rows are concepts (energy, momentum, ...), columns the layers: the holon (E8, the tick's two sides); the modem's four
stages (the waves, the projection, the screen, the lens); and four views of an observer (relativistic, Newtonian,
quantum, statistical: along the cube's edges). A cell is a formula with its source, one of
    test:<file>::<fn>   a test of the suite (tests/<file>): the law as a test
    fn:<module>.<name>  the package function that defines it
The sheet holds no physics: every fact lives in its module and its test (tests/observer/sheets/test_cheatsheet.py resolves them).
A cell that is None is open: nothing in the package yet. `render()` writes the landscape LaTeX: first the overview of
the E series (SERIES, run 2521), then the three sides (THREE_SIDES, 16 Dec), the cube of physics (CUBE), the concepts, the things and the constants.
"""
from __future__ import annotations

import ast
import functools
import importlib
import math
import pathlib
import re
from fractions import Fraction


COLUMNS: tuple[tuple[str, str, str], ...] = (
    ("holon", "one holon", "E8: one root, the tick's two sides"),
    ("holons", "holons", "several E8s: how they hold together"),
    ("waves", "waves", "modulation: steady + carriers 2, 3, 5"),
    ("projection", "projection", "E9: counts to clock and ruler"),
    ("screen", "screen", "E12: the four null links"),
    ("lens", "lens", "the observer's depth y"),
    # the views along the cube's edges (CUBE): relativistic at the corner c = 1 with Newton, its slow reading, beside
    # it; then the edges hbar (quantum) and k_B (statistical)
    ("einstein", "relativistic", "Einstein"),
    ("newton", "Newtonian", "Newton: the slow limit"),
    ("quantum", "quantum", "Schr\\\"odinger, Dirac, Born, Bell"),
    ("statistical", "statistical", "Boltzmann, Shannon"),
)
GROUPS = (("the holon", 2), ("the modem", 4), ("the views", 4))

T = "test:"
F = "fn:"
# A number in a cell is the output of a tested law (rule 10): the cell names the function, \fn{module.name(args):form},
# and fill() calls it when the sheet is built. The arguments are labels (a storey's n) or constants of the package
# (observer.matter.thermo.modem_information.HINGE_U); the form says how the output is written (number_tex).
FN_POINTER = re.compile(r"\\fn\{(?P<path>[A-Za-z_][\w.]*)(?:\((?P<args>[^(){}]*)\))?(?::(?P<form>[^{}]*))?\}")


def _package(path: str) -> object:
    """physics.<module>.<name>"""
    mod, name = path.rsplit(".", 1)
    return getattr(importlib.import_module("physics." + mod), name)


def _arg(node: ast.expr) -> object:
    """a pointer's argument: a Python literal, or a dotted name of the package"""
    if isinstance(node, (ast.Name, ast.Attribute)):
        return _package(ast.unparse(node))
    return ast.literal_eval(node)


@functools.lru_cache(maxsize=None)
def _output(path: str, args: str) -> object:
    """what physics.<path> is, or returns for the arguments"""
    x = _package(path)
    if not callable(x):
        return x
    return x(*(_arg(a) for a in ast.parse(f"f({args})", mode="eval").body.args))  # type: ignore[attr-defined]


def _surd(n: int) -> tuple[int, int]:
    """n = k^2 r with r square-free: (k, r)"""
    k = max(d for d in range(1, math.isqrt(n) + 1) if n % (d * d) == 0)
    return k, n // (k * k)


def number_tex(v: object, form: str = "") -> str:
    """a package output as LaTeX: a whole number in braces, a fraction as \\frac; a list or set joined by commas (a set
    in order). Forms: 'tfrac' (\\tfrac), 'inv' (1/v), 'pow2' (1/2^k as 2^{-k}), 'sqrt' (the root of a whole number,
    k\\sqrt{r}), 'math' (each value in its own formula, for a pointer standing in text; with another form after it,
    'math sqrt'), or a format spec ('.5f')."""
    if isinstance(v, (set, frozenset)):
        v = sorted(v)
    if "math" in form.split():                                         # each value its own formula ('math sqrt')
        rest = " ".join(f for f in form.split() if f != "math")
        return ", ".join(f"${number_tex(x, rest)}$" for x in (v if isinstance(v, (list, tuple)) else [v]))
    if isinstance(v, (list, tuple)):
        return ",".join(number_tex(x, form) for x in v)
    if type(v).__module__.startswith("sympy") and getattr(v, "is_Rational", False):
        v = Fraction(int(v.p), int(v.q))                               # type: ignore[attr-defined]
    if form == "inv":
        return number_tex(1 / Fraction(v))                             # type: ignore[arg-type]
    if form == "pow2":
        q = Fraction(v)                                                # type: ignore[arg-type]
        k = q.denominator.bit_length() - 1
        assert q == Fraction(1, 2 ** k), v
        return f"2^{{-{k}}}"
    if form == "sqrt":
        k, r = _surd(int(v))                                           # type: ignore[call-overload]
        return f"{{{k}}}" if r == 1 else f"{{{k}}}\\sqrt{{{r}}}"
    if form and form not in ("frac", "tfrac"):
        return f"{{{v:{form}}}}"
    if isinstance(v, int) or (isinstance(v, Fraction) and v.denominator == 1):
        return f"{{{int(v)}}}"
    if isinstance(v, Fraction):
        p, q, sign = abs(v.numerator), v.denominator, "-" if v < 0 else ""
        return sign + "\\" + (form or "frac") + f"{{{p}}}{{{q}}}"
    return f"{{{v}}}"


def fill(latex: str) -> str:
    """a cell with every pointer \\fn{module.name(args):form} replaced by the package's output, written"""
    return FN_POINTER.sub(lambda m: number_tex(_output(m["path"], m["args"] or ""), m["form"] or ""), latex)


NA = "n/a"      # a cell where the thing cannot be: (NA, the test that says why); drawn white, not grey
ONE_ROOT = T + "observer/nuclei/force/test_force.py::test_what_one_holon_holds_is_what_brackets_into_one_root"

# The concept rows in groups (drawn as bands): the conjugate pairs stand at the same place in their groups, time with
# energy, distance with momentum; velocity is their ratio, mass their invariant (as proper time is time's).
# The package's numbers the cells show, by pointer (fill writes them when a sheet is built): the counts, the couplings
# at rest and at the hinge u = -1/4 (observer.matter.thermo.modem_information.HINGE_U), the holon's values over E8's roots (storeys).
DAY = r"\fn{math.counts.DAY}"
YEAR = r"\fn{math.counts.YEAR}"
ROOT_COUNT = r"\fn{math.counts.ROOT_COUNT}"
LINES = r"\fn{math.e8.series.positive_roots(8)}"                     # E8's lines: a root and its opposite
_AT_HINGE = "(observer.matter.thermo.modem_information.HINGE_U)"
U_HINGE = r"\fn{observer.matter.thermo.modem_information.HINGE_U}"
U_HINGE_T = r"\fn{observer.matter.thermo.modem_information.HINGE_U:tfrac}"
ALPHA_HINGE = r"\fn{modem.modulation.tick_laws.fine_structure" + _AT_HINGE + "}"
ALPHA_HINGE_T = r"\fn{modem.modulation.tick_laws.fine_structure" + _AT_HINGE + ":tfrac}"
INV_ALPHA_HINGE = r"\fn{modem.modulation.tick_laws.fine_structure" + _AT_HINGE + ":inv}"
ALPHA_REST = r"\fn{modem.modulation.tick_laws.fine_structure(0)}"
INV_ALPHA_REST = r"\fn{modem.modulation.tick_laws.fine_structure(0):inv}"
ALPHA_G_HINGE = r"\fn{modem.modulation.tick_laws.gravitational_coupling" + _AT_HINGE + ":pow2}"
ALPHA_G_REST = r"\frac{2^{-" + YEAR + "}}{" + YEAR + "}"           # alpha_em 2^-120 at rest, alpha_em = 1/120
MIXING_HINGE_T = r"\fn{modem.projection.weak_mixing" + _AT_HINGE + ":tfrac}"
SPEEDS = r"\fn{observer.sheets.storeys.holon('abs_u')}"                         # |u| over E8's roots
ENERGIES = r"\fn{observer.sheets.storeys.holon('B')}"                           # E = p_+ + p_- over E8's roots
MASSES = r"\fn{observer.sheets.storeys.holon('m2'):sqrt}"                       # m = 2 sqrt(p_+ p_-) over E8's roots

ROW_GROUPS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("light", ("light",)),
    ("where and when", ("time", "distance", "velocity")),
    ("how much", ("energy", "momentum", "mass")),
    ("what couples", ("charge", "gravity", "area")),
    ("counting ways", ("information", "entropy", "temperature")),
)

ROWS: dict[str, dict[str, tuple[str, str] | None]] = {
    "light": {
        "holon": (r"$p_+$ or $p_-$ empty: $v=\pm1$; no single root is", T + "modem/test_views.py::test_the_interval_of_a_light_running_back_is_zero"),
        "holons": (r"opposites $a,-a$ meet: two lights back to back, $E=mc^2$", T + "modem/test_light.py::test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back"),
        "waves": (r"$v=\frac{2fs_2}{f^2+s_2^2+30(10\ell_3+6\ell_5)}$, $|v|\le\tfrac13$: no chronon is a light; its heading gives $|v|=1$, $E$ kept",
                  T + "modem/test_light.py::test_ONE_324_light_on_the_waves"),
        "projection": (r"$v=\pm1$: $1-v^2=0$ ($N\psi^2$ owed at $v=-1$)", T + "modem/test_views.py::test_the_interval_of_a_light_running_back_is_zero"),
        "screen": (r"one link; parity $P(d)$ keeps time, negates momentum",
                   T + "modem/test_light.py::test_parity_keeps_time_and_negates_momentum"),
        "lens": (r"light mass $m_L=m_0(1-u^2)$ if a carrier lifts it", F + "modem.projection.lens.light_mass"),
        "einstein": (r"$m=0$; bending $4M/b$", T + "laws/test_laws.py::test_CRY_086_light_bending"),
        "quantum": (r"a pair: $\cos2(a-b)$, CHSH $2\sqrt2$", T + "laws/test_laws.py::test_CRY_097_bells_value_two_sqrt_two"),
        "statistical": (r"horizon modes $\omega=1/(e^{2\pi E/\kappa}+1)$", F + "modem.translation.horizon_mode_share"),
        "newton": (r"clock $n=1/N=1+M/r+O(M^2)$: bending $2M/b$ (half of $4M/b$)",
                   T + "observer/spacetime/test_gravity.py::test_ONE_272_light_newtonian"),
    },
    "time": {
        "holon": (r"the tick $\aleph$, $\aleph^{" + DAY + "}=1$: a frame of " + DAY + " ticks", T + "laws/test_laws.py::test_CRY_080_recurrence_E8_returns_E9_does_not"),
        "holons": (r"both back after $\mathrm{lcm}(n_a,n_b)\mid30$ ticks; bonded $a+b$ divides it", T + "modem/test_modem.py::test_ONE_318_time_of_two_holons"),
        "waves": (r"carriers of 2, 3, 5; a root's period the lcm of those it lights", T + "modem/test_modem.py::test_period_is_ring_length"),
        "projection": (r"$N=p_-/p_+=e^{-2\eta}$, $\psi^2=(2p_+/E)^2$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"each tick onto one of the four links", F + "modem.stack.links.link"),
        "lens": (r"$N=e^{-2y}$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "einstein": (r"$d\tau=N\,dt$; $1+z=N_2/N_1$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"unitarity", T + "laws/test_laws.py::test_CRY_064_unitarity"),
        "statistical": (r"cold start $\dot\omega=c\,\alpha\omega$, $N=e^{-ct}$", F + "modem.translation.cold_start_clock"),
        "newton": (r"$N=1-M/r+O(M^2)$: the potential", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "distance": {
        "holon": (r"$v$ a tick, back the next: a swing of $" + SPEEDS + r"$ (\fn{observer.sheets.storeys.holon_counts('abs_u')} roots); never 1", T + "modem/test_seesaw.py::test_a_holons_distance_is_its_velocity_over_the_ticks"),
        "holons": (r"separation drifts as $a-b$: four frames move $(f_a-f_b)(1,1,1,1)$, along time", T + "modem/screen/test_places.py::test_ONE_319_distance_of_two_holons"),
        "waves": (r"$\mathbf c=\sum_d\mathbf c_d$: the steady part moves time only ($8\mid$ window); space is the carriers 2, 3, 5, none over four frames",
                  T + "modem/translation/test_momentum.py::test_ONE_322_distance_on_the_waves"),
        "projection": (r"ruler $\psi^2=(2p_+/E)^2$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"a place moves by its summed bit along the tick's link", T + "modem/screen/test_places.py::test_a_proton_is_one_place_and_moves_as_its_root"),
        "lens": (r"$\psi=e^{y}\operatorname{sech}y=1+\tanh y$; $\Delta x'=\Delta x\cosh y+\Delta t\sinh y$, interval kept",
                 T + "modem/test_momentum_lens.py::test_ONE_321_distance_at_the_lens"),
        "einstein": (r"areal radius $R=r\psi^2$, $N^2=1-2M/R$", T + "test_paper.py::test_gravity_clock_ruler_and_schwarzschild_CRY_188"),
        "quantum": (r"light: half a cube side a step", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"ruler from a run of ticks: $\mathrm{Var}(\hat\psi)=\frac{1-u^2}{n}$, relative $N/n$ (ticks independent)",
                        T + "observer/matter/thermo/test_kinematics_stat.py::test_ONE_323_distance_statistical"),
        "newton": (r"$r$; the pull $M/r^2$", T + "laws/test_laws.py::test_CRY_083_newtons_gravity"),
    },
    "velocity": {
        "holon": (r"the ratio $p_+:p_-$; one tick swaps them",
                  T + "modem/test_seesaw.py::test_one_tick_turns_the_seesaw_over"),
        "holons": (r"a push: $E_a\Delta v_a=-E_b\Delta v_b$", T + "modem/test_seesaw.py::test_inertia_a_push_changes_the_lighter_ones_velocity_more"),
        "waves": (r"$v=f s_2/15E$", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$v=p/E=\tanh\eta=\sin\theta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"a boost rocks the seesaw, keeps $p_+p_-$",
                   T + "modem/test_seesaw.py::test_a_boost_rocks_the_seesaw_and_keeps_the_mass"),
        "lens": (r"depth $y=\tfrac12\ln(p_+/p_-)=\eta$, $v=\tanh y$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "einstein": (r"$v=\tanh\eta$; $v_1\oplus v_2=\frac{v_1+v_2}{1+v_1v_2}$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"light: $d\omega/dk=\tfrac12$ (half a cube side a step)", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"a stream's $\mathrm{Var}(\hat u)=\frac{1-u^2}{n}$; slow $\langle v^2\rangle=T/m$ ($e^{-E/T}$ put in)",
                        T + "observer/matter/thermo/test_kinematics_stat.py::test_ONE_269_velocity_statistical"),
        "newton": (r"$v_1+v_2$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "energy": {
        "holon": (r"$E=\sum_tg_t^2=p_+ + p_-$; $E=6\ell-6Y^2+18T_3^2+4C$ for every vector of the lattice",
                  T + "observer/particles/test_one_formula.py::test_the_charges_give_energy_and_momentum_for_every_vector"),
        "holons": (r"two lights back to back keep four-momentum", T + "modem/test_recoil.py::test_four_momentum_is_kept_in_radiation"),
        "waves": (r"$E=\ell_1+15\ell_2+10\ell_3+6\ell_5$, $\ell_d=|P_da|^2$: each carrier by its turns a frame", T + "modem/test_light.py::test_energy_is_the_squared_bits_c_even_with_each_clock_weighted_by_its_turns"),
        "projection": (r"$E=p_+ + p_-$: the scale", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"$E(c)=\tfrac14\sum_jc_j$; four frames move $E\,(1,1,1,1)$",
                   T + "modem/test_recoil.py::test_a_body_carries_momentum_over_the_year"),
        "lens": (r"$E'=m\cosh(\eta+y)=E\cosh y+p\sinh y$, $m$ kept", T + "modem/test_momentum_lens.py::test_ONE_320_energy_at_the_lens"),
        "einstein": (r"$E=m\cosh\eta$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"$E=\omega$, at rest $\omega=m$; slow: $i\partial_t\psi=-\nabla^2\psi/8\nu$",
                    T + "laws/test_laws.py::test_CRY_090_schroedinger_on_the_walk"),
        "statistical": (r"$p_i\propto2^{-E_i/\varepsilon}$ (Jaynes)",
                        T + "observer/matter/thermo/test_information.py::test_ONE_016_shannon_and_jaynes_maxent"),
        "newton": (r"$E=m+\tfrac12mv^2+O(v^4)$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "momentum": {
        "holon": (r"$p=p_+ - p_-=-12\,Y\,T_3$", T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "holons": (r"recoil: the meeting that keeps both sides", T + "modem/test_seesaw.py::test_recoil_the_meeting_that_keeps_both_sides"),
        "waves": (r"$p=f\,s_2/15=-12\,Y\,T_3$: the cross term of the two charges", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$p=Ev$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"'$t$ mod 4': $\mathbf p\propto f s_2\,(1,-1,1,-1)$; default order: 0 over four frames",
                   T + "modem/test_recoil.py::test_through_the_modem_momentum_is_a_cross_term_of_two_clocks"),
        "lens": (r"$p=E\tanh y=m\sinh y$; lens boost $p_\parallel'=p_\parallel\cosh y+E_\parallel\sinh y$",
                 T + "modem/test_momentum_lens.py::test_ONE_266_momentum_at_the_lens"),
        "einstein": (r"$p=m\sinh\eta$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"$p=k$; translations kept (Noether)", T + "laws/test_laws.py::test_CRY_093_noether_on_the_tick"),
        "statistical": (r"E8: $\langle p\rangle=0$, $\langle p^2\rangle\to3$; slow: $\langle p^2\rangle=mT$ (weight $e^{-E/T}$ put in)",
                        T + "observer/matter/thermo/test_kinematics_stat.py::test_ONE_267_momentum_statistical"),
        "newton": (r"$p=mv+O(v^3)$; $m_a\Delta v_a=-m_b\Delta v_b$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "mass": {
        "holon": (r"$m^2=4p_+p_-$; the families of d and L split by the golden ratio: $34|39$, $6\phi^2$, $6/\phi^2$; of e not",
                  T + "modem/test_families_seesaw.py::test_the_families_split_by_the_golden_ratio"),
        "holons": (r"a pair: $m^2=m_a^2+m_b^2+4(p_+^ap_-^b+p_-^ap_+^b)$", T + "modem/test_seesaw.py::test_a_meeting_is_a_point_in_a_tetrahedron_of_four_corners"),
        "waves": (r"$m^2=E^2-p^2$ from $\ell_d$, $f$, $s_2$", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$m^2=E^2(1-v^2)=4p_+p_-$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"$m^2=(\sum c)^2-|c|^2$; a body two lights back to back: $3p_+p_-$",
                   T + "modem/test_seesaw.py::test_a_body_is_two_lights_back_to_back"),
        "lens": (r"carrier masses $D(y)=\sum_{d|30}\prod_{p|d}\mathrm{sech}^{2p}y\,D_d$: $y=0$ all, $y\to\infty$ steady",
                 T + "modem/test_modem.py::test_focus_limits"),
        "einstein": (r"$m^2=E^2-p^2$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"Klein--Gordon shell; Dirac", T + "laws/test_laws.py::test_CRY_089_klein_gordon_mass_shell"),
        "statistical": (r"$(m/E)^2=4p_+p_-/E^2=\mathrm{Var}(\pm 1)$; slow $\langle E\rangle=m+\tfrac12 T$ ($e^{-E/T}$ put in)",
                        T + "observer/matter/thermo/test_kinematics_stat.py::test_ONE_268_mass_statistical"),
        "newton": (r"$m$; inertia $E_a\Delta v_a=-E_b\Delta v_b$",
                   T + "modem/test_seesaw.py::test_inertia_a_push_changes_the_lighter_ones_velocity_more"),
    },
    "charge": {
        "holon": (r"$Y$, $T_3$, colour: the root's labels; $Q=T_3+Y$", T + "observer/test_textbook_labels.py::test_charge_is_weak_isospin_plus_hypercharge"),
        "holons": (r"two holons: charge $\alpha_{em}$, gravity $\alpha_G=\alpha_{em}2^{-120}$; CODATA $\alpha_G/\alpha_{em}$: $\times1.076$", T + "modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_year"),
        "waves": (r"$f=\sum g_t=-6Y$ (steady part), $s_2=\sum(-1)^tg_t=30T_3$ (carrier of two)", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$\alpha_{em}=\frac{1-u^2}{120}$: $" + ALPHA_HINGE + "$ at $u=" + U_HINGE + "$", T + "modem/test_modem.py::test_the_fine_structure_constant_through_the_modem"),
        "screen": (r"$Y(-1,-1,-1,0)+T_3(1,1,1,-2)+$ colour", F + "modem.screen.charge_image"),
        "lens": (r"the holon's $1/" + INV_ALPHA_HINGE + r"$ read by the modem at $M_Z$ (Mercator distances, the $W$ counted): $1/\alpha_{em}(0)=137.06$ (the reading at $u=-\frac14$ put in; PDG masses)", T + "observer/atoms/test_alpha_from_the_hinge.py::test_the_hinge_read_at_the_z_with_the_w_gives_alpha_at_zero"),
        "einstein": (r"comoving $-2\langle s,s\rangle=\tfrac32(1-v^2)$; $\partial_\mu F^{\mu\nu}=J^\nu$ ($\alpha_{em}$ put in, Maxwell borrowed)",
                     T + "observer/light/test_views.py::test_ONE_278_charge_relativistic"),
        "quantum": (r"anomalies cancel", T + "laws/test_laws.py::test_CRY_109_anomaly_cancellation"),
        "statistical": (r"E8: $\langle Q\rangle=0$, $\langle Q^2\rangle\to\tfrac13$; Debye $G_D\to e^{-\kappa_D r}/r$ ($e^{-q\Phi/T}$, $\alpha_{em}$ put in)",
                        T + "observer/light/test_views.py::test_ONE_279_charge_statistical"),
        "newton": (r"Gauss $(1-P)(2K_{\rm box})=\delta_0-\tfrac1n$; $F=\alpha_{em}\frac{q_1q_2}{r^2}$ ($\alpha_{em}$ put in)",
                   T + "observer/light/test_views.py::test_ONE_280_charge_newtonian"),
    },
    "gravity": {
        "holon": (r"$E=p_+ + p_-$ rank-2 charge: universal pull, $F_2=-\tfrac98$ (source $M$ owed)",
                  T + "observer/spacetime/test_gravity.py::test_ONE_276_gravity_in_the_holon"),
        "holons": (r"two holons pull with $\alpha_G=\alpha_{em}2^{-120}$ (halving per tick of four frames put in)", T + "modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_year"),
        "waves": (r"$E=\ell_1+15\ell_2+10\ell_3+6\ell_5>0$: the steady part and all three carriers couple (source $u$ owed)",
                  T + "observer/spacetime/test_gravity.py::test_ONE_277_gravity_in_the_waves"),
        "projection": (r"$u=M/2r$: $N=\frac{1-u}{1+u}$, $\psi^2=(1+u)^2$", F + "observer.spacetime.gravity.clock"),
        "screen": (r"$u=\tfrac{M}{2}G(x)$, $(1-P)G=\tfrac{\pi}{2}\delta_0$ ($G\to 1/r$ on four links)",
                   T + "observer/spacetime/test_gravity.py::test_ONE_263_gravity_on_the_four_link_screen"),
        "lens": (r"$y=\operatorname{artanh}\tfrac{M}{2r}=-\tfrac12\ln N$; $w_d\to 0$ ($d>1$) at $r\to\tfrac{M}{2}$",
                 T + "observer/spacetime/test_gravity.py::test_ONE_264_gravity_at_the_lens"),
        "einstein": (r"$G_{ab}+\Lambda g_{ab}=8\pi G\,T_{ab}$ from $\delta Q=T\,dS$ on every local horizon; Schwarzschild's vacuum: residual $0$",
                     T + "observer/spacetime/test_jacobson.py::test_einstein_from_horizons"),
        "quantum": (r"gravity entangles two bodies: $\Delta=\frac{Gm_am_bT}{\hbar}\sum_\pm\frac1{d_{ij}}$, each possibility read in the other's clock (Bose et al.)",
                    T + "observer/quantum/test_gravity_entangles.py::test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase"),
        "statistical": (r"Hawking's $T_H=\kappa/2\pi=1/8\pi M$ from the crowd's count along light: $1/T=\ln(\alpha/\omega)=2\pi E/\kappa$",
                        T + "observer/spacetime/test_evaporation.py::test_hawking_temperature_from_the_crowds_count"),
        "newton": (r"$M/r^2$; weight equals inertia", T + "laws/test_laws.py::test_CRY_160_weight_equals_inertia"),
    },
    "area": {
        "holon": None,
        "holons": (r"a dark sphere of $n_p$ protons holds $S=4\pi n_p^2\," + ALPHA_G_HINGE + r"$: one nat at $n_p=2^{63.5}/\sqrt{4\pi}$", T + "observer/spacetime/test_gravity.py::test_the_horizon_is_where_the_inversion_meets_itself"),
        "waves": None,
        "projection": (r"$r\to M^2/4r$ swaps the poles, keeps $R=r\psi^2$, $N\to-N$; meets itself at the horizon $r=M/2$", T + "observer/spacetime/test_gravity.py::test_the_horizon_is_where_the_inversion_meets_itself"),
        "screen": None,
        "lens": None,
        "einstein": (r"horizon $R=2M$, $A=16\pi M^2$", T + "observer/spacetime/test_gravity.py::test_ONE_274_gravity_statistical_horizon"),
        "quantum": None,
        "statistical": (r"$S=A/4=4\pi M^2$ from $dM=T_H\,dS$ with the crowd's temperature; half of it radiated at $t=(1-2^{-3/2})\,t_{\rm evap}$ (Page)",
                        T + "observer/spacetime/test_evaporation.py::test_page_curve_over_the_evaporation"),
        "newton": None,
    },
    "information": {
        "holon": (r"one bit a tick; eight ticks tell all " + ROOT_COUNT + r" roots apart: a chronon is 8 bits", T + "observer/test_universe.py::test_a_chronon_is_known_from_eight_ticks_of_its_bits"),
        "holons": None,
        "waves": None,
        "projection": None,
        "screen": None,
        "lens": None,
        "einstein": None,
        "quantum": None,
        "statistical": (r"Page: $S(k)=S(n-k)$ for k of n bits radiated, greatest at $k=n/2$, nought at the end: the information comes out",
                        T + "observer/spacetime/test_evaporation.py::test_page_curve_turns_at_half_the_bits"),
        "newton": None,
    },
    "entropy": {
        "holon": (r"$\Omega=\binom{n_\alpha+n_\omega}{n_\omega}$ ways to place the $n_\omega$ bits", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "holons": (r"$S=E\,h(p_+/E)\ge S_a+S_b$, equal iff one $T$; ways $\binom{30}{n_\omega^a}\binom{30}{n_\omega^b}$", T + "observer/matter/thermo/test_entropy.py::test_ONE_317_entropy_of_two_holons"),
        "waves": (r"$h(\tfrac{1+u}{2})$ (max $\ln 2$ at $fs_2=0$); carriers $-\sum\tfrac{\ell_d}{2}\log_2\tfrac{\ell_d}{2}$ (0 on 28 pure)",
                  T + "observer/matter/thermo/test_entropy.py::test_ONE_262_entropy_in_the_waves_and_lens"),
        "projection": (r"largest at $\alpha=\omega$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "screen": (r"phase bits of a fibre", F + "observer.matter.thermo.information.phase_bits"),
        "lens": (r"$h(y)=\ln(2\cosh y)-y\tanh y$; $dh/dy=-y\,\mathrm{sech}^2y$, $dh/d\omega=-2y$",
                 T + "observer/matter/thermo/test_entropy.py::test_ONE_262_entropy_in_the_waves_and_lens"),
        "einstein": (r"horizon area $16\pi M^2$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"Born: Gleason on E8's " + LINES + " lines", T + "laws/test_laws.py::test_CRY_096_borns_rule_gleason_on_120_lines"),
        "statistical": (r"$H=-\sum p\log_2p$; heat $dE=\varepsilon\,dH$", F + "observer.matter.thermo.information.first_law"),
        "newton": (r"$h(u)=\ln 2-\tfrac12 u^2+O(u^4)$; $dE=T\,dS$",
                   T + "observer/matter/thermo/test_entropy.py::test_ONE_271_entropy_newtonian"),
    },
    "temperature": {
        "holon": (r"$1/T=\ln(p_-/p_+)$ (0 on \fn{observer.sheets.storeys.holon_count('abs_u', 0)} at rest); ticks $\ln(n_\alpha/n_\omega)$ (E8: $\ln\tfrac{21}{19}$)",
                  T + "observer/matter/thermo/test_temperature.py::test_ONE_260_temperature_in_the_holon_and_waves"),
        "holons": (r"summed sides: $1/T=\ln\frac{p_-^a+p_-^b}{p_+^a+p_+^b}$, the mediant; kept by recoil", T + "observer/matter/thermo/test_temperature.py::test_ONE_316_temperature_of_two_holons"),
        "waves": (r"$1/T=\ln\frac{15E-fs_2}{15E+fs_2}$ (the steady part times the carrier of two)",
                  T + "observer/matter/thermo/test_temperature.py::test_ONE_260_temperature_in_the_holon_and_waves"),
        "projection": (r"$1/T=\ln(p_-/p_+)=-2\eta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"'$t$ mod 4': $1/T=\ln\frac{c_0+c_2}{c_1+c_3}$; default order: 0 over four frames",
                   T + "observer/matter/thermo/test_temperature.py::test_ONE_261_temperature_on_the_screen_and_lens"),
        "lens": (r"$1/T=-2y$; Tolman $T_{\rm loc}=T_\infty e^{2y}$",
                 T + "observer/matter/thermo/test_temperature.py::test_ONE_261_temperature_on_the_screen_and_lens"),
        "einstein": (r"Tolman $TN=T_\infty$: $T^2(1-2M/R)=T_\infty^2$", T + "laws/test_laws.py::test_CRY_111_tolmans_law"),
        "quantum": (r"$\omega=1/(e^{1/T}+1)$ (Fermi)", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"$1/T=dH/d\omega$", T + "observer/matter/thermo/test_information.py::test_ONE_018_two_sides_stream_temperature_exact"),
        "newton": (r"$1/T=-2u+O(u^3)$; Tolman $T=T_\infty(1+M/r+O(M^2))$",
                   T + "observer/matter/thermo/test_temperature.py::test_ONE_270_temperature_newtonian"),
    },
}


# The second axis: things, from the chronon up to water. A cell is what the thing is at that layer.
THINGS: dict[str, dict[str, tuple[str, str] | None]] = {
    "chronon": {
        "holon": (r"a root; one bit a tick, a frame of " + DAY, T + "laws/test_laws.py::test_CRY_080_recurrence_E8_returns_E9_does_not"),
        "holons": (NA, ONE_ROOT),
        "waves": (r"its brightness on each carrier", T + "modem/test_modem.py::test_a_carriers_brightness_is_one_integer_quadratic_form"),
        "projection": (r"its $p_+$, $p_-$ to $v=\tanh\eta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"light: one link a tick", T + "modem/translation/test_momentum.py::test_light_speed_tick_by_tick_and_mass_in_the_year"),
        "lens": (r"depth $y=\eta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "einstein": (r"$a,-a$ radiate two lights: $E=mc^2$",
                     T + "modem/test_light.py::test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back"),
        "quantum": (r"the walk: light $\omega\approx|k|/2$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"$1/T=-2\eta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "newton": (r"inertia", T + "modem/test_seesaw.py::test_inertia_a_push_changes_the_lighter_ones_velocity_more"),
    },
    "quark, electron": {
        "holon": (r"each half one root; $E$: $e$ 6, $u$ 12, $d$ 14; $p=-12\,Y\,T_3$", T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "holons": (NA, ONE_ROOT),
        "waves": (r"$f=-6Y$, $s_2=30T_3$", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$E$, $p=Ev$, $m^2$ from $p_+$ and $p_-$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"its charges as a point on the links", F + "modem.screen.charge_image"),
        "lens": (r"carrier masses by depth", T + "modem/test_modem.py::test_focus_limits"),
        "einstein": (r"$E^2-p^2=m^2$: $e$ 6, $u$ 12, $d$ 14, $L$ $6\sqrt6$, $Q$ $6\sqrt{10}$: counts of one half, not masses; the quarks' mass ratios near PDG's, not reached",
                     T + "observer/particles/test_kinematics.py::test_ONE_281_quark_electron_relativistic"),
        "quantum": (r"Dirac's equation", T + "laws/test_laws.py::test_CRY_088_dirac"),
        "statistical": (r"Fermi's sign: modes anticommute", T + "observer/quantum/test_fermions.py::test_modes_at_different_places_anticommute"),
        "newton": (r"$E=m+\tfrac12mv^2$; $e$ colourless, quarks confined ($\ell_3=\tfrac23$)",
                   T + "observer/particles/test_kinematics.py::test_ONE_282_quark_electron_newtonian"),
    },
    "nucleon": {
        "holon": (r"three quark roots, colourless at every tick", T + "modem/modulation/test_loop.py::test_a_nucleon_is_colourless_at_every_tick"),
        "holons": (NA, ONE_ROOT),
        "waves": (r"a ball over the ten slots", T + "modem/test_modem.py::test_the_proton_is_a_ball_over_the_ten_slots"),
        "projection": (r"as one root, $(p_+,p_-)$: $p$ $(6,9)$, $v=-\tfrac15$; $n$ $(9,6)$, $v=+\tfrac15$; $m^2=216$",
                       T + "observer/nuclei/test_nucleon_views.py::test_ONE_284_nucleon_projection"),
        "screen": (r"one place, moving as its root", T + "modem/screen/test_places.py::test_a_proton_is_one_place_and_moves_as_its_root"),
        "lens": (r"depth $y=\pm\operatorname{artanh}\tfrac15$; $\mathrm{sech}^2y=\tfrac{24}{25}$; $\ell_3=0$",
                 T + "observer/nuclei/test_nucleon_views.py::test_ONE_285_nucleon_lens"),
        "einstein": (r"as one root $m_p=m_n=6\sqrt6$; PDG $m_p\gg 3m_q$, $m_n-m_p>m_e$; the step $\fn{observer.particles.neutron_proton_step.step:.2f}$ MeV, not yet that of CODATA",
                     T + "observer/nuclei/test_nucleon_views.py::test_ONE_286_nucleon_relativistic"),
        "quantum": (r"3-quark singlet $Q=1,0$; $n=p+w$; $\pi^0=1$; $\Delta x=\sqrt{45}/m_N$",
                    T + "observer/nuclei/test_nucleon_views.py::test_ONE_287_nucleon_quantum"),
        "statistical": (r"10 slots; 90 $p$, 84 $n$ triples; $n/p=e^{-\Delta m/T}$ ($\Delta m$ PDG, $e^{-E/T}$ put in)",
                        T + "observer/nuclei/test_nucleon_views.py::test_ONE_288_nucleon_statistical"),
        "newton": (r"$pn$ binds ($a\approx4.3u$); $pp,nn$ loose; $pp$ repels ($x_d$ put in)",
                   T + "observer/nuclei/test_nucleon_views.py::test_ONE_289_nucleon_newtonian"),
    },
    "nucleus": {
        "holon": (r"a nucleon or a deuteron, nothing larger", ONE_ROOT),
        "holons": (r"deuterons on touching pixels: spin 1, 0, 1", T + "observer/nuclei/test_seesaws.py::test_the_deuteron_crystal_alternates_in_spin"),
        "waves": (r"nucleon and lepton frames split 15", T + "observer/nuclei/test_day_split.py::test_nucleon_and_lepton_days_split_15"),
        "projection": (r"$E=15A$, $p=3(N-Z)$, $v=\frac{N-Z}{5A}$; 1-root $d$: $(3,3)$, $m=6$",
                       T + "observer/nuclei/test_nucleus_views.py::test_ONE_291_nucleus_projection"),
        "screen": (r"30 $d$ bodies (12 at rest); He-4 spin 0; 2$d$ unbonded",
                   T + "observer/nuclei/test_nucleus_views.py::test_ONE_292_nucleus_screen"),
        "lens": (r"$y=\operatorname{artanh}\tfrac{N-Z}{5A}$; 1-root $d$: $\ell_2=\ell_3=0$",
                 T + "observer/nuclei/test_nucleus_views.py::test_ONE_293_nucleus_lens"),
        "einstein": (r"IAEA $B>0$ ($M<Zm_p+Nm_n$); peak $B/A$ at Fe/Ni; beta and alpha decay $Q$-values",
                     T + "observer/nuclei/test_nucleus_views.py::test_ONE_294_nucleus_relativistic"),
        "quantum": (r"light nuclei without a measured pin", T + "observer/nuclei/test_few_body.py::test_the_scale_without_the_deuterons_pin"),
        "statistical": (r"the whole chart's binding", T + "observer/nuclei/test_chart.py::test_target_every_binding_of_the_chart_is_iaeas"),
        "newton": (r"Coulomb push tilts IAEA valley $N/Z$: $1\to>1.5$",
                   T + "observer/nuclei/test_nucleus_views.py::test_ONE_295_nucleus_newtonian"),
    },
    "atom": {
        "holon": (NA, T + "observer/atoms/test_binding.py::test_p_minus_e_is_never_a_root"),
        "holons": (r"four: $p(k)+e(l)+n(l)+\nu(k)=0$, the two seesaws in opposition, $E=60$ at rest", T + "observer/atoms/test_binding.py::test_hydrogen_as_four_holons_the_two_seesaws_sum_to_nothing"),
        "waves": (r"neutral: the charges cancel", T + "observer/particles/test_particles_observer.py::test_hydrogen_is_neutral_and_a_family_cancels"),
        "projection": (r"$p,e$: $v=-\tfrac15$; $n,\nu$: $v=+\tfrac15$; the four at rest, $m=60=\frac{24\sqrt6}{\sqrt{1-v^2}}$", T + "observer/atoms/test_binding.py::test_the_four_holons_through_the_projection"),
        "screen": (r"four places held by the bond, at rest, on every slot pair; $p,e$ alone part on 30 of 90", T + "observer/atoms/test_binding.py::test_the_four_holons_hold_as_one_body_at_rest"),
        "lens": (r"levels $=\mu\,\mathrm{sech}\,y$, $\tanh y=Z\alpha_{em}/n$ (Bohr speed): all 386 NIST levels of H, D, He$^+$, Li$^{2+}$ $=$ lens $+$ Lamb ($\alpha_{em}$ put in)", T + "observer/atoms/test_binding.py::test_every_hydrogen_like_level_is_the_lens_plus_the_lamb_shift"),
        "einstein": (r"Dirac's levels", T + "observer/atoms/field/test_field.py::test_dirac_one_electron_levels"),
        "quantum": (r"levels $1,\tfrac14,\tfrac19$ from the walk's kernel ($\alpha_{em}$ put in)",
                    T + "observer/light/test_kernel.py::test_hydrogen_levels_and_lines_from_light_kernel"),
        "statistical": (r"1s as an ensemble of constructions", T + "observer/matter/thermo/test_boltzmann.py::test_ONE_024_jaynes_1s_and_measures"),
        "newton": (r"Bohr: $B=\tfrac12\mu\alpha_{em}^2$, kinetic energy at $v=\alpha_{em}$", T + "observer/atoms/test_binding.py::test_bohr_is_the_slow_limit_of_the_lens"),
    },
    "the elements": {
        "holon": (NA, ONE_ROOT), "holons": None,
        "waves": (r"neutral $Q=0$, $f=-3N$, $s_2=-15N$",
                  T + "observer/atoms/test_element_views.py::test_ONE_298_elements_waves"),
        "projection": (r"$E=15(2Z+N)$, $v=\frac{N-2Z}{5(2Z+N)}$ ($-\tfrac{1}{15}$ at $N=Z$)",
                       T + "observer/atoms/test_element_views.py::test_ONE_299_elements_projection"),
        "screen": (r"open modes at a place: the ground multiplicities",
                   T + "observer/atoms/test_valence.py::test_open_modes_read_the_ground_multiplicities"),
        "lens": None,
        "einstein": (r"Dirac lifts gold's ionization", T + "observer/atoms/field/test_field.py::test_target_ionization_of_silver_and_gold_with_dirac_is_nists"),
        "quantum": (r"the filling order builds itself; Hartree--Fock H to Ar", T + "observer/atoms/test_valence.py::test_the_order_builds_itself"),
        "statistical": (r"Thomas--Fermi $E_{\rm TF}\propto Z^{7/3}$ vs HF (TF borrowed); NIST shells $2,10,18,36,54,86$",
                        T + "observer/atoms/test_element_views.py::test_ONE_301_elements_statistical"),
        "newton": (r"bare Coulomb collapses ($r\to\lambda r$); TF $\Phi\sim 144Z/(r x^3)$ screens",
                   T + "observer/atoms/test_element_views.py::test_ONE_302_elements_newtonian"),
    },
    "molecule": {
        "holon": (NA, ONE_ROOT), "holons": None,
        "waves": (r"H$_2$ $Q=f=s_2=0$; H$_2^+$ $Q=1,f=-3,s_2=15$",
                  T + "observer/molecules/test_molecule_views.py::test_ONE_304_molecule_waves"),
        "projection": (r"H$_2$: $E=60,v=-\tfrac15$; two 4-holons: $E=120,v=0,m=120$",
                       T + "observer/molecules/test_molecule_views.py::test_ONE_305_molecule_projection"),
        "screen": (r"two hydrogens close one place as the even singlet",
                   T + "observer/atoms/test_valence.py::test_two_hydrogens_close_one_place_as_the_even_singlet"),
        "lens": None,
        "einstein": (r"H$_2$ $D_0/2m_H\approx 1.3\times 10^{-9}$; Dirac shift $\alpha_{em}^2/4$ ($\alpha_{em}$ put in)",
                     T + "observer/molecules/test_molecule_views.py::test_ONE_307_molecule_relativistic"),
        "quantum": (r"H$_2^+$ binds near $2a$; H$_2$ only in the singlet; water bent",
                    T + "observer/molecules/test_hydrogen.py::test_h2plus_binds_near_two_radii_and_h2_binds_only_in_the_singlet"),
        "statistical": (r"9 vib.\ levels ($e^{-E/T}$ put in); ortho:para $3:1$",
                        T + "observer/molecules/test_molecule_views.py::test_ONE_308_molecule_statistical"),
        "newton": (r"let go, the protons swing and stay bound", T + "observer/molecules/test_hydrogen.py::test_let_go_the_protons_swing_and_stay_bound"),
    },
    "water": {
        "holon": (NA, ONE_ROOT), "holons": None,
        "waves": (r"$Q=0$, $f=-24n$, $s_2=-120n$",
                  T + "observer/molecules/test_water_views.py::test_ONE_310_water_waves"),
        "projection": (r"$E=420n$, $p=-36n$, $v=-\tfrac{3}{35}$",
                       T + "observer/molecules/test_water_views.py::test_ONE_311_water_projection"),
        "screen": None, "lens": None,
        "einstein": (r"$^{16}$O defect $\approx 7.5\times 10^{-3}$ (IAEA); O $1s$ Dirac shift $(8\alpha_{em})^2/4$ ($\alpha_{em}$ put in)",
                     T + "observer/molecules/test_water_views.py::test_ONE_314_water_relativistic"),
        "quantum": (r"two molecules repel on the coarse net", T + "observer/molecules/test_water.py::test_water_dimer_forms_a_bound_hydrogen_bond"),
        "statistical": None, "newton": None,
    },
}



# The constants (run 2520): the exchange rates that line up the conjugate rows (1 in the holon), and the dimensionless
# constants (clean fractions in the holon, deviations on the screen). Same layers as the concepts; "ties" names the
# concept rows (keys of ROWS) a constant links. A row's name is its LaTeX label.
CONSTANT_GROUPS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("the rates", (r"$c$", r"$\hbar$", r"$k_B$")),
    ("the couplings", (r"$G$", r"$\alpha$", r"$\sin^2\theta_W$", r"$\alpha_s$")),
    ("the mass ratios", (r"$m_p/m_e$", r"$m_\mu/m_e$, $m_\tau/m_\mu$")),
)

FINE = T + "modem/test_modem.py::test_the_fine_structure_constant_through_the_modem"
FAMILY = T + "test_paper.py::test_charges_anomalies_and_weak_mixing_on_a_family_CRY_012_109_010"

_FN = T + "math/e8/test_first_numbers.py::"
_FN_MODEM = T + "modem/test_first_numbers_modem.py::"
_FN_OBSERVER = T + "observer/test_first_numbers_observer.py::"
FIRST_PHI = _FN + "test_two_reflections_turn_by_halves_and_thirds_only"
FIRST_ROOTS = _FN + "test_where_each_square_root_is_first_built"
SQRT3_BORN = _FN_OBSERVER + "test_sqrt3_is_born_at_e6_with_each_storey_alone"
FIRST_TRANS = _FN_MODEM + "test_the_transcendentals_enter_at_the_projection"

CONSTANTS: dict[str, dict] = {
    r"$c$": {
        "ties": ("distance", "time", "momentum", "energy"),
        "holon": (r"$E=p_+ + p_-$ and $p=p_+ - p_-$ in one unit: $c=1$", T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "holons": None, "waves": None,
        "projection": (r"$E^2-p^2=m^2$, $|v|\le1$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"light: half a cube side a step", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "lens": None,
        "einstein": (r"$v=\tanh\eta<1$; $E=m\cosh\eta$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": None, "statistical": None,
        "newton": (r"$c\to\infty$: $E=m+\tfrac12mv^2$, $p=mv$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    r"$\hbar$": {
        "ties": ("time", "energy", "distance", "momentum"),
        "holon": None, "holons": None, "waves": None, "projection": None, "screen": None, "lens": None, "einstein": None,
        "quantum": (r"$E=\hbar\omega$, $p=\hbar k$, $\hbar=1$: $i\partial_t\psi=-\nabla^2\psi/8\nu$", T + "laws/test_laws.py::test_CRY_090_schroedinger_on_the_walk"),
        "statistical": None, "newton": None,
    },
    r"$k_B$": {
        "ties": ("information", "entropy", "temperature", "energy"),
        "holon": (r"$1/T=\ln(p_-/p_+)$: $k_B=1$", T + "observer/matter/thermo/test_temperature.py::test_ONE_260_temperature_in_the_holon_and_waves"),
        "holons": None, "waves": None, "projection": None, "screen": None, "lens": None, "einstein": None, "quantum": None,
        "statistical": (r"heat $dE=\varepsilon\,dH$", F + "observer.matter.thermo.information.first_law"),
        "newton": (r"$dE=T\,dS$", T + "observer/matter/thermo/test_entropy.py::test_ONE_271_entropy_newtonian"),
    },
    r"$G$": {
        "ties": ("gravity", "mass", "area", "information"),
        "holon": (r"$\alpha_G=\alpha_{em}2^{-" + YEAR + r"}$ at rest: $" + ALPHA_G_REST + r"$: the charge halved once per tick of four frames (put in)",
                  T + "observer/test_series_overview_observer.py::test_the_laws_carry_the_ticks"),
        "holons": None, "waves": None,
        "projection": (r"$u=GM/2r$ with $G=1$: $N=\frac{1-u}{1+u}$", F + "observer.spacetime.gravity.clock"),
        "screen": (r"$u=\tfrac{M}{2}G(x)$, $G(x)\to1/r$ on four links", T + "observer/spacetime/test_gravity.py::test_ONE_263_gravity_on_the_four_link_screen"),
        "lens": None,
        "einstein": (r"Schwarzschild $N^2=1-2M/R$", T + "laws/test_laws.py::test_CRY_188_schwarzschild_from_the_shares"),
        "quantum": None, "statistical": None,
        "newton": (r"$M/r^2$", T + "laws/test_laws.py::test_CRY_083_newtons_gravity"),
    },
    r"$\alpha$": {
        "ties": ("charge",),
        "holon": (r"four frames, $4\times" + DAY + "=" + YEAR + r"$ ticks: $1/\alpha_{em}=" + INV_ALPHA_REST + "$ at $u=0$", T + "test_paper.py::test_frame_is_four_days_120_is_four_times_30_CRY_1475"),
        "holons": None, "waves": None,
        "projection": (r"$\alpha_{em}=\frac{1-u^2}{120}$; $" + ALPHA_HINGE_T + "$ at $u=" + U_HINGE_T + "$", FINE),
        "screen": None,
        "lens": ("$" + ALPHA_HINGE_T + r"$ at $M_Z$, each pair by $\frac{N_cQ^2}{3\pi}\ln\frac{\mu^2}{m^2}$, the $W$ at $-\tfrac{21}4$: $1/\alpha_{em}(0)=137.06$",
                 T + "observer/atoms/test_alpha_from_the_hinge.py::test_the_hinge_read_at_the_z_with_the_w_gives_alpha_at_zero"),
        "einstein": None,
        "quantum": (r"one pair screens $0$ at zero energy, far above $\tfrac{\alpha_{em}}{3\pi}N_cQ^2(2L-\tfrac53)$", T + "modem/test_modem.py::test_the_screening_of_the_charge_by_pairs"),
        "statistical": None, "newton": None,
    },
    r"$\sin^2\theta_W$": {
        "ties": ("charge",),
        "holon": (r"$\mathrm{Tr}\,T_3^2/\mathrm{Tr}\,Q^2=\tfrac38$ on a family", FAMILY),
        "holons": None, "waves": None,
        "projection": (r"$\alpha\omega=\frac{1-u^2}{4}$; $" + MIXING_HINGE_T + "$ at $u=" + U_HINGE_T + "$", FINE),
        "screen": None, "lens": None, "einstein": None, "quantum": None, "statistical": None, "newton": None,
    },
    r"$\alpha_s$": {
        "ties": ("charge",),
        "holon": (r"$\tfrac{3}{30}=\tfrac1{10}$: ten ticks, a third of a frame (put in)", T + "modem/test_modem.py::test_the_strong_reads_a_third_of_a_day"),
        "holons": None, "waves": None,
        "projection": (r"$\alpha_s=\frac{3}{30}=3\alpha_W$: a third of a frame", T + "modem/test_modem.py::test_the_strong_reads_a_third_of_a_day"),
        "screen": None,
        "lens": (r"$1/\alpha_s$ runs by $\frac{b_0}{2\pi}$ per e-fold of the Mercator, $b_0=11-\tfrac23n_f$", T + "modem/test_modem.py::test_the_strong_running_is_straight_on_the_mercator"),
        "einstein": None, "quantum": None, "statistical": None, "newton": None,
    },
    r"$m_p/m_e$": {
        "ties": ("mass",),
        "holon": (r"counts, no mass ratio: the proton whole is the electron turned over, both $E=\fn{observer.sheets.storeys.whole_energy('proton')}$",
                  T + "observer/particles/test_whole_body.py::test_the_proton_has_the_electrons_energy_momentum_and_angle"),
        "holons": None, "waves": None, "projection": None, "screen": None,
        "lens": (r"the net's single-step scale ratios: none reaches $m_p/m_e$ (a target against CODATA, not reached)",
                 T + "observer/atoms/test_hydrogen.py::test_target_alpha_inverse_and_the_mass_ratio_come_from_one_lens_step"),
        "einstein": None, "quantum": None, "statistical": None, "newton": None,
    },
    r"$m_\mu/m_e$, $m_\tau/m_\mu$": {
        "ties": ("mass",),
        "holon": (r"E8's triangle: $T=|x|\,1+|\lambda|(uP+\bar uP^{-1})$, $|x|^2=\frac43$, $|\lambda|^2=\frac23$: $Q=\frac23$ for every phase",
                  T + "observer/particles/test_koide_table.py::test_the_centre_and_arm_table_is_koides"),
        "holons": (r"an earlier route to the same table, three events of two round the family cycle: $H_{12}+H_{23}+H_{31}=1+s(uP+\bar uP^{-1})$, $s^2=\frac12$",
                   T + "observer/particles/test_koide_table.py::test_three_events_of_two_are_the_centre_and_arm_table"),
        "waves": (r"the circulant $T=d\,1+cP+\bar cP^{-1}$: $Q=\frac13(1+2|c|^2/d^2)$, $\frac23$ at $|c|/d=1/\sqrt2$",
                  T + "observer/particles/test_koide_table.py::test_the_circulant_law"),
        "projection": (r"a stay (half a mirror, there and back) and a step: $\sqrt{m_k}\propto\sqrt2+2\cos(\delta+\frac{2\pi k}{3})$, $\delta=\frac{m^2}{4E^2}$, $\delta=\tfrac29$",
                       F + "modem.projection.koide_sqrt_masses"),
        "screen": None,
        "lens": (r"places $\ln\frac{m_\mu}{m_e}$, $\ln\frac{m_\tau}{m_\mu}$ at $\delta=\tfrac29$ against the PDG masses", T + "modem/test_modem.py::test_the_screenings_weights_and_the_leptons_places"),
        "einstein": None,
        "quantum": (r"$Q=\tfrac23$ solved for $m_\tau$ from $m_e,m_\mu$: within one $\sigma$ of the PDG", T + "laws/test_established.py::test_H_096_koide_tau_prediction_2026"),
        "statistical": None, "newton": None,
    },
}


# The cube of physics (14 Dec): c is the unit, not an axis (relativistic is the bottom truth, Newton its slow reading at
# every corner); the axes are hbar and G (a square) and k_B (a cube). A corner is the set of constants switched on
# ("c" alone: none); its cell lists its named laws, each (LaTeX, pointer) as everywhere, None where the law is open (no
# test in the package: its text says what would fill it). The diagonals carry the pure numbers: ends, the number drawn
# on the line, and the cell of the key below the cube.
CUBE_AXES = ("hbar", "G", "k_B")
CUBE_CORNERS: dict[str, tuple[str, str]] = {
    "c": ("relativistic", r"$c=1$"),
    "hbar": ("quantum", r"$\hbar$"),
    "G": ("gravity", r"$G$"),
    "hbar G": ("quantum in gravity", r"$\hbar\,G$"),
    "k_B": ("statistical", r"$k_B$"),
    "hbar k_B": ("quantum statistical", r"$\hbar\,k_B$"),
    "G k_B": ("heat in gravity", r"$G\,k_B$"),
    "hbar G k_B": ("horizons", r"$\hbar\,G\,k_B$"),
}
_LW = T + "laws/test_laws.py::"
_LE = T + "laws/test_established.py::"
_VB = T + "laws/test_views_of_the_basics.py::"
CUBE: dict[str, dict[str, tuple[str, str] | None]] = {
    "c": {
        "Einstein": (r"Einstein $E=m\cosh\eta$, $p=m\sinh\eta$, $m^2=E^2-p^2$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "Lorentz": (r"Lorentz: the interval kept, $\Delta t'=\gamma\,\Delta t$, $L'=L/\gamma$", _LW + "test_CRY_075_lorentz_transformations"),
        "time dilation": (r"time dilation: a moving walker ticks slower (light clock, twins)", _LW + "test_CRY_149_time_dilation_from_speed"),
        "E=mc2": (r"$E=mc^2$: $a,-a$ radiate two lights", ROWS["light"]["holons"][1]),
        "Newton": (r"slow: Newton $E=m+\tfrac12mv^2$, $p=mv$, $v_1+v_2$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "hbar": {
        "Dirac": (r"Dirac $\cos\omega=\cos m\cos k$ on every band", _LW + "test_CRY_088_dirac"),
        "Klein-Gordon": (r"Klein--Gordon $\omega^2=m^2+k^2$", _LW + "test_CRY_089_klein_gordon_mass_shell"),
        "Schroedinger": (r"slow: Schr\"odinger $i\partial_t\psi=-\nabla^2\psi/8\nu$", _LW + "test_CRY_090_schroedinger_on_the_walk"),
        "Born": (r"Born $p=|\psi|^2$: Gleason on E8's " + LINES + " lines", _LW + "test_CRY_096_borns_rule_gleason_on_120_lines"),
        "Bell": (r"Bell: CHSH $2\sqrt2$", _LW + "test_CRY_097_bells_value_two_sqrt_two"),
        "Coulomb": (r"Coulomb $e^2/4\pi\varepsilon_0=\alpha_{em}\hbar c$: at $\hbar$, $\alpha_{em}$ in between",
                    T + "observer/test_si.py::test_coulomb_alpha_is_the_one_pure_number_charge_brings"),
        "electrical standards": (r"von Klitzing $h/e^2=\mu_0c/2\alpha_{em}$; Josephson $2e/h$ (charge to the first power)",
                                 T + "observer/test_si.py::test_the_electrical_standards_sit_where_charge_puts_them"),
        "Coulomb on the net": (r"Coulomb on the net: the walk's 1s is Brown--Ravenhall's",
                               T + "observer/atoms/test_coulomb_from_the_net.py::test_with_two_chiralities_the_1s_is_brown_and_ravenhalls_not_klein_gordons"),
        r"Heisenberg $\Delta x\,\Delta p\ge\frac{\hbar}{2}$ (CRY-091: no test)": None,
    },
    "G": {
        "Schwarzschild": (r"Schwarzschild $N^2=1-2M/R$", _LW + "test_CRY_188_schwarzschild_from_the_shares"),
        "perihelion": (r"perihelion $6\pi M/p$ a turn", _LW + "test_CRY_144_perihelion_advance"),
        "bending": (r"light bending $4M/b$", _LW + "test_CRY_086_light_bending"),
        "redshift": (r"redshift $1+z=N_2/N_1$", _LW + "test_CRY_084_gravitational_redshift"),
        "Shapiro": (r"Shapiro $1/C=1+2M/r+O(M^2)$", _LW + "test_CRY_085_shapiro_delay"),
        "Newton": (r"slow: Newton $M/r^2$; weight $=$ inertia", _LW + "test_CRY_083_newtons_gravity"),
    },
    "hbar G": {
        "COW": (r"COW: phase $mghT/\hbar$ from the clock $N$", _LE + "test_H_093_colella_overhauser_werner_phase"),
        "walk fall": (r"the walk falls: $(v/c)^2\to1-(N/N_0)^2$", T + "observer/spacetime/test_gravity.py::test_ONE_273_gravity_quantum_walk_fall"),
        "alpha_G": (r"$\alpha_G=\frac{Gm_p^2}{\hbar c}=(m_p/m_P)^2$: $" + ALPHA_G_HINGE + "$ (put in)",
                    _VB + "test_alpha_G_in_quantum_is_the_proton_mass_over_the_planck_mass_squared"),
        "gravity entangles": (r"gravity entangles two bodies: two possibilities for each place, each read in the "
                              r"other's clock; $\Delta=\frac{Gm_am_bT}{\hbar}\sum_\pm\frac1{d_{ij}}$ (pair once); "
                              r"one amount for all keeps a product",
                              T + "observer/quantum/test_gravity_entangles.py::test_07_target_Bose_et_al_the_walks_phase_is_the_newtonian_phase"),
    },
    "k_B": {
        "Shannon": (r"Shannon $H=-\sum p\log_2p$; Jaynes $p_i\propto2^{-E_i/\varepsilon}$", T + "observer/matter/thermo/test_information.py::test_ONE_016_shannon_and_jaynes_maxent"),
        "temperature": (r"$1/T=dH/d\omega=\ln(\alpha/\omega)$", T + "observer/matter/thermo/test_information.py::test_ONE_018_two_sides_stream_temperature_exact"),
        "Maxwell": (r"slow: $\langle v^2\rangle=T/m$ ($e^{-E/T}$ put in)", ROWS["velocity"]["statistical"][1]),
        r"Boltzmann $p\propto e^{-E/k_BT}$ (CRY-177: no test)": None,
    },
    "hbar k_B": {
        "Fermi": (r"Fermi $\omega=1/(e^{1/T}+1)$", ROWS["temperature"]["quantum"][1]),
        "Fermi sign": (r"Fermi's sign: modes anticommute", THINGS["quark, electron"]["statistical"][1]),
        r"Planck $u_\nu\propto\nu^3/(e^{h\nu/k_BT}-1)$ (CRY-167: no test)": None,
        "Unruh": (r"Unruh $k_BT=\frac{\hbar a}{2\pi c}$: the reader's weight $e^{-2\pi W/a}$, the turn from four quarter turns",
                  T + "observer/spacetime/test_horizons.py::test_unruh_reader_weight"),
    },
    "G k_B": {
        "Tolman": (r"Tolman $T\sqrt{g_{00}}$ constant", _LW + "test_CRY_111_tolmans_law"),
        "barometric": (r"slow: barometric $n\propto e^{-mgz/k_BT}$", _VB + "test_newton_inverse_T_is_the_barometric_formula"),
    },
    "hbar G k_B": {
        "Bekenstein-Hawking": (r"Bekenstein--Hawking $S=A/4$ from $dM=T_H\,dS$, $T_H$ from the crowd's count", ROWS["area"]["statistical"][1]),
        "surface gravity": (r"$\kappa=1/4M$, $T=\kappa/2\pi$: $T\,dS=dM$", _LE + "test_H_028_kappa_one_over_four_M_and_first_law"),
        "horizon modes": (r"horizon modes $\omega=1/(e^{2\pi E/\kappa}+1)$", ROWS["light"]["statistical"][1]),
        "a dark sphere of protons": (r"a dark sphere of $n_p$ protons: $S=4\pi n_p^2\," + ALPHA_G_HINGE + "$ (put in)", ROWS["area"]["holons"][1]),
        "Hawking spectrum": (r"Hawking's thermal spectrum: the reader at the peel rate $\kappa$ reads $e^{-2\pi W/\kappa}$, the crowd's share",
                             T + "observer/spacetime/test_horizons.py::test_hawking_thermal_spectrum_is_the_crowds_share"),
        "evaporation": (r"Hawking's evaporation: $P=\sigma AT_H^4=\frac{1}{15360\pi M^2}$, $t=5120\pi M_0^3$ (photons, no greybody factors)",
                        T + "observer/spacetime/test_evaporation.py::test_hawking_lifetime_is_the_cube_of_the_mass"),
    },
}
CUBE_DIAGONALS: dict[str, tuple[str, str, str, tuple[str, str]]] = {
    r"$\hbar$--$G$": ("hbar", "G", r"$\tfrac12$",
                      (r"Planck units $l_P=\sqrt{\hbar G/c^3}$, $m_P=\sqrt{\hbar c/G}$: $\tfrac12$", _VB + "test_G_in_quantum_is_in_the_planck_mass")),
    r"$\hbar$--$k_B$": ("c", "hbar k_B", r"$2\pi$",
                        (r"Hawking $k_BT=\frac{\hbar\kappa}{2\pi c}$ (Unruh: $a$ for $\kappa$): $2\pi$, one full turn", _LE + "test_H_028_kappa_one_over_four_M_and_first_law")),
    r"$\hbar$--$G$--$k_B$": ("c", "hbar G k_B", r"$\tfrac14$",
                             (r"Bekenstein--Hawking $S=\frac{k_BA}{4l_P^2}$: $\tfrac14$", _VB + "test_alpha_G_in_statistical_is_the_entropy_per_squared_proton_count")),
    r"$G$": ("c", "G", r"$8\pi$",
             (r"Einstein $G_{\mu\nu}=\frac{8\pi G}{c^4}T_{\mu\nu}$ (at rest): $8\pi$", _LW + "test_CRY_069_einstein_at_rest_scalar_curvature")),
}


# The overview (run 2521), the first page: the E series E0..E16, one row a storey, what each storey is (its form, roots,
# Coxeter element), the numbers it brings, and where its cells sit on the other sheets. "lives here" names things of
# THINGS and layers of COLUMNS; STOREY_LAYERS says which layers sit at a storey. The constants moved to the big sheet
# (14 Dec), one row each against every storey and layer.
SERIES_COLUMNS: tuple[tuple[str, str, str], ...] = (
    ("name", "name", "the storey"),
    ("form", "form", "det of the Cartan matrix; signature"),
    ("roots", "roots", "how many"),
    ("Coxeter", "Coxeter", "the n reflections in turn"),
    ("numbers", "numbers", "the kind that first enters"),
    ("lives here", "lives here", "things and layers of the other sheets"),
    ("seen as", "seen as", "crystal, quasicrystal, fluid"),
)
SERIES_GROUPS: tuple[tuple[str, tuple[int, ...]], ...] = (
    ("below the holon", (0, 1, 2, 3, 4, 5, 6, 7)),
    ("the holon", (8,)),
    ("the modem", (9, 10, 11, 12)),
    ("above", (13, 14, 15, 16)),
)
STOREY_LAYERS: dict[int, tuple[str, ...]] = {8: ("holon",), 9: ("waves", "projection"), 12: ("screen", "lens")}

_SO = T + "math/e8/test_series_overview.py::"
_SO_MACHINE = T + "machine/test_series_overview_machine.py::"
_SO_MODEM = T + "modem/test_series_overview_modem.py::"
_SO_OBSERVER = T + "observer/test_series_overview_observer.py::"
FORM = _SO_OBSERVER + "test_the_form_is_positive_then_degenerate_then_lorentzian"
ROOTS_N = _SO + "test_roots_finite_to_e8_then_infinite_and_imaginary"
COX = _SO_MODEM + "test_the_coxeter_element_turns_then_shears_then_stretches"
CLOCKS = _SO + "test_the_clocks_bring_their_numbers"
HOLON_NUMBERS = _SO_MODEM + "test_the_holon_counts_whole_numbers_and_fractions"
PROJ_NUMBERS = _SO_MODEM + "test_the_projection_brings_pi_and_logarithms"
NAMED = F + "observer.dictionary.STOREYS"
_BR = T + "machine/test_bracket.py::"


def _stretch(n: int) -> str:
    """E_n's stretch lambda_n, from the package (n >= 10)"""
    return rf"$\lambda_{{{n}}}=\fn{{math.e8.series.stretch_exact({n}):.5f}}$"


def _lorentz(n: int, clocks: str, name: str | None = None) -> dict:
    """A storey above E9: Lorentzian form, infinite roots, a Salem stretch."""
    return {
        "name": (name, NAMED) if name else None,
        "form": (rf"$\det={9 - n}$; Lorentzian $({n - 1},1)$", FORM),
        "roots": (r"infinite; $2\delta_0+a_{10}$ imaginary, norm $-2$", ROOTS_N),
        "Coxeter": (_stretch(n) + (rf"; rings {clocks}" if clocks else ""), COX),
        "numbers": (rf"a Salem number of degree \fn{{math.e8.series.salem_degree({n})}}", COX),
        "lives here": None,
        "seen as": None,
    }


SERIES: dict[int, dict] = {
    0: {
        "name": ("the One", NAMED),
        "form": (r"empty: $\det=1$", FORM),
        "roots": (r"$0$", ROOTS_N),
        "Coxeter": None,
        "numbers": (r"$1$: $\det=|W|=1$", HOLON_NUMBERS),
        "lives here": None,
        "seen as": None,
    },
    1: {
        "name": ("the chronon", NAMED),
        "form": (r"$\det=2$; positive", FORM),
        "roots": (r"$2$: $\pm a$", ROOTS_N),
        "Coxeter": (r"order $2$: $-1$", COX),
        "numbers": (r"whole numbers: the turn $-1$, $\Phi_2$", CLOCKS),
        "lives here": (r"the chronon: a root and its opposite", ROOTS_N),
       
        "seen as": None,
    },
    2: {
        "name": ("the latch", NAMED),
        "form": (r"$\det=4$ (not $9-2$); positive", FORM),
        "roots": (r"$4$", ROOTS_N),
        "Coxeter": (r"order $2$: $(x+1)^2$", COX),
        "numbers": (r"nothing new", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    3: {
        "name": ("the triangle", NAMED),
        "form": (r"$\det=6=9-3$: the T begins", FORM),
        "roots": (r"$8$", ROOTS_N),
        "Coxeter": (r"order $6$: $\Phi_2\Phi_3$", COX),
        "numbers": (r"fractions and $\sqrt{-3}$: $\cos\frac{2\pi}{3}=-\frac12$", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    4: {
        "name": ("the hub", NAMED),
        "form": (r"$\det=5$; positive", FORM),
        "roots": (r"$\fn{math.e8.series.root_count(4)}$", ROOTS_N),
        "Coxeter": (r"$h=5$: $\Phi_5$", COX),
        "numbers": (r"$\sqrt5$, $\phi$: $2\cos\frac{2\pi}{5}=\phi-1$", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    5: {
        "name": ("the four", NAMED),
        "form": (r"$\det=4$; positive", FORM),
        "roots": (r"$\fn{math.e8.series.root_count(5)}$", ROOTS_N),
        "Coxeter": (r"$h=8$: $\Phi_2\Phi_8$", COX),
        "numbers": (r"$\sqrt2$", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    6: {
        "name": ("the sixteen", NAMED),
        "form": (r"$\det=3$; positive", FORM),
        "roots": (r"$\fn{math.e8.series.root_count(6)}$", ROOTS_N),
        "Coxeter": (r"$h=12$: $\Phi_3\Phi_{12}$", COX),
        "numbers": (r"$\sqrt3$", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    7: {
        "name": ("the families", NAMED),
        "form": (r"$\det=2$; positive", FORM),
        "roots": (r"$\fn{math.e8.series.root_count(7)}$", ROOTS_N),
        "Coxeter": (r"$h=\fn{math.e8.series.coxeter_order(7)}$: $\Phi_2\Phi_{18}$", COX),
        "numbers": (r"a cubic: $\mathbb{Q}(\cos\frac{\pi}{9})$ of degree 3", CLOCKS),
        "lives here": None,
        "seen as": None,
    },
    8: {
        "name": ("the holon", NAMED),
        "form": (r"$\det=1$: unimodular, positive definite", FORM),
        "roots": (r"$\fn{math.e8.series.root_count(8)}$", ROOTS_N),
        "Coxeter": (r"$h=\fn{math.e8.series.coxeter_order(8)}$: $\Phi_{30}$", COX),
        "numbers": (r"$p_+$, $p_-$ whole, $v$ fractions (denominators 3, 5, 19); ring $\mathbb{Q}(\zeta_{30})\ni\sqrt5,\sqrt{-3}$, "
                    r"$\not\ni\sqrt3$: nothing new", HOLON_NUMBERS),
        "lives here": (r"one holon: chronons; each half of a quark or an electron is one root", ONE_ROOT),
        "seen as": (r"a crystal: the tick an integer symmetry of its lattice, of order $h$, allowed from "
                    r"$\psi(h)=\fn{math.e8.bracket.crystallographic_psi(30)}$ dimensions; each holon touches "
                    r"$\fn{math.e8.series.root_count(8)}$", _BR + "test_the_tick_is_a_symmetry_of_e8s_crystal_allowed_in_eight_dimensions"),
    },
    9: {
        "name": ("the stack (the modem)", NAMED),
        "form": (r"$\det=0$: degenerate $(8,0,1)$, $\delta_0^2=0$", FORM),
        "roots": (r"infinite; $\delta_0=\vartheta+a_9$ imaginary, norm $0$", ROOTS_N),
        "Coxeter": (r"a shear: $(x-1)^2\Phi_2\Phi_3\Phi_5$, no finite order", COX),
        "numbers": (r"$\pi$ and logarithms: $\theta=\arcsin u$, light at $\frac{\pi}{2}$; "
                    r"$\eta=\frac12\ln\frac{1+u}{1-u}$: the reals", PROJ_NUMBERS),
        "lives here": (r"the waves: steady $+$ carriers 2, 3, 5 of ranks 1, 2, 4", COX),
        "seen as": (r"a quasicrystal on the screen: a fifth of a turn, which no lattice in a plane has; "
                    r"ordered, never periodic", _BR + "test_e8_on_its_golden_half_is_elser_and_sloanes_quasicrystal"),
    },
    10: _lorentz(10, "", "the web") | {
        "form": (r"$\det=-1$: unimodular, Lorentzian $(9,1)$", FORM),
        "Coxeter": (_stretch(10) + ": Lehmer's polynomial", COX)},
    11: _lorentz(11, r"$\Phi_2$"),
    12: _lorentz(12, r"$\Phi_3$", "space-time") | {
        "form": (r"$\det=-3$; $(11,1)$; the complement of $E_8$ $(3,1)$", FORM),
        "lives here": (r"the screen: four null links, $(3,1)$; the lens: depth $y=k\ln\lambda_{12}$", _SO_OBSERVER + "test_what_lives_at_e12"),
        "seen as": (r"a fluid to the observer: the far view the same in every direction", _BR + "test_the_screens_far_view_is_isotropic_for_tensors_of_rank_two_and_four")},
    13: _lorentz(13, r"$\Phi_2\Phi_8$"),
    14: _lorentz(14, r"$\Phi_5$"),
    15: _lorentz(15, r"$\Phi_2\Phi_3$"),
    16: _lorentz(16, "") | {
        "Coxeter": (_stretch(16) + r", rising to $\fn{math.e8.series.stretch_limit:.5f}$, the root of $x^3=x+1$", COX),
        "lives here": (r"eight null links with a step: 7 turns that square to $-1$ and anticommute",
                       T + "test_paper.py::test_turns_available_0_1_0_3_0_1_0_7_CRY_1516_908")},
}


# The three sides (16 Dec): "this is an excellent table that we need again ... in the cheat sheets ... but also in the
# write-ups". The machine (E8) runs on the algebra alone and names nothing; the modem (E9) translates; the observer
# (E10 to E12, spacetime at E12) names what it sees; between them stands the dictionary (physics.observer.dictionary). Rows in five
# groups, in the owner's order: what the storey is, how the tick moves, numbers and counting, how it is arranged, what
# lives there and how it reads. A cell is (tex, pointer) as on the other sheets; its standing is read off its pointer
# (three_sides_standing): R when the test it points at is an expected failure (a reading not yet tested, its target
# stated), P when the cell is a published result reached (THREE_SIDES_PUBLISHED, with the source), T otherwise. The
# tests that no earlier run wrote are in tests/test_three_sides.py (TS).
THREE_SIDES_COLUMNS: tuple[tuple[str, str, str], ...] = (
    ("machine", "the machine", r"$E_8$: the algebra alone; is to name nothing"),
    ("modem", "the modem", r"$E_9$: translates"),
    ("observer", "the observer", r"$E_{10}$ to $E_{12}$: names what it sees"),
)
THREE_SIDES_GROUPS: tuple[tuple[str, tuple[str, ...]], ...] = (
    ("what the storey is", ("storey", "determinant", "form", "geometry", "roots", "symmetry", "algebra")),
    ("how the tick moves", ("tick", "eigenvalues", "growth", "time", "arrow")),
    ("numbers and counting", ("numbers", "counting", "information", "discrete or continuous", "measure")),
    ("how it is arranged", ("seen as", "order", "holography", "projection")),
    ("what lives there and how it reads", ("lives there", "light", "charge", "state", "names", "laws", "data")),
)
TS = T + "test_three_sides.py::"
TC = T + "machine/test_two_coxeter_elements.py::"
_BB = T + "math/e8/test_bulk_boundary.py::"
_BB_MODEM = T + "modem/test_bulk_boundary_modem.py::"
_SL = T + "machine/test_screen_layers.py::"
_ONE_ARROW = T + "modem/modulation/test_one_arrow.py::"
_NAMES = T + "observer/test_dictionary.py::test_the_machine_names_nothing"
_DATA = TS + "test_target_only_the_observer_reads_a_measured_table"
THREE_SIDES: dict[str, dict[str, tuple[str, str]]] = {
    # what the storey is
    "storey": {
        "machine": (r"$E_8$, the holon: one frame", TS + "test_the_three_sides_are_e8_e9_and_e10_to_e12"),
        "modem": (r"$E_9$, the stack of frames", TS + "test_the_three_sides_are_e8_e9_and_e10_to_e12"),
        "observer": (r"$E_{10}$ to $E_{12}$; spacetime at $E_{12}$", TS + "test_the_three_sides_are_e8_e9_and_e10_to_e12")},
    "determinant": {
        "machine": (r"$\det C=\fn{math.e8.series.det_exact(8)}$: unimodular", _SO + "test_det_of_the_form_is_nine_minus_n_from_e3"),
        "modem": (r"$\det C=\fn{math.e8.series.det_exact(9)}$", _SO + "test_det_of_the_form_is_nine_minus_n_from_e3"),
        "observer": (r"$\det C=9-n$: $\fn{math.e8.series.det_exact(10)}$ at $E_{10}$, $\fn{math.e8.series.det_exact(12)}$ at $E_{12}$",
                     _SO + "test_det_of_the_form_is_nine_minus_n_from_e3")},
    "form": {
        "machine": (r"positive definite, inertia $(\fn{math.e8.series.inertia(8)})$", FORM),
        "modem": (r"degenerate, inertia $(\fn{math.e8.series.inertia(9)})$; $\delta_0^2=0$", FORM),
        "observer": (r"Lorentzian $(n-1,1)$; the complement of $E_8$ at $E_{12}$: $(\fn{observer.spacetime.signature(12)})$", FORM)},
    "geometry": {
        "machine": (r"a sphere: the roots on one shell", TS + "test_the_form_makes_a_sphere_a_flat_space_and_a_hyperbolic_space"),
        "modem": (r"flat: Euclidean, $\delta_0$ the null direction", TS + "test_the_form_makes_a_sphere_a_flat_space_and_a_hyperbolic_space"),
        "observer": (r"hyperbolic: $E_{10}$'s chamber of finite volume", _BB + "test_e10s_chamber_has_finite_volume_with_one_ideal_vertex_and_e11s_does_not")},
    "roots": {
        "machine": (r"$\fn{math.e8.series.root_count(8)}$, finite", ROOTS_N),
        "modem": (r"infinite; $\delta_0$ imaginary, norm $0$", ROOTS_N),
        "observer": (r"infinite; imaginary roots of norm $-2$", ROOTS_N)},
    "symmetry": {
        "machine": (r"$W(E_8)$, finite: $|W|=\fn{math.e8.series.group_order(8)}$", TS + "test_the_symmetry_group_is_finite_then_affine"),
        "modem": (r"the affine group $W(E_8)\ltimes Q(E_8)$: translations along $\delta_0$", TS + "test_the_symmetry_group_is_finite_then_affine"),
        "observer": (r"a hyperbolic Coxeter group, growing as the triangle group of $\{n-3,3\}$ ($E_{10}$: $\{7,3\}$)",
                     _BB + "test_the_storeys_stretch_is_the_growth_of_the_triangle_group_with_its_arms")},
    "algebra": {
        "machine": (r"$E_8$'s, of dimension $\fn{math.e8.bracket.dimension}$; Killing $=2h^\vee(\cdot|\cdot)$",
                    _BR + "test_the_killing_form_is_2_hv_times_the_root_form_and_the_compact_form_is_negative_definite"),
        "modem": (r"affine Kac--Moody with its central term; the level-one module, $c=\fn{math.e8.bracket.sugawara_central_charge(1)}$",
                  _BR + "test_the_level_one_central_charge_is_the_rank"),
        "observer": (r"hyperbolic Kac--Moody ($E_{10}$): its root multiplicities",
                     TS + "test_target_e10s_root_multiplicities_at_level_one_are_the_partitions_in_eight_colours")},
    # how the tick moves
    "tick": {
        "machine": (r"the nine reflections on $E_8$: a turn of order $\fn{math.counts.DAY}$, its rings' $2\cdot3\cdot5$: it loops",
                    TC + "test_a_the_tick_is_e8s_coxeter_element_times_the_reflection_of_e9s_node"),
        "modem": (r"a shear along $\delta_0$: a straight line", COX),
        "observer": (r"a boost: a hyperbola, stretched by $\lambda_n$", COX)},
    "eigenvalues": {
        "machine": (r"$(x-1)(x+1)\Phi_3\Phi_5$: a still line and rings of $2,3,5$", TC + "test_d_carter_class_of_the_tick"),
        "modem": (r"$(x-1)^2\Phi_2\Phi_3\Phi_5$: a Jordan block on $\delta_0$", TS + "test_the_modems_tick_is_a_jordan_block_along_delta"),
        "observer": (r"Salem: $\lambda_n>1$, $1/\lambda_n$, the rest on the unit circle", COX)},
    "growth": {
        "machine": (r"none: the group is finite", TS + "test_the_symmetry_group_is_finite_then_affine"),
        "modem": (r"polynomial: a frame's power moves every vector along $\delta_0$, linearly", TS + "test_the_modems_tick_is_a_jordan_block_along_delta"),
        "observer": (r"exponential: Salem per wall crossed, Pisot per layer completed", _BB + "test_the_storeys_stretch_is_salem_and_bdfs_inflation_is_pisot")},
    "time": {
        "machine": (r"ticks, $\fn{math.counts.DAY}$ a frame; a tick empty or a bit", _SO_OBSERVER + "test_the_alphabet_is_born_on_the_storeys"),
        "modem": (r"frames stacked along $\delta_0$ (levels $a+n\delta_0$), one level a frame",
                  T + "test_paper.py::test_W_is_identity_on_E8_and_shifts_the_level_by_f_CRY_053_056"),
        "observer": (r"proper time and clocks, continuous", T + "laws/test_laws.py::test_CRY_078_proper_time_boost_invariant")},
    "arrow": {
        "machine": (r"none in the rules: each runs back (Loschmidt), no state held", _ONE_ARROW + "test_target_loschmidt_the_reversed_state_runs_back_to_the_start"),
        "modem": (r"the stack only grows along $\delta_0$", TS + "test_target_the_stacks_growth_is_the_observers_arrow"),
        "observer": (r"the observer's arrow: coarse-grained counts rise from the start", _ONE_ARROW + "test_target_the_arrow_grows_from_the_start_both_ways")},
    # numbers and counting
    "numbers": {
        "machine": (r"whole numbers and fractions; the rings' fields: $\sqrt{-3}$ at three, $\sqrt5$ at five", HOLON_NUMBERS),
        "modem": (r"$\pi$ and logarithms: $\theta=\arcsin u$, $\eta=\operatorname{artanh}u$; the reals", PROJ_NUMBERS),
        "observer": (r"Salem numbers: $\lambda_{10}$ Lehmer's, of degree $\fn{math.e8.series.salem_degree(10)}$; rising to the plastic number", COX)},
    "counting": {
        "machine": (r"shares $\alpha,\omega$, $\alpha+\omega=1$", T + "observer/test_series_overview_observer.py::test_the_shares_build_up_to_the_chronon"),
        "modem": (r"$u=\omega-\alpha=\sin\theta=\tanh\eta$", T + "test_paper.py::test_hinge_identities_CRY_1508"),
        "observer": (r"rapidity $\eta$, velocity $\tanh\eta$; the step $\ln\lambda_{12}$", _SO_OBSERVER + "test_what_lives_at_e12")},
    "information": {
        "machine": (r"bits: a root a word of $\fn{math.counts.DAY}$ bits", T + "modem/screen/test_meetings.py::test_a_chronon_s_thirty_bits_are_its_root"),
        "modem": (r"modulation and demodulation: bits $\leftrightarrow$ waves (steady $+$ carriers $2,3,5$)",
                  T + "observer/spacetime/test_horizons.py::test_page_demodulation_is_lossless_on_the_roots"),
        "observer": (r"measured quantities", T + "observer/test_scoreboard.py::test_each_measured_value_is_the_data_modules")},
    "discrete or continuous": {
        "machine": (r"discrete", HOLON_NUMBERS),
        "modem": (r"discrete counts on one continuous line", TS + "test_the_modems_counts_lie_dense_on_one_line"),
        "observer": (r"continuous: the full Lorentz group", T + "established/test_est_spacetime.py::test_target_H_163_full_lorentz_group")},
    "measure": {
        "machine": (r"counting", HOLON_NUMBERS),
        "modem": (r"length along the line: rapidities add", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "observer": (r"hyperbolic volume", TS + "test_target_the_observers_measure_is_hyperbolic_volume")},
    # how it is arranged
    "seen as": {
        "machine": (r"a crystal: periodic, in eight dimensions", _BR + "test_the_tick_is_a_symmetry_of_e8s_crystal_allowed_in_eight_dimensions"),
        "modem": (r"a quasicrystal: the tick's five-fold layered Penrose screen, five depths, the inflation $\Sigma$ by $\phi$",
                  _SL + "test_target_the_layered_screen_is_the_vertex_set_of_a_penrose_tiling"),
        "observer": (r"a fluid in the far view: a free gas without meetings; with meetings Boltzmann's count rises",
                     T + "modem/screen/test_fluid.py::test_continuity_holds_in_the_far_view")},
    "order": {
        "machine": (r"periodic", _BR + "test_the_tick_is_a_symmetry_of_e8s_crystal_allowed_in_eight_dimensions"),
        "modem": (r"ordered, never periodic, self-similar under $\phi$", _SL + "test_the_layered_screen_is_self_same_under_the_inflation"),
        "observer": (r"isotropic, statistical", _BR + "test_the_screens_far_view_is_isotropic_for_tensors_of_rank_two_and_four")},
    "holography": {
        "machine": (r"each holon carries the whole: its $\fn{math.counts.ROOT_COUNT}$ chronons are its edges", _BR + "test_each_holon_touches_240_others_along_its_chronons"),
        "modem": (r"the screen: the area bound holds to $n = \fn{math.e8.bracket.area_bound_holds_to()}$ (fails from $\fn{math.e8.bracket.area_bound_fails_from()}$), each leg of the bracket an isometry, Cardy's growth",
                  _BR + "test_target_the_states_of_a_region_are_bounded_by_its_boundary"),
        "observer": (r"the bulk, hyperbolic, its boundary the screen", _BB + "test_vertex_completion_on_the_coxeter_groups_tessellation_grows_by_bdfs_cell_inflation")},
    "projection": {
        "machine": (NA, TS + "test_the_machine_reads_no_projection"),
        "modem": (r"the modem's map, $u=\sin\theta=\tanh\eta$: BDF's global coordinate", _BB_MODEM + "test_bdfs_global_coordinate_is_the_modems_projection"),
        "observer": (r"a shift of depth: BDF's discrete Weyl transformation", _BB_MODEM + "test_bdfs_weyl_transformation_is_a_shift_of_the_modems_depth")},
    # what lives there and how it reads
    "lives there": {
        "machine": (r"the holon: chronons; each half of a quark or an electron is one root", ONE_ROOT),
        "modem": (r"the waves, the projection, the screen", COX),
        "observer": (r"spacetime $(3,1)$: bodies, light paths, horizons", _SO_OBSERVER + "test_what_lives_at_e12")},
    "light": {
        "machine": (r"$\pm u_2$, two opposite roots: the $W^+$ and $W^-$ halves in opposite phase, a bit every tick",
                    T + "machine/test_light_lead.py::test_light_s_halves_are_the_w_plus_and_w_minus_in_opposite_phase"),
        "modem": (r"$\nu=\tfrac12$ a tick; at the flat place $\alpha=\omega=\tfrac12$ its speed $N/\psi^2=1$", TS + "test_at_the_modems_flat_place_light_runs_at_one"),
        "observer": (r"null rays at $c$", T + "laws/test_laws.py::test_CRY_065_light_cone")},
    "charge": {
        "machine": (r"an invariant of a root: hypercharge on the steady part",
                    T + "modem/modulation/test_why_sides.py::test_the_steady_carrier_is_hypercharge_and_the_carrier_of_two_weak_isospin"),
        "modem": (r"the depth on the screen, $6Y\bmod 5$", _SL + "test_the_depth_read_from_space_time_is_the_hypercharge_mod_five"),
        "observer": (r"measured charges, $Q=T_3+Y$, conserved", T + "observer/test_textbook_labels.py::test_charge_is_weak_isospin_plus_hypercharge")},
    "state": {
        "machine": (r"discrete, reversible, stateless", T + "machine/test_stateless.py::test_the_chronons_steps_from_its_chronons_alone"),
        "modem": (r"amplitudes; the meeting $U=e^{i\theta\Omega}$, unitary", _BR + "test_the_brackets_meeting_is_unitary_keeps_the_weight_and_is_cpt_whole"),
        "observer": (r"readings and probabilities: Born's squares", T + "observer/quantum/test_born.py::test_certainty_needs_the_observers_continuum")},
    "names": {
        "machine": (r"none", _NAMES),
        "modem": (r"none: it translates", _NAMES),
        "observer": (r"the observer's names, from the dictionary", T + "observer/test_textbook_labels.py::test_every_root_has_a_textbook_name")},
    "laws": {
        "machine": (r"algebra: Jacobi, the Weyl group, the bracket", _BR + "test_the_bracket_is_antisymmetric_and_obeys_jacobi_on_every_triple"),
        "modem": (r"Fourier and projection: the carriers, Mercator, the levels", T + "modem/screen/test_meetings.py::test_the_day_total_reads_only_the_steady_clock"),
        "observer": (r"Einstein, Newton, Dirac, Schr\"odinger; the fluids' closure", T + "modem/screen/test_fluid.py::test_target_eulers_closure_holds_in_a_flowing_gas")},
    "data": {
        "machine": (r"the package's exact numbers", HOLON_NUMBERS),
        "modem": (r"none: no measured table", _DATA),
        "observer": (r"the measured tables, with error bars: CODATA, PDG, IAEA, NIST, Planck", T + "observer/test_scoreboard.py::test_each_data_set_is_covered_whole")},
}
# the published results the table reaches (P), with their sources
THREE_SIDES_PUBLISHED: dict[tuple[str, str], str] = {
    ("symmetry", "observer"): "Kellerhals and Liechti 2022: the growth of the triangle groups",
    ("algebra", "modem"): "Frenkel and Kac 1980: the level-one module, c = rank",
    ("growth", "observer"): "Boyle, Dickens and Flicker 2020: Pisot inflation of the boundary quasicrystal",
    ("numbers", "observer"): "Lehmer 1933: the smallest known Salem number",
    ("seen as", "modem"): "de Bruijn 1981: the Penrose tiling's vertex set",
    ("holography", "observer"): "Boyle, Dickens and Flicker 2020: the bulk and its boundary quasicrystal",
}


@functools.lru_cache(maxsize=None)
def _expected_failures(path: str) -> frozenset[str]:
    """the test functions of a test file marked as expected failures"""
    here = pathlib.Path(__file__).resolve().parents[2] / "tests" / path
    tree = ast.parse(here.read_text(encoding="utf-8"))
    return frozenset(n.name for n in ast.walk(tree) if isinstance(n, ast.FunctionDef)
                     and any("expected_failure" in ast.unparse(d) for d in n.decorator_list))


def three_sides_standing(row: str, side: str) -> str:
    """T a test holds the cell, P a published result reached, R a reading not yet tested (its test an expected
    failure)"""
    src = THREE_SIDES[row][side][1]
    if src.startswith(T):
        path, fn = src[len(T):].split("::")
        if fn in _expected_failures(path):
            return "R"
    return "P" if (row, side) in THREE_SIDES_PUBLISHED else "T"


def _three_sides_table() -> list[str]:
    cols = [c[0] for c in THREE_SIDES_COLUMNS]
    spec = r">{\bfseries}p{3.0cm}|" + "|".join(r">{\raggedright\arraybackslash}p{11.6cm}" for _ in cols)
    out = [r"\begin{tabular}{" + spec + "}",
           " & " + " & ".join(rf"\textbf{{{c[1]}}}\newline{{\scriptsize {c[2]}}}" for c in THREE_SIDES_COLUMNS)
           + r"\\ \hline\hline"]
    for title, rows in THREE_SIDES_GROUPS:
        out.append(rf"\multicolumn{{{len(cols) + 1}}}{{l}}{{\cellcolor{{band}}\small\itshape {title}}}\\ \hline")
        for row in rows:
            cells = []
            for c in cols:
                tex, src = THREE_SIDES[row][c]
                st = three_sides_standing(row, c)
                tag = rf" {{\color{{src}}\scriptsize[{st}: {_tag(src)}]}}"
                cells.append(r"{\color{src}---}" + tag if tex == NA else tex + tag)
            out.append(row + " & " + " & ".join(cells) + r"\\ \hline")
    return out + [r"\end{tabular}"]


# ------------------------------------------------------------------------------------------------- rendering
def _tag(src: str) -> str:
    if src.startswith(T):
        fn = src.split("::")[1]
        if fn.startswith("test_ONE_"):
            return "ONE-" + fn.split("_")[2]
        if fn.startswith("test_CRY_"):
            return "CRY-" + fn.split("_")[2]
        return src[len(T):].split("::")[0].split("/")[-1].removesuffix(".py").removeprefix("test_").replace("_", " ").replace("day", "frame")
    return src[len(F):].split(".")[-1].replace("_", r"\_")


def _table(rows: dict, label_width: str = "1.95cm", groups: tuple = (), ties: bool = False) -> list[str]:
    cols = [c[0] for c in COLUMNS]
    w = "3.12cm" if ties else "3.42cm"
    spec = ">{\\bfseries}p{" + label_width + "}|" + "|".join(f">{{\\raggedright\\arraybackslash}}p{{{w}}}" for _ in cols)
    out = [r"\begin{tabular}{" + spec + (r"|>{\raggedright\arraybackslash}p{2.0cm}" if ties else "") + "}"]
    g = " & ".join(rf"\multicolumn{{{n}}}{{c|}}{{\cellcolor{{band}}\normalsize\bfseries {t}}}" for t, n in GROUPS)
    out += [r" & " + g + (r" & " if ties else "") + r"\\",
            " & " + " & ".join(rf"\textbf{{{c[1]}}}\newline{{\scriptsize {c[2]}}}" for c in COLUMNS)
            + (r" & \textbf{ties}" if ties else "") + r"\\ \hline\hline"]
    starts = {rs[0]: t for t, rs in groups}
    for name, row in rows.items():
        if name in starts:
            out.append(rf"\multicolumn{{{len(cols) + 1 + ties}}}{{l}}{{\cellcolor{{band}}\scriptsize\itshape {starts[name]}}}\\ \hline")
        cells = []
        for c in cols:
            x = row.get(c)
            if x is None:
                cells.append(r"\cellcolor{open}{\color{src}$\cdot$}")
            elif x[0] == NA:
                cells.append(r"{\color{src}---}\src{" + _tag(x[1]) + "}")
            else:
                cells.append(x[0] + r"\src{" + _tag(x[1]) + "}")
        tie = (r" & {\scriptsize " + ", ".join(row["ties"]) + "}") if ties else ""
        out.append(name + " & " + " & ".join(cells) + tie + r"\\ \hline")
    return out + [r"\end{tabular}"]


# The units by storey (14 Dec): every concept row of the first sheet as a column, every storey E0..E16 as a row; E0
# starts every quantity with 1, the storeys above pick up whole numbers, fractions, surds, pi and logarithms. These are
# the storey columns of the big sheet.
UNITS_QUANTITIES: tuple[str, ...] = tuple(q for _, qs in ROW_GROUPS for q in qs)
ONE = _SO + "test_the_one_gives_every_quantity_one"
HOLON_UNITS = _SO_OBSERVER + "test_the_holon_gives_each_quantity_its_numbers"
_R = lambda q, layer: ROWS[q][layer][1]          # the test behind a concept cell, reused


def _storey(**cells) -> dict:
    return {q: cells.get(q) for q in UNITS_QUANTITIES}


UNITS: dict[int, dict] = {n: _storey() for n in range(17)}
UNITS[0] = {q: ("$1$", ONE) for q in UNITS_QUANTITIES}
BORN = _SO_MACHINE + "test_the_constants_are_born_below_the_holon"
_GOLD = {4: r", $\phi=2\cos\frac\pi5$"}
SIDES = _SO_OBSERVER + "test_the_sides_are_born_storey_by_storey"
# born at each storey (E_n's roots inside E8's): only the values no lower storey had
_BORN_AT = {"B": (1, 2, 3, 4, 7), "abs_u": (2, 4, 5), "m2": (1, 2, 3, 4, 5, 7)}  # the storeys where a value is born


def _born(q: str, n: int, form: str = "math") -> str:
    """the values of q born at E_n, from the package (storeys.born)"""
    return rf"\fn{{observer.sheets.storeys.born('{q}', {n}):{form}}}"


_E_BORN = {n: _born("B", n) for n in _BORN_AT["B"]}
_U_BORN = {1: "$v=0$", **{n: _born("abs_u", n) for n in _BORN_AT["abs_u"]}}
_P_BORN = {1: "$p=0$", 2: "$-3$", 4: r"$\pm1$, $3$", 5: "$-5$", 6: "$5$"}
_T_BORN = {1: "$1/T=0$", 2: r"$\ln\frac32$", 4: r"$\ln\frac23$, $\ln\frac9{10}$, $\ln\frac{10}9$", 5: r"$\ln2$", 6: r"$\ln\frac12$"}
_M_BORN = {n: _born("m2", n, "math sqrt") for n in _BORN_AT["m2"]}
for _n in range(1, 8):
    UNITS[_n] = _storey(time=(rf"rings \fn{{math.e8.series.clock_orders({_n}):math}}" + _GOLD.get(_n, ""), BORN),
                        charge=(rf"$\fn{{math.e8.series.positive_roots({_n})}}$ positive roots", BORN),
                        information=(rf"$|W|=\fn{{math.e8.series.group_order({_n})}}$", BORN),
                        energy=(_E_BORN[_n], SIDES) if _n in _E_BORN else None,
                        velocity=(_U_BORN[_n], SIDES) if _n in _U_BORN else None,
                        mass=(_M_BORN[_n], SIDES) if _n in _M_BORN else None,
                        momentum=(_P_BORN[_n], SIDES) if _n in _P_BORN else None,
                        temperature=(_T_BORN[_n], SIDES) if _n in _T_BORN else None)
UNITS[8] = _storey(
    light=(r"$|v|\le\frac13$: not one holon's", _R("distance", "holon")),
    time=(r"$1$ tick; a frame $" + DAY + "$", HOLON_UNITS),
    distance=(r"$v$ a tick: $" + SPEEDS + "$", _R("distance", "holon")),
    velocity=(r"$v=p/E$: $" + SPEEDS + "$", HOLON_UNITS),
    energy=(r"$E=p_+ + p_-$: $" + ENERGIES + "$", HOLON_UNITS),
    momentum=(r"$p=p_+ - p_-$: $0,\pm1,\pm3,\pm5$", HOLON_UNITS),
    mass=(r"$m=2\sqrt{p_+p_-}$: $" + MASSES + "$", HOLON_UNITS),
    charge=(r"$1/\alpha_{em}=" + INV_ALPHA_REST + "$ at $u=0$", CONSTANTS[r"$\alpha$"]["holon"][1]),
    gravity=(r"$\alpha_G=\alpha_{em}2^{-120}$ (put in)", CONSTANTS[r"$G$"]["holon"][1]),
    information=(r"$1$ bit a tick; $8$ a chronon", _R("information", "holon")),
    entropy=(r"$\ln\binom{n_\alpha+n_\omega}{n_\omega}$", _R("entropy", "holon")),
    temperature=(r"$1/T=\ln\frac{p_-}{p_+}$: $0,\ln\frac{10}9,\ln\frac32,\ln2$", _R("temperature", "holon")),
)
UNITS[9] = _storey(
    light=(r"$v=1$ at $\theta=\frac\pi2$", PROJ_NUMBERS),
    time=(r"$N=e^{-2\eta}$", _R("time", "projection")),
    distance=(r"$\psi=2p_+/E$", _R("distance", "projection")),
    velocity=(r"$v=\sin\theta=\tanh\eta$", _R("velocity", "projection")),
    energy=(r"$E=p_+ + p_-$", _R("energy", "projection")),
    momentum=(r"$p=Ev$", _R("momentum", "projection")),
    mass=(r"$m^2=4p_+p_-$", _R("mass", "projection")),
    charge=(r"$\alpha_{em}=\frac{1-u^2}{120}$; $" + ALPHA_HINGE + "$ at $u=" + U_HINGE + "$", FINE),
    gravity=(r"$\alpha_G=" + ALPHA_G_HINGE + "$ (put in)", CONSTANTS[r"$G$"]["holon"][1]),
    area=(r"$R=2M$, $A=16\pi M^2$", _R("area", "projection")),
    entropy=(r"$\ln2$ at $\alpha=\omega$", _R("entropy", "waves")),
    temperature=(r"$1/T=-2\eta$", _R("temperature", "projection")),
)
UNITS[12] = _storey(
    light=(r"one link a step", _R("light", "screen")),
    time=(r"one step", _R("time", "screen")),
    distance=(r"light: $\frac12$ a cube side a step", _R("distance", "quantum")),
    velocity=(r"light: $\frac12$", _R("velocity", "quantum")),
    energy=(r"$E=\frac14\sum_jc_j$", _R("energy", "screen")),
    mass=(r"$m^2=(\sum c)^2-|c|^2$", _R("mass", "screen")),
    charge=(r"$Y(-1,-1,-1,0)+T_3(1,1,1,-2)$", _R("charge", "screen")),
    gravity=(r"$G(x)\to1/r$", _R("gravity", "screen")),
    entropy=(r"$S=A/4$", _R("area", "projection")),
    information=(r"$4\pi n_p^2\," + ALPHA_G_HINGE + "$ nats a dark sphere of $n_p$ protons", _R("area", "projection")),
)

for _n, _clk in ((10, ""), (11, r"$\Phi_2$"), (13, r"$\Phi_2\Phi_8$"), (14, r"$\Phi_5$"), (15, r"$\Phi_2\Phi_3$"), (16, "")):
    UNITS[_n] = _storey(time=(_stretch(_n) + (f", {_clk}" if _clk else ""), COX),
                        distance=(rf"$({_n - 1},1)$: ${_n - 9}$ space directions beside $E_8$", FORM))

# The big sheet (14 Dec): concept rows and constants against the storeys E0..E16 once, left to right. The layers stand
# inside their storey (LAYERS_AT); the storey's own numbers (UNITS) join the layer it anchors (ANCHOR). The four views
# of standard physics stand apart after E16. Every cell is two things: the mathematics and the constants.
LAYERS_AT = {8: ("holon", "holons"), 9: ("waves", "projection"), 12: ("screen", "lens")}
ANCHOR = {8: "holon", 9: "projection", 12: "screen"}
VIEWS = tuple(c[0] for c in COLUMNS[-4:])                 # the views in the order of COLUMNS: along the cube's edges
_LABEL = {c[0]: c[1] for c in COLUMNS}
BIG_COLUMNS: tuple[tuple[str, int | None, str], ...] = tuple(
    col for n in range(17)
    for col in ([(k, n, _LABEL[k]) for k in LAYERS_AT[n]] if n in LAYERS_AT else [(f"E{n}", n, "")])
) + tuple((k, None, _LABEL[k]) for k in VIEWS)

_MACROS = re.compile(r"\\(?:d|t)?frac|\\sqrt|\\pi|\\ln|\\cos|\\sin|\\pm|\\mp|\\times|\\cdot|\\infty|\\ldots|\\dots|\\phi|\\,|\;|\\!")

_SYMBOL = re.compile(r"^\s*(1/)?\|?\\?[A-Za-z]+\|?(_\{?[^}=]*\}?)?(\^\{?[^}=]*\}?)?\s*$")


def _is_value(formula: str) -> bool:
    """a formula is a constant when what follows its last '=' holds no letter (numbers, fractions, roots, pi, ln, phi)
    and at most one '=' stands in it: '6, 12', '\frac1{128}', 'u=-\frac14'"""
    body = formula.strip("$")
    if body.count("=") > 1:
        return False
    if "=" in body and not _SYMBOL.match(body.split("=")[0]):
        return False                                     # '1-u^2=0' is an equation, 'u=-\frac14' a value
    rhs = body.split("=")[-1]
    return re.search(r"[A-Za-z]", _MACROS.sub("", rhs)) is None


def split_cell(latex: str) -> tuple[str, str]:
    """a cell as (mathematics, constants): its formulas sorted into equations and values; a put-in marks the constants
    (or the mathematics, if it has no constant) with a dagger; a cell with no formula keeps its words as mathematics"""
    latex = fill(latex)
    maths = re.findall(r"\$[^$]+\$", latex)
    if not maths:
        return latex, ""
    eq = ", ".join(m for m in maths if not _is_value(m))
    val = ", ".join(m for m in maths if _is_value(m))
    if "put in" in latex:
        if val:
            val += r"$^\dagger$"
        else:
            eq += r"$^\dagger$"
    return eq, val


def _join(a: tuple[str, str], b: tuple[str, str]) -> tuple[str, str]:
    def merge(x: str, y: str) -> str:
        parts = [p for p in (x, y) if p]
        return ", ".join(dict.fromkeys(", ".join(parts).split(", "))) if parts else ""
    return merge(a[0], b[0]), merge(a[1], b[1])


ALPHA = _SO_OBSERVER + "test_the_alphabet_is_born_on_the_storeys"
# The alphabet (14 Dec): the four durations and their letters, each where it is born. Columns: a storey key or a layer.
ALPHABET: dict[str, dict] = {
    r"$\aleph$ tick $\alpha,\omega,\chi$": {
        "E0": (r"one tick: $t=1$", ALPHA),
        "E1": (r"$\alpha+\omega=1$; the chronon $\pm a$: one root and its opposite", ALPHA)},
    r"$\gimel$ hour $\mu,\xi$": {
        "E3": (r"$\fn{math.counts.HOUR}=\fn{math.counts.DAY}/3$: the ring $3$", BORN),
        "E4": (r"$10$ positive roots", ALPHA),
        "holon": (r"$\fn{math.counts.HOUR}=\fn{math.counts.DAY}/3$, $\fn{math.counts.HOUR}$; $\mu,\xi$ colour", ALPHA),
        "waves": (r"the rolling $R=\aleph^{10}\aleph^{6}$: the carriers of 3 and 5 a step each, of 2 none; order $\frac12\,\mathrm{lcm}(2,3,5)$",
                  T + "observer/particles/test_rolling_triangle.py::test_the_rolling_is_the_tick_with_its_clock_of_two_silenced")},
    r"$\daleth$ day $\rho$": {
        "holon": (r"$\mathrm{lcm}(2,3,5)$, $" + DAY + "$", ALPHA),
        "projection": (r"$\sum_i\delta_i$, $" + DAY + "$", ALPHA)},
    r"$\beth$ year $\delta$": {
        "E4": (r"$|W|=\fn{math.e8.series.group_order(4)}$", ALPHA),
        "holon": ("$" + LINES + "$ positive roots", ALPHA),
        "projection": (r"$\sum_i\delta_i^2$, $" + YEAR + "$", ALPHA)},
}
SH = _SO_OBSERVER + "test_the_shares_build_up_to_the_chronon"
LAWS = _SO_OBSERVER + "test_the_laws_carry_the_ticks"
# The shares (14 Dec): the formulas of alpha + omega = 1, built up to the chronon, whose two sides make them whole.
SHARES: dict[str, dict] = {
    r"speed $u$": {
        "E0": (NA, ONE),
        "E1": (r"$u=\omega-\alpha$; at $\alpha=\omega$: $u=0$", SH),
        "holon": (r"$u=v=p/E$: \fn{observer.sheets.storeys.holon('abs_u'):math}", SH),
        "projection": (r"$u=\sin\theta=\tanh\eta$", _R("velocity", "projection")),
        "lens": (r"$u=\tanh y$", _R("velocity", "lens"))},
    r"clock $N$": {
        "E0": (NA, ONE),
        "E1": (r"$N=\alpha/\omega$; $N=1$", SH),
        "holon": (r"$N=p_-/p_+$", SH),
        "projection": (r"$N=e^{-2\eta}$", _R("time", "projection")),
        "lens": (r"$N=e^{-2y}$", _R("time", "lens"))},
    r"mass $4\sigma_e\sigma_o$": {
        "E0": (NA, ONE),
        "E1": (r"$4p_+p_-/E^2=1-v^2$; $4p_+p_-/E^2=1$", SH),
        "E5": (r"$4p_+p_-/E^2$: $\frac89$; $p_+p_-/E^2$: $\frac29$", T + "observer/sheets/test_storeys_below.py::test_e1_to_e7_shares_born_and_empty_storeys"),
        "holon": (r"$m^2=4p_+p_-$; $\delta=\frac{m^2}{4E^2}=p_+p_-/E^2$: \fn{observer.sheets.storeys.holon('sigma_e_sigma_o'):math}", SH),
        "projection": (r"$m^2=E^2(1-v^2)$", _R("mass", "projection"))},
    r"temperature $1/T$": {
        "E0": (NA, ONE),
        "E1": (r"$1/T=\ln(\alpha/\omega)$; $1/T=0$", SH),
        "holon": (r"$1/T=\ln(p_-/p_+)$", _R("temperature", "holon")),
        "projection": (r"$1/T=-2\eta$", _R("temperature", "projection"))},
    r"ruler $\psi$": {
        "E0": (NA, ONE),
        "E1": (r"$\psi=2\omega$; $\psi=1$", SH),
        "projection": (r"$\psi^2=(2\omega)^2$", _R("distance", "projection"))},
    r"chronon $\chi$": {
        "E0": (NA, ONE),
        "E1": (r"$\pm a$: $p_+=p_-=7$, $E=\fn{observer.sheets.storeys.born('B', 1)}$, $p_+/E=p_-/E$: $\frac12$", SH),
        "holon": (r"$p_-/E$, $p_+/E$, $E=p_+ + p_-$: \fn{observer.sheets.storeys.holon('B'):math}", SH)},
}
# The familiar laws with the ticks written in (14 Dec): the whole numbers under them are the new part.
TICK_LAWS: dict[str, dict] = {
    r"energy $E_k$": {
        "projection": (r"$E_k=\fn{math.counts.DAY}\,mc^2/k$: $E_{30}=mc^2$, $E_{10}=3mc^2$, $E_1=\fn{math.counts.DAY}\,mc^2$, $E_{120}=mc^2/4$", LAWS),
        "einstein": (r"$E=mc^2$", _R("light", "holons"))},
    r"scale $\kappa$": {
        "screen": (r"$\kappa=mc^2/30$, $\Delta x=\sqrt{3\cdot30/2}\,\hbar/mc$: $3\sqrt5$", LAWS)},
    r"charge $\alpha_{em}$": {
        "holon": (r"$\alpha_{em}=1/|W(E_4)|$: $" + ALPHA_REST + "$", LAWS),
        "projection": (r"$\alpha_{em}=\frac{1-u^2}{120}=\frac{\alpha\omega}{30}$: $" + ALPHA_HINGE + "$ at $u=" + U_HINGE + "$", LAWS)},
    r"weak, strong $\alpha_W$, $\alpha_s$": {
        "holon": (r"$\alpha_W=\alpha_{em}/\sin^2\theta_W$, $\alpha_s=3\alpha_W$: $\fn{modem.modulation.tick_laws.weak_coupling}$, $\fn{modem.modulation.tick_laws.strong_coupling}$ (ten ticks, three times a frame, put in)", LAWS)},
    r"gravity $\alpha_G$": {
        "holon": (r"$\alpha_G=\alpha_{em}2^{-120}$ at rest: $" + ALPHA_G_REST + "$ (put in)", LAWS)},
    r"universe $N\alpha_G^2$": {
        "E5": (r"$|W|=16|W(E_4)|$: $\fn{math.e8.series.group_order(5)}$", LAWS)},
}
# The numbers (run 2556), each in the column of the storey that first builds it from whole numbers and reflections,
# each storey read alone (first_numbers.birth: sqrt3 at E6; with the parts counted E5 would hold it); "---" before it,
# open after. Algebraic numbers at E3..E6, the transcendentals
# at the projection (E9), which reads a fraction u as an angle and a rapidity.
_NUMBER_BIRTH = {
    r"$\varphi$": ("E4", r"$\phi=2\cos\frac\pi5$, $2\cos\frac{2\pi}{5}=\phi-1$", FIRST_PHI),
    r"$\sqrt2$": ("E5", r"$2\cos\frac{2\pi}{8}=\sqrt2$", FIRST_ROOTS),
    r"$\sqrt3$": ("E6", r"its own ring: $2\cos\frac{2\pi}{12}=\sqrt3$; the diagram's $\frac{\sqrt2+\sqrt6}{2}$", SQRT3_BORN),
    r"$\pi$": ("projection", r"$\theta=\arcsin1=\frac\pi2$", FIRST_TRANS),
    r"$\ln2$": ("projection", r"$\ln2=2\operatorname{artanh}\frac13$ at the holon's $u=\frac13$", FIRST_TRANS),
    r"$e$": ("projection", r"$e^{2\eta}=\frac{1+u}{1-u}$: the base, never a value at a fraction $u$", FIRST_TRANS),
}
_BEFORE = ("E0", "E1", "E2", "E3", "E4", "E5", "E6", "E7", "holon", "holons", "waves", "projection")
NUMBERS: dict[str, dict] = {
    name: {**{k: (NA, test) for k in _BEFORE[:_BEFORE.index(key)]}, key: (cell, test)}
    for name, (key, cell, test) in _NUMBER_BIRTH.items()
}
NUMBERS[r"$\sqrt2$"]["E6"] = (r"the diagram's $\frac{\sqrt2+\sqrt6}{2}$", FIRST_ROOTS)
for _n in (r"$\pi$", r"$\ln2$", r"$e$"):
    NUMBERS[_n]["holon"] = (NA, FIRST_TRANS)

BIG_ROWS = {**ALPHABET, **SHARES, **TICK_LAWS, **NUMBERS}
BIG_GROUPS = (("the alphabet", tuple(ALPHABET)), ("the shares", tuple(SHARES)),
              ("the laws with the ticks", tuple(TICK_LAWS))) + tuple(ROW_GROUPS) + tuple(CONSTANT_GROUPS) + \
    (("the numbers, where each is built", tuple(NUMBERS)),)

# What pops (bold): a constant at the column where it is born or where storeys meet, nowhere else.
# Written with the cells' own pointers; pops() is the set filled, as the sheet shows it.
POP = {("E0", r"$t=1$"), ("E1", r"$\frac12$"), ("E1", r"$\fn{math.counts.CLOCK_OF_TWO}$"), ("E3", r"$\fn{math.counts.CLOCK_OF_THREE}$"),
       ("E4", r"$\fn{math.counts.CLOCK_OF_FIVE}$"), ("E4", r"$\phi=2\cos\frac\pi5$"),
       ("E4", r"$|W|=\fn{math.e8.series.group_order(4)}$"), ("E4", r"$\fn{math.e8.series.positive_roots(4)}$"),
       ("E5", r"$|W|=\fn{math.e8.series.group_order(5)}$"), ("holon", "$" + DAY + "$"),
       ("holon", r"$1/\alpha_{em}=" + INV_ALPHA_REST + "$"), ("projection", "$" + DAY + "$"),
       ("projection", "$" + YEAR + "$"), ("projection", "$" + ALPHA_HINGE + "$"),
       ("projection", r"$\alpha_G=" + ALPHA_G_HINGE + r"$$^\dagger$"),
       ("projection", r"$\delta=\tfrac29$"), ("E5", r"$\frac29$"), ("E5", r"$\fn{observer.sheets.storeys.born('abs_u', 5)}$"),
       ("E5", r"$\fn{math.e8.series.group_order(5)}$")}


@functools.lru_cache(maxsize=1)
def pops() -> frozenset[tuple[str, str]]:
    """POP as the sheet shows it: every pointer filled"""
    return frozenset((k, fill(p)) for k, p in POP)


def _pop(key: str, constants: str) -> str:
    return ", ".join(rf"{{\boldmath{p}}}" if (key, p) in pops() else p for p in constants.split(", ")) if constants else ""


def _visible(latex: str) -> int:
    """about how many characters a cell prints (commands, braces and dollars dropped)"""
    return len(re.sub(r"\\[A-Za-z]+|[{}$^_]", "", latex))


# Cells delivered by the runs (14 Dec): checked tables in sheets/cells/*.tsv, one line a cell,
# row <TAB> column <TAB> latex <TAB> pointer; '---' is a cell that cannot be. They only fill open cells.
CELLS_DIR = pathlib.Path(__file__).resolve().parents[5] / "sheets" / "cells"


def _load_cells() -> dict[tuple[str, str], tuple[str, str]]:
    out = {}
    for f in sorted(CELLS_DIR.glob("*.tsv")):
        for line in f.read_text().splitlines():
            if not line.strip() or line.startswith(("#", "row\t")):
                continue
            row, col, tex, ptr = line.split("\t")
            out[(row, col)] = (NA if tex.strip() == "---" else tex, ptr.strip())
    return out


# rows renamed on 14 Dec (the quantity's name, not its formula); tables written before keep landing
RENAMED = {r"$u=\omega-\alpha$": r"speed $u$", r"$N=\alpha/\omega$": r"clock $N$", r"$4\alpha\omega=1-u^2$": r"mass $4\sigma_e\sigma_o$", r"$1/T=\ln(\alpha/\omega)$": r"temperature $1/T$", r"$\psi=2\omega$": r"ruler $\psi$", r"$\chi$: $B=E_e+E_o$": r"chronon $\chi$", r"$E_k=mc^2\daleth/k$": r"energy $E_k$", r"$\kappa=mc^2/\daleth$": r"scale $\kappa$", r"$\alpha_{em}=(1-u^2)/\beth$": r"charge $\alpha_{em}$", r"$\alpha_W=1/\daleth$, $\alpha_s=1/\gimel$": r"weak, strong $\alpha_W$, $\alpha_s$", r"$\alpha_G=\alpha_{em}2^{-\beth}$": r"gravity $\alpha_G$", r"$N\alpha_G^2=16\beth$": r"universe $N\alpha_G^2$"}
EXTRA: dict[tuple[str, str], tuple[str, str]] = {(RENAMED.get(r, r), c): v for (r, c), v in _load_cells().items()}


def big_cell(row_name: str, key: str, n: int | None, extra: bool = True) -> tuple[str, str] | None:
    own = _big_cell_own(row_name, key, n)
    if own is None and extra and (row_name, key) in EXTRA:
        x = EXTRA[row_name, key]
        return ("---", "") if x[0] == NA else split_cell(x[0])
    return own


def _big_cell_own(row_name: str, key: str, n: int | None) -> tuple[str, str] | None:
    """(mathematics, constants) of a row at a column of the big sheet; None where open, ("---", "") where it cannot be"""
    if row_name in BIG_ROWS:
        x = BIG_ROWS[row_name].get(key)
        if x is not None and x[0] == NA:
            return "---", ""
        return split_cell(x[0]) if x else None
    if n == 0:
        return "", "$1$"
    if key.startswith("E") and key[1:].isdigit():
        x = UNITS[n].get(row_name) if row_name in UNITS_QUANTITIES else None
        return split_cell(x[0]) if x else None
    x = (ROWS.get(row_name) or CONSTANTS.get(row_name) or {}).get(key)
    if x is not None and x[0] == NA:
        return "---", ""
    own = split_cell(x[0]) if x else None
    extra = UNITS[n].get(row_name) if n is not None and ANCHOR.get(n) == key and row_name in UNITS_QUANTITIES else None
    extra = split_cell(extra[0]) if extra else None
    if own and extra:
        return _join(own, ("", extra[1]))               # the layer's mathematics stands; the storey adds its constants
    return own or extra


# the big sheet's first column and its bands: what is printed for a key, where the key is not the printed word (24 Dec: the
# rows of ticks, ten ticks, a frame and four frames keep their old keys, which tests and sheets/cells look up)
BIG_LABEL = {r"$c$": r"light $c$", r"$\hbar$": r"action $\hbar$", r"$k_B$": r"heat $k_B$", r"$G$": r"gravity $G$",
             r"$\alpha$": r"fine structure $\alpha_{em}$", r"$\sin^2\theta_W$": r"mixing $\sin^2\theta_W$",
             r"$\alpha_s$": r"strong $\alpha_s$", r"$m_p/m_e$": r"proton $m_p/m_e$",
             r"$m_\mu/m_e$, $m_\tau/m_\mu$": r"leptons $m_\mu/m_e$, $m_\tau/m_\mu$",
             r"universe $N\alpha_G^2$": r"universe $n_p\alpha_G^2$", r"$\varphi$": r"golden $\phi$",
             r"$\aleph$ tick $\alpha,\omega,\chi$": r"tick $\aleph$; $\alpha,\omega$", r"$\gimel$ hour $\mu,\xi$": r"ten ticks $\mu,\xi$",
             r"$\daleth$ day $\rho$": "a frame", r"$\beth$ year $\delta$": "four frames", r"chronon $\chi$": "chronon",
             r"speed $u$": r"step $u$", r"mass $4\sigma_e\sigma_o$": r"mass $m^2/E^2$", "the alphabet": "the ticks"}


def render_big() -> str:
    head = [r"\documentclass[border=20pt]{standalone}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl}",
            r"\definecolor{open}{gray}{0.9}\definecolor{band}{rgb}{0.93,0.95,1}\definecolor{val}{rgb}{0.1,0.3,0.6}",
            r"\newcommand{\cell}[2]{#1\par{\color{val}#2}}",
            r"\renewcommand{\arraystretch}{1.5}\setlength{\tabcolsep}{3pt}", r"\begin{document}\footnotesize"]
    rows = [r for _, rs in BIG_GROUPS for r in rs]
    cells = {(r, k): big_cell(r, k, n) for r in rows for k, n, _ in BIG_COLUMNS}
    empty = {k for k, _, _ in BIG_COLUMNS if all(cells[r, k] is None for r in rows)}
    longest = {k: max((_visible(c[0]) if len(c[0]) > len(c[1]) else _visible(c[1])) for r in rows
                      for c in [cells[r, k]] if c) for k, _, _ in BIG_COLUMNS if k not in empty}
    width = {k: "0.9cm" if k in empty else f"{min(6.5 if n is None else 4.6, max(1.2, 0.16 * longest[k] + 0.3)):.1f}cm"
             for k, n, _ in BIG_COLUMNS}
    spec = r">{\bfseries}p{2.1cm}|" + "|".join(
        ("|" if n is None and k == VIEWS[0] else "") + rf">{{\raggedright\arraybackslash}}p{{{width[k]}}}"
        for k, n, _ in BIG_COLUMNS)
    top, sub = [], []
    for n in range(17):
        k = len(LAYERS_AT.get(n, (0,)))
        top.append(rf"\multicolumn{{{k}}}{{c|}}{{$\boldsymbol{{E_{{{n}}}}}$}}")
    top.append(rf"\multicolumn{{{len(VIEWS)}}}{{c}}{{\textbf{{standard physics}}}}")
    sub = [rf"\textit{{{lab}}}" for _, _, lab in BIG_COLUMNS]
    out = [r"\begin{tabular}{" + spec + "}", " & " + " & ".join(top) + r"\\ \hline",
           " & " + " & ".join(sub) + r"\\ \hline\hline"]
    for title, names in BIG_GROUPS:
        out.append(rf"\multicolumn{{{len(BIG_COLUMNS) + 1}}}{{l}}{{\cellcolor{{band}}\itshape {BIG_LABEL.get(title, title)}}}\\ \hline")
        for name in names:
            row = []
            for k, _, _ in BIG_COLUMNS:
                c = cells[name, k]
                row.append(r"\cellcolor{open}" if c is None else rf"\cell{{{c[0]}}}{{{_pop(k, c[1])}}}")
            out.append(BIG_LABEL.get(name, name) + " & " + " & ".join(row) + r"\\ \hline")
    out.append(rf"\multicolumn{{{len(BIG_COLUMNS) + 1}}}{{l}}{{Black: the mathematics. {{\color{{val}}Blue: the constants}}, {{\color{{val}}\bfseries bold}} where one is born or storeys meet; $E_1$ to $E_7$ show only what is born there. "
               r"$^\dagger$ put in. Grey: open. --- cannot be.}\\")
    return fill("\n".join(head + out + [r"\end{tabular}", r"\end{document}"]) + "\n")

def _series_table() -> list[str]:
    widths = {"name": "2.5cm", "form": "4.0cm", "roots": "3.8cm", "Coxeter": "4.8cm", "numbers": "5.6cm",
              "lives here": "5.2cm", "seen as": "3.8cm"}
    cols = [c[0] for c in SERIES_COLUMNS]
    spec = ">{\\bfseries}p{1.0cm}|" + "|".join(f">{{\\raggedright\\arraybackslash}}p{{{widths[c]}}}" for c in cols)
    out = [r"\begin{tabular}{" + spec + "}",
           " & " + " & ".join(rf"\textbf{{{c[1]}}}\newline{{\scriptsize {c[2]}}}" for c in SERIES_COLUMNS) + r"\\ \hline\hline"]
    for title, ns in SERIES_GROUPS:
        out.append(rf"\multicolumn{{{len(cols) + 1}}}{{l}}{{\cellcolor{{band}}\small\itshape {title}}}\\ \hline")
        for n in ns:
            cells = []
            for c in cols:
                x = SERIES[n].get(c)
                if x is None:
                    cells.append(r"\cellcolor{open}{\color{src}$\cdot$}")
                elif x[0] == NA:
                    cells.append(r"{\color{src}---}\src{" + _tag(x[1]) + "}")
                elif c == "name":
                    cells.append(r"\textit{" + x[0] + "}")
                else:
                    cells.append(x[0] + r"\src{" + _tag(x[1]) + "}")
            out.append(rf"$E_{{{n}}}$ & " + " & ".join(cells) + r"\\ \hline")
    return out + [r"\end{tabular}"]


# Where the cube is drawn (cm): from the corner c = 1, hbar to the right, G up, k_B into the page; the corners' boxes
# stand in two columns (left: no hbar, right: hbar), bottom to top in the order of their vertices' heights.
_CUBE_O = (14.0, 7.4)
_CUBE_STEP = {"hbar": (7.2, 0.0), "G": (0.0, 7.2), "k_B": (4.2, 2.1)}
_CUBE_BOX = {"c": ("L", 0), "k_B": ("L", 1), "G": ("L", 2), "G k_B": ("L", 3),
             "hbar": ("R", 0), "hbar k_B": ("R", 1), "hbar G": ("R", 2), "hbar G k_B": ("R", 3)}


def _cube_xy(corner: str) -> tuple[float, float]:
    x, y = _CUBE_O
    for a in corner.split():
        if a in _CUBE_STEP:
            x, y = x + _CUBE_STEP[a][0], y + _CUBE_STEP[a][1]
    return x, y


def _cube_page() -> list[str]:
    P = lambda xy: f"({xy[0]:.2f},{xy[1]:.2f})"
    out = [r"\begin{center}{\LARGE\bfseries Holon theory: the cube of physics}\\[4pt]",
           r"{\small $c$ is the unit: relativistic at every corner, Newton its slow reading; the axes $\hbar$ and $G$, "
           r"and $k_B$}\end{center}", r"\vspace{-4pt}\noindent", r"\begin{tikzpicture}[x=1cm,y=1cm]",
           r"\useasboundingbox (0,0) rectangle (39.4,24.6);"]
    corners = list(CUBE_CORNERS)
    sets = {k: set(k.split()) - {"c"} for k in corners}
    for a in corners:                                               # the twelve edges: one constant switched on
        for b in corners:
            if sets[a] < sets[b] and len(sets[b] - sets[a]) == 1:
                out.append(rf"\draw[src,thick] {P(_cube_xy(a))} -- {P(_cube_xy(b))};")
    for a, b, num, _ in CUBE_DIAGONALS.values():                    # the pure numbers
        pa, pb = _cube_xy(a), _cube_xy(b)
        t = {1: 0.5, 2: 0.72, 3: 0.58}[len(sets[a] ^ sets[b])]
        mid = (pa[0] + t * (pb[0] - pa[0]), pa[1] + t * (pb[1] - pa[1]))
        style = "val,thick" if len(sets[a] ^ sets[b]) == 1 else "val,thick,dashed"
        side = "left" if len(sets[a] ^ sets[b]) == 1 else "fill=white,inner sep=1pt"
        out.append(rf"\draw[{style}] {P(pa)} -- {P(pb)};")
        out.append(rf"\node[{side},text=val] at {P(mid)} {{\Large {num}}};")
    for k, (side, slot) in _CUBE_BOX.items():
        v = _cube_xy(k)
        out.append(rf"\fill {P(v)} circle (2.2pt);")
        out.append(rf"\node[{'below left' if side == 'L' else 'below right'},inner sep=2pt] at {P(v)} {{\large {CUBE_CORNERS[k][1]}}};")
        x, anchor, edge = (6.25, "north", "east") if side == "L" else (33.15, "north", "west")
        y = 6.0 + 6.15 * slot
        rows = [rf"\cellcolor{{band}}\textbf{{{CUBE_CORNERS[k][1]}: {CUBE_CORNERS[k][0]}}}"]
        for name, cell in CUBE[k].items():
            rows.append(rf"\cellcolor{{open}}\textcolor{{src}}{{{name}}}" if cell is None else cell[0])
        body = r"\begin{tabular}{|>{\raggedright\arraybackslash}p{12.0cm}|}\hline " + r"\\ \hline ".join(rows) + r"\\ \hline\end{tabular}"
        out.append(rf"\node[anchor={anchor},inner sep=0pt] (b{slot}{side}) at ({x:.2f},{y:.2f}) {{\normalsize {body}}};")
        out.append(rf"\draw[src,thin] (b{slot}{side}.{edge}) -- {P(v)};")
    key = [rf"{{\color{{val}}\Large {num}}} & {lab} & {cell[0]}" for lab, (_, _, num, cell) in CUBE_DIAGONALS.items()]
    out.append(r"\node[anchor=north] at (19.8,5.6) {\normalsize\renewcommand{\arraystretch}{1.6}"
               r"\begin{tabular}{c>{\bfseries}l>{\raggedright\arraybackslash}p{9.6cm}}"
               r"\multicolumn{3}{l}{\itshape on the diagonals the units cancel: pure numbers}\\ \hline "
               + r"\\ ".join(key) + r"\\ \hline\end{tabular}};")
    out.append(r"\end{tikzpicture}")
    out += [r"\vspace{2pt}", "", r"\noindent\scriptsize A corner is the set of constants switched on; $c=1$ at every one. "
            r"Grey: open, no test in the package yet; the line says what would fill it. "
            r"Every line points at the test that holds it."]
    return out


def render() -> str:
    head = [r"\documentclass[9pt]{extarticle}", r"\usepackage[a3paper,landscape,margin=1.2cm]{geometry}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl,tikz}", r"\pagestyle{empty}",
            r"\definecolor{open}{gray}{0.88}\definecolor{src}{gray}{0.45}\definecolor{band}{rgb}{0.93,0.95,1}",
            r"\definecolor{val}{rgb}{0.1,0.3,0.6}",
            r"\renewcommand{\arraystretch}{1.55}\setlength{\tabcolsep}{4pt}",
            r"\newcommand{\src}[1]{\newline{\color{src}\scriptsize #1}}",
            r"\begin{document}"]
    page0 = [r"\begin{center}{\LARGE\bfseries Holon theory: the E series}\\[4pt]",
             r"{\small $E_n$, the first $n$ nodes of the T-shaped diagram (arms 1, 2, $n-4$): what each storey is, the numbers it brings, "
             r"and where its cells sit on the other sheets}\end{center}",
             r"\vspace{2pt}\noindent\small"] + _series_table() + [r"\vspace{6pt}", "",
             r"\noindent\scriptsize $\Phi_d$ the cyclotomic polynomial of the $d$-th roots of unity: a ring of period $d$; $h$ the Coxeter "
             r"number; $\lambda_n$ the Coxeter element's largest eigenvalue (a Salem number: one root outside the unit circle); "
             r"$\delta_0=\vartheta+a_9$ the null vector of $E_9$; $u$ the projection's one number, $\theta$ its angle, $\eta$ its rapidity. "
             r"Numbers: the kind that first enters in the storey's rings (the fields $\mathbb{Q}(\cos\frac{2\pi}{d})$ of its $\Phi_d$) "
             r"or, at $E_9$, through the projection. Grey: nothing in the package yet. Under each entry the test that holds it.",
             r"\newpage"]
    page_sides = [r"\begin{center}{\LARGE\bfseries Holon theory: the three sides}\\[4pt]",
                  r"{\small the machine runs on the algebra alone and is to name nothing; the modem translates; the observer "
                  r"names what it sees, through the dictionary that stands between them}\end{center}",
                  r"\vspace{2pt}\noindent\small\renewcommand{\arraystretch}{1.35}"] + _three_sides_table() + [
                  r"\renewcommand{\arraystretch}{1.55}\vspace{6pt}", "",
                  r"\noindent\scriptsize Under each entry its standing and the test that holds it: T a test holds it, P a "
                  r"published result reached, R a reading not yet tested (its test an expected failure stating the target). "
                  r"$\delta_0$ the null root of $E_9$; the tick the nine reflections of affine $E_8$ (not $E_8$'s Coxeter element), "
                  r"its order a frame; $h^\vee$ the dual Coxeter number; $\lambda_n$ the stretch of $E_n$'s Coxeter "
                  r"element; $\Phi_d$ the cyclotomic polynomial of period $d$; $\Sigma$ the tick's inflation of the screen; "
                  r"$\Omega$ the meeting's generator; $u$, $\theta$, $\eta$ the projection's step, angle and rapidity; "
                  r"$N$ the clock, $\psi^2$ the ruler. A dash: the side has no such thing.",
                  r"\newpage"]
    page_cube = _cube_page() + [r"\newpage"]
    page1 = [r"\begin{center}{\LARGE\bfseries Holon theory: the cheat sheet}\\[4pt]",
             r"{\small concepts by layers: the holon (E8), the modem (E9 to E12) and four views of an observer}\end{center}",
             r"\vspace{2pt}\noindent\footnotesize\renewcommand{\arraystretch}{1.35}"] + _table(ROWS, groups=ROW_GROUPS) + [r"\vspace{6pt}", "",
             r"\noindent\scriptsize $\aleph$ the tick; $g_t$ the bit at tick $t=0..29$; $p_+,p_-$ the squared bits on a frame's even and odd ticks (gathered so: put in); "
             r"$E=p_+ + p_-$, $p=p_+ - p_-$, $v=p/E$; $\ell_d=|P_da|^2$ the squared length on the carrier of $d$, $\ell$ their sum, $C=\ell_3$; "
             r"$f$, $s_2$ a frame's sum and alternating sum of $g_t$; $n_\alpha,n_\omega$ the empty ticks and those with a bit, $n$ both, $\alpha,\omega$ their shares; "
             r"$u=\omega-\alpha$, on the shares $p_-/E,p_+/E$ the velocity $v$; $\eta$ the rapidity; $N$ the clock, $\psi^2$ the ruler; "
             r"$c$ a move on the four links; $\phi$ the golden ratio. "
             r"Grey: open, nothing in the package yet; a white dash: cannot be there. Under each formula its source: the record whose test holds it, the test file, "
             r"or the function that defines it."]
    page2 = [r"\newpage", r"\begin{center}{\LARGE\bfseries Holon theory: the cheat sheet of things}\\[4pt]",
             r"{\small from the chronon up to water, by layers: what each thing is in the holon, through the modem, and in each view}\end{center}",
             r"\vspace{2pt}\noindent\small"] + _table(THINGS, "2.1cm") + [r"\vspace{6pt}", "",
             r"\noindent\scriptsize Grey: the thing has nothing at that layer in the package yet; a white dash: it cannot be there (the test under it says why: one holon holds one root); a grey cell in the atom's row is "
             r"a piece of the atom the holon does not make yet. Under each entry the test that holds it."]
    page3 = [r"\newpage", r"\begin{center}{\LARGE\bfseries Holon theory: the constants}\\[4pt]",
             r"{\small the rates that line up the conjugate rows (1 in the holon), and the couplings and mass ratios (fractions in the holon, deviations on the screen)}\end{center}",
             r"\vspace{2pt}\noindent\small"] + _table(CONSTANTS, "2.1cm", CONSTANT_GROUPS, ties=True) + [r"\vspace{6pt}", "",
             r"\noindent\scriptsize The column ties lists the concept rows of the first sheet that a constant links. Grey: nothing in the package yet. "
             r"Under each entry the test or function that holds it."]
    return fill("\n".join(head + page0 + page_sides + page_cube + page1 + page2 + page3 + [r"\end{document}"]) + "\n")


# ------------------------------------------------------------------------------------------- the condensed sheets
# For the papers' appendix (paper/OUTLINE.md, "The sheets"): the note and the letter carry the big sheet condensed
# (subjects by storeys: E0, E1 to E7 merged, E8, E9, E12, the views) and the star table (the four columns); the
# article and the book the full sheets. A merged column shows a row's first birth only: the first of its members, in
# order, that holds a value; at a storey with two layers the anchor comes first. Every cell is a big-sheet cell, whole.
_N_OF = {k: n for k, n, _ in BIG_COLUMNS}
CONDENSED_COLUMNS: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("E0", r"$E_0$", ("E0",)),
    ("E1-E7", r"$E_1$ to $E_7$", tuple(f"E{n}" for n in range(1, 8))),
) + tuple((f"E{n}", rf"$E_{{{n}}}$", tuple(sorted(LAYERS_AT[n], key=lambda k, n=n: k != ANCHOR[n]))) for n in sorted(LAYERS_AT)) \
  + tuple((k, _LABEL[k], (k,)) for k in VIEWS)
_MEMBERS = {k: m for k, _, m in CONDENSED_COLUMNS}
# the series above the rows: det and signature (the form), the roots, the clocks (the Coxeter element)
CONDENSED_SERIES: tuple[tuple[str, str], ...] = (("form", "det, signature"), ("roots", "roots"), ("Coxeter", "rings"))


def condensed_source(row_name: str, key: str) -> str | None:
    """the member column whose cell a condensed column shows for a row: its first that holds a value"""
    for m in _MEMBERS[key]:
        c = big_cell(row_name, m, _N_OF[m])
        if c is not None and c != ("---", ""):
            return m
    return None


def condensed_cell(row_name: str, key: str) -> tuple[str, str] | None:
    """(mathematics, constants) of a row at a condensed column; ("---", "") where every member cannot be; None open"""
    src = condensed_source(row_name, key)
    if src is not None:
        return big_cell(row_name, src, _N_OF[src])
    return ("---", "") if any(big_cell(row_name, m, _N_OF[m]) is not None for m in _MEMBERS[key]) else None


def condensed_series(key: str) -> tuple[int, ...]:
    """the storeys whose series cells head a condensed column: its first and its last; none for a view"""
    ns = sorted({_N_OF[m] for m in _MEMBERS[key] if _N_OF[m] is not None})
    return (ns[0], ns[-1]) if len(ns) > 1 else tuple(ns)


# The star table (Sheet 2, the four columns): holon | modem | Einstein | Newton, five rows, every cell a cell of ROWS.
STAR_COLUMNS: tuple[tuple[str, str], ...] = (("holon", "holon"), ("projection", "modem"), ("einstein", "Einstein"),
                                             ("newton", "Newton"))
STAR: dict[str, dict] = {q: {k: ROWS[q][k] for k, _ in STAR_COLUMNS} for q in ("energy", "momentum", "mass", "velocity")}
STAR["inertia"] = {"holon": ROWS["velocity"]["holons"], "projection": None, "einstein": None, "newton": ROWS["mass"]["newton"]}


def _condensed_series_cell(key: str, field: str) -> str:
    ns = condensed_series(key)
    if not ns:
        return ""
    if any(SERIES[n].get(field) is None for n in ns):
        return r"\cellcolor{open}"
    if len(ns) == 1:
        return SERIES[ns[0]][field][0]
    return r"\newline ".join(rf"{{\itshape $E_{{{n}}}$:}} {SERIES[n][field][0]}" for n in ns)


def _condensed_row_cell(row_name: str, key: str) -> str:
    c = condensed_cell(row_name, key)
    if c is None:
        return r"\cellcolor{open}"
    src = condensed_source(row_name, key)
    maths, constants = c[0], _pop(src, c[1]) if src else c[1]
    if key == "E1-E7" and src is not None:                       # the merged storeys: each cell names its storey
        maths = rf"{{\itshape $E_{{{_N_OF[src]}}}$:}} " + maths
    elif src is not None and src != _MEMBERS[key][0]:            # a storey's second layer: named
        maths = rf"{{\itshape {_LABEL[src]}:}} " + maths
    return rf"\cell{{{maths}}}{{{constants}}}"


def render_condensed() -> str:
    """the condensed sheets: an A3 landscape document of two pages, subjects by storeys and the four columns"""
    head = [r"\documentclass{article}", r"\usepackage[a3paper,landscape,margin=1.2cm]{geometry}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl,adjustbox}", r"\pagestyle{empty}",
            r"\definecolor{open}{gray}{0.88}\definecolor{band}{rgb}{0.93,0.95,1}\definecolor{val}{rgb}{0.1,0.3,0.6}",
            r"\newcommand{\cell}[2]{#1\par{\color{val}#2}}",
            r"\renewcommand{\arraystretch}{1.1}\setlength{\tabcolsep}{3pt}", r"\begin{document}"]
    width = {"E0": "1.6cm", "E1-E7": "7.0cm", "E8": "8.2cm", "E9": "8.2cm", "E12": "7.2cm"}     # wide and short: scaled to fit
    keys = [k for k, _, _ in CONDENSED_COLUMNS]
    spec = r">{\bfseries}p{2.8cm}|" + "|".join(
        ("|" if k == VIEWS[0] else "") + rf">{{\raggedright\arraybackslash}}p{{{width.get(k, '7.4cm')}}}" for k in keys)
    out = [r"\begin{center}{\LARGE\bfseries Holon theory: subjects by storeys}\\[4pt]",
           r"{\small the big sheet condensed: $E_1$ to $E_7$ merged, each row at its first birth; the layers inside $E_8$, "
           r"$E_9$ and $E_{12}$ merged, the anchor first}\end{center}",
           r"\begin{adjustbox}{max width=\linewidth,max totalheight=\dimexpr\textheight-3cm\relax,center}\footnotesize",
           r"\begin{tabular}{" + spec + "}",
           " & " + " & ".join(rf"\textbf{{{lab}}}" for _, lab, _ in CONDENSED_COLUMNS) + r"\\ \hline\hline",
           rf"\multicolumn{{{len(keys) + 1}}}{{l}}{{\cellcolor{{band}}\itshape the series}}\\ \hline"]
    for field, label in CONDENSED_SERIES:
        out.append(label + " & " + " & ".join(_condensed_series_cell(k, field) for k in keys) + r"\\ \hline")
    for title, names in BIG_GROUPS:
        out.append(rf"\multicolumn{{{len(keys) + 1}}}{{l}}{{\cellcolor{{band}}\itshape {BIG_LABEL.get(title, title)}}}\\ \hline")
        for name in names:
            out.append(BIG_LABEL.get(name, name) + " & " + " & ".join(_condensed_row_cell(name, k) for k in keys) + r"\\ \hline")
    out.append(rf"\multicolumn{{{len(keys) + 1}}}{{l}}{{Black: the mathematics. {{\color{{val}}Blue: the constants}}, "
               r"{\color{val}\bfseries bold} where one is born or storeys meet. In $E_1$ to $E_7$ each cell names its storey, "
               r"in $E_8$, $E_9$ and $E_{12}$ the second layer is named. $^\dagger$ put in. Grey: open. --- cannot be.}\\")
    out += [r"\end{tabular}", r"\end{adjustbox}", r"\newpage"]
    spec2 = r">{\bfseries}p{2.2cm}|" + "|".join(r">{\raggedright\arraybackslash}p{5.4cm}" for _ in STAR_COLUMNS)
    out += [r"\begin{center}{\LARGE\bfseries Holon theory: the four columns}\\[4pt]",
            r"{\large holon $\to$ modem: the modulation; modem $\to$ Einstein: the projection, exact, both ways; "
            r"Einstein $\to$ Newton: the slow limit, a series in $v$, one way}\end{center}", r"\vspace{8pt}",
            r"\begin{adjustbox}{width=\linewidth,center}\renewcommand{\arraystretch}{1.6}", r"\begin{tabular}{" + spec2 + "}",
            " & " + " & ".join(rf"\textbf{{{lab}}}" for _, lab in STAR_COLUMNS) + r"\\ \hline\hline"]
    for q, row in STAR.items():
        cells = [r"\cellcolor{open}" if row[k] is None else row[k][0] for k, _ in STAR_COLUMNS]
        out.append(q + " & " + " & ".join(cells) + r"\\ \hline")
    out += [r"\end{tabular}\end{adjustbox}", r"\par\vspace{10pt}",
            r"\noindent\large Every cell is a cell of the concept sheet and points at the test that holds it. "
            r"Grey: open, nothing in the package yet."]
    return fill("\n".join(head + out + [r"\end{document}"]) + "\n")
