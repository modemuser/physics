"""The cheat sheet of holon theory: concepts by layers (run 2452).

Rows are concepts (energy, momentum, ...), columns the layers: the holon (E8, the tick's two sides); the modem's four
stages (the waves, the projection, the screen, the lens); and four views of an observer (relativistic, quantum,
statistical, Newtonian). A cell is a formula with its source, one of
    check:<name>        a function in CHECKS below, run when the sheet is built and by tests/test_cheatsheet.py
    test:<file>::<fn>   a test of the suite (tests/<file>)
    fn:<module>.<name>  the package function that defines it
A cell that is None is open: nothing in the package yet. `render()` writes the landscape LaTeX.
"""
from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from typing import Callable

import numpy as np

COLUMNS: tuple[tuple[str, str, str], ...] = (
    ("holon", "the holon", "E8: the tick's two sides"),
    ("waves", "waves", "modulation: steady + clocks 2, 3, 5"),
    ("projection", "projection", "E9: counts to clock and ruler"),
    ("screen", "screen", "E12: the four null links"),
    ("lens", "lens", "the observer's depth y"),
    ("einstein", "relativistic", "Einstein"),
    ("quantum", "quantum", "Schr\\\"odinger, Dirac, Born, Bell"),
    ("statistical", "statistical", "Boltzmann, Shannon"),
    ("newton", "Newtonian", "Newton: the slow limit"),
)
GROUPS = (("the holon", 1), ("the modem", 4), ("the views", 4))

S = "check:"
T = "test:"
F = "fn:"

ROWS: dict[str, dict[str, tuple[str, str] | None]] = {
    "energy": {
        "holon": (r"$E=\sum_{\rm day}g_t^2=E_e+E_o$; $E=12-6Y^2+2C_2^{(3)}+6C_2^{(2)}$ (gauge bosons above)",
                  T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "waves": (r"$E=b_1+15b_2+10b_3+6b_5$, $b_d=|P_da|^2$: each clock by its turns a day", S + "energy_by_clocks"),
        "projection": (r"$B=E_e+E_o$", S + "hinge"),
        "screen": (r"$E(c)=\tfrac14\sum_jc_j$; a year's move $E\,(1,1,1,1)$",
                   T + "modem/test_recoil.py::test_owed_no_body_carries_momentum_over_the_year"),
        "lens": None,
        "einstein": (r"$E=m\cosh\varphi$", S + "einstein"),
        "quantum": (r"$E=\omega$, at rest $\omega=m$; slow: $i\partial_t\psi=-\nabla^2\psi/8\nu$",
                    T + "laws/test_laws.py::test_CRY_090_schroedinger_on_the_walk"),
        "statistical": (r"$p_i\propto2^{-E_i/\varepsilon}$ (Jaynes)",
                        T + "thermo/test_information.py::test_CRY_NEW_16_shannon_and_jaynes_maxent"),
        "newton": (r"$E=m+\tfrac12mv^2+O(v^4)$", S + "newton"),
    },
    "momentum": {
        "holon": (r"$p=E_e-E_o=-12\,Y\,T_3$", T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "waves": (r"$p=-f\,s_2/15$: the one cross term (steady $\times$ two)", S + "momentum_cross_term"),
        "projection": (r"$Bu=E_e-E_o$", S + "hinge"),
        "screen": (r"'$t$ mod 4': $\mathbf p=\tfrac{fs_2}{30}(1,-1,1,-1)$; default order: 0 a year",
                   T + "modem/test_recoil.py::test_through_the_modem_momentum_is_a_cross_term_of_two_clocks"),
        "lens": None,
        "einstein": (r"$p=m\sinh\varphi$", S + "einstein"),
        "quantum": (r"$p=k$; translations kept (Noether)", T + "laws/test_laws.py::test_CRY_093_noether_on_the_tick"),
        "statistical": None,
        "newton": (r"$p=mv+O(v^3)$; $m_a\Delta v_a=-m_b\Delta v_b$", S + "newton"),
    },
    "mass": {
        "holon": (r"$m^2=4E_eE_o$; families split by $\phi$: $34|39,\ 6\phi^2,\ 6/\phi^2$ ($d$, $L$); $e$ does not",
                  T + "modem/test_families_seesaw.py::test_the_families_split_by_the_golden_ratio"),
        "waves": (r"$m^2=E^2-p^2$ from $b_d$, $f$, $s_2$", S + "mass_from_waves"),
        "projection": (r"$m^2=B^2(1-u^2)=4B^2\alpha\omega$", S + "hinge"),
        "screen": (r"$m^2=(\sum c)^2-|c|^2$; a body two lights back to back: $3E_eE_o$",
                   T + "modem/test_seesaw.py::test_a_body_is_two_lights_back_to_back"),
        "lens": (r"field masses $D(y)=\sum_{d|30}\prod_{p|d}\mathrm{sech}^{2p}y\,D_d$: $y=0$ all, $y\to\infty$ steady",
                 T + "modem/test_modem.py::test_focus_limits"),
        "einstein": (r"$m^2=E^2-p^2$", S + "einstein"),
        "quantum": (r"Klein--Gordon shell; Dirac", T + "laws/test_laws.py::test_CRY_089_klein_gordon_mass_shell"),
        "statistical": None,
        "newton": (r"$m$; inertia $E_a\Delta u_a=-E_b\Delta u_b$",
                   T + "modem/test_seesaw.py::test_inertia_a_push_changes_the_lighter_ones_velocity_more"),
    },
    "velocity": {
        "holon": (r"the sides' ratio $E_e:E_o$; one tick swaps them",
                  T + "modem/test_seesaw.py::test_one_tick_turns_the_seesaw_over"),
        "waves": (r"$u=-f s_2/15E$", S + "momentum_cross_term"),
        "projection": (r"$u=\omega-\alpha=\tanh\varphi=\sin\theta$", S + "hinge"),
        "screen": (r"a boost rocks the seesaw, keeps $E_eE_o$",
                   T + "modem/test_seesaw.py::test_a_boost_rocks_the_seesaw_and_keeps_the_mass"),
        "lens": (r"depth $y=\tfrac12\ln(E_e/E_o)=\varphi$, $u=\tanh y$", S + "depth"),
        "einstein": (r"$v=\tanh\varphi$; $v_1\oplus v_2=\frac{v_1+v_2}{1+v_1v_2}$", S + "velocities"),
        "quantum": (r"light: $d\omega/dk=\tfrac12$ (half a cube side a step)", S + "walk"),
        "statistical": None,
        "newton": (r"$v_1+v_2$", S + "newton"),
    },
    "charge": {
        "holon": (r"$Y$, $T_3$, colour: the root's labels; $Q=T_3+Y$", S + "charge_labels"),
        "waves": (r"$f=\sum g_t=-6Y$ (steady wave), $s_2=\sum(-1)^tg_t=-30T_3$ (wave of two)", S + "charge_waves"),
        "projection": None,
        "screen": (r"$Y(-1,-1,-1,0)+T_3(1,1,1,-2)+$ colour", F + "modem.screen.charge_image"),
        "lens": None,
        "einstein": None,
        "quantum": (r"anomalies cancel", T + "laws/test_laws.py::test_CRY_109_anomaly_cancellation"),
        "statistical": None,
        "newton": None,
    },
    "time": {
        "holon": (r"the tick $W$, $W^{30}=1$: a day of 30 ticks", S + "tick_order"),
        "waves": (r"clocks of 2, 3, 5; a root's period the lcm of those it lights", S + "periods"),
        "projection": (r"$N=\alpha/\omega=e^{-2\varphi}$, $\psi^2=(2\omega)^2$", S + "hinge"),
        "screen": (r"tick $t$ onto link $\ell(t)$", F + "modem.links.link"),
        "lens": (r"$N=e^{-2y}$", S + "depth"),
        "einstein": (r"$d\tau=N\,dt$; $1+z=N_2/N_1$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"unitarity", T + "laws/test_laws.py::test_CRY_064_unitarity"),
        "statistical": (r"cold start $\dot\omega=c\,\alpha\omega$, $N=e^{-ct}$", F + "modem.dictionary.cold_start_clock"),
        "newton": (r"$N=1-M/\rho+O(M^2)$: the potential", S + "newton"),
    },
    "temperature": {
        "holon": None,
        "waves": None,
        "projection": (r"$1/T=\ln(\alpha/\omega)=-2\varphi$", S + "temperature"),
        "screen": None,
        "lens": None,
        "einstein": (r"Tolman; horizon $T=1/8\pi M$", T + "laws/test_laws.py::test_CRY_111_tolmans_law"),
        "quantum": (r"$\omega=1/(e^{1/T}+1)$ (Fermi)", S + "temperature"),
        "statistical": (r"$1/T=dH/d\omega$", T + "thermo/test_information.py::test_CRY_NEW_18_two_sides_stream_temperature_exact"),
        "newton": None,
    },
    "entropy": {
        "holon": (r"$W=\binom{B}{Q}$ ways to place $Q$ bits in $B$ ticks", S + "ways"),
        "waves": None,
        "projection": (r"largest at $\alpha=\omega$", S + "ways"),
        "screen": (r"phase bits of a fibre", F + "thermo.information.phase_bits"),
        "lens": None,
        "einstein": (r"horizon area $16\pi M^2$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"Born: Gleason on E8's 120 lines", T + "laws/test_laws.py::test_CRY_096_borns_rule_gleason_on_120_lines"),
        "statistical": (r"$H=-\sum p\log_2p$; heat $dE=\varepsilon\,dH$", F + "thermo.information.first_law"),
        "newton": None,
    },
    "light": {
        "holon": (r"opposites $a,-a$ meet: two lights back to back, $E=mc^2$",
                  T + "modem/test_light.py::test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back"),
        "waves": None,
        "projection": (r"$u=\pm1$: $1-u^2=0$ ($N\psi^2$ owed at $u=-1$)", S + "hinge"),
        "screen": (r"one link; parity $P(d)$ keeps time, negates momentum",
                   T + "modem/test_light.py::test_parity_keeps_time_and_negates_momentum"),
        "lens": (r"light mass $m=c(1-u^2)$ if a carrier lifts it", F + "modem.lens.light_mass"),
        "einstein": (r"$m=0$; bending $4M/b$", T + "laws/test_laws.py::test_CRY_086_light_bending"),
        "quantum": (r"a pair: $\cos2(a-b)$, CHSH $2\sqrt2$", T + "laws/test_laws.py::test_CRY_097_bells_value_two_sqrt_two"),
        "statistical": (r"horizon modes $\omega=1/(e^{2\pi E/\kappa}+1)$", F + "modem.dictionary.horizon_mode_share"),
        "newton": None,
    },
    "gravity": {
        "holon": None,
        "waves": None,
        "projection": (r"$u=M/2\rho$: $N=\frac{1-u}{1+u}$, $\psi^2=(1+u)^2$", F + "spacetime.gravity.clock"),
        "screen": None,
        "lens": None,
        "einstein": (r"Schwarzschild $N^2=1-2M/R$; perihelion", T + "laws/test_laws.py::test_CRY_188_schwarzschild_from_the_shares"),
        "quantum": None,
        "statistical": None,
        "newton": (r"$M/\rho^2$; weight $=$ inertia", T + "laws/test_laws.py::test_CRY_160_weight_equals_inertia"),
    },
}


# ------------------------------------------------------------------------------------------------- the checks
def _days():
    from physics import e8
    from physics.e8 import ROOTS, Root
    from physics.machine import tick
    W = np.array(tick.tick_matrix(), dtype=np.int64)
    row = np.array(e8.THETA, dtype=np.int64) @ np.array(e8.CARTAN, dtype=np.int64)
    out = []
    for a in ROOTS:
        v, g = np.array(a, dtype=np.int64), []
        for _ in range(30):
            v = W @ v
            g.append(int(row @ v))
        out.append((Root(a), g))
    return out


def _sides(a):
    from physics.machine import reflect
    return reflect.sides(a)


def energy_by_clocks() -> None:
    from physics.modem import modulation as M
    for a, g in _days():
        b = M.brightness(a)
        assert sum(x * x for x in g) == sum(_sides(a)) == b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]


def momentum_cross_term() -> None:
    for a, g in _days():
        e, o = _sides(a)
        f, s2 = sum(g), sum((-1) ** t * x for t, x in enumerate(g))
        assert e - o == Fraction(-f * s2, 15)


def mass_from_waves() -> None:
    from physics.modem import modulation as M
    for a, g in _days():
        e, o = _sides(a)
        b = M.brightness(a)
        f, s2 = sum(g), sum((-1) ** t * x for t, x in enumerate(g))
        E, p = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5], Fraction(-f * s2, 15)
        assert E * E - p * p == 4 * e * o


def charge_labels() -> None:
    from physics import particles as P
    for a, _ in _days():
        p = P.particle(a)
        assert p.charge == p.T3 + p.Y


def charge_waves() -> None:
    from physics import particles as P
    for a, g in _days():
        p = P.particle(a)
        assert sum(g) == -6 * p.Y
        assert sum((-1) ** t * x for t, x in enumerate(g)) == -30 * p.T3


def hinge() -> None:
    from physics.modem import projection as J
    for a, _ in _days():
        e, o = _sides(a)
        if e == 0 or o == 0:
            continue
        h = J.from_counts(o, e)
        assert h.B == e + o and h.B * h.u == e - o and h.B ** 2 * h.interval == 4 * e * o
        assert h.N == Fraction(o, e) and abs(h.N - math.exp(-2 * h.phi)) < 1e-12
        assert abs(math.tanh(h.phi) - h.u) < 1e-12 and abs(math.sin(h.theta) - h.u) < 1e-12
    assert J.interval(Fraction(1)) == 0 and J.from_counts(9, 0).u == -1 and 1 - J.from_counts(9, 0).u ** 2 == 0
    try:                                    # owed: the interval as N psi^2 is not defined at u = -1 (N = 2/0)
        J.interval(Fraction(-1))
        raise AssertionError("interval at u = -1 now defined: update the light cell")
    except ZeroDivisionError:
        pass


def depth() -> None:
    from physics import observer
    from physics.modem import projection as J
    h = J.from_counts(6, 9)
    y = observer.from_counts(6, 9).y
    assert abs(y - 0.5 * math.log(9 / 6)) < 1e-15 and abs(y - h.phi) < 1e-15
    assert abs(math.exp(-2 * y) - float(h.N)) < 1e-12 and abs(math.tanh(y) - float(h.u)) < 1e-12


def einstein() -> None:
    import sympy as sp
    e, o = sp.symbols("E_e E_o", positive=True)
    m, ph = 2 * sp.sqrt(e * o), sp.log(e / o) / 2
    assert sp.simplify((m * sp.cosh(ph)).rewrite(sp.exp) - (e + o)) == 0
    assert sp.simplify((m * sp.sinh(ph)).rewrite(sp.exp) - (e - o)) == 0
    assert sp.simplify((e + o) ** 2 - (e - o) ** 2 - m ** 2) == 0


def velocities() -> None:
    from physics.modem import dictionary as D, projection as J
    v1, v2 = Fraction(1, 2), Fraction(2, 5)
    assert J.clock(D.add_velocities(v1, v2)) == J.clock(v1) * J.clock(v2)


def newton() -> None:
    import sympy as sp
    m, v, M, r = sp.symbols("m v M rho", positive=True)
    v1, v2 = sp.symbols("v1 v2")
    g = 1 / sp.sqrt(1 - v ** 2)
    assert sp.simplify(sp.series(m * g, v, 0, 4).removeO() - (m + m * v ** 2 / 2)) == 0
    assert sp.simplify(sp.series(m * g * v, v, 0, 3).removeO() - m * v) == 0
    eps = sp.Symbol("eps")
    add = (eps * v1 + eps * v2) / (1 + eps ** 2 * v1 * v2)
    assert sp.simplify(sp.series(add, eps, 0, 2).removeO() - eps * (v1 + v2)) == 0
    from physics.spacetime import gravity
    assert gravity.clock(Fraction(1), Fraction(10 ** 6)) == Fraction(2 * 10 ** 6 - 1, 2 * 10 ** 6 + 1)
    N = (2 * r - M) / (2 * r + M)
    assert sp.simplify(sp.series(N, M, 0, 2).removeO() - (1 - M / r)) == 0


def walk() -> None:
    from physics.modem import dictionary as D
    assert abs(D.walk_omega(0.4, 0, 0, 0) - 0.4) < 1e-12
    k = 1e-3
    assert abs(D.walk_omega(0.0, k, 0, 0) / k - 0.5) < 1e-5


def tick_order() -> None:
    from physics.machine import tick
    W = np.array(tick.tick_matrix(), dtype=np.int64)
    P = np.eye(8, dtype=np.int64)
    for n in range(1, 31):
        P = P @ W
        assert (P == np.eye(8, dtype=np.int64)).all() == (n == 30)


def periods() -> None:
    from physics.modem import modulation as M
    c = Counter(M.period(a) for a, _ in _days())
    assert set(c) <= {1, 2, 3, 5, 6, 10, 15, 30} and max(c) == 30


def temperature() -> None:
    from physics.modem import dictionary as D, projection as J
    h = J.from_counts(6, 9)
    inv_T = D.inverse_temperature(h.alpha, h.omega)
    assert abs(inv_T + 2 * h.phi) < 1e-12 and abs(D.fermi_share(inv_T) - float(h.omega)) < 1e-12


def ways() -> None:
    from physics.modem import dictionary as D
    assert max(range(31), key=lambda q: D.ways(30, q)) == 15 and D.ways(15, 9) == 5005


CHECKS: dict[str, Callable[[], None]] = {f.__name__: f for f in (
    energy_by_clocks, momentum_cross_term, mass_from_waves, charge_labels, charge_waves, hinge, depth, einstein,
    velocities, newton, walk, tick_order, periods, temperature, ways)}


def run_checks() -> list[str]:
    used = {src[len(S):] for row in ROWS.values() for c in row.values() if c and (src := c[1]).startswith(S)}
    for name in sorted(used):
        CHECKS[name]()
    return sorted(used)


# ------------------------------------------------------------------------------------------------- rendering
def _tag(src: str) -> str:
    if src.startswith(S):
        return "checked here"
    if src.startswith(T):
        fn = src.split("::")[1]
        if fn.startswith("test_CRY_NEW_"):
            return "CRY-NEW-" + fn.split("_")[3]
        if fn.startswith("test_CRY_"):
            return "CRY-" + fn.split("_")[2]
        return src[len(T):].split("::")[0].split("/")[-1].removesuffix(".py").removeprefix("test_").replace("_", " ")
    return src[len(F):].split(".")[-1].replace("_", r"\_")


def render() -> str:
    cols = [c[0] for c in COLUMNS]
    w = "3.75cm"
    head = [r"\documentclass[9pt]{extarticle}", r"\usepackage[a3paper,landscape,margin=1.2cm]{geometry}",
            r"\usepackage{amsmath,amssymb,array,xcolor,colortbl}", r"\pagestyle{empty}",
            r"\definecolor{open}{gray}{0.88}\definecolor{src}{gray}{0.45}\definecolor{band}{rgb}{0.93,0.95,1}",
            r"\renewcommand{\arraystretch}{1.55}\setlength{\tabcolsep}{4pt}",
            r"\newcommand{\src}[1]{\newline{\color{src}\scriptsize #1}}",
            r"\begin{document}", r"\begin{center}{\LARGE\bfseries Holon theory: the cheat sheet}\\[4pt]",
            r"{\small concepts by layers: the holon (E8), the modem (E9 to E12) and four views of an observer}\end{center}",
            r"\vspace{2pt}\noindent\small",
            r"\begin{tabular}{>{\bfseries}p{1.95cm}|" + "|".join(f">{{\\raggedright\\arraybackslash}}p{{{w}}}" for _ in cols) + "}"]
    g = " & ".join(rf"\multicolumn{{{n}}}{{c|}}{{\cellcolor{{band}}\normalsize\bfseries {t}}}" for t, n in GROUPS)
    body = [r" & " + g + r"\\", " & " + " & ".join(rf"\textbf{{{c[1]}}}\newline{{\scriptsize {c[2]}}}" for c in COLUMNS) + r"\\ \hline\hline"]
    for concept, row in ROWS.items():
        cells = []
        for c in cols:
            x = row.get(c)
            cells.append(r"\cellcolor{open}{\color{src}$\cdot$}" if x is None else x[0] + r"\src{" + _tag(x[1]) + "}")
        body.append(concept + " & " + " & ".join(cells) + r"\\ \hline")
    foot = [r"\end{tabular}", r"\vspace{6pt}", "",
            r"\noindent\scriptsize $g_t$ the chronon's bit at tick $t$; $E_e,E_o$ the squared bits on even and odd ticks of a day; "
            r"$b_d=|P_da|^2$ its brightness on clock $d$; $f$ and $s_2$ the day's sum and alternating sum of $g_t$; "
            r"$\alpha,\omega$ the shares $E_o/B$, $E_e/B$; $u=\omega-\alpha$; $\varphi$ the rapidity; $N$ the clock, $\psi^2$ the ruler; "
            r"$c$ a move on the four links; $\phi$ the golden ratio. "
            r"Grey: open, nothing in the package yet. Under each formula its source: `checked here' (physics.cheatsheet, run when "
            r"the sheet is built), a record, a test, or the function that defines it.",
            r"\end{document}"]
    return "\n".join(head + body + foot) + "\n"
