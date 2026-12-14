"""The cheat sheet of holon theory: concepts by layers (run 2452).

Rows are concepts (energy, momentum, ...), columns the layers: the holon (E8, the tick's two sides); the modem's four
stages (the waves, the projection, the screen, the lens); and four views of an observer (relativistic, quantum,
statistical, Newtonian). A cell is a formula with its source, one of
    test:<file>::<fn>   a test of the suite (tests/<file>): the law as a test
    fn:<module>.<name>  the package function that defines it
The sheet holds no physics: every fact lives in its module and its test (tests/test_cheatsheet.py resolves them).
A cell that is None is open: nothing in the package yet. `render()` writes the landscape LaTeX.
"""
from __future__ import annotations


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

T = "test:"
F = "fn:"

ROWS: dict[str, dict[str, tuple[str, str] | None]] = {
    "energy": {
        "holon": (r"$E=\sum_{\rm day}g_t^2=E_e+E_o$; $E=12-6Y^2+2C_2^{(3)}+6C_2^{(2)}$ (gauge bosons above)",
                  T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "waves": (r"$E=b_1+15b_2+10b_3+6b_5$, $b_d=|P_da|^2$: each clock by its turns a day", T + "modem/test_light.py::test_energy_is_the_squared_bits_c_even_with_each_clock_weighted_by_its_turns"),
        "projection": (r"$B=E_e+E_o$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"$E(c)=\tfrac14\sum_jc_j$; a year's move $E\,(1,1,1,1)$",
                   T + "modem/test_recoil.py::test_owed_no_body_carries_momentum_over_the_year"),
        "lens": None,
        "einstein": (r"$E=m\cosh\varphi$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"$E=\omega$, at rest $\omega=m$; slow: $i\partial_t\psi=-\nabla^2\psi/8\nu$",
                    T + "laws/test_laws.py::test_CRY_090_schroedinger_on_the_walk"),
        "statistical": (r"$p_i\propto2^{-E_i/\varepsilon}$ (Jaynes)",
                        T + "thermo/test_information.py::test_CRY_NEW_16_shannon_and_jaynes_maxent"),
        "newton": (r"$E=m+\tfrac12mv^2+O(v^4)$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "momentum": {
        "holon": (r"$p=E_e-E_o=-12\,Y\,T_3$", T + "modem/test_seesaw.py::test_the_seesaw_is_the_particles_quantum_numbers"),
        "waves": (r"$p=f\,s_2/15=-12\,Y\,T_3$: the cross term of the two charges", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$Bu=E_e-E_o$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"'$t$ mod 4': $\mathbf p\propto f s_2\,(1,-1,1,-1)$; default order: 0 a year",
                   T + "modem/test_recoil.py::test_through_the_modem_momentum_is_a_cross_term_of_two_clocks"),
        "lens": (r"$p=E\tanh y=m\sinh y$; lens boost $p_\parallel'=p_\parallel\cosh y+E_\parallel\sinh y$",
                 T + "modem/test_momentum_lens.py::test_CRY_NEW_266_momentum_at_the_lens"),
        "einstein": (r"$p=m\sinh\varphi$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"$p=k$; translations kept (Noether)", T + "laws/test_laws.py::test_CRY_093_noether_on_the_tick"),
        "statistical": (r"$P(p)\propto e^{-p^2/2mT}$, $\langle p\rangle=0$, $\langle p^2\rangle=mT$ (E8: $\langle p\rangle=0$)",
                        T + "thermo/test_kinematics_stat.py::test_CRY_NEW_267_momentum_statistical"),
        "newton": (r"$p=mv+O(v^3)$; $m_a\Delta v_a=-m_b\Delta v_b$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "mass": {
        "holon": (r"$m^2=4E_eE_o$; families split by $\phi$: $34|39,\ 6\phi^2,\ 6/\phi^2$ ($d$, $L$); $e$ does not",
                  T + "modem/test_families_seesaw.py::test_the_families_split_by_the_golden_ratio"),
        "waves": (r"$m^2=E^2-p^2$ from $b_d$, $f$, $s_2$", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$m^2=B^2(1-u^2)=4B^2\alpha\omega$", T + "modem/test_seesaw.py::test_energy_momentum_and_mass_in_one_place_the_modems_projection"),
        "screen": (r"$m^2=(\sum c)^2-|c|^2$; a body two lights back to back: $3E_eE_o$",
                   T + "modem/test_seesaw.py::test_a_body_is_two_lights_back_to_back"),
        "lens": (r"field masses $D(y)=\sum_{d|30}\prod_{p|d}\mathrm{sech}^{2p}y\,D_d$: $y=0$ all, $y\to\infty$ steady",
                 T + "modem/test_modem.py::test_focus_limits"),
        "einstein": (r"$m^2=E^2-p^2$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"Klein--Gordon shell; Dirac", T + "laws/test_laws.py::test_CRY_089_klein_gordon_mass_shell"),
        "statistical": (r"$(m/B)^2=4\alpha\omega=\mathrm{Var}(\pm 1)$; slow $\langle E\rangle=m+\tfrac12 T$, $m=\langle p^2\rangle/T$",
                        T + "thermo/test_kinematics_stat.py::test_CRY_NEW_268_mass_statistical"),
        "newton": (r"$m$; inertia $E_a\Delta u_a=-E_b\Delta u_b$",
                   T + "modem/test_seesaw.py::test_inertia_a_push_changes_the_lighter_ones_velocity_more"),
    },
    "velocity": {
        "holon": (r"the sides' ratio $E_e:E_o$; one tick swaps them",
                  T + "modem/test_seesaw.py::test_one_tick_turns_the_seesaw_over"),
        "waves": (r"$u=f s_2/15E$", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": (r"$u=\omega-\alpha=\tanh\varphi=\sin\theta$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"a boost rocks the seesaw, keeps $E_eE_o$",
                   T + "modem/test_seesaw.py::test_a_boost_rocks_the_seesaw_and_keeps_the_mass"),
        "lens": (r"depth $y=\tfrac12\ln(E_e/E_o)=\varphi$, $u=\tanh y$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "einstein": (r"$v=\tanh\varphi$; $v_1\oplus v_2=\frac{v_1+v_2}{1+v_1v_2}$", T + "modem/test_views.py::test_einstein_from_the_two_sides"),
        "quantum": (r"light: $d\omega/dk=\tfrac12$ (half a cube side a step)", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"stream $\mathrm{Var}(\hat u)=\frac{1-u^2}{B}$; slow $P(v)\propto e^{-mv^2/2T}$, $\langle v^2\rangle=T/m$",
                        T + "thermo/test_kinematics_stat.py::test_CRY_NEW_269_velocity_statistical"),
        "newton": (r"$v_1+v_2$", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "charge": {
        "holon": (r"$Y$, $T_3$, colour: the root's labels; $Q=T_3+Y$", T + "test_textbook_labels.py::test_charge_is_weak_isospin_plus_hypercharge"),
        "waves": (r"$f=\sum g_t=-6Y$ (steady wave), $s_2=\sum(-1)^tg_t=30T_3$ (wave of two)", T + "modem/test_seesaw.py::test_the_charges_are_the_day_sums_and_momentum_their_cross_term"),
        "projection": None,
        "screen": (r"$Y(-1,-1,-1,0)+T_3(1,1,1,-2)+$ colour", F + "modem.screen.charge_image"),
        "lens": None,
        "einstein": None,
        "quantum": (r"anomalies cancel", T + "laws/test_laws.py::test_CRY_109_anomaly_cancellation"),
        "statistical": None,
        "newton": None,
    },
    "time": {
        "holon": (r"the tick $W$, $W^{30}=1$: a day of 30 ticks", T + "laws/test_laws.py::test_CRY_080_recurrence_E8_returns_E9_does_not"),
        "waves": (r"clocks of 2, 3, 5; a root's period the lcm of those it lights", T + "modem/test_modem.py::test_period_is_ring_length"),
        "projection": (r"$N=\alpha/\omega=e^{-2\varphi}$, $\psi^2=(2\omega)^2$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"tick $t$ onto link $\ell(t)$", F + "modem.links.link"),
        "lens": (r"$N=e^{-2y}$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "einstein": (r"$d\tau=N\,dt$; $1+z=N_2/N_1$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"unitarity", T + "laws/test_laws.py::test_CRY_064_unitarity"),
        "statistical": (r"cold start $\dot\omega=c\,\alpha\omega$, $N=e^{-ct}$", F + "modem.dictionary.cold_start_clock"),
        "newton": (r"$N=1-M/\rho+O(M^2)$: the potential", T + "modem/test_views.py::test_newton_is_the_slow_limit"),
    },
    "temperature": {
        "holon": (r"$1/T=\ln(E_o/E_e)$ (0 on 128 at rest); tick $\ln(E_0/Q)$ (E8: $\ln\tfrac{21}{19}$)",
                  T + "thermo/test_temperature.py::test_CRY_NEW_260_temperature_in_the_holon_and_waves"),
        "waves": (r"$1/T=\ln\frac{15E-fs_2}{15E+fs_2}$ (steady $\times$ two)",
                  T + "thermo/test_temperature.py::test_CRY_NEW_260_temperature_in_the_holon_and_waves"),
        "projection": (r"$1/T=\ln(\alpha/\omega)=-2\varphi$", T + "modem/test_views.py::test_the_projection_reads_the_sides_as_clock_ruler_and_depth"),
        "screen": (r"'$t$ mod 4': $1/T=\ln\frac{c_0+c_2}{c_1+c_3}$; default order: 0 a year",
                   T + "thermo/test_temperature.py::test_CRY_NEW_261_temperature_on_the_screen_and_lens"),
        "lens": (r"$1/T=-2y$; Tolman $T_{\rm loc}=T_\infty e^{2y}$",
                 T + "thermo/test_temperature.py::test_CRY_NEW_261_temperature_on_the_screen_and_lens"),
        "einstein": (r"Tolman; horizon $T=1/8\pi M$", T + "laws/test_laws.py::test_CRY_111_tolmans_law"),
        "quantum": (r"$\omega=1/(e^{1/T}+1)$ (Fermi)", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "statistical": (r"$1/T=dH/d\omega$", T + "thermo/test_information.py::test_CRY_NEW_18_two_sides_stream_temperature_exact"),
        "newton": (r"$1/T=-2u+O(u^3)$; Tolman $T=T_\infty(1+M/\rho+O(M^2))$",
                   T + "thermo/test_temperature.py::test_CRY_NEW_270_temperature_newtonian"),
    },
    "entropy": {
        "holon": (r"$W=\binom{B}{Q}$ ways to place $Q$ bits in $B$ ticks", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "waves": (r"$h(\tfrac{1+u}{2})$ (max $\ln 2$ at $fs_2=0$); clock $-\sum\tfrac{b_d}{2}\log_2\tfrac{b_d}{2}$ (0 on 28 pure)",
                  T + "thermo/test_entropy.py::test_CRY_NEW_262_entropy_in_the_waves_and_lens"),
        "projection": (r"largest at $\alpha=\omega$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "screen": (r"phase bits of a fibre", F + "thermo.information.phase_bits"),
        "lens": (r"$h(y)=\ln(2\cosh y)-y\tanh y$; $dh/dy=-y\,\mathrm{sech}^2y$, $dh/d\omega=-2y$",
                 T + "thermo/test_entropy.py::test_CRY_NEW_262_entropy_in_the_waves_and_lens"),
        "einstein": (r"horizon area $16\pi M^2$", T + "test_paper.py::test_dictionary_redshift_velocity_heat_walk_bell"),
        "quantum": (r"Born: Gleason on E8's 120 lines", T + "laws/test_laws.py::test_CRY_096_borns_rule_gleason_on_120_lines"),
        "statistical": (r"$H=-\sum p\log_2p$; heat $dE=\varepsilon\,dH$", F + "thermo.information.first_law"),
        "newton": (r"$h(u)=\ln 2-\tfrac12 u^2+O(u^4)$; $dE=T\,dS$",
                   T + "thermo/test_entropy.py::test_CRY_NEW_271_entropy_newtonian"),
    },
    "light": {
        "holon": (r"opposites $a,-a$ meet: two lights back to back, $E=mc^2$",
                  T + "modem/test_light.py::test_e_equals_m_c_squared_opposites_radiate_two_lights_back_to_back"),
        "waves": None,
        "projection": (r"$u=\pm1$: $1-u^2=0$ ($N\psi^2$ owed at $u=-1$)", T + "modem/test_views.py::test_owed_the_interval_of_a_light_running_back"),
        "screen": (r"one link; parity $P(d)$ keeps time, negates momentum",
                   T + "modem/test_light.py::test_parity_keeps_time_and_negates_momentum"),
        "lens": (r"light mass $m=c(1-u^2)$ if a carrier lifts it", F + "modem.lens.light_mass"),
        "einstein": (r"$m=0$; bending $4M/b$", T + "laws/test_laws.py::test_CRY_086_light_bending"),
        "quantum": (r"a pair: $\cos2(a-b)$, CHSH $2\sqrt2$", T + "laws/test_laws.py::test_CRY_097_bells_value_two_sqrt_two"),
        "statistical": (r"horizon modes $\omega=1/(e^{2\pi E/\kappa}+1)$", F + "modem.dictionary.horizon_mode_share"),
        "newton": (r"clock $n=1/N=1+M/\rho+O(M^2)$: bending $2M/b$ (half of $4M/b$)",
                   T + "spacetime/test_gravity.py::test_CRY_NEW_272_light_newtonian"),
    },
    "gravity": {
        "holon": None,
        "waves": None,
        "projection": (r"$u=M/2\rho$: $N=\frac{1-u}{1+u}$, $\psi^2=(1+u)^2$", F + "spacetime.gravity.clock"),
        "screen": (r"$u=\tfrac{M}{2}G(x)$, $(1-P)G=\tfrac{\pi}{2}\delta_0$ ($G\to 1/r$ on four links)",
                   T + "spacetime/test_gravity.py::test_CRY_NEW_263_gravity_on_the_four_link_screen"),
        "lens": (r"$y=\operatorname{artanh}\tfrac{M}{2\rho}=-\tfrac12\ln N$; $w_d\to 0$ ($d>1$) at $\rho\to\tfrac{M}{2}$",
                 T + "spacetime/test_gravity.py::test_CRY_NEW_264_gravity_at_the_lens"),
        "einstein": (r"Schwarzschild $N^2=1-2M/R$; perihelion", T + "laws/test_laws.py::test_CRY_188_schwarzschild_from_the_shares"),
        "quantum": (r"walk fall $(v/c)^2=1-\frac{\sin^2 m}{\sin^2(mN_0/N)}\to 1-(\tfrac{N}{N_0})^2$; turns at $\tfrac{m}{\pi-m}$",
                    T + "spacetime/test_gravity.py::test_CRY_NEW_273_gravity_quantum_walk_fall"),
        "statistical": (r"$dM=T_H\,dS\Rightarrow S=4\pi M^2=A/4$; Tolman $TN=T_\infty$",
                        T + "spacetime/test_gravity.py::test_CRY_NEW_274_gravity_statistical_horizon"),
        "newton": (r"$M/\rho^2$; weight $=$ inertia", T + "laws/test_laws.py::test_CRY_160_weight_equals_inertia"),
    },
}


# ------------------------------------------------------------------------------------------------- rendering
def _tag(src: str) -> str:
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
            r"Grey: open, nothing in the package yet. Under each formula its source: the record whose test holds it, the test file, "
            r"or the function that defines it.",
            r"\end{document}"]
    return "\n".join(head + body + foot) + "\n"
