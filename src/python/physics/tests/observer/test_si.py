"""The machine's axes and the standard view (run 2547): time, length, mass, temperature as the axes; the constants
as D4's roots; triality; Coulomb and Avogadro on the cube."""
from __future__ import annotations

from fractions import Fraction as F
import math
from math import sqrt

from physics.data import codata
from physics.observer import si as K


def test_the_base_units_are_time_length_mass_and_the_bit() -> None:
    """Target (run 2769, 16 Dec): the axes are (T, L, M, bit). k_B is the bit's axis itself (C_POWER 0), the
    kelvin an energy per bit (eps = k_B T ln 2): T^-2 L^2 M bit^-1. Over them c = L/T, hbar/c = L M, G/c^2 = L/M,
    k_B = bit: determinant 2 and Gram determinant 4 as before, all of the 2 in c, hbar, G over (T, L, M); the lattice
    is D3 + Z (12 roots, the bit of length one), not D4."""
    assert K.AXES == ("T", "L", "M", "bit")
    assert [K.root(n) for n in K.CONSTANTS] == [(-1, 1, 0, 0), (0, 1, 1, 0), (0, 1, -1, 0), (0, 0, 0, 1)]
    assert K.over_axes(K.SI["k_B"]) == (0, 0, 0, 1) and K.over_axes((0, 0, 0, 1, 0, 0, 0)) == (-2, 2, 1, -1)
    assert K.determinant() == 2 and K.gram_determinant() == 4
    assert len(K.lattice_roots()) == 12 and all(r[3] == 0 for r in K.lattice_roots())
    assert K.to_standard("bit") == {"k_B": 1}
    assert abs(K.in_si("bit") / (K.value("k_B") * math.log(2.0)) - 1) < 1e-15


def test_the_sis_frame_the_four_constants_are_a_basis_of_d4() -> None:
    """In the SI's frame (T, L, M, K), the kelvin a base unit: c = L/T, hbar/c = L M, G/c^2 = L/M, k_B/c^2 = M/K, each a
    root e_i +- e_j; determinant -2, Gram determinant 4 (D4's)."""
    f = K.SI_AXES
    assert [K.root(n, f) for n in K.CONSTANTS] == [(-1, 1, 0, 0), (0, 1, 1, 0), (0, 1, -1, 0), (0, 0, 1, -1)]
    assert K.determinant(f) == -2 and K.gram_determinant(f) == 4
    assert len(K.lattice_roots(f)) == 24


def test_the_tick_is_our_planck_time_and_needs_no_setting() -> None:
    """Our own Planck units are the hypercube's: duration, distance, mass and temperature each one, unitless; the tick is
    one on the time axis. Rotated into the standard view it is humanity's Planck time, so how long a tick lasts is not
    a Setting: tick_seconds() is the time axis in the standard view, CODATA's Planck time within its uncertainty."""
    from physics import config
    assert "tick_seconds" not in config.SETTINGS, "a tick's length would be a put-in; it is the time axis"
    t = K.tick_seconds()
    t_p, dt_p, _ = codata.value("Planck time")
    assert t == K.in_si("T") and abs(t - t_p) <= dt_p, (t, t_p)


def test_triality_three_classes_of_eight() -> None:
    """In the SI's frame, D4's dual has three classes of eight shortest vectors: the axes +-e_i and the corners
    (+-1/2)^4 with an even and an odd number of minus signs; a map of order three keeps D4 and carries each class to
    the next. Over the bit the lattice is D3 + Z and the corners are not in its dual: triality is the SI's frame's."""
    assert not K.in_dual((F(1, 2),) * 4)
    classes = K.shortest_classes()
    assert sorted(len(c) for c in classes.values()) == [8, 8, 8]
    t = K.triality()
    assert K.order(t) == 3 and K.keeps_roots(t)
    assert K.carry(t, classes["axes"]) == classes["even corners"]
    assert K.carry(t, classes["even corners"]) == classes["odd corners"]
    assert K.carry(t, classes["odd corners"]) == classes["axes"]


def test_over_the_bit_the_duals_shortest_are_the_eight_corners_of_d3s_cube_and_the_bit_is_in_the_lattice() -> None:
    """Target (D3 + Z, run 2769): the dual of D3 + Z is D3's dual + Z; its shortest vectors are the eight corners
    (+-1/2)^3 over (T, L, M), squared length 3/4, one class of eight with no triality; the axes T, L, M are in the dual
    only (each a Planck unit with its square root), the bit's axis is in the lattice itself (k_B, no square root). In the
    SI's frame the shortest are D4's dual's 24, the three classes of triality."""
    h = F(1, 2)
    corners = {(a, b, c, F(0)) for a in (h, -h) for b in (h, -h) for c in (h, -h)}
    assert K.dual_shortest() == corners
    assert K.dual_shortest(K.SI_AXES) == set().union(*K.shortest_classes().values())
    unit = lambda i, s: tuple(s * int(i == j) for j in range(4))
    assert [K.in_lattice(unit(i, s)) for i in range(4) for s in (1, -1)] == [False] * 6 + [True] * 2
    assert all(K.in_dual(unit(i, s)) for i in range(4) for s in (1, -1))
    assert not any(K.in_lattice(unit(i, 1), K.SI_AXES) for i in range(4))
    assert all(K.in_lattice(r) for r in K.lattice_roots())


def test_coulomb_alpha_is_the_one_pure_number_charge_brings() -> None:
    """With current a fifth unit and e, eps_0 two more constants, the only new pure number is e^2/(eps_0 hbar c);
    with CODATA's values e^2/(4 pi eps_0 hbar c) is CODATA's alpha. Charge squared sits on hbar's root (Coulomb at the
    hbar corner, alpha in between); charge itself is half a root, in D4's dual for no power of c."""
    assert K.pure_numbers(("c", "hbar", "G", "k_B", "e", "eps_0")) == [{"c": -1, "hbar": -1, "e": 2, "eps_0": -1}]
    e, eps0 = codata.value("elementary charge")[0], codata.value("vacuum electric permittivity")[0]
    (a, da, _), hbar, c = codata.value("fine-structure constant"), K.value("hbar"), K.value("c")
    assert abs(e ** 2 / (4 * math.pi * eps0 * hbar * c) - a) < 3 * da     # the paper's pi
    assert K.charge_squared_root() == K.root("hbar")
    assert not any(K.in_dual(K.charge_times_c(F(j, 2))) for j in range(-12, 13))


def test_avogadro_is_a_given_count() -> None:
    """The mole is a count: N_A and amount of substance come together, so no new pure number; N_A k_B = R and
    N_A m_u = M_u (CODATA)."""
    assert K.pure_numbers(("c", "hbar", "G", "k_B", "N_A")) == []
    n_a, k_b, (r, _, _) = codata.value("Avogadro constant")[0], codata.value("Boltzmann constant")[0], \
        codata.value("molar gas constant")
    assert abs(n_a * k_b / r - 1) < 1e-9
    m_u, (mm, dmm, _) = codata.value("atomic mass constant")[0], codata.value("molar mass constant")
    assert abs(n_a * m_u - mm) < 3 * dmm


def test_the_seven_defining_constants_of_the_si_each_have_a_place() -> None:
    """c, h on the cube as roots, k_B the bit's axis (one bit is k_B ln 2), e through alpha; N_A and K_cd each bring their own unit and no pure number (a
    count, the eye); Delta nu_Cs brings no unit and one pure number: one atom's property, fixed by the masses and
    alpha, which the cube does not hold."""
    assert set(K.SI_DEFINING) == {"Delta_nu_Cs", "c", "h", "e", "k_B", "N_A", "K_cd"}
    assert K.pure_numbers(("c", "hbar", "G", "k_B", "N_A", "K_cd")) == []
    assert len(K.pure_numbers(("c", "hbar", "G", "k_B", "Delta_nu_Cs"))) == 1
    assert {K.SI_DEFINING[n] for n in ("c", "h")} == {"root"} and K.SI_DEFINING["k_B"] == "the bit"
    assert K.SI_DEFINING["N_A"] == "count" and K.SI_DEFINING["K_cd"] == "observer"
    assert K.SI_DEFINING["e"] == "alpha" and K.SI_DEFINING["Delta_nu_Cs"] == "in between: masses and alpha"


def test_the_electrical_standards_sit_where_charge_puts_them() -> None:
    """von Klitzing R_K = h/e^2 = mu_0 c/(2 alpha) (on hbar's root, alpha in between); Josephson K_J = 2e/h (charge to
    the first power, half a root); Faraday F = N_A e (a count of charges); R_K K_J^2 = 4/h."""
    v = lambda q: codata.value(q)[0]
    h, e, c = v("Planck constant"), v("elementary charge"), K.value("c")
    (a, da, _), (mu0, dmu0, _) = codata.value("fine-structure constant"), codata.value("vacuum mag. permeability")
    r_k, k_j = v("von Klitzing constant"), v("Josephson constant")
    assert abs(h / e ** 2 / r_k - 1) < 1e-9 and abs(2 * e / h / k_j - 1) < 1e-9
    assert abs(mu0 * c / (2 * a) / r_k - 1) < 3 * (da / a + dmu0 / mu0)
    assert abs(v("Avogadro constant") * e / v("Faraday constant") - 1) < 1e-9
    assert abs(r_k * k_j ** 2 * h / 4 - 1) < 1e-9


def test_the_derived_units_over_the_axes_charge_from_coulomb() -> None:
    """The machine's units are the four axes; current comes from Coulomb (charge^2 = 4 pi alpha hbar c in Gaussian
    form, so a charge is half a root and carries alpha^(1/2)). Mechanical units are whole over the axes; an
    electrical unit is whole exactly when charge enters squared (ohm, farad, henry, siemens), half when it enters once
    (coulomb, ampere, volt, tesla, weber). The mole and the candela are not axes (a count, the eye); Celsius is the
    kelvin moved by an offset the observer chose."""
    whole = {u for u, (v, a) in K.derived().items() if all(x.denominator == 1 for x in v)}
    assert {"Hz", "N", "Pa", "J", "W"} <= whole
    assert {"ohm", "F", "H", "S"} <= whole and not {"C", "A", "V", "T", "Wb"} & whole
    assert K.derived()["ohm"] == ((1, -1, 0, 0), -1)          # resistance = 1/(alpha c): T/L over the axes, alpha^-1
    assert K.derived()["Hz"] == ((-1, 0, 0, 0), 0)
    assert set(K.NOT_AXES) == {"mol", "cd", "degC"}


def test_the_named_units_are_codatas() -> None:
    """The named units, built from CODATA's SI values and the exact defining constants, give back the conversions
    CODATA lists: the Hartree and Rydberg energies in eV, hbar c in MeV fm, one per centimetre (h c) in eV, the atomic
    mass constant and the electron's mass in MeV, the Bohr radius in metres. A CODATA row printed cut off ("...") is
    met to its printed digits; a measured row to well inside its uncertainty. The Rydberg energy is half the Hartree."""
    def row(q):
        v, u, _ = codata.value(q)
        return v, max(u / v, 1e-9 if "..." in codata.table()[q]["value_text"] else 1e-13)
    for (x, a, b), q in (((1, "E_h", "eV"), "Hartree energy in eV"),
                         ((1, "Ry", "eV"), "Rydberg constant times hc in eV"),
                         ((1, "a_0", "m"), "Bohr radius"),
                         ((0.01, "cm^-1", "eV"), "inverse meter-electron volt relationship")):
        v, tol = row(q)
        assert abs(K.convert(x, a, b) / v - 1) < 2 * tol, (a, b, K.convert(x, a, b), v)
    for m, q in (("u", "atomic mass constant energy equivalent in MeV"),
                 ("m_e", "electron mass energy equivalent in MeV")):           # a mass is an energy through c^2
        v, tol = row(q)
        assert abs(K.from_si(K.to_si(1, m) * K.value("c") ** 2, "MeV") / v - 1) < 2 * tol, m
    v, tol = row("reduced Planck constant times c in MeV fm")
    assert abs(K.hbar_c("MeV", "fm") / v - 1) < tol
    assert abs(K.hbar_c("eV", "angstrom") / K.hbar_c("MeV", "fm") / 1e1 - 1) < 1e-14       # 1e6 eV x 1e-5 A
    assert abs(2 * K.to_si(1, "Ry") / K.to_si(1, "E_h") - 1) < 1e-12
    assert K.to_si(1, "julian_year") == 365.25 * 86400 and K.from_si(K.to_si(2.5, "GeV"), "GeV") == 2.5
    assert abs(K.convert(1, "angstrom", "fm") - 1e5) < 1e-9


def test_convert_refuses_units_of_different_axes() -> None:
    """A conversion is a pure number only between units over the same axes: MeV to fm, the year to the electron's
    mass and hbar c with its arguments swapped are refused."""
    for a, b in (("MeV", "fm"), ("julian_year", "m_e"), ("a_0", "E_h"), ("u", "cm^-1")):
        try:
            K.convert(1, a, b)
        except ValueError:
            continue
        raise AssertionError((a, b))
    try:
        K.hbar_c("fm", "MeV")
    except ValueError:
        pass
    else:
        raise AssertionError("hbar_c took a length for an energy")


def test_every_named_energy_is_over_the_joules_axes() -> None:
    """Every named energy (eV and its multiples, the Hartree and Rydberg energies, the wavenumber read as h c / lambda)
    has the joule's vector over the axes, T^-2 L^2 M; the lengths, masses and the year have L, M and T."""
    joule = K.derived()["J"][0]
    units = K.named_units()
    assert {u for u, (_, v) in units.items() if v == joule} == {"J", "eV", "keV", "MeV", "GeV", "TeV", "E_h", "Ry",
                                                               "cm^-1"}
    assert {u for u, (_, v) in units.items() if v == (0, 1, 0, 0)} == {"m", "fm", "angstrom", "a_0", "AU", "pc", "Mpc"}
    assert {u for u, (_, v) in units.items() if v == (0, 0, 1, 0)} == {"kg", "u", "m_e"}
    assert {u for u, (_, v) in units.items() if v == (1, 0, 0, 0)} == {"s", "julian_year"}


def test_the_pure_part_is_on_the_math_side_and_the_definitions_are_exact() -> None:
    """physics.math.units (the axes, the roots, triality, the derived units, the exact definitions) stands on the math
    side, which every side may read; the measured-data modules take their prefixes and lengths from it."""
    from physics import sides
    from physics.math import units
    from physics.data import pdg
    from physics.data import planck
    assert sides.side("physics.math.units") == "math" and sides.side("physics.observer.si") == "application"
    assert pdg.TO_MEV == {"eV": 1e-6, "keV": 1e-3, "MeV": 1.0, "GeV": 1e3, "TeV": 1e6}
    assert planck.AU == units.AU_M == 149597870700.0 and planck.mpc() == units.mpc_m()
    assert K.convert(1, "Mpc", "pc") == 1e6 and K.convert(1, "julian_year", "s") == 365.25 * 86400
    assert K.root("hbar") == units.root("hbar")


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
