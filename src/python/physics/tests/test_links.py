"""The machine's links and the standard view (run 2547): time, length, mass, temperature as the links; the constants
as D4's roots; triality; Coulomb and Avogadro on the cube."""
from __future__ import annotations

from fractions import Fraction as F
from math import pi, sqrt

from physics import codata
from physics import links as K


def test_time_restored_the_four_constants_are_a_basis_of_d4() -> None:
    """Over (T, L, M, Theta): c = L/T, hbar/c = L M, G/c^2 = L/M, k_B/c^2 = M/Theta, each a root e_i +- e_j;
    determinant 2, Gram determinant 4 (D4's)."""
    assert [K.root(n) for n in K.CONSTANTS] == [(-1, 1, 0, 0), (0, 1, 1, 0), (0, 1, -1, 0), (0, 0, 1, -1)]
    assert K.determinant() == -2 and K.gram_determinant() == 4
    assert len(K.lattice_roots()) == 24


def test_the_links_rotated_into_the_standard_view_are_the_planck_units() -> None:
    """A link is a half sum of constants: L = sqrt(hbar G / c^3), T = sqrt(hbar G / c^5), M = sqrt(hbar c / G),
    Theta = sqrt(hbar c^5 / G) / k_B."""
    h = F(1, 2)
    assert K.to_standard("L") == {"hbar": h, "G": h, "c": F(-3, 2)}
    assert K.to_standard("T") == {"hbar": h, "G": h, "c": F(-5, 2)}
    assert K.to_standard("M") == {"hbar": h, "G": -h, "c": h}
    assert K.to_standard("Theta") == {"hbar": h, "G": -h, "c": F(5, 2), "k_B": -1}
    l_p = K.in_si("L")
    hbar, G, c = (K.value(n) for n in ("hbar", "G", "c"))
    assert abs(l_p / sqrt(hbar * G / c ** 3) - 1) < 1e-12 and 1e-35 < l_p < 2e-35


def test_triality_three_classes_of_eight() -> None:
    """D4's dual has three classes of eight shortest vectors: the links +-e_i and the half links with an even and an
    odd number of minus signs; a map of order three keeps D4 and carries each class to the next."""
    classes = K.shortest_classes()
    assert sorted(len(c) for c in classes.values()) == [8, 8, 8]
    t = K.triality()
    assert K.order(t) == 3 and K.keeps_roots(t)
    assert K.carry(t, classes["links"]) == classes["even halves"]
    assert K.carry(t, classes["even halves"]) == classes["odd halves"]
    assert K.carry(t, classes["odd halves"]) == classes["links"]


def test_coulomb_alpha_is_the_one_pure_number_charge_brings() -> None:
    """With current a fifth unit and e, eps_0 two more constants, the only new pure number is e^2/(eps_0 hbar c);
    with CODATA's values e^2/(4 pi eps_0 hbar c) is CODATA's alpha. Charge squared sits on hbar's root (Coulomb at the
    hbar corner, alpha in between); charge itself is half a root, in D4's dual for no power of c."""
    assert K.pure_numbers(("c", "hbar", "G", "k_B", "e", "eps_0")) == [{"c": -1, "hbar": -1, "e": 2, "eps_0": -1}]
    e, eps0 = codata.value("elementary charge")[0], codata.value("vacuum electric permittivity")[0]
    (a, da, _), hbar, c = codata.value("fine-structure constant"), K.value("hbar"), K.value("c")
    assert abs(e ** 2 / (4 * pi * eps0 * hbar * c) - a) < 3 * da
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
    """c, h, k_B on the cube as roots, e through alpha; N_A and K_cd each bring their own unit and no pure number (a
    count, the eye); Delta nu_Cs brings no unit and one pure number: one atom's property, fixed by the masses and
    alpha, which the cube does not hold."""
    assert set(K.SI_DEFINING) == {"Delta_nu_Cs", "c", "h", "e", "k_B", "N_A", "K_cd"}
    assert K.pure_numbers(("c", "hbar", "G", "k_B", "N_A", "K_cd")) == []
    assert len(K.pure_numbers(("c", "hbar", "G", "k_B", "Delta_nu_Cs"))) == 1
    assert {K.SI_DEFINING[n] for n in ("c", "h", "k_B")} == {"root"}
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


def test_the_derived_units_over_the_links_charge_from_coulomb() -> None:
    """The machine's units are the four links; current comes from Coulomb (charge^2 = 4 pi alpha hbar c in Gaussian
    form, so a charge is half a root and carries alpha^(1/2)). Mechanical units are whole over the links; an
    electrical unit is whole exactly when charge enters squared (ohm, farad, henry, siemens), half when it enters once
    (coulomb, ampere, volt, tesla, weber). The mole and the candela are not links (a count, the eye); Celsius is the
    kelvin moved by an offset the observer chose."""
    whole = {u for u, (v, a) in K.derived().items() if all(x.denominator == 1 for x in v)}
    assert {"Hz", "N", "Pa", "J", "W"} <= whole
    assert {"ohm", "F", "H", "S"} <= whole and not {"C", "A", "V", "T", "Wb"} & whole
    assert K.derived()["ohm"] == ((1, -1, 0, 0), -1)          # resistance = 1/(alpha c): T/L over the links, alpha^-1
    assert K.derived()["Hz"] == ((-1, 0, 0, 0), 0)
    assert set(K.NOT_LINKS) == {"mol", "cd", "degC"}


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
