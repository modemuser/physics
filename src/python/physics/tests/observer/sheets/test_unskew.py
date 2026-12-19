"""The big sheet in the axes' frame (physics.observer.sheets.unskew, run 2557): each row a vector over (T, L, M, Theta), each column a
storey and a corner of the cube, each blue constant read for its kind and the storey where that kind is first built."""
from __future__ import annotations

import sys
from fractions import Fraction as Fr

from physics.observer.sheets import unskew as U

INF = float("inf")
CENTRE = {"c": 1, "hbar": 1, "G": 1, "k_B": 1}
H = Fr(1, 2)


def test_the_concept_rows_sit_on_the_axes() -> None:
    """time T, distance L, mass M, temperature Theta; velocity c's root L - T; momentum L + M - T; energy 2L + M - 2T;
    area 2L; entropy in k_B a count at the origin."""
    v = {r: U.row_vector(r).vector for r in ("time", "distance", "mass", "temperature", "velocity", "momentum",
                                              "energy", "area", "entropy")}
    assert v == {"time": (1, 0, 0, 0), "distance": (0, 1, 0, 0), "mass": (0, 0, 1, 0), "temperature": (0, 0, 0, 1),
                 "velocity": (-1, 1, 0, 0), "momentum": (-1, 1, 1, 0), "energy": (-2, 2, 1, 0),
                 "area": (0, 2, 0, 0), "entropy": (0, 0, 0, 0)}
    assert [U.row_vector(r).shell for r in ("time", "velocity", "momentum", "energy", "area")] == [1, 2, 3, 9, 4]


def test_charge_is_a_half_vector_with_alpha_to_the_half() -> None:
    """A charge squared is an energy times a length (Coulomb, eps_0 the unit): charge = (2L + M - 2T + L)/2 =
    (-1, 3/2, 1/2, 0), shell 7/2, the elementary charge carrying alpha^(1/2)."""
    q = U.row_vector("charge")
    assert q.vector == (-1, Fr(3, 2), H, 0) and q.shell == Fr(7, 2) and q.alpha == H


def test_the_rates_are_their_constants_and_roots() -> None:
    """c, hbar, k_B, G as constants over the axes; with their powers of c each is a root of D4 (shell 2)."""
    want = {r"$c$": ((-1, 1, 0, 0), (-1, 1, 0, 0)), r"$\hbar$": ((-1, 2, 1, 0), (0, 1, 1, 0)),
            r"$k_B$": ((-2, 2, 1, -1), (0, 0, 1, -1)), r"$G$": ((-2, 3, -1, 0), (0, 1, -1, 0))}
    for name, (vec, root) in want.items():
        rv = U.row_vector(name)
        assert (rv.vector, rv.root) == (vec, root), (name, rv)
        assert sum(x * x for x in rv.root) == 2


def test_counts_sit_at_the_origin() -> None:
    """The alphabet, the shares, the couplings, the mass ratios, the numbers, information and entropy: no axis."""
    origin = {r for r in U.big_rows() if U.row_vector(r).vector == (0, 0, 0, 0)}
    assert len(origin) == 23, sorted(origin)
    assert {r"$\alpha$", r"$\sin^2\theta_W$", r"$\alpha_s$", r"$m_p/m_e$", r"$\pi$", "information", "entropy",
            r"speed $u$", r"$\aleph$ tick $\alpha,\omega,\chi$"} <= origin


def test_rows_with_no_single_quantity_say_what_they_are() -> None:
    """light (a null pair), the six laws with the ticks, gravity (coupling, potential and pull in one row): None,
    each with its reason and the vectors of the quantities it holds."""
    none = [r for r in U.big_rows() if U.row_vector(r).vector is None]
    assert len(none) == 8 and "light" in none and "gravity" in none, none
    for r in none:
        rv = U.row_vector(r)
        assert rv.reason and rv.parts, r
    assert U.row_vector("gravity").parts["potential"] == (-2, 2, 0, 0)
    assert U.row_vector(r"energy $E_k$").parts["energy"] == (-2, 2, 1, 0)


def test_the_column_places() -> None:
    """Storeys and layers at the centre of the cube; the views at their corners, read from cube.LAWS: Einstein G on,
    Newton c to infinity, quantum the hbar edge, statistical the k_B edge."""
    assert U.column_place("E3") == U.Place(3, CENTRE, False)
    assert U.column_place("E16") == U.Place(16, CENTRE, False)
    assert U.column_place("holon") == U.Place(8, CENTRE, False)
    assert U.column_place("holons") == U.Place(8, CENTRE, True)
    assert [U.column_place(k).storey for k in ("waves", "projection", "screen", "lens")] == [9, 9, 12, 12]
    assert U.column_place("einstein").corner == {"c": 1, "hbar": 0, "G": 1, "k_B": 0}
    assert U.column_place("newton").corner == {"c": INF, "hbar": 0, "G": 1, "k_B": 0}
    assert U.column_place("quantum").corner == {"c": 1, "hbar": 1, "G": 0, "k_B": 0}
    assert U.column_place("statistical").corner == {"c": 1, "hbar": 0, "G": 0, "k_B": 1}
    assert all(U.column_place(k).storey is None for k in ("einstein", "newton", "quantum", "statistical"))


def test_cell_numbers_reads_each_kind() -> None:
    """whole, fraction, quadratic surd with its birth, transcendental at E9, a Salem stretch checked against the
    package, a put-in, a symbol; anything else unread."""
    def kinds(blue: str, text: str = "") -> list[tuple[str, int | None]]:
        nums, _ = U.cell_numbers(("", blue), text)
        return [(n.kind, n.birth) for n in nums]
    assert kinds(r"$6, 12, 14$") == [("whole", 1)] * 3
    assert kinds(r"$u=0$, $\aleph=1$") == [("whole", 0), ("whole", 0)]
    assert kinds(r"$u=\pm\frac1{19}$") == [("fraction", 3), ("fraction", 3)]
    assert kinds(r"$6\sqrt6$") == [("quadratic surd", 6)]                 # born at E6, its diagram (each storey alone)
    assert kinds(r"$\varphi=2\cos\frac\pi5$") == [("quadratic surd", 4)]
    assert kinds(r"$c_w=\frac1{\sqrt2}$") == [("quadratic surd", 5)]
    assert kinds(r"$1/T=\ln\frac32$") == [("transcendental", 9)]
    assert kinds(r"$\Omega_{4}=\frac83\pi^2$") == [("transcendental", 9)]
    assert kinds(r"$\lambda_{10}=1.17628$") == [("algebraic", 10)]
    assert kinds(r"$2^{-127}$$^\dagger$") == [("measured", None)]
    assert kinds(r"$2.5$", "misses it by $2.5$ per cent") == [("measured", None)]
    assert kinds(r"$\times$") == [("symbol only", None)]
    nums, unread = U.cell_numbers(("", r"$34|39,\ 6\phi^2$"))
    assert [n.kind for n in nums] == ["quadratic surd"] and [u[0] for u in unread] == ["34|39"]
    _, unread = U.cell_numbers(("", r"$\lambda_{10}=1.23$"))
    assert len(unread) == 1, "a stretch that is not the package's is not read"


def test_the_births_are_first_numbers() -> None:
    """unskew.first_storey is first_numbers.birth to the sheet's last storey: each storey alone (sqrt3 at E6)."""
    from physics.math.e8 import first_numbers as F
    assert all(U.first_storey(q) == F.birth(q, U.TOP) for q in (-3, 2, 3, 5, 6, 7, 10, 15))
    assert U.first_storey(3) == 6


def test_out_of_order_numbers() -> None:
    """A number shown below the storey where its kind is first built: fractions at E1 and E2, the temperature's
    logarithms below E9, sqrt6 at E2, pi in the holons."""
    a = U.audit()
    ooo = {(o.row, o.column, o.text) for o in a.out_of_order}
    assert (r"speed $u$", "E2", r"-\frac15") in ooo
    assert ("temperature", "holon", r"\ln\frac{10}9") in ooo
    assert ("mass", "E2", r"6\sqrt{6}") in ooo                         # storeys.born writes the root with braces
    assert ("area", "holons", r"2^{63.5}/\sqrt{4\pi}") in ooo
    assert not any(o.column in ("einstein", "newton", "quantum", "statistical") for o in a.out_of_order)


def test_no_anchor_numbers() -> None:
    """In the storey columns, numbers neither the storey's own (its rank, form, group, roots, clocks, exponents, clock
    values, diagram eigenvalue, the roots it first builds, its stretch) nor measured."""
    a = U.audit()
    na = {(x.row, x.column, x.text): x.in_holon_row for x in a.no_anchor}
    assert na[("energy", "E1", "14")] is True
    assert na[(r"$\sin^2\theta_W$", "E7", r"\frac{27}{92}")] is False
    assert ("charge", "E4", "10") not in na                       # the ten positive roots of A4
    assert ("time", "E4", r"2\cos\frac\pi5") not in na           # the hub's own number, phi
    assert all(x.column.startswith("E") for x in a.no_anchor)


def test_every_blue_constant_is_read_or_listed() -> None:
    """Each cell's blue pieces are classified or put on the unread list, never dropped."""
    a = U.audit()
    for c in a.cells:
        pieces = U.blue_pieces(c.constants)
        assert len(pieces) <= len(c.numbers) + len(c.unread) + c.dropped_duplicates, c


def test_the_audit_headline_counts() -> None:
    """Regression pin on the discovery counts of unskew.audit() (run 2557) plus structural invariants:
    rows * columns == filled + cannot be + open; numbers == per-row and per-column sums; 37 out of order (13 at E2,
    4 at E1, 7 at E4, 2 each at E5 and E6, 3 at E15, 6 in the holon layer); 100 with no anchor, 36 standing again in
    the holon's cell of their row."""
    a = U.audit()
    # Structural invariants of the audit
    assert a.counts["rows"] == len(U.big_rows())
    assert a.counts["columns"] == len(U.C.BIG_COLUMNS)
    assert a.counts["filled"] == len(a.cells)
    assert a.counts["filled"] + a.counts["cannot be"] + a.counts["open"] == a.counts["rows"] * a.counts["columns"]
    assert a.counts["numbers"] == sum(v["numbers"] for v in a.per_row.values())
    assert a.counts["numbers"] == sum(v["numbers"] for v in a.per_column.values())
    assert a.counts["out of order"] == len(a.out_of_order)
    assert a.counts["no anchor"] == len(a.no_anchor)
    assert a.counts["unread"] == len(a.unread)
    # Regression pin (run 2557 discovery counts)
    assert a.counts == {"rows": 44, "columns": 24, "filled": 647, "cannot be": 268, "open": 141,
                        "numbers": 517, "out of order": 37, "no anchor": 100, "unread": 3}, a.counts
    by_col: dict[str, int] = {}
    for o in a.out_of_order:
        by_col[o.column] = by_col.get(o.column, 0) + 1
    assert by_col == {"E1": 4, "E2": 13, "E4": 7, "E5": 2, "E6": 2, "E15": 3, "holon": 5, "holons": 1}
    assert sum(x.in_holon_row for x in a.no_anchor) == 36


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
