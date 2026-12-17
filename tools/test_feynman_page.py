"""The Feynman diagrams page leads with its result (the owner, 18 Dec: "the power matrix power, what it collapses ...
we are hiding it too much"; "put the Feynman complexity next to it ... some big O notation of the orders").

The page opens with the electron's moment order by order in the coupling: QED's published diagrams per loop beside the
package's histories, those back at the start, their signed sum and the matrix power's work, as a figure and a table,
then the three facts with their tests, and what is reached and what is not; the drawn diagrams come after. Every
number shown is the package's (physics.modem.screen.feynman.collapse) or the published data's.

    PYTHONPATH=src/python python tools/test_feynman_page.py
"""
from __future__ import annotations

import ast
import functools
import html
import pathlib
import re
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / "src" / "python"))

import build_feynman_page as B  # noqa: E402

from physics.machine.tick import DAY  # noqa: E402
from physics.modem.screen import feynman as F  # noqa: E402
from physics.observer.particles import anomalous_moment as AM  # noqa: E402

ROOT = pathlib.Path(__file__).resolve().parents[1]


@functools.lru_cache(maxsize=None)
def _page() -> str:
    with tempfile.TemporaryDirectory() as d:
        return pathlib.Path(B.build(d)).read_text(encoding="utf-8")


def _collapse() -> F.Collapse:
    return F.collapse(AM.lines()["e"][0], {h: 1 for h in AM.photon_roots()}, DAY, B.K_LEAD)


def _num(cell: str) -> int | None:
    t = re.sub(r"<[^>]+>", "", cell).replace(",", "").replace("−", "-").strip()
    return int(t) if re.fullmatch(r"-?\d+", t) else None


def test_the_result_comes_before_the_diagrams() -> None:
    p = _page()
    at = {k: p.index(f'id="{k}"') for k in ("result", "rules", "diagrams", "code")}
    assert at["result"] < at["rules"] < at["diagrams"] < at["code"], at
    for needle in ("class='fdc-legend'", "<svg class='fdc fdc-wide'", "<svg class='fdc fdc-narrow'",
                   "id='fd-lead-table'", "class=\"fd-facts\"", 'id="reached"'):
        assert at["result"] < p.index(needle) < at["rules"], needle
    assert p.index("<svg class='fd'") > at["diagrams"]          # the drawn diagrams follow as the illustration


def test_the_tables_numbers_are_the_packages() -> None:
    p, c, qed = _page(), _collapse(), B.qed_diagrams()
    table = p[p.index("id='fd-lead-table'"):]
    table = table[:table.index("</table>")]
    rows = re.findall(r"<tr data-k='(\d+)'>(.*?)</tr>", table, re.S)
    assert [int(k) for k, _ in rows] == list(range(B.K_LEAD + 1))
    for k, row in rows:
        k = int(k)
        cells = re.findall(r"<td[^>]*>(.*?)</td>", row, re.S)
        n = [_num(x) for x in cells]
        assert n[0] == k
        assert n[2] == (qed.get(k // 2) if k % 2 == 0 and k else None), (k, cells[2])
        assert n[3:] == [c.histories[k], c.returning[k], c.signed[k], c.multiply_adds[k]], (k, n)
    assert qed == {1: 1, 2: 7, 3: 72, 4: 891, 5: 12_672}


def test_the_figures_points_are_the_packages() -> None:
    p, c, qed = _page(), _collapse(), B.qed_diagrams()
    wide = p[p.index("<svg class='fdc fdc-wide'"):]
    wide = wide[:wide.index("</svg>")]
    want = {"qed": [(2 * n, v) for n, v in qed.items()],
            "hist": list(enumerate(c.histories)),
            "back": [(k, v) for k, v in enumerate(c.returning) if k % 2 == 0],
            "sum": [(k, abs(v)) for k, v in enumerate(c.signed) if k % 2 == 0],
            "work": list(enumerate(c.multiply_adds))}
    for key, pts in want.items():
        g = wide[wide.index(f"data-series='{key}'"):]
        g = g[:g.index("</g></g>") if "</g></g>" in g else len(g)]
        got = [(int(k), int(v)) for k, v in re.findall(r"data-k='(\d+)' data-v='(\d+)'", g)]
        assert got == pts, (key, got[:3], pts[:3])
    assert p.count("<li><svg class='fdc-key'") == len(want)


def test_the_facts_link_tests_that_exist() -> None:
    p = _page()
    lead = p[p.index('id="result"'):p.index('id="rules"')]
    # the tests are [T] marks (18 Dec): the link on the mark, the test's name in readable words on hover
    marks = re.findall(r"<span class='wbmk wbmk-T'>(.*?)</span>", lead)
    links = [(rel, int(line), title) for m in marks
             for rel, line, title in re.findall(r"href='[^']*blob/main/([^#']+)#L(\d+)' title='([^']*)'", m)]
    assert len(marks) == 6 and len(links) >= 9, (len(marks), links)
    names = set()
    for rel, line, title in links:
        src = (ROOT / rel).read_text(encoding="utf-8").splitlines()
        m = re.match(r"def (test_\w+)\(", src[line - 1])
        assert m, (rel, line, src[line - 1])                       # the mark lands on the test's def
        assert html.unescape(title).startswith(m.group(1)[len("test_"):].replace("_", " ")), (title, m.group(1))
        tree = ast.parse("\n".join(src))
        assert m.group(1) in {n.name for n in tree.body if isinstance(n, ast.FunctionDef)}, (rel, m.group(1))
        names.add(m.group(1))
    assert not re.search(r"\btest_\w+", re.sub(r"<[^>]+>", " ", lead)), "a raw test name in the lead"
    assert {"test_target_the_one_loop_coefficient_is_schwingers",
            "test_target_the_two_loop_coefficient_is_petermanns"} <= names    # what is not reached, linked


def test_the_grows_like_row_is_plain_big_o_in_the_loops() -> None:
    """Target (the owner, 18 Dec: "can we like say QED diagrams grow by O of n factorial, and then the history by
    something to the k, and then matrix power is O of n basically?"): the table's last row says, in one variable n, the
    number of loops: QED's diagrams O(n!), the histories O(c^n), the matrix power's work O(n); the exact laws stay in
    the facts below the table."""
    page = _page()
    row = re.search(r"<tr class='grows'>(.*?)</tr>", page, re.S)
    assert row, "no grows-like row"
    cells = re.findall(r"\\\((.*?)\\\)", row.group(1))
    assert cells == ["O(n!)", "O(c^n)", "O(n)"], cells
    assert "binom{N}{k}" in page.split("<tr class='grows'>", 1)[1], "the exact law of the histories left the page"


def test_the_lead_states_the_coefficient_not_reached() -> None:
    p = _page()
    lead = p[p.index('id="reached"'):p.index('id="rules"')]
    coef = AM.one_loop_modem_value(AM.lines()["e"][0], DAY, AM.theta_turn).real * B.alphabet.turn()
    assert f"{coef:.4f}" in lead and "8/5" in lead


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k)
    return 0


if __name__ == "__main__":
    sys.exit(main())
