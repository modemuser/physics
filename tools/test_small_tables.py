"""The Tables page as many small tables (the owner, 16 Dec): the targets, as tests.

    test_the_groups_come_in_the_pages_order      laws, numbers, three sides, storeys, dictionary, clocks, ledger,
                                                 not reached, data sets: each group has at least one table, in order
    test_every_table_is_small                    at most MAX_ROWS rows and two to four columns
    test_every_row_links_its_claim_or_test       the first cell of every row is a link
    test_every_old_sheet_row_is_in_a_small_table every row of By subject, One-page table and Machine view is in a small
                                                 table or in LEFT_OUT with a reason (a target, reached 16 Dec)
    test_the_tables_page_draws_every_table       site/sheets/index.html holds every table's section (needs a built site)

    python tools/test_small_tables.py
"""
from __future__ import annotations

import functools
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

import small_tables as ST  # noqa: E402
from physics.tests.targets import run_module  # noqa: E402


@functools.lru_cache(maxsize=None)
def _tables() -> tuple:
    return tuple(ST.tables(ROOT))


def _missing() -> list[str]:
    rows = ST.old_sheet_rows()
    left = ST.LEFT_OUT()
    return sorted(set(rows) - ST.covered(list(_tables())) - set(left))


def coverage() -> tuple[int, int]:
    """(old rows covered or left out with a reason, all old rows)"""
    rows = ST.old_sheet_rows()
    return len(rows) - len(_missing()), len(rows)


def test_the_groups_come_in_the_pages_order() -> None:
    groups = [t.group for t in _tables()]
    firsts = [g for i, g in enumerate(groups) if i == 0 or groups[i - 1] != g]
    assert firsts == list(ST.GROUPS), firsts


def test_every_table_is_small() -> None:
    for t in _tables():
        assert 1 <= len(t.rows) <= ST.MAX_ROWS, (t.key, len(t.rows))
        assert 2 <= len(t.headers) <= 4, (t.key, t.headers)
        for r in t.rows:
            assert len(r.cells) == len(t.headers), (t.key, r.cells)


def test_every_row_links_its_claim_or_test() -> None:
    for t in _tables():
        for r in t.rows:
            assert r.href and (r.href.startswith("../") or r.href.startswith("https://")), (t.key, r.cells[:1], r.href)


def _reason() -> str:
    done, total = coverage()
    miss = _missing()
    return (f"{done} of {total} old sheet rows are in a small table or left out with a reason; missing {len(miss)}: "
            + "; ".join(miss[:12]) + (" ..." if len(miss) > 12 else ""))


def test_every_old_sheet_row_is_in_a_small_table() -> None:
    miss = _missing()
    assert not miss, _reason()


def test_the_tables_page_draws_every_table() -> str | None:
    page = os.path.join(ROOT, "site", "sheets", "index.html")
    if not os.path.isfile(page):
        return "expected failure: site/sheets/index.html not built (run tools/build_site.sh --fast)"
    txt = open(page, encoding="utf-8").read()
    for t in _tables():
        assert f"id='t-{t.key}'" in txt, f"sheets/index.html lacks the table {t.key}"
    order = [txt.index(f"id='t-{t.key}'") for t in _tables()]
    assert order == sorted(order), "the small tables are not in the page's order"
    assert txt.index("id='t-") < txt.index('<section class="doors">'), "the small tables come before the sheets"
    return None


def main() -> int:
    rc = run_module(globals())
    done, total = coverage()
    print(f"coverage: {done} of {total} old sheet rows", flush=True)
    return rc


if __name__ == "__main__":
    raise SystemExit(main())
