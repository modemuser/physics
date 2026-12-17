#!/usr/bin/env python3
"""Tests are cited on the site as marks, like records: [T], or [T 1 2 3] for several tests of one claim.

The owner, 18 Dec: "on the Feynman page, especially, all the blue links in the rules and whatnot everywhere,
basically, really distract ... with those long names and underscores and whatnot, we should use what we use
everywhere, the square brackets, and then maybe a new category T for test ... Don't really want to give them other
IDs than their name." So a test shows as a [T] mark (styled as the record marks [L CRY-...] are), the link on the
mark and the test's name in readable words on hover; several tests of one claim share one bracket whose numbers are
only their places in it, never ids.

Where the rule holds: the prose and the body of a page, not its foot. The owner, 18 Dec: "the guard is too strong
because I think the footer can have long names and lists of stuff and tests and whatnot, but just not in the prose or
in the body of the text." A page's foot (its code-and-tests listing, the footer) is a container with the class
page-foot (or the <footer>): it may keep long test names, file paths and lists, and this test does not read it.

Targets (each a test below):
  - the helper (site_common.mark_tests): one test is [T] with the link on the T; n tests are [T 1 .. n], each number a
    link; the hover title is the test's name in readable words with the module's short path after it;
  - on every built page under site/, the visible body text (outside the foot, scripts and styles) holds no raw test
    name: no identifier test_<words> and no path tests/<...>.py. Exempt: the Tables pages (site/sheets/), whose
    tables list tests as their data; a shell command in <code> (python -m ...), which is code to type, not a name cited;
  - every link to a test in the body is a [T] mark: inside a .wbmk-T bracket, its text T or a place number, with a
    title in readable words (no underscore before the module's path);
  - a bracket of n tests shows 1 .. n in order.

    PYTHONPATH=src/python python tools/test_test_marks.py [--site site]
"""
from __future__ import annotations

import html
import os
import re
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.tests.targets import run_module  # noqa: E402

SITE = os.environ.get("SITE_DIR", os.path.join(ROOT, "site"))
EXEMPT_DIRS = ("sheets/",)          # the Tables pages list tests as their data
RAW_RE = re.compile(r"\btest_[a-z0-9_]+|\btests/[A-Za-z0-9_./]*\btest_\w+\.py")
TEST_HREF_RE = re.compile(r"/src/python/physics/tests(?:/|$|#)")
A_RE = re.compile(r"<a\b([^>]*)>(.*?)</a>", re.S | re.I)
HREF_RE = re.compile(r"""\bhref=(["'])(.*?)\1""", re.S)
TITLE_RE = re.compile(r"""\btitle=(["'])(.*?)\1""", re.S)
MARK_T_RE = re.compile(r"""<span class=(["'])wbmk wbmk-T\1>(.*?)</span>""", re.S)


def _drop_element(text: str, start: int) -> int:
    """The end of the element whose start tag begins at start (nested elements of the same name counted)."""
    name = re.match(r"<([a-zA-Z0-9]+)", text[start:]).group(1).lower()
    tag_re = re.compile(rf"<(/?){name}\b[^>]*>", re.I)
    depth = 0
    for m in tag_re.finditer(text, start):
        if m.group(0).endswith("/>"):
            continue
        depth += -1 if m.group(1) else 1
        if depth == 0:
            return m.end()
    return len(text)


FOOT_RE = re.compile(r"""<([a-zA-Z0-9]+)\b[^>]*\bclass=(["'])(?:[^"']*\s)?page-foot(?:\s[^"']*)?\2[^>]*>|<footer\b[^>]*>""",
                     re.I)


def body_of(page: str) -> str:
    """The page's body as this test reads it: no head, scripts, styles, navigation, foot or footer."""
    page = re.sub(r"<head\b.*?</head>|<script\b.*?</script>|<style\b.*?</style>|<template\b.*?</template>", " ",
                  page, flags=re.S | re.I)
    out, i = [], 0
    while True:
        m = FOOT_RE.search(page, i)
        if not m:
            out.append(page[i:])
            break
        out.append(page[i:m.start()])
        i = _drop_element(page, m.start())
    return "".join(out)


def visible_text(body: str) -> str:
    body = re.sub(r"</code>\s*<code>", "", body)                             # one name broken over code spans
    body = re.sub(r"<code>\s*python3? (?:-m |tools/).*?</code>", " ", body, flags=re.S)  # a command to type
    return re.sub(r"<[^>]+>", " ", body)


def _pages() -> list[tuple[str, str]]:
    out = []
    for dp, _dn, fns in os.walk(SITE):
        for fn in fns:
            if fn.endswith(".html"):
                p = os.path.join(dp, fn)
                rel = os.path.relpath(p, SITE).replace(os.sep, "/")
                if rel.startswith(EXEMPT_DIRS):
                    continue
                out.append((rel, open(p, encoding="utf-8", errors="replace").read()))
    return out


_CACHE: list[tuple[str, str]] = []


def bodies() -> list[tuple[str, str]]:
    if not _CACHE:
        assert os.path.isdir(SITE), f"no built site at {SITE}: build it first (tools/build_site.sh --fast)"
        _CACHE.extend((rel, body_of(t)) for rel, t in _pages())
    return _CACHE


# ---- the helper -------------------------------------------------------------------------------------------------

def test_one_test_is_a_t_mark_with_the_link_on_the_t() -> None:
    from site_common import mark_tests
    h = mark_tests(["modem/screen/test_feynman.py::test_feynmans_sum_over_histories_is_the_matrix_power"])
    m = MARK_T_RE.fullmatch(h)
    assert m, h
    links = A_RE.findall(m.group(2))
    assert len(links) == 1 and links[0][1] == "T", h
    assert re.sub(r"<[^>]+>", "", m.group(2)) == "[T]", h
    href = HREF_RE.search(links[0][0]).group(2)
    assert "src/python/physics/tests/modem/screen/test_feynman.py#L" in href, href
    title = TITLE_RE.search(links[0][0]).group(2)
    assert title == "feynmans sum over histories is the matrix power (modem/screen/test_feynman)", title


def test_several_tests_share_one_bracket_numbered_by_place() -> None:
    from site_common import mark_tests
    specs = ["physics.tests.observer.particles.test_anomalous_moment::test_two_loops",
             "observer/particles/test_anomalous_moment.py::test_against_petermann_the_sign_holds",
             "src/python/physics/tests/modem/test_modem.py"]
    h = mark_tests(specs)
    m = MARK_T_RE.fullmatch(h)
    assert m, h
    assert re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", m.group(2))) == "[T 1 2 3]", h
    links = A_RE.findall(m.group(2))
    assert [t for _a, t in links] == ["1", "2", "3"], links
    titles = [html.unescape(TITLE_RE.search(a).group(2)) for a, _t in links]
    assert titles[0] == "two loops (observer/particles/test_anomalous_moment)", titles
    assert titles[2] == "the module's tests (modem/test_modem)", titles
    assert mark_tests([]) == ""


# ---- the built pages ----------------------------------------------------------------------------------------------

def test_no_raw_test_name_in_the_body_of_any_page() -> None:
    bad: dict[str, list[str]] = {}
    for rel, body in bodies():
        hits = RAW_RE.findall(visible_text(body))
        if hits:
            bad[rel] = hits
    n = sum(len(v) for v in bad.values())
    first = sorted(bad.items(), key=lambda kv: -len(kv[1]))[:8]
    assert not bad, f"{n} raw test names on {len(bad)} pages, most: " + "; ".join(
        f"{rel} ({len(v)}: {v[0]})" for rel, v in first)


def test_every_link_to_a_test_in_the_body_is_a_t_mark() -> None:
    bad: list[str] = []
    for rel, body in bodies():
        marked = set()
        for m in MARK_T_RE.finditer(body):
            for a in A_RE.finditer(m.group(2)):
                marked.add(m.start(2) + a.start())
        for a in A_RE.finditer(body):
            hm = HREF_RE.search(a.group(1))
            if not hm or not TEST_HREF_RE.search(hm.group(2)):
                continue
            if a.start() not in marked:
                bad.append(f"{rel}: {re.sub(r'<[^>]+>', '', a.group(2))[:70]}")
                continue
            tm = TITLE_RE.search(a.group(1))
            words = tm.group(2).split(" (", 1)[0] if tm else ""
            if not words or "_" in words:
                bad.append(f"{rel}: title {words!r}")
    assert not bad, f"{len(bad)} test links not marks: {bad[:6]}"


def test_a_bracket_of_n_tests_shows_1_to_n() -> None:
    bad: list[str] = []
    seen = 0
    for rel, body in bodies():
        for m in MARK_T_RE.finditer(body):
            seen += 1
            texts = [re.sub(r"<[^>]+>", "", t).strip() for _a, t in A_RE.findall(m.group(2))]
            shown = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", m.group(2))).strip()
            n = len(texts)
            want = (["T"], "[T]") if n == 1 else ([str(k) for k in range(1, n + 1)],
                                                 "[T " + " ".join(str(k) for k in range(1, n + 1)) + "]")
            if n == 0 or texts != want[0] or shown != want[1]:
                bad.append(f"{rel}: {shown[:60]}")
    assert seen >= 50, f"only {seen} [T] marks on the site"
    assert not bad, f"{len(bad)} malformed [T] brackets: {bad[:6]}"


if __name__ == "__main__":
    for i, a in enumerate(sys.argv):
        if a == "--site" and i + 1 < len(sys.argv):
            SITE = os.path.abspath(sys.argv[i + 1])
    sys.exit(run_module(globals()))
