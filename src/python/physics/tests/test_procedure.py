"""The method page (METHOD.md, the site's method.html) as code: an essay of a few pages on what is new in the method,
for a reader of scientific method and knowledge engineering, generated from procedure/rules.toml and held by checks.

The essay (17 Dec, the owner: "a core of what the methodology is as an essay in a few pages"): a preface; a few
sections, each a principle with a short title, its short line in bold and running prose; the three steps of
test-driven physics in the first; then a closing table, what holds each principle (the checks, or what no code holds
yet and why). Science basics (research first, predictions before results, a failed prediction stays failed, sources
cited) get a sentence of background, never a section. The organisation of the work (commits, pull requests, branches,
folders, site navigation, tool commands) is in CONTRIBUTING.md, briefly, once; personal preferences appear nowhere
public. Each section carries the private firm rules it says (`private`, a list); the rest are named in `private_only`
with the reason.

    test_every_section_has_its_fields_and_what_holds_it   number, private, title, short, body; held_by or discipline
    test_the_short_lines_are_short                      each short at most 120 characters; --short at most 25 lines
    test_every_check_named_exists                       each path::function names a file and a function in it
    test_every_check_runs_in_run_all_or_check_sh        and runs in run_all's modules or in check.sh
    test_the_sections_carry_the_private_list            numbered 1, 2, ...; each private rule said by one section at
                                                        most, every private rule said or named private_only with a reason
    test_the_rules_carry_the_method_only                no private working words (the owner, the agents' queue, ...)
    test_the_public_method_names_no_workflow            no brief, subagent, coordinator, orchestrator, chat, prompt
    test_the_method_names_no_organisation               no commit, signature, pull request, branch, merge, push, review
                                                        before main, navigation, folder, touched tests, tool command
    test_no_section_is_a_science_basics_rule            no section is research first, predictions, failed predictions,
                                                        citing sources or lab notes
    test_the_page_is_an_essay_of_a_few_pages            at least 1500 words, no cap; each section at least 150 words of prose
    test_nothing_on_the_page_is_said_twice              no sentence twice; no run of ten words in two paragraphs
    test_every_principle_shows_what_holds_it            the closing table: one row a section, its checks or its reason
    test_the_three_steps_carry_the_private_lists_first_three   the method's three steps, described, carry the phrases
                                                        of their meaning, as the private list's first three do
    test_the_method_does_not_shout                      no word of four capitals but the sources' names
    test_the_methods_name_is_said_once                  test-driven physics: twice on the page, once on the home page
    test_the_method_describes_and_does_not_instruct     no heading or paragraph opens with an imperative verb
    test_no_line_of_the_method_is_bold_whole            no line bold from end to end
    test_the_way_of_writing_the_page_is_stored          procedure/README.md and render_method's docstring name it
    test_method_md_is_generated_from_the_rules          METHOD.md is tools/procedure.py's render, its header says so
    test_every_section_has_a_short_title                a title of at most ten words, not the short line
    test_the_method_headings_are_short_titles           every heading at most five words after its number
    test_each_section_keeps_its_full_sentence           the short line, word for word in bold, opens its section
    test_every_section_anchor_stands_and_every_link_to_one_resolves   rule-n anchors; links to #rule-n in tracked text
    test_the_front_door_restates_no_principle           README, CONTRIBUTING, AGENTS: no 12 words of the page; a link
    test_contributing_holds_the_organisation            what moved out of the method stands in CONTRIBUTING.md
    test_no_public_file_mentions_signatures_in_commits  a personal preference, kept private
    test_the_record_search_ranks_all_words_and_newest_first   the record search: all words first, then the newest
    test_the_method_names_each_borrowed_method_with_its_tool  the section of methods from software engineering names
                                                        the seven, each with its tool, held by the tool's tests
    test_the_method_cites_published_work_by_key         a published work is cited by its key in paper/refs.bib
                                                        ([@key]), never by a pasted link or a bare author and year;
                                                        METHOD.md lists each cited work once, whole, under References
    the tool tools/brief.py (checked as a tool; no principle requires it), and the runs' notes:
    test_the_brief_opens_with_the_three_lines_and_a_fourth, test_the_brief_carries_its_search, ...
    test_every_run_has_its_lab_notes                    every tracked run from 2700: searched, predictions, results, slips
    test_a_run_folder_holds_no_script_without_its_reason
The commit tool's own tests are in test_commit_tool.py (organisation, not method).
"""
from __future__ import annotations

import ast
import importlib.util
import re
import subprocess
import sys
from functools import lru_cache
from pathlib import Path
from types import ModuleType
from typing import Any, Callable, cast

from physics.tests.targets import run_module

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]                       # the repository (this file is src/python/physics/tests/)
TOOLS = ROOT / "tools"
RULES = ROOT / "procedure" / "rules.toml"
FIRST_CHECKED_RUN = 2700                     # the lab-notes sections are checked from this run on (15 Dec)


def _load(name: str) -> ModuleType:
    """A tool of tools/ as a module (tools/ is not a package; the tools import each other by their directory)."""
    path = TOOLS / f"{name}.py"
    assert path.exists(), f"no {path.relative_to(ROOT)}"
    if str(TOOLS) not in sys.path:
        sys.path.insert(0, str(TOOLS))
    spec = importlib.util.spec_from_file_location(f"tools_{name}", path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _fn(mod: ModuleType, name: str) -> Callable[..., Any]:
    f = getattr(mod, name, None)
    assert callable(f), f"{mod.__name__} has no {name}"
    return cast(Callable[..., Any], f)


@lru_cache(maxsize=1)
def _procedure() -> ModuleType:
    return _load("procedure")


def _data() -> dict[str, Any]:
    return cast(dict[str, Any], _fn(_procedure(), "data")())


def _sections() -> list[dict[str, Any]]:
    return cast(list[dict[str, Any]], _fn(_procedure(), "sections")())


def _held(section: dict[str, Any]) -> list[str]:
    h = section.get("held_by")
    return [h] if isinstance(h, str) else [str(x) for x in cast(list[Any], h or [])]


def _method() -> str:
    return (ROOT / "METHOD.md").read_text()


def _para(s: Any) -> str:
    return " ".join(str(s).split())


def _git(*args: str) -> str | None:
    try:
        out = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return out.stdout if out.returncode == 0 else None


def test_every_section_has_its_fields_and_what_holds_it() -> None:
    assert RULES.exists(), "no procedure/rules.toml"
    sections = _sections()
    assert sections, "procedure/rules.toml holds no section"
    assert "rule" not in _data() and "part" not in _data(), "the essay has sections; the old rules and parts are gone"
    for s in sections:
        n = s.get("number")
        assert isinstance(n, int) and n > 0, f"section number {n!r}"
        priv = s.get("private")
        assert isinstance(priv, list) and all(isinstance(x, int) for x in priv), f"section {n}: private is a list"
        for field in ("title", "short"):
            st = str(s.get(field, "")).strip()
            assert st and "\n" not in st, f"section {n}: one line of {field}"
        assert str(s.get("body", "")).strip(), f"section {n}: no body"
        held = _held(s)
        assert held or str(s.get("discipline", "")).strip(), f"section {n}: neither held_by nor discipline"
        assert all("::" in c for c in held), f"section {n}: held_by is path::function"


SHORT_MAX = 120          # characters of a section's short line
SHORT_LINES_MAX = 25     # lines of tools/procedure.py --short: the steps and the shorts


def test_the_short_lines_are_short() -> None:
    long = [(s["number"], len(str(s["short"]))) for s in _sections() if len(str(s.get("short", ""))) > SHORT_MAX]
    assert long == [], f"shorts over {SHORT_MAX} characters: {long}"
    out = str(_fn(_procedure(), "render_short")())
    lines = out.strip().splitlines()
    assert len(lines) <= SHORT_LINES_MAX, f"--short is {len(lines)} lines"
    steps = cast(str, _fn(_procedure(), "method_lines")()).strip()
    assert out.startswith(steps), "--short opens with the method's steps"
    for s in _sections():
        assert str(s["short"]) in out and _para(s["body"])[:120] not in out, s["number"]


def _code_checks() -> list[tuple[str, str]]:
    return [(str(s["number"]), c) for s in _sections() for c in _held(s)]


def test_every_check_named_exists() -> None:
    absent: list[str] = []
    for n, c in _code_checks():
        path, fn = c.split("::")
        f = ROOT / path
        if not f.is_file():
            absent.append(f"section {n}: no file {path}")
            continue
        names = {x.name for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef))}
        if fn not in names:
            absent.append(f"section {n}: no function {fn} in {path}")
    assert absent == [], absent


def _run_all_modules() -> set[str]:
    """The test modules physics.tests.run_all runs, read from its imports (importing it would import every test)."""
    tree = ast.parse((HERE / "run_all.py").read_text())
    out: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.level == 1:
            pkg = (node.module.replace(".", "/") + "/") if node.module else ""
            out |= {f"src/python/physics/tests/{pkg}{a.name}.py" for a in node.names}
    return out


def test_every_check_runs_in_run_all_or_check_sh() -> None:
    run_all = _run_all_modules()
    check_sh = (TOOLS / "check.sh").read_text()
    wrong: list[str] = []
    for n, c in _code_checks():
        path = c.split("::")[0]
        if path.startswith("src/python/physics/tests/"):
            ok = path in run_all
        else:
            ok = re.search(rf"(?m)^[^#\n]*\b{re.escape(path)}\b", check_sh) is not None
        if not ok:
            wrong.append(f"section {n}: {path} runs in neither run_all nor tools/check.sh")
    assert wrong == [], wrong


def test_the_sections_carry_the_private_list() -> str | None:
    """The sections are numbered 1, 2, ...; each private firm rule is said by one section at most (the essay's order
    is its own), and every private rule is said by a section or named in private_only with the reason."""
    sections = _sections()
    numbers = [int(s["number"]) for s in sections]
    assert numbers == list(range(1, len(numbers) + 1)), f"numbered 1, 2, ...: {numbers}"
    carried = [int(x) for s in sections for x in s["private"]]
    assert len(carried) == len(set(carried)), f"a private rule said by two sections: {carried}"
    only = {int(k): str(v) for k, v in cast(dict[str, Any], _data().get("private_only", {})).items()}
    assert all(v.strip() for v in only.values()), "a private-only rule says why it stays private"
    assert not set(only) & set(carried), f"carried and private-only: {set(only) & set(carried)}"
    private = cast(Callable[[], "list[int] | None"], _fn(_procedure(), "private_rule_numbers"))()
    if private is None:
        return "skip"                                # the private list is not on this machine
    assert private == list(range(1, len(private) + 1)), private
    assert sorted(set(carried) | set(only)) == private, (
        f"every private rule is said or private-only: said {sorted(carried)}, private-only {sorted(only)}, private {private}")


PRIVATE_WORDS = (r"\bTom\b", r"\bGemini\b", r"\bsubagents?\b", r"\bQUEUE\b", r"physics-atom", r"physics-cloud",
                 r"\bswap\b", r"progress messages?", r"\bvm_stat\b", r"\bchat\b", r"theme B")


def test_the_rules_carry_the_method_only() -> None:
    """procedure/rules.toml carries the method only: how the work is organised among its agents, the machine's memory
    and the owner's chat stay in the private list."""
    text = RULES.read_text()
    hits = [w for w in PRIVATE_WORDS if re.search(w, text)]
    assert hits == [], f"private working words in procedure/rules.toml: {hits}"


# A workflow word: how the work is organised and handed on, and how one talks to agents (16 Dec, the owner: "I don't
# want to dictate how people work or how they speak to their agents"). "agent" alone is allowed; a path to the helping
# tool tools/brief.py is a file name, not a sentence about briefing.
WORKFLOW_WORDS = (r"\bbrief(?:s|ed|ing)?\b", r"\bsub-?agents?\b", r"\bcoordinators?\b", r"\borchestrat\w*",
                  r"\bto an agent\b", r"\bchats?\b", r"\bprompts?\b")
TOOL_PATH = re.compile(r"(?:tools/)?brief\.py")
FRONT_DOOR = ("README.md", "CONTRIBUTING.md", "AGENTS.md")


def _workflow_hits(text: str) -> list[str]:
    text = TOOL_PATH.sub(" ", text)
    return [m.group(0) for w in WORKFLOW_WORDS for m in re.finditer(w, text, re.I)]


def _prose_pieces() -> dict[str, str]:
    """Every piece of the page's prose in rules.toml: preface, steps, failed prediction, and each section's title,
    short, body and discipline."""
    d = _data()
    pieces = {k: str(d.get(k, "")) for k in ("preface", "steps", "failed_prediction", "closing")}
    for s in _sections():
        for field in ("title", "short", "body", "discipline"):
            pieces[f"section {s['number']} {field}"] = str(s.get(field, ""))
    return pieces


def test_the_public_method_names_no_workflow() -> None:
    """No workflow word in rules.toml (its prose, the reasons a rule stays private, the file whole), in METHOD.md, or
    in the front door; what holds a section, read as words, names none either."""
    pieces = _prose_pieces()
    for k, v in cast(dict[str, Any], _data().get("private_only", {})).items():
        pieces[f"private_only {k}"] = str(v)
    pieces["procedure/rules.toml"] = RULES.read_text()
    pieces["METHOD.md"] = _method()
    for name in FRONT_DOOR:
        pieces[name] = (ROOT / name).read_text()
    for s in _sections():
        pieces[f"section {s['number']} held_by"] = " ".join(_held(s)).replace("_", " ")
    found = {k: h for k, v in pieces.items() if (h := _workflow_hits(v))}
    assert found == {}, f"workflow words in the public method: {found}"


# The organisation of the work, which is CONTRIBUTING.md's (17 Dec, the owner: "how you open a pull request ... that's
# procedural. That's not the core of what we developed with the methodology"). The interpreter's command, python in
# small letters, is organisation; the language's name is not (19 Dec: the method says the theory is a Python package).
ORGANISATION_WORDS = (r"\bcommit\w*", r"\bsignatures?\b", r"\bsign(?:ed|ing)\b", r"\bpull requests?\b", r"\bbranch\w*",
                      r"\bmerg\w*", r"\bpush\w*", r"\bbefore main\b", r"\bto main\b", r"\bnavigation\b", r"\bmenus?\b",
                      r"\bfolders?\b", r"\btouched\b", r"\bcommands?\b", r"(?-i:\bpython3?\b)", r"\blake\b", r"\btools/",
                      r"\bscripts/", r"(?<![\w-])--[a-z]", r"\bpre-push\b", r"\bhooks?\b", r"\btrain\b")


def _organisation_hits(text: str) -> list[str]:
    text = re.sub(r"(?s)<!--.*?-->", " ", text)              # the generated page's header is not text
    text = re.sub(r"\]\([^)]*\)", "] ", text)                # a link's address is not text
    text = re.sub(r"\[`[^`\]]*\.py`: `[^`\]]*`\]", " ", text)  # a check's name in the closing table is a check
    return sorted({m.group(0) for w in ORGANISATION_WORDS for m in re.finditer(w, text, re.I)})


def test_the_method_names_no_organisation() -> None:
    """No piece of the method's prose, and nothing on METHOD.md but the names of the checks, speaks of commits,
    signatures, pull requests, branches, merges, pushes, review before main, navigation, folders, touched tests or a
    tool's command: they are the organisation of the work, in CONTRIBUTING.md."""
    pieces = _prose_pieces()
    pieces["METHOD.md"] = _method()
    found = {k: h for k, v in pieces.items() if (h := _organisation_hits(v))}
    assert found == {}, f"organisation in the method: {found}"


# Science basics: good practice everywhere, background on the page, never a principle of its own (17 Dec, the owner:
# "even searching the record first, yeah, obviously, you have to do your research ... This is going back to science
# basics ... nothing new").
BASICS = (r"\bsearch\w*", r"\bresearch\b", r"\bpredict\w*", r"\bfailed\b", r"\bcit(?:e|es|ing|ation)\b", r"\blab notes\b",
          r"\brecords? first\b")


def test_no_section_is_a_science_basics_rule() -> None:
    bad = [f"section {s['number']}: {w}" for s in _sections() for w in BASICS
           if re.search(w, f"{s['title']} {s['short']}", re.I)]
    assert bad == [], f"a section that is a science-basics rule: {bad}"


def _page_words(text: str) -> list[str]:
    """The words of a Markdown text as a reader counts them (a check's name is one word): link addresses, tags and
    the generated header out."""
    text = re.sub(r"(?s)<!--.*?-->", " ", text)
    text = re.sub(r"\]\([^)]*\)", "] ", text)
    text = re.sub(r"<[^>]+>", " ", text)
    return [w for w in text.split() if re.search(r"[A-Za-z0-9]", w)]


PAGE_WORDS_MIN = 1500            # an essay, not a list of lines: checked from below only, no cap (the owner, 18 Dec)
SECTION_WORDS_MIN = 60           # a section is running prose, not a line (150 until 19 Dec; the owner's essay has
                                 # short sections, "One history" and "Why it works", each a few sentences)


def test_the_method_page_has_no_word_cap() -> None:
    """The owner, 18 Dec: "There is no fucking cap anywhere. Especially not on things like a method page." The page is
    checked from below only (an essay, not a list of lines): no length bound of this module has an upper end."""
    caps = [n for n, v in globals().items() if n.endswith("_WORDS") and isinstance(v, tuple) and v
            and all(isinstance(x, int) for x in v)]
    assert not caps, f"a word cap on the method page: {caps}"


def test_the_page_is_an_essay_of_a_few_pages() -> None:
    n = len(_page_words(_method()))
    assert n >= PAGE_WORDS_MIN, f"METHOD.md has {n} words; an essay is at least {PAGE_WORDS_MIN}"
    short = [(s["number"], k) for s in _sections() if (k := len(_page_words(str(s["body"])))) < SECTION_WORDS_MIN]
    assert short == [], f"sections under {SECTION_WORDS_MIN} words: {short}"


SAID_TWICE_WORDS = 10    # a run of this many words in two paragraphs of the page is said twice


def _paragraphs(text: str) -> list[str]:
    text = re.sub(r"(?ms)^```.*?^```", "", text)
    out: list[str] = []
    for block in re.split(r"\n\s*\n", text):
        s = block.strip()
        if not s or s.startswith(("<a id=", "<!--", "#", "|")):
            continue
        out.append(s)
    return out


def _words(text: str) -> list[str]:
    text = re.sub(r"\]\([^)]*\)", "] ", text)                 # a link's address is not words
    return re.findall(r"[a-z0-9]+", text.replace("`", "").replace("*", "").lower())


def test_nothing_on_the_page_is_said_twice() -> None:
    """No sentence of the page stands twice, and no run of ten words stands in two of its paragraphs (17 Dec: "there
    are repeats in there ... twice")."""
    paras = _paragraphs(_method())
    sentences: dict[str, int] = {}
    for p in paras:
        for s in re.split(r"(?<=[.!?])\s+", " ".join(_words(p) and p.split())):
            key = " ".join(_words(s))
            if len(key.split()) >= 5:
                sentences[key] = sentences.get(key, 0) + 1
    twice = [s for s, k in sentences.items() if k > 1]
    assert twice == [], f"sentences said twice: {twice}"
    seen: dict[tuple[str, ...], int] = {}
    shared: set[str] = set()
    for i, p in enumerate(paras):
        w = _words(p)
        for j in range(len(w) - SAID_TWICE_WORDS + 1):
            key = tuple(w[j:j + SAID_TWICE_WORDS])
            if key in seen and seen[key] != i:
                shared.add(" ".join(key))
            seen.setdefault(key, i)
    assert shared == set(), f"runs of {SAID_TWICE_WORDS} words in two paragraphs: {sorted(shared)}"


CLOSING = "What holds each principle"


def test_every_principle_shows_what_holds_it() -> None:
    """The page closes with a table, what holds each principle: one row a section, "n. title", with its checks or,
    where no code holds a part yet, the reason."""
    method = _method()
    assert f"## {CLOSING}" in method, f"no closing heading {CLOSING!r}"
    table = method.split(f"## {CLOSING}", 1)[1]
    rows = [r for r in table.splitlines() if r.startswith("|") and not re.match(r"\|\s*-", r)][1:]
    assert len(rows) == len(_sections()), f"{len(rows)} rows for {len(_sections())} sections"
    for s, row in zip(_sections(), rows):
        assert f"{s['number']}. {s['title']}" in row, (s["number"], row[:80])
        for c in _held(s):
            assert c.split("::")[1] in row, (s["number"], c)
        if s.get("discipline"):
            assert "Not yet held by code" in row, (s["number"], row[:80])


# The three steps of test-driven physics, each by the phrases that carry its meaning (16 Dec: the public page describes
# the method, the private list instructs; the tie between them is one of meaning, not of wording).
STEP_PHRASES: tuple[tuple[tuple[str, ...], ...], ...] = (
    (("test",), ("target",), ("first", "before")),
    (("fail", "red"), ("physics",), ("green",)),
    (("expected failure",), ("target",), ("passing test that asserts the miss",)),
)


def _steps(text: str) -> list[str]:
    """The numbered steps of a text: each "n. ..." line with its continuation, the bold marks taken off."""
    out: list[str] = []
    for line in text.replace("**", "").splitlines():
        s = line.strip()
        if re.match(r"\d+\. ", s):
            out.append(s)
        elif s and out:
            out[-1] += " " + s
    return out


def test_the_three_steps_carry_the_private_lists_first_three() -> str | None:
    """The method's steps are three, told as a description, each carrying the phrases of its meaning; the page shows
    them; the private list's first three lines, which say the same as instructions, carry the same phrases."""
    ours = _steps(cast(str, _fn(_procedure(), "method_lines")()))
    assert [x[:3] for x in ours] == ["1. ", "2. ", "3. "], ours
    def missing(steps: list[str]) -> list[str]:
        return [f"step {k + 1}: {' or '.join(g)}" for k, groups in enumerate(STEP_PHRASES) for g in groups
                if not any(ph in steps[k].lower() for ph in g)]
    assert missing(ours) == [], missing(ours)
    assert all(x in _method() for x in ours), "METHOD.md carries the three steps"
    theirs = cast(Callable[[], "list[str] | None"], _fn(_procedure(), "private_four_lines"))()
    if theirs is None:
        return "skip"
    assert missing([x.replace("**", "") for x in theirs[:3]]) == [], "the private list's first three lines changed meaning"


# Words of four or more capitals that may stand on the method page and the home page's method section: the names of
# sources and theories. Anything else in capitals is shouting (16 Dec: "too much all caps").
ACRONYMS = {"PDG", "CODATA", "IAEA", "NIST", "AME", "GWTC", "CMB", "QED", "QCD", "SI", "BBN", "TOML", "JSON", "HTML",
            "LaTeX", "CPT", "README", "PDF", "PDFs"}
# The opening word of an instruction. A heading or a paragraph of the method describes what holds; it does not instruct.
IMPERATIVES = {"search", "find", "run", "keep", "write", "never", "every", "always", "put", "pin", "shake", "look",
               "use", "say", "read", "replace", "test", "make", "do", "don't", "fix", "change", "commit", "check",
               "list", "name", "give", "add", "go", "let", "see", "rank", "ask", "state", "take", "build", "start",
               "open", "link", "mark", "note", "record", "compare", "count", "price", "guard", "follow", "avoid"}
NAME = "test-driven physics"
NAME_MAX_METHOD, NAME_MAX_HOME = 2, 1


def _prose(text: str) -> str:
    """Markdown read as prose: code blocks, code spans and link addresses taken out."""
    text = re.sub(r"(?ms)^```.*?^```", " ", text)
    text = re.sub(r"`[^`]*`", " ", text)
    return re.sub(r"\]\([^)]*\)", "] ", text)


def _home_method() -> str:
    """The home page's method section as text: its headings and sentences, as tools/build_site_pages.py reads them."""
    pages = _load("build_site_pages")
    if not hasattr(pages, "_method_summary_lines"):     # since 18 Dec the home page carries the laws table, not a
        return ""                                       # method section (tools/test_site_data.py checks it is gone)
    pairs = cast(list[tuple[str, str]], _fn(pages, "_method_summary_lines")(str(ROOT), limit=4))
    return "\n".join(f"{h}\n{s}" for h, s in pairs)


def _shouting(text: str) -> list[str]:
    return sorted({w for w in re.findall(r"\b[A-Z][A-Za-z]*[A-Z]{3,}[A-Za-z]*\b|\b[A-Z]{4,}\b", _prose(text))
                   if w not in ACRONYMS})


def test_the_method_does_not_shout() -> None:
    # the page's own words: an entry of its references carries the cited work's title and venue as published (IEEE,
    # SIGPLAN), names of sources, and is written by the citation pass from paper/refs.bib, not by the method
    own = _method().split("\n## References\n", 1)[0]
    found = {"METHOD.md": _shouting(own), "home": _shouting(_home_method())}
    assert found == {"METHOD.md": [], "home": []}, found


def test_the_method_is_physics_in_git() -> None:
    """Target (the owner, 19 Dec: "It's not test-driven physics. It's physics in Git ... test-driven physics is but one
    part of the method"; the page says "what it is, what it does, why it works, what tools we found on the way"): the
    page's heading and its opening name the method physics in Git, the opening says its two halves, mapping and
    building; a section says why it works and another the tools found on the way; test-driven physics is the first
    tool, named in section 1."""
    page = _method()
    assert page.startswith("# Method: physics in Git\n"), page[:40]
    opening = page.split('<a id="rule-1">', 1)[0]
    for phrase in ("its name is physics in Git", "mapping", "building"):
        assert phrase in opening, f"the opening does not say: {phrase}"
    assert "roadmap" in opening and "ledger" in opening and "history" in opening
    heads = _headings(page)
    assert any(h.endswith("Why it works") for h in heads), "no section says why it works"
    assert any(h.endswith("Tools found on the way") for h in heads), "no section on the tools found on the way"
    first = page.split('<a id="rule-1">', 1)[1].split('<a id="rule-2">', 1)[0]
    assert "We call this test-driven physics" in first, "section 1 does not name its tool, test-driven physics"


def test_the_methods_name_is_said_once() -> None:
    """The name test-driven physics stands at most twice on the method page (its section and the sentence that
    introduces it) and at most once in the home page's method section."""
    method = _method().lower().count(NAME)
    home = _home_method().lower().count(NAME)
    assert method <= NAME_MAX_METHOD and home <= NAME_MAX_HOME, {"METHOD.md": method, "home": home}


def _openings(text: str) -> list[str]:
    """The headings and the paragraph openings of a Markdown text (code, tables, anchors out), each as its first
    words; a paragraph that opens with a bold sentence is read from the words after it."""
    text = re.sub(r"(?ms)^```.*?^```", "", text)
    out: list[str] = []
    for block in re.split(r"\n\s*\n", text):
        s = block.strip()
        if not s or s.startswith(("|", "<")):
            continue
        s = re.sub(r"^#+\s*", "", s)
        s = re.sub(r"^\d+\.\s+", "", s).replace("**", "").replace("*", "")
        s = re.sub(r"^[^.]*\.\s+(?=[A-Z`])", "", s) if block.lstrip().startswith("**") and not block.lstrip().startswith("**1") else s
        out.append(s[:60])
    return out


def test_the_method_describes_and_does_not_instruct() -> None:
    texts = {"METHOD.md": _method(), "home": _home_method().replace("\n", "\n\n")}
    found = [f"{k}: {o!r}" for k, t in texts.items() for o in _openings(t)
             if (w := re.findall(r"[A-Za-z'-]+", o)) and w[0].lower() in IMPERATIVES]
    assert found == [], found


def test_no_line_of_the_method_is_bold_whole() -> None:
    bold = [x for x in _method().splitlines() if re.fullmatch(r"\s*\*\*.*\*\*\s*", x)]
    assert bold == [], bold


# How the method page is written, stored where it is regenerated: procedure/README.md and render_method's docstring
# each name these points; rules.toml's header points to the README.
WAY_OF_WRITING = ("essay", "what is new", "science basics", "knowledge engineering", '"we"', "presents", "capitals",
                  "once", "short title", "what holds each principle", "nothing is said twice", "contributing.md",
                  "never edited by hand")


def test_the_way_of_writing_the_page_is_stored() -> None:
    readme = ROOT / "procedure" / "README.md"
    assert readme.is_file(), "no procedure/README.md"
    doc = str(getattr(_fn(_procedure(), "render_method"), "__doc__", "") or "")
    found = {name: [p for p in WAY_OF_WRITING if p not in " ".join(text.split()).lower()]
             for name, text in (("procedure/README.md", readme.read_text()), ("render_method", doc))}
    assert found == {"procedure/README.md": [], "render_method": []}, f"points not named: {found}"
    head = "\n".join(RULES.read_text().splitlines()[:15])
    assert "procedure/README.md" in head, "rules.toml's header does not point to procedure/README.md"


METHOD_HEADER = "generated from procedure/rules.toml by tools/procedure.py --method; do not edit"
RESTATE_WORDS = 12       # a run of this many words of the page, found in a front-door file, is a restatement


def test_method_md_is_generated_from_the_rules() -> None:
    method = _method()
    assert METHOD_HEADER in "\n".join(method.splitlines()[:3]), "METHOD.md's header does not say it is generated"
    assert method == str(_fn(_procedure(), "render_method")()), "METHOD.md is not tools/procedure.py --method's output"


TITLE_WORDS_MAX = 10       # words of a section's title (17 Dec: whole sentences as headings read badly in the contents;
                           # four until 19 Dec, when the owner approved the essay's headings, the longest of ten words)
HEADING_WORDS_MAX = 10     # a heading's words after its number


def test_every_section_has_a_short_title() -> None:
    bad: list[str] = []
    for s in _sections():
        title = str(s.get("title", "")).strip()
        words = re.findall(r"[A-Za-z0-9'-]+", title)
        if not title:
            bad.append(f"section {s['number']}: no title")
        elif len(title.split()) > TITLE_WORDS_MAX:
            bad.append(f"section {s['number']}: title of {len(title.split())} words: {title!r}")
        elif words[0].lower() in IMPERATIVES:
            bad.append(f"section {s['number']}: title opens with an imperative: {title!r}")
        if title.rstrip(".") == str(s.get("short", "")).rstrip("."):
            bad.append(f"section {s['number']}: title is the whole sentence")
    assert bad == [], bad


def _headings(text: str) -> list[str]:
    text = re.sub(r"(?ms)^```.*?^```", "", text)
    return re.findall(r"(?m)^#{1,6}\s+(.*?)\s*$", text)


def test_the_method_headings_are_short_titles() -> None:
    heads = _headings(_method())
    long = [h for h in heads if len(re.sub(r"^\d+\.\s+", "", h).split()) > HEADING_WORDS_MAX]
    assert long == [], f"headings over {HEADING_WORDS_MAX} words: {long}"
    for s in _sections():
        assert f"{s['number']}. {str(s.get('title', '')).strip()}" in heads, f"section {s['number']}: no heading 'n. title'"


def _section(text: str, start: str, ends: list[str]) -> str:
    i = text.find(start)
    assert i >= 0, f"{start!r} not on the page"
    j = min([k for k in (text.find(e, i + len(start)) for e in ends) if k >= 0] or [len(text)])
    return text[i:j]


def test_each_section_keeps_its_full_sentence() -> None:
    """Each section's short line, word for word and in bold, opens its first paragraph."""
    method = _method()
    stops = [f'<a id="rule-{s["number"]}">' for s in _sections()] + [f"## {CLOSING}"]
    bad: list[str] = []
    for s in _sections():
        sec = _section(method, f'<a id="rule-{s["number"]}">', stops)
        paras = [b.strip() for b in re.split(r"\n\s*\n", sec) if b.strip()]
        first = paras[2] if len(paras) > 2 else ""          # the anchor, the heading, then the first paragraph
        if not first.startswith(f"**{str(s['short']).strip()}**"):
            bad.append(f"section {s['number']}: does not open with its short line in bold: {first[:80]!r}")
    assert bad == [], bad


def test_every_section_anchor_stands_and_every_link_to_one_resolves() -> None:
    """Each section keeps its anchor rule-n on METHOD.md, and every link to #rule-n in a tracked text file names a
    section that exists."""
    method = _method()
    have = {int(n) for n in re.findall(r'<a id="rule-(\d+)"></a>', method)}
    assert have == {int(s["number"]) for s in _sections()}, f"anchors on METHOD.md: {sorted(have)}"
    files = subprocess.run(["git", "-C", str(ROOT), "ls-files", "*.md", "*.py", "*.toml", "*.tex", "*.html", "*.json"],
                           capture_output=True, text=True, check=True).stdout.split()
    bad: list[str] = []
    for f in files:
        path = ROOT / f
        if not path.is_file():
            continue
        for n in re.findall(r"(?:METHOD\.md|method\.html)#rule-(\d+)\b", path.read_text(errors="replace")):
            if int(n) not in have:
                bad.append(f"{f}: #rule-{n}")
    assert bad == [], f"links to a section that does not exist: {bad}"


def test_the_front_door_restates_no_principle() -> None:
    """README, CONTRIBUTING and AGENTS restate nothing of the page: no run of twelve words of its preface, steps or
    sections stands in them; each links to METHOD.md."""
    shingles: dict[tuple[str, ...], str] = {}
    for name, s in _prose_pieces().items():
        w = _words(s)
        for i in range(len(w) - RESTATE_WORDS + 1):
            shingles.setdefault(tuple(w[i:i + RESTATE_WORDS]), name)
    found: list[str] = []
    for name in FRONT_DOOR:
        text = (ROOT / name).read_text()
        assert "](METHOD.md" in text, f"{name} does not link to METHOD.md"
        w = _words(text)
        hit = {shingles[tuple(w[i:i + RESTATE_WORDS])] for i in range(len(w) - RESTATE_WORDS + 1)
               if tuple(w[i:i + RESTATE_WORDS]) in shingles}
        found += [f"{name}: {h!r}" for h in sorted(hit)]
    assert found == [], found


# What moved out of the method into CONTRIBUTING.md (17 Dec), each by a phrase that must stand there.
ORGANISATION_POINTS = {
    "changes reach main by a reviewed pull request": r"reviewed pull request",
    "the commit tool": r"tools/commit\.py",
    "the author is the citation's": r"CITATION\.cff",
    "a change runs the tests it touches": r"tools/touched_tests\.py",
    "the targets watch after a change to the package": r"tools/targets_watch\.py",
    "physics in the package, a run folder for its notes": r"sims/runNNNN/lab_notes\.md",
    "the package by its sides": r"physics/sides\.py",
    "measured values by source": r"physics/data/",
    "site navigation through one table": r"docs/SITE-NAV\.md",
    "a light and a dark theme": r"light and (?:a )?dark",
    "the method page regenerated": r"tools/procedure\.py --method",
}


def test_contributing_holds_the_organisation() -> None:
    text = " ".join((ROOT / "CONTRIBUTING.md").read_text().split())
    missing = [k for k, pat in ORGANISATION_POINTS.items() if not re.search(pat, text)]
    assert missing == [], f"CONTRIBUTING.md lacks: {missing}"


# The public documents: what a reader reads (the code that enforces a private preference may name it; a document may
# not). A sentence that speaks of a commit and of signing, or names an attribution trailer, is a personal preference.
PUBLIC_DOCS = ("README.md", "METHOD.md", "CONTRIBUTING.md", "AGENTS.md", "HOW-IT-WAS-MADE.md", "procedure/README.md",
               "procedure/building-the-site.md", "procedure/rules.toml", "docs/SITE-NAV.md", "paper/site-words.tex")


def test_no_public_file_mentions_signatures_in_commits() -> None:
    bad: list[str] = []
    for name in PUBLIC_DOCS:
        path = ROOT / name
        if not path.is_file():
            continue
        text = " ".join(path.read_text().split())
        for sent in re.split(r"(?<=[.;:!?])\s+", text):
            if (re.search(r"\bcommit", sent, re.I) and re.search(r"\bsign(?:ature|ed|ing)?s?\b", sent, re.I)) \
                    or re.search(r"co-author(?:ed)|attribution trailer|generated[- ]with line", sent, re.I):
                bad.append(f"{name}: {sent[:100]!r}")
    assert bad == [], bad


# -- the record search (principle 1), and the helping tool tools/brief.py (a tool's tests; no principle requires it)

WORDS = (("dark", "sphere"), ("spinning", "charge"))


@lru_cache(maxsize=1)
def _brief() -> str:
    brief = _load("brief")
    return str(_fn(brief, "build")("the dark sphere", [list(w) for w in WORDS], "Do the task."))


GENERIC_FOURTH = "**4. Whoever does this work keeps these lines.**"


def test_the_brief_opens_with_the_three_lines_and_a_fourth() -> None:
    """A brief opens with the private list's heading and four lines, word for word, when the private list is on this
    machine; else with the method's three steps from rules.toml and a generic fourth."""
    brief = _load("brief")
    fourth = _fn(brief, "fourth_line")
    assert fourth(None) == GENERIC_FOURTH and fourth([]) == GENERIC_FOURTH
    assert fourth(["**1. a**", "**2. b**", "**3. c**", "**4. d**"]) == "**4. d**"
    lines = cast(str, _fn(_procedure(), "method_lines")()).strip()
    private = cast(Callable[[], "list[str] | None"], _fn(_procedure(), "private_four_lines"))()
    heading = cast(Callable[[], "str | None"], _fn(_procedure(), "private_heading"))()
    if private and len(private) >= 4 and heading:
        assert _brief().startswith("\n".join([heading, *private[:4]]) + "\n"), _brief()[:600]
    else:
        assert _brief().startswith(lines + "\n" + fourth(private) + "\n"), _brief()[:600]


def test_the_brief_carries_its_search() -> None:
    text = _brief()
    m = re.search(r"(?m)^## Search done\b(.*?)(?=^## |\Z)", text, re.S)
    assert m, "no 'Search done' section"
    section = m.group(1)
    assert re.search(r"(?i)searched with:", section), "the search does not say which registry it used"
    for words in WORDS:
        assert f"registry.py find {' '.join(words)}" in section, words
        assert f"seen.py {' '.join(words)}" in section, words
    assert text.index("## Search done") < text.index("## Task"), "the search comes before the task"


def test_the_brief_lists_the_principles_and_keeps_failed_predictions_failed() -> None:
    text = _brief()
    line = cast(str, _fn(_procedure(), "failed_prediction")())
    assert line.startswith("A prediction that failed stays failed, in its test and its notes:")
    assert line in text
    for s in _sections():
        assert str(s["short"]).strip() in text, f"section {s['number']}'s short line not in the brief"
        assert _para(s["body"])[:200] not in text, f"section {s['number']}: the brief carries the short line only"
    assert "METHOD.md#rule-" in text, "the brief does not point to the sections' detail"
    assert text.rstrip().endswith("Do the task.")


def test_the_brief_search_ranks_all_words_and_newest_first() -> None:
    brief = _load("brief")
    sec = str(_fn(brief, "search_section")([["end", "nucleus", "crystal"], ["neutron", "star"]]))
    for query, n_words in (("end nucleus crystal", 3), ("neutron star", 2)):
        marker = f"registry.py find {query}:"
        assert marker in sec, sec
        block = sec.split(marker, 1)[1].split("\n\n", 1)[0]
        hits = [line for line in block.splitlines() if line.strip().startswith("[")]
        assert len(hits) == 8, (query, hits)
        assert all(line.strip().startswith(f"[{n_words}/{n_words}]") for line in hits), (query, hits)
        assert any("ONE-440" in line for line in hits), (query, hits)
        assert any("ONE-441" in line for line in hits), (query, hits)


def test_the_record_search_ranks_all_words_and_newest_first() -> None:
    """The record search named in principle 1, scripts/registry.py find: the records that hold every word come first, and among records that
    hold as many words, the newest first."""
    reg_mod_path = ROOT / "scripts" / "registry.py"
    spec = importlib.util.spec_from_file_location("scripts_registry", reg_mod_path)
    assert spec is not None and spec.loader is not None
    reg = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(reg)
    import io
    from contextlib import redirect_stdout
    buf = io.StringIO()
    with redirect_stdout(buf):
        reg.find(["neutron", "star"], limit=20)
    pairs = re.findall(r"\[(\d+)/2\] (\S+)", buf.getvalue())
    assert pairs and int(pairs[0][0]) == 2, buf.getvalue()[:400]
    dates = {r["id"]: r.get("date", "") for r in reg.load("all")}
    matched = [(int(k), dates[i]) for k, i in pairs]
    assert matched == sorted(matched, reverse=True), list(zip(pairs, matched))


# -- runs (principle 1: the run's notes) ---------------------------------------------------------------------------------------

def test_the_lab_notes_reading_on_examples() -> None:
    missing = _fn(_procedure(), "lab_notes_missing")
    good = "# Run\n## Searched first\nx\n## Predictions (before computing)\ny\n### Results\nz\n## Slips, limits\nnone recorded\n"
    assert missing(good) == []
    assert missing(good.replace("## Slips, limits", "## Limits")) == ["slips"]
    assert missing(good.replace("## Searched first", "## Search")) == []
    assert missing(good.replace("Predictions (before", "Predicted (before")) == []
    late = "# Run\n## Searched first\n## Results\n## Predictions\n## Slips\n"
    assert missing(late) == ["predictions before results"]
    assert missing("Searched first\nPredictions\nResults\nSlips\n") == ["searched first", "predictions", "results", "slips"]


def _tracked_runs() -> list[Path]:
    listed = _git("ls-files", "sims")
    if listed is None:
        names = {p.name for p in (ROOT / "sims").glob("run*") if p.is_dir()}
    else:
        names = {line.split("/")[1] for line in listed.splitlines() if line.count("/") >= 2}
    runs = [ROOT / "sims" / n for n in names if re.fullmatch(r"run\d+", n)]
    return sorted((r for r in runs if int(r.name[3:]) >= FIRST_CHECKED_RUN), key=lambda r: int(r.name[3:]))


def test_every_run_has_its_lab_notes() -> None:
    """Every run from 2700 that git holds (committed or staged; a run still being written is checked by tools/commit.py
    when it is committed) has lab_notes.md with the sections searched first, predictions (before the results), results
    and slips."""
    missing = _fn(_procedure(), "lab_notes_missing")
    bad: list[str] = []
    for run in _tracked_runs():
        notes = run / "lab_notes.md"
        if not notes.is_file():
            bad.append(f"{run.name}: no lab_notes.md")
            continue
        lack = cast(list[str], missing(notes.read_text()))
        if lack:
            bad.append(f"{run.name}: {', '.join(lack)}")
    assert bad == [], bad


def test_a_run_folder_holds_no_script_without_its_reason() -> None:
    """The physics goes into the package; a run from 2700 keeps no script unless its lab notes have a heading that says
    why the script stays there (a heading with the word script)."""
    bad: list[str] = []
    for run in _tracked_runs():
        scripts = sorted(p.name for p in run.glob("*.py"))
        notes = run / "lab_notes.md"
        said = notes.is_file() and re.search(r"(?mi)^#+ .*\bscript", notes.read_text()) is not None
        if scripts and not said:
            bad.append(f"{run.name}: {scripts}")
    assert bad == [], bad


def test_every_test_module_is_run_by_run_all() -> None:
    """Principle 5: the full suite (tests/run_all.py) runs every test module of the package: a module it does not import is a
    set of targets nobody runs (16 Dec: sixteen were missing, among them the day's CPT tests)."""
    import ast
    here = Path(__file__).resolve().parent
    tree = ast.parse((here / "run_all.py").read_text())
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.level == 1:
            pkg = (node.module or "").replace(".", "/")
            for a in node.names:
                imported.add(f"{pkg}/{a.name}" if pkg else a.name)
    files = {str(f.relative_to(here).with_suffix("")) for f in here.rglob("test_*.py")}
    assert sorted(files - imported) == [], sorted(files - imported)


# The methods borrowed from software engineering (18 Dec, the owner: "a new section, borrowing ideas from ... software
# engineering. And then list them ... each of these should be documented"): one section names each method, the tool
# that does it here and the test module that holds the tool; the physics shake is ours and stays in "Structure is found".
BORROWED_TITLE = "Tools found on the way"
BORROWED = (("mutation testing", "mutation_score.py", "test_se_mutation.py"),
            ("read graph", "read_graph.py", "test_se_read_graph.py"),
            ("test impact analysis", "impact_analysis.py", "test_se_impact.py"),
            ("coupling metrics", "coupling_metrics.py", "test_se_coupling.py"),
            ("design structure matrix", "dsm.py", "test_se_dsm.py"),
            ("covering array", "covering_array.py", "test_se_covering_array.py"),
            ("temporal coupling", "temporal_coupling.py", "test_se_temporal.py"))


def test_the_method_names_each_borrowed_method_with_its_tool() -> None:
    """The section "Tools found on the way" names each of the seven borrowed methods; each has its tool (a file that
    exists among the tools) and the section is held by the tool's test module; the page shows it. The tools' file
    names are no longer in the prose (the owner's essay of 19 Dec says each method in plain words)."""
    found = [s for s in _sections() if str(s.get("title", "")).strip() == BORROWED_TITLE]
    assert len(found) == 1, f"no section {BORROWED_TITLE!r}"
    s = found[0]
    body = " ".join(str(s["body"]).split()).lower()
    held = " ".join(_held(s))
    bad: list[str] = []
    for method, tool, test in BORROWED:
        if method not in body:
            bad.append(f"method not named: {method}")
        if not (TOOLS / tool).is_file():
            bad.append(f"{method}: no tool {tool}")
        if f"src/python/physics/tests/{test}::" not in held:
            bad.append(f"{method}: not held by {test}")
    assert bad == [], bad
    assert f"## {s['number']}. {BORROWED_TITLE}" in _method(), "METHOD.md does not show the section"


# Published work on the method page is cited as the papers cite it (the owner, 18 Dec: "there are citations that are
# just links to DOIs ... We have standards!"): by the key of its one entry in paper/refs.bib, written [@key] in
# rules.toml. The author and year in the sentence are made from that entry, and the page ends with the list of
# references, each whole and with its DOI, numbered in order of first citation (the site's page numbers them the same
# way, by the papers' own citation pass).
CITE_KEY = r"\[@([A-Za-z0-9:_-]+)\]"
BIB_FIELDS = {"article": ("author", "title", "journal", "volume", "pages", "year", "doi"),
              "inproceedings": ("author", "title", "booktitle", "pages", "year", "doi"),
              "book": ("author", "title", "publisher", "year")}


def _rules_prose() -> list[str]:
    d = _data()
    out = [str(d["preface"]), str(d["closing"])]
    for s in _sections():
        out += [str(s["short"]), str(s["body"]), str(s.get("discipline", ""))]
    return [_para(x) for x in out]


def _bib() -> dict[str, tuple[str, dict[str, str]]]:
    text = (ROOT / "paper" / "refs.bib").read_text(encoding="utf-8")
    out: dict[str, tuple[str, dict[str, str]]] = {}
    for m in re.finditer(r"(?ms)^@(\w+)\{([^,\s]+),(.*?)^\}", text):
        fields = {k.lower(): v for k, v in re.findall(r"(?m)^\s*(\w+)\s*=\s*\{(.*)\},?\s*$", m.group(3))}
        out[m.group(2)] = (m.group(1).lower(), fields)
    return out


def test_the_method_cites_published_work_by_key() -> None:
    """Target: every published work the method names is cited by the key of its entry in paper/refs.bib ([@key] in
    rules.toml), the entry whole (authors, title, where it appeared, year, and its DOI where it has one). No link to
    doi.org is pasted into the method's source, and none stands on METHOD.md outside its list of references; no
    author and year stand in parentheses without a key. METHOD.md ends with References: one entry a cited work, in
    order of first citation, each cited, each reached by the link at its citation."""
    prose = _rules_prose()
    assert "doi.org" not in RULES.read_text(), "rules.toml pastes a link to doi.org; cite the work by its key, [@key]"
    bare: list[str] = []
    for text in prose:
        flat = re.sub(r"\]\([^)]*\)", "]", text)                    # a link's address is not the sentence
        for m in re.finditer(r"\(([^()]*)\)", flat):
            for part in m.group(1).split(";"):
                if re.search(r"\b[A-Z][A-Za-z]+\b.*\b(?:1[5-9]|20)\d\d\b", part) and not re.search(CITE_KEY, part):
                    bare.append(part.strip())
    assert bare == [], f"an author and year with no key in rules.toml: {bare}"
    keys: list[str] = []
    for text in prose:
        for k in re.findall(CITE_KEY, text):
            if k not in keys:
                keys.append(k)
    assert keys, "the method cites no published work by key"
    bib = _bib()
    unknown = [k for k in keys if k not in bib]
    assert unknown == [], f"keys with no entry in paper/refs.bib: {unknown}"
    lacking = {k: [f for f in BIB_FIELDS.get(bib[k][0], ("author", "title", "year")) if not bib[k][1].get(f)]
               for k in keys}
    assert not any(lacking.values()), f"entries not whole: { {k: v for k, v in lacking.items() if v} }"
    method = _method()
    assert "[@" not in method, "METHOD.md shows a raw citation key"
    assert method.count("\n## References\n") == 1, "METHOD.md has no References section (or more than one)"
    text, refs = method.split("\n## References\n", 1)
    assert "doi.org" not in text, "METHOD.md links to doi.org outside its references"
    cited: list[str] = []
    for k in re.findall(r"\]\(#ref-([A-Za-z0-9:_-]+)\)", text):
        if k not in cited:
            cited.append(k)
    listed = re.findall(r'(?m)^<a id="ref-([A-Za-z0-9:_-]+)"></a>', refs)
    assert cited == keys, f"METHOD.md cites {cited}; rules.toml cites {keys}"
    assert listed == keys, f"METHOD.md lists {listed}; cited, in order of first citation: {keys}"
    entries = [e for e in refs.strip().split("\n\n") if e.strip()]
    assert len(entries) == len(keys), f"{len(entries)} entries for {len(keys)} works"
    for n, (k, entry) in enumerate(zip(keys, entries), 1):
        assert entry.startswith(f'<a id="ref-{k}"></a>[{n}] '), (k, entry[:60])
        doi = bib[k][1].get("doi")
        assert not doi or f"https://doi.org/{doi}" in entry, f"{k}: its DOI is not in its entry"
        assert bib[k][1]["year"] in entry, (k, entry)



def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
