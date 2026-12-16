"""The procedure as code: the firm rules of the method, each held by a check or named as discipline.

The rules are data, in the method's one public source, procedure/rules.toml (16 Dec): each rule has its public number,
the number of the private firm rule it carries (the public list is the private one filtered to the method, in the same
order), a short line (at most 120 characters: what a session or a brief loads), a one-line statement, a paragraph, and
what holds it: the tests or tools that enforce it (path::function, each run by physics.tests.run_all or tools/check.sh),
and, for what no code holds yet, "discipline" with the reason. METHOD.md is generated from it (tools/procedure.py
--method); README, CONTRIBUTING and AGENTS link to it and restate no rule. The public method states what a result must
meet and how it is checked, for anyone (16 Dec): it names no workflow (who does the work, how a task is handed on, how
one talks to an agent), which is the private setup's. Two readings hold the steps that were remembered and then
forgotten: tools/commit.py (commits: no signature, the author of CITATION.cff, the targets watch after a package
commit) and the lab notes of every run (searched first, predictions, results, slips), read by tools/procedure.py.
tools/brief.py is a helping tool that no rule requires; its tests check the tool, not a rule.

    test_every_rule_has_a_statement_and_what_holds_it   short, statement, paragraph; held_by or discipline with its reason
    test_the_short_lines_are_short                      each short at most 120 characters; --short at most 25 lines
    test_every_check_named_exists                       each path::function names a file and a function in it
    test_every_check_runs_in_run_all_or_check_sh        and runs in run_all's modules or in check.sh
    test_the_rules_follow_the_private_list              numbered 1, 2, ...; each carries a private rule, in order;
                                                        every private rule carried or named private_only with a reason
    test_the_rules_carry_the_method_only                no private working words (the owner, the agents' queue, ...)
    test_the_public_method_names_no_workflow            no brief, subagent, coordinator, orchestrator, chat, prompt, "to
                                                        an agent" in the rules, the lines, METHOD.md or the front door
    test_the_three_steps_carry_the_private_lists_first_three   the method's three steps, described, carry the phrases
                                                        of their meaning, as the private list's first three do
    test_the_method_does_not_shout                      no word of four capitals but the sources' names, on the page
                                                        and in the home page's method section
    test_the_methods_name_is_said_once                  test-driven physics: twice on the page, once on the home page
    test_the_method_describes_and_does_not_instruct     no heading or paragraph opens with an imperative verb
    test_no_line_of_the_method_is_bold_whole            no line bold from end to end
    test_every_rule_says_why_it_exists                  a why for each rule, not its statement again, on the page;
                                                        the page's opening is rules.toml's intro
    test_the_way_of_writing_the_page_is_stored          procedure/README.md and render_method's docstring name it
    test_method_md_is_generated_from_the_rules          METHOD.md is tools/procedure.py's render, its header says so
    test_every_rule_has_a_short_title                   a title of at most four words for each rule and each part
                                                        (17 Dec: whole sentences as headings read badly in the contents)
    test_the_method_headings_are_short_titles           every heading at most five words after its number: "n. title"
    test_each_rule_keeps_its_full_sentence              the short line, word for word in bold, opens its section
    test_every_rule_anchor_stands_and_every_link_to_one_resolves   rule-n anchors; links to #rule-n in tracked text
    test_the_front_door_restates_no_rule                README, CONTRIBUTING, AGENTS: no 12 words of a rule; a link
    test_the_commit_tool_refuses_a_signature            an attribution trailer or a generated-with line is refused
    test_the_commit_tool_takes_the_authors_name_from_the_citation
    test_the_commit_tool_watches_the_targets_after_a_package_commit
    test_no_commit_on_this_branch_carries_a_signature   since the merge base with main (or the last 200)
    test_the_record_search_ranks_all_words_and_newest_first   rule 2's search: all words first, then the newest
    the tool tools/brief.py (checked as a tool; no rule requires it):
    test_the_brief_opens_with_the_three_lines_and_a_fourth   the private heading and four lines, or the steps and a
                                                        generic fourth
    test_the_brief_carries_its_search                   two searches with different words, each named, the tree named
    test_the_brief_search_ranks_all_words_and_newest_first
    test_the_brief_lists_the_rules_and_keeps_failed_predictions_failed
    test_the_lab_notes_reading_on_examples              what counts as a heading of each section
    test_every_run_has_its_lab_notes                    every tracked run from 2700: searched, predictions, results, slips
    test_a_run_folder_holds_no_script_without_its_reason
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


def _rules() -> list[dict[str, Any]]:
    return cast(list[dict[str, Any]], _fn(_procedure(), "rules")())


def _held(rule: dict[str, Any]) -> list[str]:
    h = rule.get("held_by")
    return [h] if isinstance(h, str) else [str(x) for x in cast(list[Any], h or [])]


def _code_checks() -> list[tuple[str, str]]:
    return [(str(r["number"]), c) for r in _rules() for c in _held(r) if c != "discipline"]


def test_every_rule_has_a_statement_and_what_holds_it() -> None:
    assert RULES.exists(), "no procedure/rules.toml"
    rules = _rules()
    assert rules, "procedure/rules.toml holds no rule"
    for r in rules:
        n = r.get("number")
        assert isinstance(n, int) and n > 0, f"rule number {n!r}"
        assert isinstance(r.get("private"), int), f"rule {n}: the private rule it carries"
        for field in ("short", "statement"):
            st = str(r.get(field, "")).strip()
            assert st and "\n" not in st, f"rule {n}: one line of {field}"
        assert str(r.get("text", "")).strip(), f"rule {n}: no paragraph"
        held = _held(r)
        assert held or str(r.get("discipline", "")).strip(), f"rule {n}: neither held_by nor discipline"
        assert "discipline" not in held, f"rule {n}: discipline is its own field, with its reason"
        assert all("::" in c for c in held), f"rule {n}: held_by is path::function"


SHORT_MAX = 120          # characters of a rule's short line (16 Dec: what every session and brief loads is short)
SHORT_LINES_MAX = 25     # lines of tools/procedure.py --short: the four lines and the shorts


def test_the_short_lines_are_short() -> None:
    long = [(r["number"], len(str(r["short"]))) for r in _rules() if len(str(r.get("short", ""))) > SHORT_MAX]
    assert long == [], f"shorts over {SHORT_MAX} characters: {long}"
    out = str(_fn(_procedure(), "render_short")())
    lines = out.strip().splitlines()
    assert len(lines) <= SHORT_LINES_MAX, f"--short is {len(lines)} lines"
    lines = cast(str, _fn(_procedure(), "method_lines")()).strip()
    assert out.startswith(lines), "--short opens with the method's lines"
    for r in _rules():
        assert str(r["short"]) in out and str(r["statement"]) not in out, r["number"]


def test_every_check_named_exists() -> None:
    absent: list[str] = []
    for n, c in _code_checks():
        path, fn = c.split("::")
        f = ROOT / path
        if not f.is_file():
            absent.append(f"rule {n}: no file {path}")
            continue
        names = {x.name for x in ast.walk(ast.parse(f.read_text())) if isinstance(x, (ast.FunctionDef, ast.AsyncFunctionDef))}
        if fn not in names:
            absent.append(f"rule {n}: no function {fn} in {path}")
    for r in _rules():
        tool = r.get("tool")
        if tool is not None and not (ROOT / str(tool)).is_file():
            absent.append(f"rule {r['number']}: no tool {tool}")
    d = cast(dict[str, Any], _fn(_procedure(), "data")())
    held = cast(list[str], d.get("lines_held_by", []))
    assert held, "the method's lines name what holds them"
    for c in held:
        path, fn = c.split("::")
        if not (ROOT / path).is_file() or f"def {fn}(" not in (ROOT / path).read_text():
            absent.append(f"the method's lines: no {c}")
    tool = d.get("lines_tool")
    if tool is not None and not (ROOT / str(tool)).is_file():
        absent.append(f"the method's lines: no tool {tool}")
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
    for r in _rules():
        for c in _held(r):
            path = c.split("::")[0]
            if path.startswith("src/python/physics/tests/"):
                ok = path in run_all
            else:
                ok = re.search(rf"(?m)^[^#\n]*\b{re.escape(path)}\b", check_sh) is not None
            if not ok:
                wrong.append(f"rule {r['number']}: {path} runs in neither run_all nor tools/check.sh")
    assert wrong == [], wrong


def test_the_rules_follow_the_private_list() -> str | None:
    rules = _rules()
    numbers = [int(r["number"]) for r in rules]
    assert numbers == list(range(1, len(numbers) + 1)), f"numbered 1, 2, ...: {numbers}"
    carried = [int(r["private"]) for r in rules]
    assert carried == sorted(set(carried)), f"each carries one private rule, in order: {carried}"
    only = {int(k): str(v) for k, v in cast(dict[str, Any], _fn(_procedure(), "data")().get("private_only", {})).items()}
    assert all(v.strip() for v in only.values()), "a private-only rule says why it stays private"
    assert not set(only) & set(carried), f"carried and private-only: {set(only) & set(carried)}"
    private = cast(Callable[[], "list[int] | None"], _fn(_procedure(), "private_rule_numbers"))()
    if private is None:
        return "skip"                                # the private list is not on this machine
    assert private == list(range(1, len(private) + 1)), private
    assert sorted(set(carried) | set(only)) == private, (
        f"every private rule is carried or private-only: carried {carried}, private-only {sorted(only)}, private {private}")


PRIVATE_WORDS = (r"\bTom\b", r"\bGemini\b", r"\bsubagents?\b", r"\bQUEUE\b", r"physics-atom", r"physics-cloud",
                 r"\bswap\b", r"progress messages?", r"\bvm_stat\b", r"\bchat\b", r"theme B")


def test_the_rules_carry_the_method_only() -> None:
    """The public rules carry the method only: how the work is organised among its agents, the machine's memory and
    the owner's chat stay in the private list."""
    text = RULES.read_text()
    hits = [w for w in PRIVATE_WORDS if re.search(w, text)]
    assert hits == [], f"private working words in procedure/rules.toml: {hits}"


# A workflow word: how the work is organised and handed on, and how one talks to agents (16 Dec, the owner: "I don't
# want to dictate how people work or how they speak to their agents"). "agent" alone is allowed, as in "a person or an
# agent" alike; a path to the helping tool tools/brief.py is a file name, not a sentence about briefing.
WORKFLOW_WORDS = (r"\bbrief(?:s|ed|ing)?\b", r"\bsub-?agents?\b", r"\bcoordinators?\b", r"\borchestrat\w*",
                  r"\bto an agent\b", r"\bchats?\b", r"\bprompts?\b")
TOOL_PATH = re.compile(r"(?:tools/)?brief\.py")


def _workflow_hits(text: str) -> list[str]:
    text = TOOL_PATH.sub(" ", text)
    return [m.group(0) for w in WORKFLOW_WORDS for m in re.finditer(w, text, re.I)]


def test_the_public_method_names_no_workflow() -> None:
    """The public method states what a result must meet and how it is checked, for anyone, person or agent; who does
    the work, how a task is handed on and how one talks to agents is the private setup's, not in public files: no
    workflow word in rules.toml (its rules' shorts, statements, paragraphs and disciplines, the lines, the lead, the
    preface, the reasons a rule stays private, and the file whole), in METHOD.md, or in the front door."""
    d = cast(dict[str, Any], _fn(_procedure(), "data")())
    pieces: dict[str, str] = {"preface": str(d.get("preface", "")), "steps": str(d.get("steps", "")),
                              "intro": str(d.get("intro", "")),
                              "failed_prediction": str(d.get("failed_prediction", ""))}
    for k, v in cast(dict[str, Any], d.get("private_only", {})).items():
        pieces[f"private_only {k}"] = str(v)
    for r in _rules():
        for field in ("short", "why", "statement", "text", "discipline"):
            pieces[f"rule {r['number']} {field}"] = str(r.get(field, ""))
    pieces["procedure/rules.toml"] = RULES.read_text()
    pieces["METHOD.md"] = (ROOT / "METHOD.md").read_text()
    for name in FRONT_DOOR:
        pieces[name] = (ROOT / name).read_text()
    # what holds a rule or the lines: a check's name read as words (test_the_brief_... names a brief)
    for r in _rules():
        pieces[f"rule {r['number']} held_by"] = " ".join(_held(r)).replace("_", " ")
    pieces["lines_held_by"] = " ".join(str(c) for c in d.get("lines_held_by", [])).replace("_", " ")
    found = {k: h for k, v in pieces.items() if (h := _workflow_hits(v))}
    assert found == {}, f"workflow words in the public method: {found}"
    # a helping tool may stay public, but no rule requires it
    required = [str(r["tool"]) for r in _rules() if r.get("tool")] + [str(d.get("lines_tool", ""))]
    assert not [t for t in required if TOOL_PATH.search(t)], f"a rule requires the brief tool: {required}"


# The three steps of test-driven physics, each by the phrases that carry its meaning (16 Dec: the public page describes
# the method, the private list instructs; the tie between them is one of meaning, not of wording). A group is met when
# any of its phrases stands in the step, case ignored.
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
    """The method's public steps are three (targets written as tests first; each seen failing before the physics is
    written, then turning green; one still open kept as an expected failure, STEP_PHRASES), told as a description.
    Each carries the phrases of its meaning; the private list's first three lines, which say the same as
    instructions, carry the same phrases."""
    d = cast(dict[str, Any], _fn(_procedure(), "data")())
    assert "four_lines" not in d and "lines" not in d, "the public method has steps, described; the key is steps"
    ours = _steps(cast(str, _fn(_procedure(), "method_lines")()))
    assert [x[:3] for x in ours] == ["1. ", "2. ", "3. "], ours
    def missing(steps: list[str]) -> list[str]:
        return [f"step {k + 1}: {' or '.join(g)}" for k, groups in enumerate(STEP_PHRASES) for g in groups
                if not any(ph in steps[k].lower() for ph in g)]
    assert missing(ours) == [], missing(ours)
    method = (ROOT / "METHOD.md").read_text()
    assert all(x in method for x in ours), "METHOD.md carries the three steps"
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
    pairs = cast(list[tuple[str, str]], _fn(pages, "_method_summary_lines")(str(ROOT), limit=4))
    return "\n".join(f"{h}\n{s}" for h, s in pairs)


def _shouting(text: str) -> list[str]:
    return sorted({w for w in re.findall(r"\b[A-Z][A-Za-z]*[A-Z]{3,}[A-Za-z]*\b|\b[A-Z]{4,}\b", _prose(text))
                   if w not in ACRONYMS})


def test_the_method_does_not_shout() -> None:
    """No word of four or more capitals on the method page or the home page's method section, but the names of
    sources and theories (ACRONYMS)."""
    found = {"METHOD.md": _shouting((ROOT / "METHOD.md").read_text()), "home": _shouting(_home_method())}
    assert found == {"METHOD.md": [], "home": []}, found


def test_the_methods_name_is_said_once() -> None:
    """The name test-driven physics stands at most twice on the method page (its heading and the sentence that
    introduces it) and at most once in the home page's method section."""
    method = (ROOT / "METHOD.md").read_text().lower().count(NAME)
    home = _home_method().lower().count(NAME)
    assert method <= NAME_MAX_METHOD and home <= NAME_MAX_HOME, {"METHOD.md": method, "home": home}


def _openings(text: str) -> list[str]:
    """The headings and the paragraph openings of a Markdown text (code, tables, anchors and the held-by lines out),
    each as its first words."""
    text = re.sub(r"(?ms)^```.*?^```", "", text)
    out: list[str] = []
    for block in re.split(r"\n\s*\n", text):
        s = block.strip()
        if not s or s.startswith(("|", "<", "*Held by", "*Tool:", "*Not yet")):
            continue
        s = re.sub(r"^#+\s*", "", s)
        s = re.sub(r"^\d+\.\s+", "", s).replace("**", "").replace("*", "")
        s = re.sub(r"^[^.]*\.\s+(?=[A-Z`])", "", s) if block.lstrip().startswith("**") and not block.lstrip().startswith("**1") else s
        out.append(s[:60])
    return out


def test_the_method_describes_and_does_not_instruct() -> None:
    """No heading or paragraph of the method page, nor of the home page's method section, opens with an imperative
    verb (IMPERATIVES): a heading says what holds, a paragraph explains it."""
    texts = {"METHOD.md": (ROOT / "METHOD.md").read_text(), "home": _home_method().replace("\n", "\n\n")}
    found = [f"{k}: {o!r}" for k, t in texts.items() for o in _openings(t)
             if (w := re.findall(r"[A-Za-z'-]+", o)) and w[0].lower() in IMPERATIVES]
    assert found == [], found


WHY_OVERLAP_MAX = 0.5     # share of a why's words that may also stand in its rule's statement


def test_every_rule_says_why_it_exists() -> None:
    """Every rule carries a why: a paragraph for a reader on why the rule exists (what goes wrong without it, what it
    protects), not a repeat of its statement (at most half its words in the statement), and the page shows it."""
    method = (ROOT / "METHOD.md").read_text()
    render = str(_fn(_procedure(), "render_method")())
    para = lambda s: " ".join(str(s).split())                       # noqa: E731
    bad: list[str] = []
    for r in _rules():
        why = para(r.get("why", ""))
        if not why:
            bad.append(f"rule {r['number']}: no why")
            continue
        words = set(_words(why))
        shared = len(words & set(_words(str(r["statement"])))) / max(len(words), 1)
        if shared > WHY_OVERLAP_MAX:
            bad.append(f"rule {r['number']}: why repeats the statement ({shared:.0%})")
        if why not in render or why not in method:
            bad.append(f"rule {r['number']}: why not on the page")
    d = cast(dict[str, Any], _fn(_procedure(), "data")())
    intro = para(d.get("intro", ""))
    if not intro or intro not in render:
        bad.append("the page's opening is not rules.toml's intro")
    assert bad == [], bad


# How the method page is written, stored where it is regenerated (16 Dec): procedure/README.md and render_method's
# docstring each name these points; rules.toml's header points to the README.
WAY_OF_WRITING = ("seen from outside", "same list", "why each rule exists", '"we"', "presents", "capitals",
                  "once in the opening", "short title", "stating sentence", "in practice", "what holds it", "never edited by hand")


def test_the_way_of_writing_the_page_is_stored() -> None:
    readme = ROOT / "procedure" / "README.md"
    assert readme.is_file(), "no procedure/README.md"
    doc = str(getattr(_fn(_procedure(), "render_method"), "__doc__", "") or "")
    found = {name: [p for p in WAY_OF_WRITING if p not in " ".join(text.split()).lower()]
             for name, text in (("procedure/README.md", readme.read_text()), ("render_method", doc))}
    assert found == {"procedure/README.md": [], "render_method": []}, f"points not named: {found}"
    head = "\n".join(RULES.read_text().splitlines()[:15])
    assert "procedure/README.md" in head, "rules.toml's header does not point to procedure/README.md"


def test_no_line_of_the_method_is_bold_whole() -> None:
    """No line of the method page is bold from end to end: emphasis is for a few words, a heading is a heading."""
    bold = [x for x in (ROOT / "METHOD.md").read_text().splitlines() if re.fullmatch(r"\s*\*\*.*\*\*\s*", x)]
    assert bold == [], bold


METHOD_HEADER = "generated from procedure/rules.toml by tools/procedure.py --method; do not edit"
FRONT_DOOR = ("README.md", "CONTRIBUTING.md", "AGENTS.md")
RESTATE_WORDS = 12       # a run of this many words of a rule, found in a front-door file, is a restatement


def test_method_md_is_generated_from_the_rules() -> None:
    method = (ROOT / "METHOD.md").read_text()
    assert METHOD_HEADER in "\n".join(method.splitlines()[:3]), "METHOD.md's header does not say it is generated"
    assert method == str(_fn(_procedure(), "render_method")()), "METHOD.md is not tools/procedure.py --method's output"
    for r in _rules():
        assert f'id="rule-{r["number"]}"' in method, f"no anchor rule-{r['number']}"


TITLE_WORDS_MAX = 4        # words of a rule's title (17 Dec: "the titles of the method sections are whole sentences,
HEADING_WORDS_MAX = 5      # and it doesn't look good in the contents sidebar"); a heading's words after its number


def _parts() -> list[dict[str, Any]]:
    return cast(list[dict[str, Any]], _fn(_procedure(), "data")().get("part", []))


def test_every_rule_has_a_short_title() -> None:
    """Each rule and each part of the page has a title of at most four words: what the contents list shows. It names
    the rule and does not instruct (no imperative opening), and it is not the short line itself."""
    bad: list[str] = []
    for name, item in [(f"rule {r['number']}", r) for r in _rules()] + [(f"part {i}", p) for i, p in enumerate(_parts())]:
        title = str(item.get("title", "")).strip()
        words = re.findall(r"[A-Za-z0-9'-]+", title)
        if not title:
            bad.append(f"{name}: no title")
        elif len(title.split()) > TITLE_WORDS_MAX:
            bad.append(f"{name}: title of {len(title.split())} words: {title!r}")
        elif words[0].lower() in IMPERATIVES:
            bad.append(f"{name}: title opens with an imperative: {title!r}")
        if title.rstrip(".") == str(item.get("short", item.get("sentence", ""))).rstrip("."):
            bad.append(f"{name}: title is the whole sentence")
    assert bad == [], bad


def _headings(text: str) -> list[str]:
    text = re.sub(r"(?ms)^```.*?^```", "", text)
    return re.findall(r"(?m)^#{1,6}\s+(.*?)\s*$", text)


def test_the_method_headings_are_short_titles() -> None:
    """Every heading of METHOD.md is at most five words after its number; a rule's heading is "n. title", a part's
    heading its title."""
    method = (ROOT / "METHOD.md").read_text()
    heads = _headings(method)
    long = [h for h in heads if len(re.sub(r"^\d+\.\s+", "", h).split()) > HEADING_WORDS_MAX]
    assert long == [], f"headings over {HEADING_WORDS_MAX} words: {long}"
    for r in _rules():
        assert f"{r['number']}. {str(r.get('title', '')).strip()}" in heads, f"rule {r['number']}: no heading 'n. title'"
    for p in _parts():
        assert str(p.get("title", "")).strip() in heads, f"part {p.get('title')!r}: no heading"


def _section(text: str, start: str, ends: list[str]) -> str:
    i = text.find(start)
    assert i >= 0, f"{start!r} not on the page"
    j = min([k for k in (text.find(e, i + len(start)) for e in ends) if k >= 0] or [len(text)])
    return text[i:j]


def test_each_rule_keeps_its_full_sentence() -> None:
    """Each rule's short line (and each part's sentence), word for word and in bold, opens its section: the first
    paragraph under the heading begins with it."""
    method = (ROOT / "METHOD.md").read_text()
    rules = _rules()
    stops = [f'<a id="rule-{r["number"]}">' for r in rules] + [f"## {p.get('title', '')}" for p in _parts()]
    bad: list[str] = []
    for r in rules:
        sec = _section(method, f'<a id="rule-{r["number"]}">', stops)
        paras = [b.strip() for b in re.split(r"\n\s*\n", sec) if b.strip()]
        first = paras[2] if len(paras) > 2 else ""          # the anchor, the heading, then the first paragraph
        if not first.startswith(f"**{str(r['short']).strip()}**"):
            bad.append(f"rule {r['number']}: section does not open with its short line in bold: {first[:80]!r}")
    for p in _parts():
        sec = _section(method, f"## {p.get('title', '')}\n", ["\n## "])
        paras = [b.strip() for b in re.split(r"\n\s*\n", sec) if b.strip()]
        first = paras[1] if len(paras) > 1 else ""
        if not first.startswith(f"**{str(p.get('sentence', '')).strip()}"):
            bad.append(f"part {p.get('title')!r}: section does not open with its sentence in bold: {first[:80]!r}")
    assert bad == [], bad


def test_every_rule_anchor_stands_and_every_link_to_one_resolves() -> None:
    """Each rule keeps its stable anchor rule-n on METHOD.md (other pages cite METHOD.md#rule-n and method.html#rule-n),
    and every link to #rule-n in a tracked Markdown, Python or TOML file names a rule that exists."""
    method = (ROOT / "METHOD.md").read_text()
    have = {int(n) for n in re.findall(r'<a id="rule-(\d+)"></a>', method)}
    assert have == {int(r["number"]) for r in _rules()}, f"rule anchors on METHOD.md: {sorted(have)}"
    files = subprocess.run(["git", "-C", str(ROOT), "ls-files", "*.md", "*.py", "*.toml", "*.tex", "*.html"],
                           capture_output=True, text=True, check=True).stdout.split()
    bad: list[str] = []
    for f in files:
        path = ROOT / f
        if not path.is_file():
            continue
        for n in re.findall(r"(?:METHOD\.md|method\.html)#rule-(\d+)\b", path.read_text(errors="replace")):
            if int(n) not in have:
                bad.append(f"{f}: #rule-{n}")
    assert bad == [], f"links to a rule that does not exist: {bad}"


def _words(text: str) -> list[str]:
    text = re.sub(r"\]\([^)]*\)", "] ", text)                 # a link's address is not words
    return re.findall(r"[a-z0-9]+", text.replace("`", "").replace("*", "").lower())


def test_the_front_door_restates_no_rule() -> None:
    """README, CONTRIBUTING and AGENTS restate no rule: no run of twelve words of any rule (its short line, statement
    or paragraph), of the method's lines or of the failed-prediction line stands in them; each links to METHOD.md."""
    d = cast(dict[str, Any], _fn(_procedure(), "data")())
    sources = [str(d["steps"]), str(d["intro"]), str(d["failed_prediction"])]
    for r in _rules():
        sources += [str(r["short"]), str(r["why"]), str(r["statement"]), str(r["text"])]
    shingles: dict[tuple[str, ...], str] = {}
    for s in sources:
        w = _words(s)
        for i in range(len(w) - RESTATE_WORDS + 1):
            shingles.setdefault(tuple(w[i:i + RESTATE_WORDS]), s[:50])
    found: list[str] = []
    for name in FRONT_DOOR:
        text = (ROOT / name).read_text()
        assert "](METHOD.md" in text, f"{name} does not link to METHOD.md"
        w = _words(text)
        hit = {shingles[tuple(w[i:i + RESTATE_WORDS])] for i in range(len(w) - RESTATE_WORDS + 1)
               if tuple(w[i:i + RESTATE_WORDS]) in shingles}
        found += [f"{name}: {h!r}" for h in sorted(hit)]
    assert found == [], found


# -- commits (rules 6 and 7) -------------------------------------------------------------------------------------

def test_the_commit_tool_refuses_a_signature() -> None:
    commit = _load("commit")
    refusals = _fn(commit, "refusals")
    # the trailer is built in two pieces, as tools/check_forbidden.py builds its own list: whole, the word is refused
    trailer = "Co-" + "Authored-By: Someone <someone@example.invalid>"
    assert refusals("A plain message\n\nWith a body.") == []
    assert refusals(f"A message\n\n{trailer}") != []
    assert refusals("A message\n\n\U0001F916 Generated with a tool (https://example.invalid)") != []
    assert refusals("A message\n\nGenerated with something") != []
    assert refusals("Tables generated with the package") == []       # ordinary words, not a signature line
    assert refusals("") != []                                         # an empty message is refused too


def test_the_commit_tool_takes_the_authors_name_from_the_citation() -> None:
    commit = _load("commit")
    name, email = cast(tuple[str, str], _fn(commit, "author")())
    cff = (ROOT / "CITATION.cff").read_text()
    given = re.search(r"given-names:\s*(\S.*)", cff)
    family = re.search(r"family-names:\s*(\S.*)", cff)
    assert given and family
    assert name == f"{given.group(1).strip()} {family.group(1).strip()}"
    assert email == "physics@misera.org"


def test_the_commit_tool_watches_the_targets_after_a_package_commit() -> None:
    commit = _load("commit")
    touches = _fn(commit, "touches_package")
    assert touches(["src/python/physics/observer/atoms/lamb.py"]) and touches(["docs/MAP.md", "src/python/physics/config.py"])
    assert not touches(["docs/MAP.md", "sims/run2703/lab_notes.md", "src/lean/Physics/E8/Basic.lean"])
    cmd = [str(x) for x in _fn(commit, "watch_command")()]
    assert cmd[-2:] == ["tools/targets_watch.py", "--fast"] or cmd[-2:] == [str(TOOLS / "targets_watch.py"), "--fast"], cmd
    loud = _fn(commit, "is_loud")
    assert loud("targets: 66; ok 64, REACHED 1, ERROR 0; wall 9.8s") and loud("targets: 66; ok 65, REACHED 0, ERROR 1")
    assert loud("1 REACHED, 0 ERROR") and not loud("targets: 66; ok 60, REACHED 0, ERROR 0, skipped (SLOW) 6; wall 9.8s")


def _git(*args: str) -> str | None:
    try:
        out = subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True, timeout=60)
    except (OSError, subprocess.TimeoutExpired):
        return None
    return out.stdout if out.returncode == 0 else None


def test_no_commit_on_this_branch_carries_a_signature() -> str | None:
    """Every commit since the merge base with main (or, without main, the last 200) is free of an attribution trailer
    and of a generated-with line: the same reading the commit tool refuses by."""
    if _git("rev-parse", "HEAD") is None:
        return "skip"                                  # not a git checkout
    base = (_git("merge-base", "HEAD", "main") or _git("merge-base", "HEAD", "origin/main") or "").strip()
    span = [f"{base}..HEAD"] if base else ["-200"]
    log = _git("log", "--format=%H%x00%B%x01", *span) or ""
    refusals = _fn(_load("commit"), "refusals")
    signed: list[str] = []
    for entry in log.split("\x01"):
        if "\x00" not in entry:
            continue
        sha, body = entry.strip().split("\x00", 1)
        if [r for r in refusals(body) if "empty" not in r]:
            signed.append(sha[:10])
    assert signed == [], f"commits carrying a signature: {signed}"


# -- the record search (rule 2), and the helping tool tools/brief.py (a tool's tests; no rule requires the tool) --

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


def test_the_brief_lists_the_rules_and_keeps_failed_predictions_failed() -> None:
    text = _brief()
    line = cast(str, _fn(_procedure(), "failed_prediction")())
    assert line.startswith("A prediction that failed stays failed, in its test and its notes:")
    assert line in text
    for r in _rules():
        assert str(r["short"]).strip() in text, f"rule {r['number']}'s short line not in the brief"
        assert str(r["statement"]).strip() not in text, f"rule {r['number']}: the brief carries the short line only"
    assert "METHOD.md#rule-" in text, "the brief does not point to the rules' detail"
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
        assert any("CRY-NEW-506" in line for line in hits), (query, hits)
        assert any("CRY-NEW-507" in line for line in hits), (query, hits)


def test_the_record_search_ranks_all_words_and_newest_first() -> None:
    """Rule 2's search, scripts/registry.py find: the records that hold every word come first, and among records that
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


# -- runs (rule 6: lab notes) ---------------------------------------------------------------------------------------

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
    """Rule 6's full suite (tests/run_all.py) runs every test module of the package: a module it does not import is a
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



def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
