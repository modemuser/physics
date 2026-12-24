"""A claim's status is said only by its mark (procedure, 16 Dec).

A reader of the book found parentheses that said "Lean" or "computed exactly" with no link to the runs. The rule: a claim's
standing (proven in Lean, computed exactly, computed in digits, by hand, a reading, put in, open, a prediction that
failed) is said only by its mark, \\mk{L CRY-n, ...}, whose letter is the standing and whose ids the site turns into
links to the records (scripts/webbook.lua: one-map.html#<id>). Never a typed "(Lean)" or "(computed exactly)".

The targets, each a test:
  1. no standing typed in any paper source: the standing lives in the mark. A typed standing is a standing word
     (proven, proved, Lean, computed, by hand, a reading, put in, open and their variants) in one of four shapes:
     a. a parenthesis that opens with it, "(Lean)", "(computed exactly for $n$ to 40)", "(Lean for the steps) \\mk{...}";
     b. a table cell that holds it, "& Lean \\mk{L ...} \\\\", "& computed \\\\", "& open \\\\";
     c. a sentence or heading led by it and a colon, "Computed exactly: the splits ...", "In Lean: ...", "A reading:
        that ...", "Proved in Lean: ...", "; computed in digits: ...".
     Leads "Put in:" and "Open:" that list what a section puts in or leaves open are the ledger's content, not the
     standing of a claim, and are not read. A word defined in a legend ("\\emph{interpretation} (a reading of a
     mathematical object ...)") is not a standing: such places are named in DEFINITIONS, not let through by a looser
     pattern;
  2. every mark (the legends that explain the letters aside) starts each of its groups (split by ';') with a letter
     L C D H R P O F and names at least one record id of the registry (registry/results/*.jsonl, old map included);
  3. a mark's letter claims no more than its records: the weakest record decides (a proven record allows any letter,
     a computed one C or D or weaker, by hand H or weaker, a put-in, adopted, open, parked or settled one R, P or O,
     a failed or withdrawn one F or O);
  4. a mark's ids are drawn on the page its links open (site/one-map.html, when the site is built), and that page shows
     the record with its runs and the package's tests that hold it.

Where no record could be found for a sentence, the sentence is listed in UNREACHED: the guards below pass on every
other mark, and the target over all of them stays an expected failure stating it, until each gets its record.
The papers' sheets (paper/sheets/) are generated tables and are not read.
"""
from __future__ import annotations

import base64
import glob
import gzip
import json
import os
import re

from physics.tests.targets import expected_failure, run_module

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), "..", "..", "..", ".."))
PAPER = os.path.join(ROOT, "paper")

STANDING = (r"proven in Lean|in Lean|proven|Lean|computed exactly|computed in digits|computed, in digits|computed|"
            r"by hand|a reading|put in|open")
# the three shapes of a typed standing (target 1)
TYPED = re.compile(r"\(\s*(?:" + STANDING + r")\b", re.I)                                    # a. a parenthesis
CELL = re.compile(r"&\s*(?:" + STANDING + r")\s*(?=\\mk(?![A-Za-z])|\\\\|&|;)", re.I)              # b. a table cell
LEAD = re.compile(r"(?:^|(?<=[.;:])\s+|(?<=\\item)\s+|(?<=\})\s*|(?<=\{)\s*)"                         # c. a lead and a colon
                  r"((?:proved in Lean|proven in Lean|in Lean|Lean|computed exactly|computed in digits|computed|"
                  r"by hand|a reading|proven|proved)\b[^.:\n{}]{0,40}):", re.I)
# Words defined in the legends, not standings: (file, the text the typed word opens).
DEFINITIONS: tuple[tuple[str, str], ...] = (
    ("paper/book/how-it-is-built.tex", "(a reading of a mathematical object as a physical one)"),
    ("paper/article/7-put-in-and-not-reached.tex", "(a reading of a mathematical object as a"),
    ("paper/book/negative-results/negative-results.tex", "(computed and further off)"),
    ("paper/article/7-put-in-and-not-reached.tex", "(computed and"),
    # the site's legends: the fill levels of a named law and the states of an observation, labels, not claims
    ("paper/site-words.tex", "(proven)"),
    ("paper/site-words.tex", "(computed)"),
    ("paper/site-words.tex", "(open, undecided, no-go holds, contradicted)"),
)
COORDINATOR = ("paper/note.tex", "paper/letter/", "paper/article/", "paper/book.tex", "paper/book/three-sides.tex",
               "paper/book/front.tex")
LETTERS = "LCDHRPOF"
ID = re.compile(r"(?<![A-Za-z-])[A-Z]{2,4}-(?:NEW-)?\d+\b")

# what each record status allows a mark's letter to claim (a weaker claim is allowed, a stronger one never)
ALLOWED = {"proven": set("LCDHRPOF"), "computed": set("CDHRPOF"), "by-hand": set("HRPOF"),
           "put-in": set("RPOF"), "adopted": set("RPOF"), "open": set("RPOF"), "parked": set("RPOF"),
           "settled": set("RPOF"), "failed": set("FO"), "withdrawn": set("FO")}

# Sentences whose mark names no record of the registry, none found by search (file, the words just before the
# mark): the target of test 2 is not reached for them. Each turns green when its sentence gets a record. Most say
# what a test of the package holds (the guards, the settings, the labels): the records of the method are still to write.
A2, A6 = "paper/article/1-from-counting-to-particles.tex", "paper/article/7-put-in-and-not-reached.tex"
L2, L6 = "paper/letter/1-from-counting-to-particles.tex", "paper/letter/7-put-in-and-not-reached.tex"
HB, PI = "paper/book/how-it-is-built.tex", "paper/book/what-is-put-in/put-ins.tex"
UNREACHED: tuple[tuple[str, str], ...] = (
    (A2, "the code holds each in that form"),
    (A2, "agrees with it on whole frames"),
    (A2, "the two neutral gluons among them"),
    (A2, "breaks the agreement somewhere"),
    (A2, "from their antiparticles; the machine can"),
    (A6, "the guard is itself tested on such a miss"),
    (A6, "a test reads the modules for the listing"),
    (A6, "does not read it from the settings fails a test"),
    (A6, "read as"),
    (A6, "values"),
    (A6, r"\nPriceSwitch{} switches, and \nPriceMeasured{} are measured reals"),
    (A6, "Born's rule and the reduced mass"),
    (A6, "or no test that compares it)"),
    (L2, "swapping any two breaks the agreement"),
    (L6, "it so"),
    (L6, "a borrowed law lists it"),
    (L6, "and Planck~\\cite{planck2020}"),
    (L6, r"\nPriceSwitch{} switches, and \nPriceMeasured{} are measured reals"),
    (L6, "Born's rule and the reduced mass"),
    (HB, "the guard is itself tested on such a miss"),
    (HB, "every module that uses it lists it, which a test checks"),
    (HB, "does not read it from the settings fails a test"),
    (HB, "a test scans the package for typed values"),
    (HB, "which comes from the frame"),
    (PI, "uses a borrowed law without listing it"),
    (PI, "settings"),
    (PI, r"\nPriceSwitch{} switches, and \nPriceMeasured{} measured reals"),
    (PI, "Born's rule and the reduced mass"),
    ("paper/book/negative-results/negative-results.tex", "or no test that compares it)"),
    ("paper/book/cosmology-the-universe-as-a-whole/cosmology-targets.tex", "the module it needs is not yet in the package"),
)


def sources() -> list[str]:
    out = []
    for f in sorted(glob.glob(os.path.join(PAPER, "**", "*.tex"), recursive=True)):
        if os.sep + "sheets" + os.sep not in f:
            out.append(f)
    return out


def _text(path: str) -> str:
    """The source with its comments blanked (line numbers kept)."""
    lines = open(path, encoding="utf-8").read().split("\n")
    return "\n".join(re.sub(r"(?<!\\)%.*$", "", ln) for ln in lines)


def _balanced(t: str, j: int) -> int:
    d = 0
    for e in range(j, len(t)):
        if t[e] == "{":
            d += 1
        elif t[e] == "}":
            d -= 1
            if d == 0:
                return e
    return len(t)


def marks() -> list[tuple[str, int, str, str]]:
    """Every mark of the papers: (file relative to the repository, line, body, the text it closes: from the end of the
    mark before it on its line, or the line's start); the legends and the definition aside. A legend is a line that
    explains at least four letters with bare marks."""
    out = []
    for f in sources():
        t = _text(f)
        rel = os.path.relpath(f, ROOT)
        found = []
        last = 0
        for m in re.finditer(r"\\mk(?![A-Za-z])\s*\{", t):
            j = m.end() - 1
            e = _balanced(t, j)
            start = max(last, t.rfind("\n", 0, m.start()) + 1)
            found.append((t.count("\n", 0, m.start()) + 1, t[j + 1:e].strip(), t[start:m.start()]))
            last = e + 1
        bare: dict[int, set[str]] = {}
        for line, body, _lead in found:
            if len(body) == 1 and body in LETTERS:
                bare.setdefault(line, set()).add(body)
        for line, body, lead in found:
            if body == "#1" or (len(body) == 1 and len(bare.get(line, ())) >= 4):
                continue
            out.append((rel, line, body, lead))
    return out


def records() -> dict[str, dict]:
    out: dict[str, dict] = {}
    for p in sorted(glob.glob(os.path.join(ROOT, "registry", "results", "*.jsonl"))):
        for ln in open(p, encoding="utf-8"):
            if ln.strip():
                r = json.loads(ln)
                out[str(r["id"])] = r
    return out


def groups(body: str) -> list[str]:
    return [g.strip() for g in body.split(";")]


def _listed(rel: str, lead: str) -> bool:
    return any(rel == f and lead.rstrip().endswith(phrase) for f, phrase in UNREACHED)


def typed_standings() -> list[str]:
    """Every typed standing (target 1), in its three shapes, the definitions of the legends aside."""
    out = []
    for f in sources():
        rel = os.path.relpath(f, ROOT)
        for n, ln in enumerate(_text(f).split("\n"), 1):
            hits = [(m.start(), "paren") for m in TYPED.finditer(ln)]
            hits += [(m.start(), "cell") for m in CELL.finditer(ln)]
            hits += [(m.start(1), "lead") for m in LEAD.finditer(ln)]
            for at, shape in sorted(hits):
                if any(rel == df and ln.startswith(dt, at) for df, dt in DEFINITIONS):
                    continue
                out.append(f"{rel}:{n}: {shape}: {ln[at:at + 60]}")
    return out


def bad_marks(skip_listed: bool) -> list[str]:
    recs = records()
    out = []
    for rel, line, body, lead in marks():
        if skip_listed and _listed(rel, lead):
            continue
        for g in groups(body):
            ids = ID.findall(g)
            if not re.match(r"^[" + LETTERS + r"](?:\s|$)", g):
                out.append(f"{rel}:{line}: no letter: [{g}]")
            if not ids:
                out.append(f"{rel}:{line}: no record: [{g}]")
            for i in ids:
                if i not in recs:
                    out.append(f"{rel}:{line}: {i} is not in the registry")
    return out


def disagreements() -> list[str]:
    recs = records()
    out = []
    for rel, line, body, _lead in marks():
        for g in groups(body):
            m = re.match(r"^([" + LETTERS + r"])(?:\s|$)", g)
            ids = [i for i in ID.findall(g) if i in recs]
            if not m or not ids:
                continue
            ok = set(LETTERS)
            for i in ids:
                ok &= ALLOWED[recs[i]["status"]]
            if m.group(1) not in ok:
                st = ", ".join(f"{i} {recs[i]['status']}" for i in ids)
                out.append(f"{rel}:{line}: [{g}] claims {m.group(1)}, its records allow {''.join(sorted(ok)) or 'none'} ({st})")
    return out


DIGITS = re.compile(r"^Computed,? in digits")


def exact_said_of_digits() -> list[str]:
    """Marks whose letter C (computed exactly) stands on a record whose statement opens 'Computed in digits'."""
    recs = records()
    out = []
    for rel, line, body, _lead in marks():
        for g in groups(body):
            if not re.match(r"^C(?:\s|$)", g):
                continue
            ids = [i for i in ID.findall(g) if i in recs and DIGITS.match(recs[i].get("statement", ""))]
            if ids:
                out.append(f"{rel}:{line}: [{g}] says computed exactly; computed in digits: {', '.join(ids)}")
    return out


def test_no_mark_says_exact_of_a_record_computed_in_digits() -> None:
    """Target 3, finer (a hostile read of the note, 20 Dec): the registry's status 'computed' holds both the exact and
    the digits; a record says which in its statement's first words. A mark C on a record computed in digits claims more
    than the record: it is D."""
    bad = exact_said_of_digits()
    assert not bad, "marks that say computed exactly of a record computed in digits, " + _say(bad)


def _say(bad: list[str]) -> str:
    return f"{len(bad)}:\n  " + "\n  ".join(bad[:40]) + ("\n  ..." if len(bad) > 40 else "")


def test_no_standing_typed_in_parentheses() -> None:
    """Target 1: a claim's standing is said by its mark only, never typed: in a parenthesis, a table cell or a lead."""
    bad = typed_standings()
    theirs = [b for b in bad if b.startswith(COORDINATOR)]
    ours = [b for b in bad if not b.startswith(COORDINATOR)]
    assert not bad, (f"standings typed, {len(bad)}: in the note, the letter, the article and the front ({len(theirs)}):"
                     + "".join("\n  " + b for b in theirs) + f"\nin the book and the rest ({len(ours)}):"
                     + "".join("\n  " + b for b in ours[:60]) + ("\n  ..." if len(ours) > 60 else ""))


def test_the_definitions_list_is_current() -> None:
    """Every entry of DEFINITIONS still opens a typed word in its file: the allow-list holds no dead places."""
    dead = [f"{f}: {t!r}" for f, t in DEFINITIONS if t not in _text(os.path.join(ROOT, f))]
    assert not dead, "DEFINITIONS entries no longer in their files: " + "; ".join(dead)


def test_every_mark_has_a_letter_and_a_record() -> None:
    """Guard of target 2: every mark not listed in UNREACHED starts each group with a letter and names records."""
    bad = bad_marks(skip_listed=True)
    assert not bad, "marks with no letter or no record, " + _say(bad)


def test_the_unreached_list_is_current() -> None:
    """Every entry of UNREACHED still points at exactly one mark, and that mark still lacks its record."""
    recs = records()
    stale = []
    for f, phrase in UNREACHED:
        hits = [body for rel, _line, body, lead in marks() if rel == f and lead.rstrip().endswith(phrase)]
        if len(hits) != 1:
            stale.append(f"{f}: {phrase!r} closes {len(hits)} marks")
        elif not any(not ID.findall(g) or any(i not in recs for i in ID.findall(g)) for g in groups(hits[0])):
            stale.append(f"{f}: {phrase!r} now has its record (remove the entry)")
    assert not stale, "UNREACHED entries out of date: " + "; ".join(stale)


@expected_failure(lambda: f"{len(UNREACHED)} sentences have no record found yet (UNREACHED)")
def test_every_claim_names_its_record() -> None:
    """Target 2, whole: every mark of every paper names a record of the registry, with its letter."""
    bad = bad_marks(skip_listed=False)
    assert not bad, "marks with no letter or no record, " + _say(bad)


def test_mark_letters_agree_with_their_records() -> None:
    """Target 3: a mark claims no more than its weakest record."""
    bad = disagreements()
    assert not bad, "marks whose letter claims more than their records, " + _say(bad)


# --- A reading is not a put-in (the owner, 7 Dec: "Readings are not put in ... If you say that a reading is put in,
# everything in the core is put in"; procedure rule 10). The papers' legend: R a reading, P put in. What is put in is
# said by the ledger (physics.config) and by the registry's put-in records, nothing else.
#
# The note and the letter are read too (since their cadence rewrite landed, 18 Dec).
NOT_YET: tuple[str, ...] = ()   # the note and the letter were rewritten in cadence on 18 Dec and are read too
LEDGER_PUT = ("put in", "ansatz", "borrowed", "given")


def ledger_ties() -> dict[str, set[str]]:
    """record id -> the kinds of the ledger's settings that name it (in their meaning, to_find or found_by)."""
    from physics import config
    ties: dict[str, set[str]] = {}
    for s in config.DEFAULTS.values():
        for i in ID.findall(" ".join((s.meaning, s.to_find, s.found_by))):
            ties.setdefault(i, set()).add(s.kind)
    return ties


def record_kind(rid: str, recs: dict[str, dict], ties: dict[str, set[str]]) -> str:
    """What a record is for its mark: 'put in', 'reading' or 'result', mechanically, in this order:
      1. named by a ledger setting of kind put in, ansatz, borrowed or given: 'put in' (the ledger counts it);
      2. named by a ledger setting of kind interpretation, or sorted 'reading' by the registry itself
         (the record's own field `sort`): 'reading';
      3. any other premise or debt of the registry (its own field `kind`): 'put in';
      4. everything else (a result, a lead, a question): 'result', whose letter follows what its sentence says."""
    k = ties.get(rid, set())
    if k & set(LEDGER_PUT):
        return "put in"
    if "interpretation" in k or recs[rid].get("sort") == "reading":
        return "reading"
    if recs[rid]["kind"] in ("premise", "debt"):
        return "put in"
    return "result"


def _lettered_groups():
    """(file, line, letter, record ids in the registry, the text the mark closes) for every group of every mark read
    here (the note and the letter aside)."""
    recs = records()
    for rel, line, body, lead in marks():
        if rel.startswith(NOT_YET):
            continue
        for g in groups(body):
            m = re.match(r"^([" + LETTERS + r"])(?:\s|$)", g)
            if m:
                yield rel, line, m.group(1), [i for i in ID.findall(g) if i in recs], lead


def readings_marked_put_in() -> list[str]:
    recs, ties = records(), ledger_ties()
    out = []
    for rel, line, letter, ids, _lead in _lettered_groups():
        if letter == "P":
            bad = [i for i in ids if record_kind(i, recs, ties) == "reading"]
            if bad:
                out.append(f"{rel}:{line}: P {', '.join(ids)}: {', '.join(bad)} a reading")
    return out


def records_of_two_kinds() -> list[str]:
    recs, ties = records(), ledger_ties()
    seen: dict[str, dict[str, list[str]]] = {}
    for rel, line, letter, ids, _lead in _lettered_groups():
        if letter in "PR":
            for i in ids:
                seen.setdefault(i, {}).setdefault(letter, []).append(f"{rel}:{line}")
    return [f"{i} ({record_kind(i, recs, ties)}): P at {', '.join(d['P'][:3])}; R at {', '.join(d['R'][:3])}"
            for i, d in sorted(seen.items()) if "P" in d and "R" in d and record_kind(i, recs, ties) != "result"]


def ansatze_called_put_in() -> list[str]:
    recs, ties = records(), ledger_ties()
    out = []
    for rel, line, letter, ids, lead in _lettered_groups():
        if (letter == "P" and ids and all("ansatz" in ties.get(i, ()) for i in ids)
                and re.search(r"\bput in\b", lead.split(". ")[-1], re.I)):
            out.append(f"{rel}:{line}: P {', '.join(ids)}: ...{lead.strip()[-90:]}")
    return out


def test_a_reading_is_marked_R_not_P() -> None:
    """A reading is marked R, never P. The criterion, mechanical: a record is a reading when a ledger setting of kind
    interpretation names it or the registry sorts it 'reading', and no setting of kind put in, ansatz, borrowed or given
    names it (record_kind); no P group of the article, the book or the other papers (the note and the letter aside)
    names a reading. A sentence that states a reading and a put-in splits its mark: R for the one, P for the other."""
    bad = readings_marked_put_in()
    assert not bad, "readings marked P, " + _say(bad)


def test_one_record_one_kind() -> None:
    """A reading or a put-in (record_kind) is marked with one kind across the papers read here: never P in one place
    and R in another. A result is free: its sentence may state a put-in in one place and a reading in another."""
    bad = records_of_two_kinds()
    assert not bad, "records marked P in one place and R in another, " + _say(bad)


def test_an_ansatz_is_called_an_ansatz() -> None:
    """A P group whose records are all ledger ansatze (settings of kind ansatz) closes no sentence that calls its step
    "put in": an ansatz is counted in the ledger beside the put-ins and is called an ansatz of the ledger."""
    bad = ansatze_called_put_in()
    assert not bad, "ansatze called put in, " + _say(bad)


def _map_data() -> dict | None:
    page = os.path.join(ROOT, "site", "one-map.html")
    if not os.path.exists(page):
        return None
    m = re.search(r'const B64 = "([A-Za-z0-9+/=]+)"', open(page, encoding="utf-8").read())
    if not m:
        return None
    return json.loads(gzip.decompress(base64.b64decode(m.group(1))))


def _mark_ids() -> set[str]:
    return {i for _r, _l, body, _lead in marks() for i in ID.findall(body)}


def test_mark_links_open_their_records() -> None:
    """Target 4: every id in a mark is a record drawn on the page its link opens (one-map.html#<id>)."""
    data = _map_data()
    if data is None:
        return "skip"   # the site is not built here (tools/build_site.sh)
    have = {i: r for i, r in zip(data["ids"], data["R"]) if not r.get("gone")}
    missing = sorted(_mark_ids() - set(have))
    assert not missing, f"ids marked in the papers and not on the map, {_say(missing)}"


@expected_failure("the map's record panel shows the runs and the Lean files, not the package's tests that hold the record (site side)")
def test_mark_links_show_the_records_tests() -> None:
    """Target 4, whole: the page a mark opens shows the record with its runs and the package's tests that hold it."""
    data = _map_data()
    assert data is not None, "the site is not built"
    have = dict(zip(data["ids"], data["R"]))
    without = sorted(i for i in _mark_ids() if i in have and "ts" not in have[i])
    assert not without, f"records opened by a mark whose page names no tests, {_say(without)}"


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
