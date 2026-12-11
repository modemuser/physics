#!/usr/bin/env python3
"""The book's rewrite guard: a rewrite in cadence may change the words, never what is claimed.

For every section file under paper/book/ changed since a base commit (default: the tag `book-before-rewrite`, else the
merge base with `main`, or --base REV), compare the old and the new text:

  marks      every record id in \\mk{...} (L, C, D, H, B, bare): none may be lost; new ones are listed for review
  citations  every key in \\cite{...}: none may be lost
  labels     every \\label{...}: none may be lost (other files point to them)
  equations  every display equation (\\[...\\], equation, align, gather), compared with spaces removed: none may be
             lost or changed; a moved equation is fine
  numbers    every number of two or more significant digits in the running text (3/8, 0.2076, 6\\sqrt2 ...):
             a number that appears only in the new text is listed for review (a rewrite must not invent one),
             and a number that the new text dropped is listed too (a dropped range or limit reads stronger)

Exit status 1 if anything was lost or changed (marks, citations, labels, equations); new marks and new numbers are
reported but do not fail. Usage: python3 tools/book_guard.py [--base REV] [files ...]
"""
import os, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def git(*a):
    return subprocess.run(["git", "-C", ROOT, *a], capture_output=True, text=True).stdout


def old_text(base, rel):
    r = subprocess.run(["git", "-C", ROOT, "show", f"{base}:{rel}"], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else ""


def strip_comments(t):
    return re.sub(r"(?<!\\)%.*", "", t)


def marks(t):
    ids = set()
    for m in re.finditer(r"\\mk\{([^}]*)\}", t):
        ids |= set(re.findall(r"[A-Z]{1,4}-\d+[a-z]?", m.group(1)))
    return ids


def cites(t):
    keys = set()
    for m in re.finditer(r"\\cite[pt]?\*?(?:\[[^\]]*\])?\{([^}]*)\}", t):
        keys |= {k.strip() for k in m.group(1).split(",") if k.strip()}
    return keys


def labels(t):
    return set(re.findall(r"\\label\{([^}]*)\}", t))


def equations(t):
    eqs = re.findall(r"\\\[(.*?)\\\]", t, re.S)
    eqs += re.findall(r"\\begin\{(?:equation|align|gather|multline)\*?\}(.*?)\\end\{(?:equation|align|gather|multline)\*?\}", t, re.S)
    return {re.sub(r"\s+", "", e).replace("\\,", "").replace("\\;", "").replace("\\!", "").replace("\\quad", "")
            .replace("\\qquad", "").rstrip(".,;") for e in eqs}


def numbers(t):
    t = re.sub(r"\\(?:label|ref|eqref|cite[pt]?|mk|input|includegraphics)\*?(?:\[[^\]]*\])?\{[^}]*\}", " ", t)
    return {n for n in re.findall(r"(?<![\w.])\d+(?:[./]\d+)+|(?<![\w.])\d{2,}", t)}


def main():
    args = sys.argv[1:]
    base = None
    if "--base" in args:
        i = args.index("--base"); base = args[i + 1]; del args[i:i + 2]
    if base is None:   # the tag set before the rewrite in cadence began, else the merge base with main
        base = git("rev-parse", "-q", "--verify", "book-before-rewrite").strip() or git("merge-base", "HEAD", "main").strip() or "HEAD"
    if args:
        files = args
    else:
        changed = git("diff", "--name-only", base, "--", "paper/book").split()
        changed += git("ls-files", "--others", "--exclude-standard", "paper/book").split()
        files = sorted({f for f in changed if f.endswith(".tex")})
    bad = 0
    for rel in files:
        new = strip_comments(open(os.path.join(ROOT, rel), encoding="utf-8").read()) if os.path.exists(os.path.join(ROOT, rel)) else ""
        old = strip_comments(old_text(base, rel))
        if not old:
            print(f"NEW FILE {rel}: no base to compare (review by hand)")
            continue
        lost = {
            "marks": marks(old) - marks(new),
            "citations": cites(old) - cites(new),
            "labels": labels(old) - labels(new),
            "equations": equations(old) - equations(new),
        }
        added_marks = marks(new) - marks(old)
        added_nums = numbers(new) - numbers(old)
        problems = {k: v for k, v in lost.items() if v}
        if problems:
            bad += 1
            print(f"FAIL {rel}")
            for k, v in problems.items():
                shown = sorted(v)[:6]
                print(f"   lost {k} ({len(v)}): " + " | ".join(s[:90] for s in shown))
        if added_marks:
            print(f"REVIEW {rel}: new marks {sorted(added_marks)}")
        if added_nums:
            print(f"REVIEW {rel}: numbers only in the new text {sorted(added_nums)[:12]}")
        ids_old = set(re.findall(r"\b(?:CRY|BOT|MAT|QUA|WAL|STA|COS|H)-\d+[a-z]?\b", old))
        ids_new = set(re.findall(r"\b(?:CRY|BOT|MAT|QUA|WAL|STA|COS|H)-\d+[a-z]?\b", new))
        if ids_old - ids_new:   # a record id the old text named, in a mark or in plain text, that the new text dropped
            print(f"LOST-IDS {rel}: {sorted(ids_old - ids_new)}")
        lost_nums = numbers(old) - numbers(new)
        if lost_nums:   # a dropped limit or range reads stronger than the old text: check each by hand
            print(f"LOST-NUMBERS {rel}: {sorted(lost_nums)[:20]}" + (f" (+{len(lost_nums) - 20})" if len(lost_nums) > 20 else ""))
    print(f"book guard: {len(files)} files against {base[:10]}; {bad} with something lost or changed")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
