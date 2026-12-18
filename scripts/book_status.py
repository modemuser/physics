#!/usr/bin/env python3
"""The book's migration from the retired outline drafts is done (15 Dec: no file is marked \\fromspine). What is left is a
short check that the book stays whole:
  1. no file under paper/book is still marked \\fromspine;
  2. every .tex file under paper/book is \\input, from paper/book.tex or from a file it inputs;
  3. every section of registry/headlines.json (and each chapter's opening) has its file, and the file is \\input.
It prints the counts and any problem; --check exits non-zero on a problem.

    .venv/bin/python scripts/book_status.py [--check]
"""
import json, os, re, sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
paper = os.path.join(root, 'paper')
INPUT = re.compile(r'\\input\{([^}]+)\}')
COMMENT = re.compile(r'(?<!\\)%.*')


def slug(s):
    return re.sub(r'[^a-z0-9]+', '-', s.lower()).strip('-')


# a chapter whose folder under paper/book is not its title's slug (the folder was named before the chapter had sections
# in registry/headlines.json; a chapter's title is free, its folder stays)
FOLDER = {'One diagram, node by node': 'one-diagram'}


def name(path):
    """A file's name as \\input writes it: relative to paper/, without .tex."""
    return os.path.relpath(path, paper)[:-len('.tex')]


def inputs_from(top):
    """Every file \\input from paper/<top>.tex, followed through the files it inputs (comments skipped)."""
    seen, todo = set(), [top]
    while todo:
        f = todo.pop()
        p = os.path.join(paper, f + '.tex')
        if not os.path.exists(p): continue
        for line in open(p):
            for g in INPUT.findall(COMMENT.sub('', line)):
                g = g[:-4] if g.endswith('.tex') else g
                if g not in seen: seen.add(g); todo.append(g)
    return seen


def main():
    files = sorted(os.path.join(d, f) for d, _, fs in os.walk(os.path.join(paper, 'book')) for f in fs if f.endswith('.tex'))
    inputs = inputs_from('book')
    problems = []
    marked = [name(p) for p in files if re.search(r'^\\fromspine', open(p).read(), re.M)]
    problems += [f'{f}.tex: still marked \\fromspine' for f in marked]
    problems += [f'{name(p)}.tex: not \\input from paper/book.tex' for p in files if name(p) not in inputs]
    H = json.load(open(os.path.join(root, 'registry', 'headlines.json')))
    chapters = {}
    for h in H: chapters.setdefault(h['group'], []).append(h['key'])
    want = [f'book/{FOLDER.get(g) or slug(g)}/{k}' for g, ks in chapters.items() for k in ['opening'] + ks]
    for f in want:
        if not os.path.exists(os.path.join(paper, f + '.tex')): problems.append(f'{f}.tex: section file missing')
        elif f not in inputs: problems.append(f'{f}.tex: section not \\input from paper/book.tex')
    print(f'{len(files)} files under paper/book, {len(files) - len(marked)} rewritten, {len(marked)} still marked \\fromspine')
    print(f'{len(chapters)} chapters, {len(want)} sections and openings; {len(inputs)} files \\input from book.tex')
    for p in problems: print('  ' + p)
    print('book whole' if not problems else f'{len(problems)} problems')
    if '--check' in sys.argv and problems: sys.exit(1)


if __name__ == '__main__':
    main()
