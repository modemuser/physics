#!/usr/bin/env python3
"""How far the book has come from the spine: per chapter, the sections and openings still marked \\fromspine (copied from
the spine, not yet rewritten), and any spine section the book does not \\input. --check exits non-zero only when a spine
section has no file or is not in book.tex (a marked section is progress still to make, not a problem).

    .venv/bin/python scripts/book_status.py [--check]
"""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import spine as S

root = S.root


def main():
    H = json.load(open(root + '/registry/headlines.json'))
    book = open(root + '/paper/book.tex').read() if os.path.exists(root + '/paper/book.tex') else ''
    inputs = set(re.findall(r'\\input\{([^}]+)\}', book))
    problems = []; rows = []; tot = [0, 0]
    chapters = {}
    for h in H: chapters.setdefault(h['group'], []).append(h)
    for g, hs in chapters.items():
        cs = S.slug(g); files = [f'book/{cs}/opening'] + [f'book/{cs}/{h["key"]}' for h in hs]
        marked = 0
        for f in files:
            p = f'{root}/paper/{f}.tex'
            if not os.path.exists(p): problems.append(f'{f}.tex: missing (run scripts/book_seed.py)'); continue
            if f not in inputs: problems.append(f'{f}.tex: not \\input in paper/book.tex')
            if re.search(r'^\\fromspine', open(p).read(), re.M): marked += 1
        rows.append((g, len(files), marked)); tot[0] += len(files); tot[1] += marked
    for g, n, m in rows: print(f'{n - m:3d} of {n:3d} rewritten  {g}')
    print(f'{tot[0] - tot[1]} of {tot[0]} sections and openings rewritten; {tot[1]} still from the spine')
    for p in problems: print('  ' + p)
    if '--check' in sys.argv and problems: sys.exit(1)


if __name__ == '__main__':
    main()
