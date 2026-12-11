"""Have we done this already?  Run BEFORE any new run, Lean file, or proposed result.

    .venv/bin/python scripts/seen.py flow lines body speed
    .venv/bin/python scripts/seen.py --all "radiated power" stress

Searches every place a result can be recorded: the Lean files (headers, theorem names),
BOXES.md, lab_notes.md, PREMISES.md, the plans, the lab notes of every run, the paper sources.
A line scores by how many of the words it holds; the best lines are shown, grouped by file.
Words are matched without regard to case; a quoted phrase is one word.  --all: only lines
holding every word.  Nothing is written."""
import sys, glob, os, re, collections
args = [a for a in sys.argv[1:] if not a.startswith('--')]
need_all = '--all' in sys.argv
if not args:
    print(__doc__); sys.exit(0)
words = [a.lower() for a in args]
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
files = (glob.glob(root + '/lean/**/*.lean', recursive=True) + glob.glob(root + '/*.md') + glob.glob(root + '/docs/*.md') + glob.glob(root + '/notes/*.md') + glob.glob(root + '/registry/results/*.jsonl')
         + glob.glob(root + '/sims/*/lab_notes.md') + glob.glob(root + '/sims/*/*.md')
         + glob.glob(root + '/paper/*.tex'))
hits = []
for f in sorted(set(files)):
    try:
        lines = open(f, errors='ignore').read().split('\n')
    except OSError:
        continue
    for i, line in enumerate(lines):
        low = line.lower()
        k = sum(1 for w in words if w in low)
        if k == 0 or (need_all and k < len(words)): continue
        if k >= max(2, len(words) - 1) or len(words) == 1 or need_all:
            hits.append((k, os.path.relpath(f, root), i + 1, line.strip()))
hits.sort(key=lambda h: (-h[0], h[1], h[2]))
by = collections.OrderedDict()
for k, f, i, line in hits[:60]:
    by.setdefault(f, []).append((k, i, line))
print(f"{len(hits)} lines hold at least {'all' if need_all else 'most'} of: {', '.join(words)}  (showing the best 60)")
for f, ls in by.items():
    print(f"\n{f}")
    for k, i, line in ls:
        print(f"  [{k}/{len(words)}] {i}: {line[:230]}")
