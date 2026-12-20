"""The registry: check it, search it, draw the map.  See registry/README.md."""
import sys, os, re, json, glob, collections
root = os.environ.get('REGISTRY_ROOT') or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LEAN = root + '/src/lean'   # the Lean libraries; records cite their files as Physics/..., relative to this folder (lakefile.toml: srcDir)
DOCS = root + '/docs'   # the generated Markdown indexes (MAP.md, MAP-old.md, ESTABLISHED.md, SPINE-INDEX.md) and PREMISES.md
SITE = root + '/site'   # the generated pages, as GitHub Pages serves them (not tracked; tools/build_site.sh)
def lean_path(ref):
    """A record's Lean reference ('Physics/E8/Hub.three_eighths' or 'Physics/E8/Hub') -> the file's path from the repository root."""
    return 'src/lean/' + ref.partition('.')[0] + '.lean'
ROPES = [('BOT', 'bottom', 'The bottom: bits, ticks, the event of two, the net'), ('STA', 'statics', 'Gravity at rest'),
         ('EIN', 'einstein', 'Einstein in time'),
         ('QUA', 'quantum', 'Quantum'), ('WAL', 'wall', 'The wall and the region'), ('MAT', 'matter', 'Matter, charge, the tower'),
         ('COS', 'cosmology', 'Cosmology: the universe as a whole, its beginning and its end (no comparison with measurements yet)'),
         ('PRJ', 'project', 'Papers, cleanup, tooling'),
         # The bridges from the clean crystal to the old one (27 to 28 Nov), archived on the old map; ids stay CRY-nnn.
         ('REB', 'rebase', 'Bridges from the clean crystal to the old one (archived 28 Nov; ids CRY-nnn)')]
# Two maps since 28 Nov 2026.
# The old map: the ropes above, registry/layout-old.json, MAP-old.md, map-old.html. The new map: the rope below, registry/layout.json, MAP.md, map.html.
NEW_ROPES = [('CRY', 'crystal', 'The clean crystal: the machine built up the tower, a frame, the stack of frames, the view from inside')]
ALL_ROPES = ROPES + NEW_ROPES
WHICH = 'new'   # which map load(), placed() and places() speak of when not told
def ropes_of(which): return {'old': ROPES, 'new': NEW_ROPES, 'all': ALL_ROPES}[which or WHICH]
def layout_of(which): return root + ('/registry/layout-old.json' if (which or WHICH) == 'old' else '/registry/layout.json')
SORTS = ['premise', 'definition', 'reading', 'extra', 'borrowed', 'tower', 'net', 'project', 'duplicate']
SORT_SAY = {'extra': 'Further assumptions, adopted along the way: to be derived, folded into P1 to P4, or kept openly', 'project': 'Decisions about the project, not the model', 'definition': 'Definitions: what a word means', 'premise': 'Older wordings of the presuppositions P1 to P4', 'reading': 'Readings: the dictionary at the foot of a column', 'borrowed': 'Borrowed forms: to be derived or dropped', 'tower': 'Inputs from the tower', 'net': 'The net we calculate on (not the model)', 'duplicate': 'The same as another record'}
ORIGINS = ['ours', 'established', 'named', 'housekeeping']
ORIGIN_SAY = {'ours': 'Ours: the framework\'s own inputs', 'established': 'From established science', 'named': 'Only named: definitions and readings', 'housekeeping': 'Housekeeping: older wordings, duplicates, project decisions, the net\'s own numbers'}
KINDS = {'result', 'premise', 'debt', 'question', 'lead', 'inconsistency'}
STATUS = ['proven', 'computed', 'by-hand', 'adopted', 'put-in', 'open', 'parked', 'failed', 'withdrawn', 'settled']
OPEN_CLASS = ['limit', 'lead', 'by-hand', 'assumption', 'scope', 'stale']
MARK_DEBT = '◉'
MARK = {'proven': '■', 'computed': '▣', 'by-hand': '▤', 'adopted': '◆', 'put-in': '◇', 'open': '○', 'parked': '◌', 'failed': '✗', 'withdrawn': '⌀', 'settled': '✓'}
# Established results (1 Dec 2026; called diamonds until 10 Dec, still drawn as a diamond): published or measured results to reach, listed in registry/established.json BEFORE they are tested; not records, so no issues. States, in the order of the counts line.
ESTABLISHED_STATES = [('filled', 'filled', 'filled'), ('escaped', 'escaped', 'escaped: a no-go theorem that does not apply, for a stated reason'), ('part', 'in part', 'filled in part or on a condition'), ('different', 'different', 'different: the framework gives a definite other answer'),
                  ('evaded', 'evaded', 'evaded by incompleteness: a no-go theorem escaped only because something is not yet specified'), ('not_evaded', 'not evaded', 'not evaded: the no-go theorem bites'),
                  ('undecided', 'not decided', 'not decided'), ('broken', 'broken', 'broken: the framework cannot reach it as it stands'), ('hollow', 'hollow', 'hollow: listed, not yet tried')]
ESTABLISHED_TIERS = {1: 'could break the framework', 2: 'sharp formulas to reproduce', 3: 'programmes to compare with'}
def established():
    p = root + '/registry/established.json'
    return json.load(open(p)) if os.path.exists(p) else []
HL_LEVELS = {'lean': 'Lean', 'exact': 'computed exactly', 'numeric': 'computed, in digits', 'reading': 'a reading'}   # the ladder of a headline's claims, strongest first
def headlines():
    """The headlines (2 Dec 2026): the big findings, kept at the top of the new map so they are not forgotten; registry/headlines.json is the source of truth (id HL-nn, title, says, standing, open, records)."""
    p = root + '/registry/headlines.json'
    return json.load(open(p)) if os.path.exists(p) else []
def established_counts(ds):
    c = collections.Counter(d['state'] for d in ds)
    return f"{len(ds)} established results: " + ', '.join(f"{c[k]} {say}" for k, say, _ in ESTABLISHED_STATES)
def stands():
    """How each named result stands, one line by hand per record id (scripts/named_stands.json); the name itself is the record's "name"."""
    p = root + '/scripts/named_stands.json'
    return json.load(open(p)) if os.path.exists(p) else {}
def named_class(r):
    """The scoreboard's five heads for a named result: proven, computed, by hand, put in (or adopted), open (any other status)."""
    s = r['status']
    return s if s in ('proven', 'computed', 'by-hand') else 'put in' if s in ('put-in', 'adopted') else 'open'
NAMED_HEADS = ['proven', 'computed', 'by-hand', 'put in', 'open']
# One name, one box (1 Dec 2026). A record with "part_of" is an earned part of a named box, not a box of its own. Every named box has a green frame; its inside fills in four steps.
FILL_SAY = ['empty', 'first fill', 'second fill', 'full']
FILL_LEGEND = ["nothing on the tower's own objects yet", "the box, or one of its parts, is computed on the tower's own objects", "a part is proven in Lean on the tower's own objects (a `part_of` record with status proven)", "the whole name is proven, with nothing split off"]
def fill_level(r, parts):
    """The fill of a named box (not of a part): 0 empty, 1 first fill, 2 second fill, 3 full; None for a status with no fill (parked, failed, withdrawn, settled: drawn as before).
    Rule: a proven part -> 2; a proven box that has parts is not whole -> 2; a computed box or computed part -> 1; no parts and proven -> 3; any other live status -> 0."""
    if r['status'] in ('parked', 'failed', 'withdrawn', 'settled'): return None
    if r.get('whole') and r['status'] == 'proven': return 3  # the law itself is a Lean theorem on the tower's objects (the working rules, 1 Dec evening); its parts stay listed
    if any(q['status'] == 'proven' for q in parts): return 2
    if parts and r['status'] == 'proven': return 2
    if r['status'] == 'computed' or any(q['status'] == 'computed' for q in parts): return 1
    return 3 if r['status'] == 'proven' else 0
def parts_of(recs):
    d = collections.defaultdict(list)
    for r in recs:
        if r.get('part_of'): d[r['part_of']].append(r)
    return d
def load(which=None):
    recs = []
    for code, rope, _ in ropes_of(which):
        p = f'{root}/registry/results/{rope}.jsonl'
        if not os.path.exists(p): continue
        for n, line in enumerate(open(p), 1):
            if not line.strip(): continue
            try: r = json.loads(line)
            except Exception as e: print(f'{rope}.jsonl:{n}: not JSON: {e}'); continue
            r['_where'] = f'{rope}.jsonl:{n}'; recs.append(r)
    return recs
def placed(recs=None, which=None):
    """Where every record hangs, from registry/layout.json. Returns (columns, records in map order, problems); each record gets '_col'."""
    recs = load(which) if recs is None else recs; lay = json.load(open(layout_of(which))); probs = []
    cols = [dict(lay['spine'], row=0)] + [dict(c, row=i + 1) for i, row in enumerate(lay['rows']) for c in row]
    keys = [c['key'] for c in cols]; claim = {}; have = set((r['rope'], r['rung']) for r in recs)
    for c in cols:
        for f, g in c.get('rungs', []):
            if (f, g) in claim: probs.append(f'layout: rung {f}/{g} is in {claim[(f, g)]} and in {c["key"]}')
            if (f, g) not in have and (which or WHICH) == 'old': probs.append(f'layout: no rung {f}/{g} in the registry')
            claim[(f, g)] = c['key']
    pk = [p['key'] for p in lay.get('places', [])]
    for c in cols:
        if c.get('place') and c['place'] not in pk: probs.append(f"layout: rope {c['key']}: no place {c['place']}")
    whole = {c['file']: c['key'] for c in cols if c.get('file')}; ids = {r['id'] for r in recs}
    for i, k in lay.get('moves', {}).items():
        if i not in ids: probs.append(f'layout: moves {i}: no such record')
        if k not in keys: probs.append(f'layout: moves {i}: no rope {k}')
    order = {k: [] for k in keys}
    for n, r in enumerate(recs):
        k = lay.get('moves', {}).get(r['id']) or claim.get((r['rope'], r['rung'])) or whole.get(r['rope'])
        if k not in order: probs.append(f"{r['id']}: rung {r['rope']}/{r['rung']} hangs nowhere in registry/layout.json"); k = lay.get('rest', {}).get(r['rope'], keys[-1])
        r['_col'] = k; r['_n'] = n
    for c in cols:
        for f, g in c.get('rungs', []):
            if g not in order[c['key']]: order[c['key']].append(g)
    for r in recs:
        if r['rung'] not in order[r['_col']]: order[r['_col']].append(r['rung'])
    for k, o in order.items():   # what is presupposed heads its column (26 Nov); not in the row of what is owed
        if k != 'owed' and 'What is presupposed' in o: o.remove('What is presupposed'); o.insert(0, 'What is presupposed')
    recs = sorted(recs, key=lambda r: (keys.index(r['_col']), order[r['_col']].index(r['rung']), r['_n']))
    return cols, recs, probs
def places(which=None):
    """The places of the spine, in order, from registry/layout.json (empty for a layout without places)."""
    return json.load(open(layout_of(which))).get('places', [])
def lean_names():
    names = {}
    for lib in ('Physics', 'Laws', 'Reached', 'Mixed', 'TopDown', 'Contrib'):
        lib_dir = os.path.join(LEAN, lib)
        if not os.path.isdir(lib_dir):
            continue
        for f in glob.glob(lib_dir + '/**/*.lean', recursive=True):
            key = os.path.relpath(f, LEAN)[:-5]   # as records cite it: Physics/E8/Basic
            txt = open(f).read()
            s = set(re.findall(r'^\s*(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev|structure|instance|inductive)\s+([^\s:(\[{]+)', txt, re.M))
            for exp_body in re.findall(r'^\s*export\s+[\w.]+\s*\(([^)]*)\)', txt, re.M):
                for tok in exp_body.split():
                    s.add(tok)
                    if '.' in tok:
                        s.add(tok.split('.')[-1])
            names[key] = s
    return names
def check(allow_branch_placeholders=False):
    recs = load('all'); names = lean_names(); bad = 0; seen = {}
    prem = set(re.findall(r'^\| `([A-Z0-9]+)` \|', open(DOCS + '/PREMISES.md').read(), re.M))
    hl_keys = {h['key'] for h in headlines()}
    def err(r, m):
        nonlocal bad; bad += 1; print(f"{r['_where']} {r.get('id', '?')}: {m}")
    for r in recs:
        for k in ('id', 'rope', 'rung', 'title', 'statement', 'kind', 'status', 'direction'):
            if not r.get(k): err(r, f'no {k}')
        if r.get('direction') not in ('bottom-up', 'top-down', 'mixed'):
            err(r, f"direction {r.get('direction')!r} must be bottom-up, top-down, or mixed")
        if any(ref.startswith('Mixed/') for ref in (r.get('lean') or [])) and r.get('direction') != 'mixed':
            err(r, 'record citing Mixed/ must have direction mixed')
        i = r.get('id', '')
        if i in seen: err(r, f'id also at {seen[i]}')
        seen[i] = r['_where']
        code = dict((b, a) for a, b, _ in ALL_ROPES).get(r.get('rope'))
        id_ok = bool(re.fullmatch('(' + '|'.join(c for c, _, _ in ALL_ROPES) + r'|BOD|ONE)-\d{3,4}', i))
        is_placeholder = bool(re.fullmatch(r'(?:[A-Z]+-NEW-\d+|DRAFT-[A-Za-z0-9_-]+|N\d+-\d+(?:-\d+)?)', i))
        if not code: err(r, 'unknown rope')
        elif not id_ok and not (allow_branch_placeholders and is_placeholder):
            err(r, 'id is not a known prefix and three or four digits (placeholder ids allowed only with --branch)')
        if r.get('kind') not in KINDS: err(r, f"kind {r.get('kind')}")
        if r.get('status') not in STATUS: err(r, f"status {r.get('status')}")
        if r.get('status') == 'open' and r.get('weight') not in ('debt', 'question'): err(r, 'open without a weight (debt or question)')
        if 'weight' in r and r.get('status') not in ('open', 'parked', 'settled', 'withdrawn'):
            err(r, f"non-open status {r.get('status')!r} should not carry weight (use importance)")
        if 'weight' in r and r['weight'] not in ('debt', 'question'):
            err(r, f"invalid weight {r['weight']!r} (expected debt or question)")
        if 'importance' in r and r['importance'] not in ('major', 'minor'):
            err(r, f"invalid importance {r['importance']!r} (expected major or minor)")
        sec = r.get('section')
        if not isinstance(sec, str) or not sec.strip() or (sec != 'none' and sec not in hl_keys):
            err(r, f"invalid or missing section {sec!r}")
        for ax in r.get('also_in_sections') or []:
            if ax not in hl_keys:
                err(r, f"also_in_sections {ax!r}: unknown section")
        if 'origin' in r and r['origin'] not in ORIGINS:
            err(r, f"origin {r['origin']!r} not in {ORIGINS}")
        if r.get('status') == 'proven' and r.get('open') and r.get('open_class') not in OPEN_CLASS: err(r, 'proven with an open note, without open_class (' + ', '.join(OPEN_CLASS) + ')')
        if r.get('status') in ('put-in', 'adopted') and r.get('rung') != 'What is presupposed' and r.get('sort') not in SORTS: err(r, 'put in or adopted, without a valid sort')
        if r.get('status') in ('put-in', 'adopted') and r.get('origin') not in ORIGINS: err(r, 'put in or adopted, without a valid origin (' + ', '.join(ORIGINS) + ')')
        if r.get('status') in ('put-in', 'adopted') and r.get('origin') in ORIGINS and not r.get('origin_note'): err(r, 'origin without an origin_note')
        if r.get('forced') is not None:
            if r.get('status') not in ('put-in', 'adopted'): err(r, 'forced is for a put-in or adopted record')
            if r['forced'] not in ('proven', 'in-part'): err(r, 'forced must be proven or in-part')
            if not r.get('forced_by'): err(r, 'forced without forced_by (ids of the records that force it)')
        for l in r.get('lean', []):
            f, _, t = l.partition('.')
            if f not in names: err(r, f'no Lean file {f}')
            elif t and t not in names[f] and t.split('.')[-1] not in names[f]: err(r, f'no {t} in {f}')
            if r.get('rope') == 'crystal' and r.get('status') == 'proven' and f.startswith(('Laws/', 'TopDown/')):
                err(r, f'proven crystal record cannot cite top-down or target {f} in lean (use Reached/ or target_lean and keep open/parked)')
        for l in r.get('target_lean', []):
            f, _, t = l.partition('.')
            if f not in names: err(r, f'no target_lean file {f}')
            elif t and t not in names[f] and t.split('.')[-1] not in names[f]: err(r, f'no {t} in {f}')
        for n in r.get('runs', []):
            if not os.path.isdir(f'{root}/sims/run{n}'): err(r, f'no sims/run{n}')
        for p in r.get('rests', []):
            if p not in prem: err(r, f'premise {p} not in PREMISES.md')
    ids = set(seen); st = stands(); named = {}
    for r in recs:
        for s in r.get('see', []):
            if s not in ids: err(r, f'see {s}: no such record')
        for s in r.get('forced_by', []):
            if s not in ids: err(r, f'forced_by {s}: no such record')
        if 'name' in r:
            if not isinstance(r['name'], str) or not r['name'].strip(): err(r, 'name is not a plain word or words')
            elif (r['rope'] == 'crystal', r['name']) in named: err(r, f"name {r['name']!r} also on {named[(r['rope'] == 'crystal', r['name'])]}")
            else: named[(r['rope'] == 'crystal', r['name'])] = r['id']  # a name may stand once on each map
            if r['id'] not in st and not r.get('part_of'): err(r, 'named, without a line of how it stands in scripts/named_stands.json')
    byid = {r['id']: r for r in recs}
    for r in recs:
        for c in r.get('corrected_by') or []:
            if c not in byid: err(r, f'corrected_by {c}: no such record')
            elif r['id'] not in (byid[c].get('corrects') or []): err(r, f'corrected_by {c} missing back-link corrects')
        for c in r.get('corrects') or []:
            if c not in byid: err(r, f'corrects {c}: no such record')
            elif r['id'] not in (byid[c].get('corrected_by') or []): err(r, f'corrects {c} missing forward-link corrected_by')
        if 'part_of' in r:
            t = byid.get(r['part_of'])
            if t is None: err(r, f"part_of {r['part_of']}: no such record")
            elif not t.get('name'): err(r, f"part_of {r['part_of']}: not a named record")
            elif t.get('part_of'): err(r, f"part_of {r['part_of']}: is itself a part")
            elif t['rope'] != r['rope']: err(r, f"part_of {r['part_of']}: on another map")
            if r['id'] in st: err(r, 'a part has no line in scripts/named_stands.json (its box has it)')
    for r in recs:   # a target hit (1 Dec 2026): a published result reached from the tower; drawn as a green ◈
        if 'target_hit' in r:
            th = r['target_hit']
            if not isinstance(th, dict) or any(not isinstance(th.get(k), str) or not th[k].strip() for k in ('source', 'match', 'adds', 'checked')): err(r, 'target_hit needs source, match, adds and checked, all non-empty')
            elif th['checked'] not in ('abstract', 'paper'): err(r, 'target_hit checked must be abstract or paper')
            if r.get('status') not in ('computed', 'proven'): err(r, 'target_hit needs status computed or proven')
    for n, h in enumerate(headlines(), 1):   # registry/headlines.json
        if h.get('id') != f'HL-{n:02d}': bad += 1; print(f"registry/headlines.json #{n}: id should be HL-{n:02d} (unique, in order)")
        for k in ('title', 'says', 'standing', 'key'):
            if not isinstance(h.get(k), str) or not h[k].strip(): bad += 1; print(f"registry/headlines.json {h.get('id')}: no {k}")
        if [x.get('key') for x in headlines()].count(h.get('key')) > 1: bad += 1; print(f"registry/headlines.json {h.get('id')}: key {h.get('key')} is used twice (the key names the section's prose file spine/<key>.md and must stay fixed)")
        if not h.get('records'): bad += 1; print(f"registry/headlines.json {h.get('id')}: no records")
        for c in h.get('records', []) + h.get('putins', []):
            if c not in ids: bad += 1; print(f"registry/headlines.json {h.get('id')}: record {c} does not exist")
        for c in h.get('names', []):
            if c not in named.values() or c in {r['id'] for r in recs if r.get('part_of')}: bad += 1; print(f"registry/headlines.json {h.get('id')}: {c} is not a named box")
        dids = {d['id'] for d in established()}
        for c in h.get('established', []):
            if c not in dids: bad += 1; print(f"registry/headlines.json {h.get('id')}: established result {c} does not exist")
        byid = {r['id']: r for r in recs}
        for k, pt in enumerate(h.get('parts', []), 1):   # the ladder: a claim's level must be carried by its records
            if pt.get('level') not in HL_LEVELS: bad += 1; print(f"registry/headlines.json {h.get('id')} part {k}: level must be one of " + ', '.join(HL_LEVELS))
            if not pt.get('claim') or not pt.get('records'): bad += 1; print(f"registry/headlines.json {h.get('id')} part {k}: no claim or no records")
            for c in pt.get('records', []):
                if c not in ids: bad += 1; print(f"registry/headlines.json {h.get('id')} part {k}: record {c} does not exist")
            if pt.get('level') == 'lean' and not any(byid.get(c, {}).get('status') == 'proven' and byid.get(c, {}).get('lean') for c in pt.get('records', [])):
                bad += 1; print(f"registry/headlines.json {h.get('id')} part {k}: called Lean, but no cited record is proven with a Lean theorem")
    ds = established(); okst = {k for k, _, _ in ESTABLISHED_STATES}   # registry/established.json
    for n, d in enumerate(ds, 1):
        def derr(m):
            nonlocal bad; bad += 1; print(f"registry/established.json {d.get('id', '#' + str(n))}: {m}")
        if d.get('id') != f'H-{n:03d}': derr(f'id should be H-{n:03d} (unique, in order)')
        for k in ('name', 'source', 'statement', 'test', 'cost'):
            if not isinstance(d.get(k), str) or not d[k].strip(): derr(f'no {k}')
        if d.get('tier') not in (1, 2, 3): derr('tier must be 1, 2 or 3')
        if d.get('source_status') not in ('page', 'memory', 'checked'): derr('source_status must be page, memory or checked')
        if d.get('state') not in okst: derr(f"state {d.get('state')} not in " + ', '.join(sorted(okst)))
        for c in d.get('records', []):
            if c not in ids: derr(f'records {c}: no such record')
        for n_ in d.get('runs', []):
            if not os.path.isdir(f'{root}/sims/run{n_}'): derr(f'no sims/run{n_}')
        if d.get('state') != 'hollow' and not d.get('records') and not d.get('runs'): derr('a state other than hollow needs at least one record or run')
    partids = {r['id'] for r in recs if r.get('part_of')}
    # A named box drawn FULL (crystal, no part_of, proven, no parts) must cite at least one theorem in Physics/, Reached/, or Mixed/.
    pts_all = parts_of(recs)
    for r in recs:
        if r.get('rope') == 'crystal' and r.get('name') and not r.get('part_of') and fill_level(r, pts_all[r['id']]) == 3 and not any(l.startswith(('Physics/', 'Reached/', 'Mixed/')) for l in r.get('lean', [])):
            err(r, 'a named box drawn full must cite a theorem in Physics/, Reached/, or Mixed/')
    for i in st:
        if i not in ids or i not in named.values() or i in partids: bad += 1; print(f'scripts/named_stands.json: {i} is not a named record (or is a part)')
    for w in ('old', 'new'):
        for m in placed(which=w)[2]: bad += 1; print(m)
    print(f'{len(recs)} records checked; {bad} problems'); return bad
def find(words, limit=25):
    ws = [w.lower() for w in words]; out = []
    for idx, r in enumerate(load('all')):
        text = json.dumps({k: v for k, v in r.items() if k != '_where'}, ensure_ascii=False).lower()
        hit = sum(w in text for w in ws)
        if hit * 2 >= len(ws): out.append((hit, r.get('date') or '', idx, r))
    out.sort(key=lambda x: (x[0], x[1], x[2]), reverse=True)
    print(f'{len(out)} records hold at least half of: {", ".join(ws)}')
    for hit, _date, _idx, r in out[:limit]:
        lean, runs = r.get('lean') or [], r.get('runs') or []
        lean, runs = ([lean] if isinstance(lean, str) else list(lean)), ([runs] if isinstance(runs, (str, int)) else list(runs))
        src = ' '.join(lean[:3] + [f'run {n}' for n in runs[:4]])
        print(f"  [{hit}/{len(ws)}] {r['id']} {MARK.get(r['status'], '?')} {r['status']}: {r['title']}. {r['statement']}" + (f"  ({src})" if src else '') + (f"  OPEN: {r['open']}" if r.get('open') else ''))
def next_id(rope):
    # since the ONE series (19 Dec) a new record of any rope takes the next ONE-nnn; earlier series keep their ids
    nums = [int(r['id'][4:]) for r in load('all') if re.fullmatch(r'ONE-\d{3,4}', r['id'])]
    print(f'ONE-{max(nums, default=0) + 1:03d}')
def make_map():
    cols, recs, _ = placed(); by = collections.defaultdict(list)
    for r in recs: by[r['_col']].append(r)
    ROPES = [(c['key'], c['key'], c['name']) for c in cols]
    pname = {p['key']: p['name'] for p in places()}; place_of = {c['key']: c.get('place') for c in cols}
    def opens(rope, prev):  # the place a rope opens, or None when it hangs in the same place as the rope before
        if not pname: return None
        p = place_of.get(rope)
        if prev is not None and place_of.get(prev) == p: return None
        return pname.get(p, 'Outside the spine')
    L = ['# The map' if WHICH == 'new' else '# The top-down tree', '', 'Generated by `scripts/registry.py map` from `registry/results/`, hung as `registry/layout.json` says. Do not edit by hand.', '',
         'Marks: ' + ', '.join(f'{MARK[s]} {s}' for s in STATUS) + f'; {MARK_DEBT} an open debt (something rests on it), ○ an open question. The word *case* after a mark: a worked case, the rules tried on one set-up (see registry/README.md). The word *named* after a mark: a named result, one of the big names the climb aims at (see The names).', '', '## Where things stand', '',
         '| Rope | ' + ' | '.join(STATUS) + ' | all | worked cases |', '|---|' + '---|' * (len(STATUS) + 2)]
    prev = None
    for code, rope, name in ROPES:
        h = opens(rope, prev); prev = rope
        if h: L.append(f'| **{h}** |' + ' |' * (len(STATUS) + 2))
        c = collections.Counter(r['status'] for r in by[rope]); nc = sum(1 for r in by[rope] if r.get('case'))
        L.append(f'| [{name}](#{code.lower()}) | ' + ' | '.join(str(c[s]) if c[s] else '' for s in STATUS) + f' | {len(by[rope])} | {nc or ""} |')
    L += ['', f"Worked cases in all: {sum(1 for r in recs if r.get('case'))} of {sum(1 for r in recs if r['kind'] == 'result')} results."]
    th = [r for r in recs if r.get('target_hit')] if WHICH == 'new' else []
    nam = [r for r in recs if r.get('name') and not r.get('part_of')]; pts = parts_of(recs); fillon = WHICH == 'new'
    fl = {r['id']: fill_level(r, pts[r['id']]) for r in nam} if fillon else {}
    if nam:   # the names the climb aims at (26 Nov): where each hangs and how it stands; the name says which summit, never that it is reached
        st = stands(); nc = collections.Counter(named_class(r) for r in nam)
        lean_on = sum(1 for r in nam if r.get('whole') and r['status'] == 'proven' and r.get('open_class') in ('assumption', 'by-hand'))
        hl = headlines()
        if hl:
            L += ['', '## Headlines', '', f"{len(hl)} findings to keep in view, each with the records that carry it (`registry/headlines.json`; added and reworded by hand, checked by `scripts/registry.py check`). A headline says what stands and how; what is still open is said once, at its end.", '']
            g = None; byid = {r['id']: r for r in recs}; dby = {d['id']: d for d in established()}; pts = parts_of(recs); FILLW = {0: 'empty', 1: 'computed', 2: 'part in Lean', 3: 'whole'}
            for h in hl:
                if h.get('group') != g: g = h.get('group'); L += [f'### {g}', '']
                L += [f"**{h['id']}. {h['title']}** {h['says']}", '']
                for pt in h.get('parts', []):
                    L.append(f"- *{HL_LEVELS[pt['level']]}:* {pt['claim']}" + (f" ({pt['note']})" if pt.get('note') else '') + ' ' + ', '.join(f'`{c}`' for c in pt['records']))
                if not h.get('parts'): L.append(f"- *Standing:* {h['standing']}")
                if h.get('names'): L.append('- *Named laws under it:* ' + '; '.join(f"{byid[c]['name']} `{c}` ({FILLW[fill_level(byid[c], pts[c])]})" for c in h['names'] if c in byid))
                if h.get('established'): L.append('- *Established results:* ' + '; '.join(f"{dby[c]['name']} `{c}` ({dict((k, say) for k, say, _ in ESTABLISHED_STATES)[dby[c]['state']]})" for c in h['established'] if c in dby))
                if h.get('putins'): L.append('- *Puts in:* ' + ', '.join(f'`{c}`' for c in h['putins']))
                if h.get('open'): L.append(f"- *Ahead:* {h['open']}")
                L += ['- Records: ' + ', '.join(f'`{c}`' for c in h['records']) + '.', '']
            placedn = {c for h in hl for c in h.get('names', [])}; placedd = {c for h in hl for c in h.get('established', [])}
            restn = [r for r in recs if r.get('name') and not r.get('part_of') and r['id'] not in placedn]; restd = [d for d in established() if d['id'] not in placedd]
            if any(h.get('names') for h in hl): L += [f"Not yet under a headline: {len(restn)} named laws" + (': ' + '; '.join(f"{r['name']} `{r['id']}`" for r in restn) if restn else '') + f"; {len(restd)} established results" + (': ' + ', '.join(f"`{d['id']}`" for d in restd) if restd else '') + '.', '']
        L += ['', '## The names', '', f"The big names the climb aims at, each on the one record that states the law on the map. {len(nam)} named results: "
              + ', '.join(f'{nc[h]} {h}' for h in NAMED_HEADS if nc[h]) + f". Of the whole, {sum(1 for r in nam if r.get('whole') and not r.get('assumes'))} put in nothing beyond the tower; the others point to the records of what they put in (each counted once, under what is put in). "
              "A full box is a name reached: the law is a Lean theorem on the tower's own objects. For the others the name says which summit, not that it is reached.", '']
        if fillon:
            fc = collections.Counter(fl.values()); nin = fc[1] + fc[2]
            L += [f"**One name, one box.** {len(nam)} names: {fc[3]} full, {nin} in part, {fc[0]} empty" + (f", {fc[None]} drawn by status only" if fc[None] else '') + ". "
                  "An earned part of a box (a record with `part_of`) is listed under its box and is not a name of its own. Every box has a green frame; the inside fills in steps:", '']
            L += [f'- {FILL_SAY[i]}: {FILL_LEGEND[i]}' for i in range(4)] + ['']
        if th: L += [f"**{len(th)} targets hit** ({sum(1 for r in th if r['status'] == 'proven')} proven, {sum(1 for r in th if r['status'] == 'computed')} computed), beside the names: see Targets hit below.", '']
        L += ['| Place | Name | Record | Mark | How it stands |' if not fillon else '| Place | Name | Record | Mark | Fill | How it stands |', '|---|---|---|---|---|' if not fillon else '|---|---|---|---|---|---|']
        pl = None
        for r in nam:
            p_ = pname.get(place_of.get(r['_col']), 'Outside the spine') if pname else ''
            pt = ''.join(f" Earned part: `{q['id']}` {q['title']} ({MARK[q['status']]} {q['status']})." for q in pts[r['id']]) if fillon else ''
            L.append(f"| {p_ if p_ != pl else ''} | **{r['name']}** | `{r['id']}` {r['title']} | {MARK_DEBT if r['status'] == 'open' and r.get('weight') == 'debt' else MARK[r['status']]} {r['status']} | " + (f"{FILL_SAY[fl[r['id']]] if fl[r['id']] is not None else 'by status'} | " if fillon else '') + f"{st.get(r['id'], '')}{pt} |"); pl = p_
    if th:   # targets hit (1 Dec 2026): published results the tower reached without aiming at them
        L += ['', '## Targets hit', '', f"{len(th)} targets hit ({sum(1 for r in th if r['status'] == 'proven')} proven, {sum(1 for r in th if r['status'] == 'computed')} computed): a published result of physics reached from the tower without aiming at it, with its source. Neither a name (green box) nor an established result listed before it was tested; drawn as a green ◈.", '']
        for r in th:
            h = r['target_hit']
            L += [f"- ◈ `{r['id']}` {r['title']} ({MARK[r['status']]} {r['status']}). **Source:** {h['source']}. **Match:** {h['match']} **Adds:** {h['adds']} *Matched from the {'abstract' if h['checked'] == 'abstract' else 'paper'}.*"]
    ds = established() if WHICH == 'new' else []
    if ds:   # established results (1 Dec 2026; the word since 10 Dec): every published or measured result to reach, by state; the states are kept in registry/established.json
        L += ['', '## Established results', '', established_counts(ds) + '.', '', 'An established result is a published or measured result about objects the framework also has (a measured value, a published theorem or derivation, or a published objection), listed before it is tested (`registry/established.json`; the full text is `notes/HOLLOW-DIAMONDS.md`; drawn on the map as a diamond). Observations are targets, not put-ins. The list of everything green, named laws and established results, is `ESTABLISHED.md`. States: ' + '; '.join(long for _, _, long in ESTABLISHED_STATES) + '.', '',
              '| id | name | tier | state | records |', '|---|---|---|---|---|']
        sayof = {k: say for k, say, _ in ESTABLISHED_STATES}
        for d in ds: L.append(f"| {d['id']} | {d['name']} | {d['tier']} | {sayof[d['state']]} | {', '.join('`' + c + '`' for c in d.get('records', []))} |")
    OWED = ('BOT-089',)   # P2: owed by the angle since 26 Nov 2026 (BOT-131), no longer presupposed
    pre = [r for r in recs if r['rung'] == 'What is presupposed' and r['id'] not in OWED]
    L += ['', '## What is presupposed', ''] + [f"- **{r['title']}.** {r['statement']}" for r in pre]
    owed = [r for r in recs if r['id'] in OWED]
    if owed:
        L += ['', '**Owed, no longer presupposed** (the first thing the angle has to deliver):', ''] + [f"- **{r['title']}.** {r['statement']}" for r in owed]
    put = [r for r in recs if r.get('sort')]
    og = lambda r: r.get('origin')
    ours = [r for r in put if og(r) == 'ours']; est = [r for r in put if og(r) == 'established']; nam = [r for r in put if og(r) == 'named']
    house = [r for r in put if og(r) == 'housekeeping']; unsorted = [r for r in put if og(r) not in ORIGINS]
    grp = lambda r: r.get('group') or r['id']
    ngrp = lambda rs: len(set(grp(r) for r in rs))
    L += ['', '## What the model takes on trust beyond P1 to P4', '',
          f"**Ours: {ngrp(ours)} questions** ({len(ours)} records). **From established science: {ngrp(est)} questions** ({len(est)} records). **Only named: {ngrp(nam)} questions** ({len(nam)} records). "
          "Put in and adopted are both inputs; the difference is only who decided (put in: nobody chose it on purpose; adopted: we said yes). "
          "Ours has to stand against established science. What is forced is not here at all: it is proven from the rest and sits in the rope sections below. "
          f"Folded away: {len(house)} housekeeping records (older wordings of P1 to P4, duplicates, project decisions, the net's own numbers)."
          + (f" {len(unsorted)} not sorted yet (no origin)." if unsorted else ''), '']
    def lines(rs, with_sort):
        for g in dict.fromkeys(grp(r) for r in rs):
            L.append(f'- *{g}*')
            for r in rs:
                if grp(r) == g: L.append('  - `%s` (%s%s) %s. %s' % (r['id'], 'put in' if r['status'] == 'put-in' else 'adopted', ', ' + r['sort'] if with_sort else '', r['title'], r.get('origin_note') or r.get('sort_note', '')))
        L.append('')
    for head, rs in (('Ours: the framework\'s own inputs', ours), ('From established science', est), ('Only named: definitions and readings', nam)):
        L += [f'### {head}', '']
        lines(rs, head.startswith('Ours') or head.startswith('From'))
    if unsorted:
        L += ['### Not sorted yet', '']; lines(unsorted, True)
    L += ['### Folded away: housekeeping', '']
    for s_ in ['premise', 'duplicate', 'project', 'net'] + [x for x in SORTS if x not in ('premise', 'duplicate', 'project', 'net')]:
        g_ = [r for r in house if r['sort'] == s_]
        if not g_: continue
        L += [f'**{SORT_SAY[s_]}** ({len(g_)})', '']
        lines(g_, False)
    L += ['## What is owed', '', 'Debts: open things that something else rests on. ' + f"{sum(1 for r in recs if r['status'] == 'open' and r.get('weight') == 'debt')} of them.", '']
    for code, rope, name in ROPES:
        owed = [r for r in by[rope] if r['status'] == 'open' and r.get('weight') == 'debt']
        if not owed: continue
        L.append(f'**{name}**')
        for r in owed: L.append(f"- {MARK_DEBT} `{r['id']}` {r['title']}: {r['statement']}" + (f" (#{r['issue']})" if r.get('issue') else ''))
        L.append('')
    must = [r for r in recs if r['status'] == 'proven' and r.get('open_class') == 'by-hand' and not r.get('open_covered') and r.get('open_weight') != 'light']
    unc = [r for r in recs if r['status'] == 'proven' and r.get('open_class') == 'assumption' and not r.get('open_covered')]
    todo = [r for r in recs if r['status'] == 'proven' and (r.get('open_class') in ('limit', 'lead') or (r.get('open_class') == 'by-hand' and not r.get('open_covered') and r.get('open_weight') == 'light'))]
    L += ['## On proven records', '', f"A proven record can carry an open note. {len(todo)} are boxes to tick (a limit of scope or a lead: □). {len(must)} rest on a step by hand that no record counts (to do), {len(unc)} on an assumption that no record counts.", '']
    L += ['**Steps by hand, to do**'] + [f"- `{r['id']}` {r['title']}: {r.get('open_why', '')}" for r in must] + ['']
    L += ['**Assumptions with no record of their own**'] + [f"- `{r['id']}` {r['title']}: {r.get('open_why', '')}" for r in unc] + ['']
    L += ['## Open questions', '', 'Open, with nothing resting on them yet.', '']
    for code, rope, name in ROPES:
        qs = [r for r in by[rope] if r['status'] == 'open' and r.get('weight') != 'debt']
        if not qs: continue
        L.append(f'**{name}**: ' + '; '.join(f"`{r['id']}` {r['title']}" for r in qs))
        L.append('')
    prev = None
    for code, rope, name in ROPES:
        h = opens(rope, prev); prev = rope
        if h: L += [f'## {h}', '']
        L += [f'<a id="{code.lower()}"></a>', f'## {name}', '']
        rungs = []
        for r in by[rope]:
            if r['rung'] not in rungs: rungs.append(r['rung'])
        for g in rungs:
            L += [f'### {g}', '']
            for r in by[rope]:
                if r['rung'] != g: continue
                src = ', '.join([f'`{l}`' for l in r.get('lean', [])[:4]] + ([f"runs {', '.join(map(str, r['runs'][:6]))}"] if r.get('runs') else []))
                L.append(f"- {MARK_DEBT if r['status'] == 'open' and r.get('weight') == 'debt' else MARK[r['status']]}{' case' if r.get('case') else ''}{' part of `' + r['part_of'] + '`' if r.get('part_of') else ' named' if r.get('name') else ''}{' ◈ target hit' if r.get('target_hit') and WHICH == 'new' else ''} `{r['id']}` **{r['title']}.** {r['statement']}" + (f" — {src}" if src else '') + (f" *Open: {r['open']}*" if r.get('open') else ''))
            L.append('')
    out = 'MAP.md' if WHICH == 'new' else 'MAP-old.md'
    os.makedirs(DOCS, exist_ok=True); open(DOCS + '/' + out, 'w').write('\n'.join(L) + '\n'); print(f'docs/{out} written: {len(recs)} records')
BIB = root + '/paper/refs.bib'   # the shared bibliography of the papers (the `cites` keys)
def bib_author_year():
    """paper/refs.bib as key -> 'Authors, year' (one or two surnames, else 'First et al.'), for ESTABLISHED.md."""
    import unicodedata
    out = {}
    if not os.path.exists(BIB): return out
    ACC = {'"': '\u0308', "'": '\u0301', '`': '\u0300', '^': '\u0302', '~': '\u0303', 'c': '\u0327', 'v': '\u030c', 'H': '\u030b', '.': '\u0307', 'u': '\u0306'}
    LIG = {'ss': 'ß', 'ae': 'æ', 'AE': 'Æ', 'oe': 'œ', 'o': 'ø', 'O': 'Ø', 'l': 'ł', 'L': 'Ł', 'aa': 'å', 'AA': 'Å', 'i': 'ı'}
    def plain(x):
        x = re.sub(r'\\([\"\'`^~.]|[cvHu](?=\{|\s))\s*\{?([A-Za-z])\}?', lambda m: unicodedata.normalize('NFC', m.group(2) + ACC[m.group(1)]), x or '')
        x = re.sub(r'\\(ss|ae|AE|oe|aa|AA|o|O|l|L|i)(?![A-Za-z])\s*', lambda m: LIG[m.group(1)], x)
        return re.sub(r'\s+', ' ', re.sub(r'\\[a-zA-Z]+\s*|[{}$\\]', '', x or '').replace('~', ' ')).strip()
    for m in re.finditer(r'^@(\w+)\{([^,\s]+),(.*?)\n\}', open(BIB, encoding='utf-8').read(), re.M | re.S):
        f = dict((k.lower(), v) for k, v in re.findall(r'^\s*(\w+)\s*=\s*\{(.*)\},?\s*$', m.group(3), re.M))
        au = [plain(a).split(',')[0].strip() for a in re.split(r'\s+and\s+', f.get('author') or f.get('editor') or '')]
        au = [a for a in au if a]; others = 'others' in au; au = [a for a in au if a != 'others']
        who = (au[0] + ' et al.' if len(au) > 2 or others else ' and '.join(au)) if au else plain(f.get('title', ''))[:40] or m.group(2)
        out[m.group(2)] = f"{who}, {plain(f.get('year', '')) or 'n.d.'}"
    return out
FILL_WORD = {3: 'whole', 2: 'a part proven', 1: 'computed', 0: 'open'}   # the fill of a named box in ESTABLISHED.md (fill_level), with None: by its status
EST_ORDER = ['not_evaded', 'undecided', 'filled', 'part', 'hollow']   # ESTABLISHED.md: what bites first, then what is reached, then what is untried; the rest after
def make_established():
    """ESTABLISHED.md (10 Dec 2026): one list of everything green: the named laws (records with a name and no part_of, on the new map)
    and the established results (registry/established.json), each with the papers underneath (`cites`, rendered from paper/refs.bib)."""
    recs = load('new'); pts = parts_of(recs); bib = bib_author_year(); ds = established(); hl = headlines()
    papers = lambda cs: '; '.join(bib.get(k, f'`{k}`') for k in (cs or [])) or '(none)'
    cell = lambda s: str(s).replace('|', '\\|').replace('\n', ' ')
    under = {}
    for h in hl:
        for c in h.get('names', []): under.setdefault(c, h.get('short') or h['id'])
    nam = [r for r in recs if r.get('name') and not r.get('part_of')]
    fl = {r['id']: fill_level(r, pts[r['id']]) for r in nam}
    fc = collections.Counter(fl.values()); sc = collections.Counter(d['state'] for d in ds)
    sayof = {k: say for k, say, _ in ESTABLISHED_STATES}; longof = {k: long for k, _, long in ESTABLISHED_STATES}
    L = ['# Everything green: the named laws and the established results', '',
         'Generated by `scripts/registry.py map` from `registry/results/crystal.jsonl`, `registry/established.json`, `registry/headlines.json` and `paper/refs.bib`. Do not edit by hand.', '',
         f"**{len(nam)} named laws** (records with a `name` and no `part_of`; drawn as green squares): " + ', '.join(f"{fc[k]} {FILL_WORD[k]}" for k in (3, 2, 1, 0)) + (f", {fc[None]} by status only" if fc[None] else '') + '. '
         f"**{len(ds)} established results** (published or measured results, listed before they are tested; drawn on the map as diamonds): " + ', '.join(f"{sc[k]} {sayof[k]}" for k, _, _ in ESTABLISHED_STATES if sc[k]) + '.', '',
         'Papers are the `cites` of each entry, keys of `paper/refs.bib`, given as authors and year.', '',
         '## Named laws', '',
         'A named law is whole when the law, as a textbook states it, is a Lean theorem on the tower\'s own objects. Fill: '
         '*whole* (the whole law is proven), *a part proven* (an earned part, a `part_of` record, is proven in Lean, or the box is proven with parts split off), '
         '*computed* (the box or a part is computed on the tower\'s objects), *open* (nothing on the tower\'s own objects yet). Parts: the `part_of` records, counted, with how many are proven.', '']
    for k in (3, 2, 1, 0, None):
        rs = [r for r in nam if fl[r['id']] == k]
        if not rs: continue
        L += [f"### {FILL_WORD[k].capitalize() if k is not None else 'By status only'} ({len(rs)})", '', '| Name | Record | Status | Parts | Under | Papers |', '|---|---|---|---|---|---|']
        for r in rs:
            ps = pts[r['id']]; npv = sum(1 for q in ps if q['status'] == 'proven')
            L.append(f"| **{cell(r['name'])}** | `{r['id']}` | {MARK[r['status']]} {r['status']} | {(str(len(ps)) + (f' ({npv} proven)' if npv else '')) if ps else ''} | {cell(under.get(r['id'], ''))} | {cell(papers(r.get('cites')))} |")
        L.append('')
    L += ['## Established results', '',
          'A published or measured result about objects the framework also has (a measured value, a published theorem or derivation, or a published objection), listed before it is tested; the full text is `notes/HOLLOW-DIAMONDS.md`. '
          'Grouped by state: what bites or is not decided first, then what is reached, then what is not yet tried, then the rest. Tier: ' + '; '.join(f'{k} {v}' for k, v in ESTABLISHED_TIERS.items()) + '.', '']
    order = EST_ORDER + [k for k, _, _ in ESTABLISHED_STATES if k not in EST_ORDER]
    for k in order:
        g = [d for d in ds if d['state'] == k]
        if not g: continue
        L += [f"### {sayof[k].capitalize()} ({len(g)})", '', f"*{longof[k].capitalize()}.*", '', '| id | Name | Tier | Records | Papers |', '|---|---|---|---|---|']
        for d in g:
            L.append(f"| {d['id']} | {cell(d['name'])} | {d.get('tier', '')} | {', '.join('`' + c + '`' for c in d.get('records', []))} | {cell(papers(d.get('cites')))} |")
        L.append('')
    os.makedirs(DOCS, exist_ok=True); open(DOCS + '/ESTABLISHED.md', 'w', encoding='utf-8').write('\n'.join(L) + '\n')
    print(f'docs/ESTABLISHED.md written: {len(nam)} named laws, {len(ds)} established results')
def lay_head(which):
    """The page's title and opening line, from the layout file ('title', 'intro'); the old map keeps the template's own."""
    lay = json.load(open(layout_of(which))); return {'title': lay.get('title'), 'intro': lay.get('intro')}
def make_html():
    import datetime
    cols, placed_recs, _ = placed()
    recs = [dict({k: v for k, v in r.items() if not k.startswith('_')}, rope=r['_col'], file=r['rope']) for r in placed_recs]
    if WHICH == 'new':   # the fill of every named box (see fill_level); a part has none, and is drawn inside its box, not as a box
        pts = parts_of(recs)
        for r in recs:
            if r.get('name') and not r.get('part_of'): r['fill'] = fill_level(r, pts[r['id']])
    data = {'records': recs, 'ropes': [{'code': c['key'], 'rope': c['key'], 'name': c['name'], 'short': c['short'], 'row': c['row'], 'place': c.get('place')} for c in cols], 'places': places(),
            'when': datetime.date.today().strftime('%-d %b %Y'), 'sorts': SORTS, 'sortSay': SORT_SAY, 'origins': ORIGINS, 'originSay': ORIGIN_SAY, 'stands': stands(), 'fillSay': FILL_SAY, 'fillLegend': FILL_LEGEND, 'issues': ''}
    tpl = open(root + '/scripts/map_template.html').read()
    out = 'map.html' if WHICH == 'new' else 'map-old.html'
    data['which'] = WHICH; data['other'] = {'href': 'map-old.html', 'label': 'the top-down tree'} if WHICH == 'new' else {'href': 'map.html', 'label': 'the new map (bottom-up crystal)'}
    data['head'] = lay_head(WHICH)
    if WHICH == 'new': data['headlines'] = headlines()
    if WHICH == 'new': data['diamonds'] = established(); data['diamondStates'] = [{'key': k, 'say': say, 'long': long} for k, say, long in ESTABLISHED_STATES]; data['diamondTiers'] = ESTABLISHED_TIERS   # keys read by the retired map_template.html
    os.makedirs(SITE, exist_ok=True); open(SITE + '/' + out, 'w').write(tpl.replace('/*DATA*/', json.dumps(data, ensure_ascii=False).replace('</', '<\\/')))
    print(f'site/{out} written: {len(recs)} records')
if __name__ == '__main__':
    argv = sys.argv[1:]
    if '--root' in argv:
        ri = argv.index('--root')
        root = os.path.abspath(argv[ri + 1])
        LEAN, DOCS, SITE = root + '/src/lean', root + '/docs', root + '/site'
        argv = argv[:ri] + argv[ri + 2:]
    cmd = argv[0] if argv else 'check'
    rest = argv[1:]
    if cmd == 'check': sys.exit(1 if check(allow_branch_placeholders=('--branch' in rest)) else 0)
    elif cmd == 'map':
        g = globals()
        for w in ('old', 'new'):
            g['WHICH'] = w; make_map()   # MAP.md, MAP-old.md; the pages map.html and map-old.html retired 10 Dec: one-map.html is the map
        g['WHICH'] = 'new'; make_established()   # ESTABLISHED.md: everything green, the named laws and the established results (10 Dec 2026)
        import subprocess
        for w in ('old', 'new'):
            subprocess.run([sys.executable, root + '/scripts/crystal.py', w], stdout=subprocess.DEVNULL); print('site/proofs.html written' if w == 'new' else 'site/proofs-old.html written')
        subprocess.run([sys.executable, root + '/scripts/one_map.py'])    # site/progress.html: earlier and current records through time, four zooms, the structure as drawn each day
    elif cmd == 'find': find(rest)
    elif cmd == 'next': next_id(rest[0])
