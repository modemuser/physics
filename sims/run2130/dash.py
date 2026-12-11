"""live progress: progress.json + dashboard.html (pattern of sims/run2127)"""
import json, time, html
class Dash:
    def __init__(s, title, stages, note, fn='progress.json', page='dashboard.html'):
        s.st = dict(title=title, started=time.time(), stages={k: 0. for k in stages}, timing={}, rows={}, note=note, done=None)
        s.fn = fn; s.page = page; s.w()
    def prog(s, k):
        def f(x): s.st['stages'][k] = x; s.st['now'] = time.time(); s.w()
        return f
    def timing(s, k, sec): s.st['stages'][k] = 1.; s.st['timing'][k] = sec; s.w()
    def rows(s, k, rows): s.st['rows'][k] = rows; s.w()
    def done(s, summary=None): s.st['done'] = time.time(); s.st['summary'] = summary; s.w()
    def w(s):
        st = s.st; json.dump(st, open(s.fn, 'w'), default=float)
        el = ((st['done'] or time.time()) - st['started']) / 60
        h = [f"<!doctype html><meta http-equiv=refresh content=20><title>{html.escape(st['title'])}</title>",
             "<style>body{font:14px system-ui;margin:2em}td,th{padding:2px 10px;text-align:right}</style>",
             f"<h2>{html.escape(st['title'])}</h2><p>elapsed {el:.1f} min{' — done' if st['done'] else ''}</p><table>"]
        for k, v in st['stages'].items():
            h.append(f"<tr><td>{k}</td><td><progress value='{v}' max='1'></progress> {100*v:.0f}%</td><td>{st['timing'].get(k,''):}</td></tr>")
        h.append("</table>")
        for k, rows in st['rows'].items():
            if not rows: continue
            keys = [c for c in rows[0] if c != 'rule']
            h.append(f"<h3>{k}</h3><table><tr>" + "".join(f"<th>{c}</th>" for c in keys) + "</tr>")
            for r in rows:
                h.append("<tr>" + "".join(f"<td>{r[c]:.3e}</td>" if isinstance(r.get(c), float) else f"<td>{r.get(c, '')}</td>" for c in keys) + "</tr>")
            h.append("</table>")
        h.append(f"<p style=color:gray>{html.escape(st['note'])}</p>")
        open(s.page, 'w').write("\n".join(h))
