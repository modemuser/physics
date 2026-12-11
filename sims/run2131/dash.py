import json, os, time
T0 = time.time()
def update(name, frac, extra=None, path=os.path.dirname(os.path.abspath(__file__))):
    pj = os.path.join(path, 'progress.json')
    try: d = json.load(open(pj))
    except Exception: d = {}
    d[name] = {'frac': round(frac, 4), 'elapsed_s': round(time.time() - T0, 1), **(extra or {})}
    tmp = pj + '.%d' % os.getpid(); json.dump(d, open(tmp, 'w'), indent=1); os.replace(tmp, pj)
    rows = ''.join("<tr><td>%s</td><td><progress value='%s' max='1'></progress> %d%%</td><td>%s s</td><td>%s</td></tr>"
                   % (k, v['frac'], 100 * v['frac'], v['elapsed_s'], v.get('note', '')) for k, v in d.items())
    html = ("<!doctype html><meta http-equiv=refresh content=20><title>run2131</title><style>body{font:14px system-ui;margin:2em}"
            "td{padding:2px 10px}</style><h2>run2131: integer slides on eight links</h2><table>%s</table>" % rows)
    tmp = os.path.join(path, 'dashboard.html.%d' % os.getpid()); open(tmp, 'w').write(html); os.replace(tmp, os.path.join(path, 'dashboard.html'))
