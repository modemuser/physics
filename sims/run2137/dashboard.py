"""writes dashboard.html from progress.json (run2127's pattern)."""
import json, time
d = json.load(open('<local-path>'))
rows = ''.join(f'<tr><td>{k}</td><td>{v.get("stage", "running")}</td><td>{v.get("secs", "")}</td></tr>'
               for k, v in d['parts'].items())
open('<local-path>', 'w').write(
    "<!doctype html><meta http-equiv=refresh content=20><title>run2137</title>"
    "<style>body{font:14px system-ui;margin:2em}td,th{padding:2px 10px;text-align:left}</style>"
    f"<h2>run2137: Pauli's principle as E8's alternating sign</h2><p>elapsed {(d['now'] - d['started']) / 60:.1f} min</p>"
    f"<table><tr><th>part</th><th>stage</th><th>secs</th></tr>{rows}</table>"
    "<p>See lab_notes.md for results.</p>")
