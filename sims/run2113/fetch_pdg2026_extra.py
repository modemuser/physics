"""Fetch additional PDG 2026 API docs, SQLite DB, and CKM/QCD/EW review tables."""
import os
import re
import sqlite3
import urllib.request

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pdg2026")
HEADERS = {"User-Agent": "physics-pdg2026-audit/1.0"}

URLS = {
    "restapi.html": "https://pdgapi.lbl.gov/doc/restapi.html",
    "status.html": "https://pdgapi.lbl.gov/doc/status.html",
    "reviews_index.html": "https://pdg.lbl.gov/2026/reviews/contents_sports.html",
    "rpp2026-rev-ckm-matrix.pdf": "https://pdg.lbl.gov/2026/reviews/rpp2026-rev-ckm-matrix.pdf",
    "rpp2026-rev-phys-constants.pdf": "https://pdg.lbl.gov/2026/reviews/rpp2026-rev-phys-constants.pdf",
    "rpp2026-rev-qcd.pdf": "https://pdg.lbl.gov/2026/reviews/rpp2026-rev-qcd.pdf",
    "rpp2026-rev-standard-model.pdf": "https://pdg.lbl.gov/2026/reviews/rpp2026-rev-standard-model.pdf",
    "pdg-2026.0.sqlite": "https://pdg.lbl.gov/2026/api/pdg-2026.0.sqlite",
}


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    for fname, url in URLS.items():
        out = os.path.join(OUT_DIR, fname)
        try:
            req = urllib.request.Request(url, headers=HEADERS)
            with urllib.request.urlopen(req, timeout=45) as resp:
                data = resp.read()
            with open(out, "wb") as f:
                f.write(data)
            print(f"OK  {fname}  bytes={len(data)}")
        except Exception as e:
            print(f"ERR {fname}  {e}")

    db_path = os.path.join(OUT_DIR, "pdg-2026.0.sqlite")
    if os.path.exists(db_path):
        conn = sqlite3.connect(db_path)
        tables = [r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()]
        print(f"SQLite tables ({len(tables)}): {tables}")
        conn.close()


if __name__ == "__main__":
    main()
