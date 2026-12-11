"""Fetch live PDG 2026 API summaries and metadata into sims/run2113/pdg2026/."""
import json
import os
import re
import time
import urllib.error
import urllib.request

OUT_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)), "pdg2026")
HEADERS = {"User-Agent": "physics-pdg2026-audit/1.0"}

SUMMARY_IDS = [
    "Q001",  # d
    "Q002",  # u
    "Q003",  # s
    "Q004",  # c, m_c/m_s, m_b/m_c
    "Q005",  # b, m_b/m_s
    "Q007",  # t
    "Q123",  # Light quarks (u, d, s), m_u/m_d, m_s/mbar
    "S003",  # e
    "S004",  # mu
    "S035",  # tau
    "S043",  # W
    "S044",  # Z
    "S066",  # Neutrino properties
    "S067",  # Neutrino mixing
    "S126",  # Higgs
]

EXTRA_URLS = {
    "info.json": "https://pdgapi.lbl.gov/info",
    "api_doc.html": "https://pdgapi.lbl.gov/doc",
    "pdg_2026_api_index.html": "https://pdg.lbl.gov/2026/api/index.html",
    "listings_S066MNS.json": "https://pdgapi.lbl.gov/listings/S066MNS",
    "listings_S044.json": "https://pdgapi.lbl.gov/listings/S044",
    "pdg_2026_tables_index.html": "https://pdg.lbl.gov/2026/tables/contents_tables.html",
}


def fetch_url(url):
    req = urllib.request.Request(url, headers=HEADERS)
    with urllib.request.urlopen(req, timeout=20) as resp:
        return resp.status, resp.read()


def main():
    os.makedirs(OUT_DIR, exist_ok=True)
    report = []

    for pid in SUMMARY_IDS:
        url = f"https://pdgapi.lbl.gov/summaries/{pid}"
        out_path = os.path.join(OUT_DIR, f"{pid}.json")
        try:
            status, raw = fetch_url(url)
            data = json.loads(raw.decode("utf-8"))
            with open(out_path, "wb") as f:
                f.write(raw)
            report.append(
                f"OK  {pid}.json  status={data.get('status_code')} edition={data.get('edition')} desc={data.get('description')}"
            )
        except Exception as e:
            report.append(f"ERR {pid}.json  {e}")
        time.sleep(0.2)

    for fname, url in EXTRA_URLS.items():
        out_path = os.path.join(OUT_DIR, fname)
        try:
            status, raw = fetch_url(url)
            with open(out_path, "wb") as f:
                f.write(raw)
            extra = ""
            if fname.endswith(".json"):
                data = json.loads(raw.decode("utf-8"))
                extra = f"status={data.get('status_code')} edition={data.get('edition')}"
            else:
                extra = f"bytes={len(raw)}"
            report.append(f"OK  {fname}  {extra}")
        except Exception as e:
            report.append(f"ERR {fname}  {e}")
        time.sleep(0.2)

    # Parse tables index or api index if downloaded to discover CKM / alpha_s / constants endpoints
    tbl_html = os.path.join(OUT_DIR, "pdg_2026_tables_index.html")
    if os.path.exists(tbl_html):
        txt = open(tbl_html, "r", encoding="utf-8", errors="ignore").read()
        hits = re.findall(r'href="([^"]*(?:ckm|qcd|alpha|const|electroweak|quark|lepton|neutrino)[^"]*)"', txt, re.I)
        report.append(f"Table links matching keywords ({len(hits)}): {hits[:20]}")

    for line in report:
        print(line)


if __name__ == "__main__":
    main()
