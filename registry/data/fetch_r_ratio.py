"""Fetch the Particle Data Group's compilation of R = sigma(e+e- -> hadrons)/sigma(e+e- -> mu+mu-), one row a point.

    python3 registry/data/fetch_r_ratio.py            writes registry/data/pdg_r_ratio.csv

The source: the PDG's file rpp2022-hadronicrpp_page1001.dat (1400 points, dated 12.08.2019 in its header), served
on the 2024 edition's page of cross-section data, https://pdg.lbl.gov/2024/hadronic-xsections/ (Review of Particle
Physics, R. L. Workman et al., PTEP 2022, 083C01, doi:10.1093/ptep/ptac097; the 2024 Review, S. Navas et al., Phys.
Rev. D 110, 030001, doi:10.1103/PhysRevD.110.030001, serves the same file; DOIs checked at api.crossref.org).
Each data line is parsed as the file's own Fortran reader reads it: a line whose first field is blank carries one more
point-to-point systematic of the point above (its comment joined to the point's with ';'). Nothing is changed in the values: they are written as printed.
Read by physics.data.pdg_r_ratio.
"""
import csv, os, re, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'pdg_r_ratio.csv')
URL = 'https://pdg.lbl.gov/2024/hadronic-xsections/rpp2022-hadronicrpp_page1001.dat'
COLS = ['ecm', 'ecm_min', 'ecm_max', 'R', 'stat_plus', 'stat_minus', 'norm_percent', 'code', 'reference',
        'sys_plus', 'sys_minus', 'comment']
POINT = re.compile(r"^\s*(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+(\S+)\s+'([^']*)'\s+'([^']*)'\s+(\S+)\s+(\S+)\s+'(.*)$")
MORE = re.compile(r"^\s+([+-]\S+)\s+([+-]\S+)\s+'(.*)$")


def main() -> None:
    req = urllib.request.Request(URL, headers={'User-Agent': 'physics-data/1.0'})
    with urllib.request.urlopen(req, timeout=60) as r:
        text = r.read().decode('latin-1')
    rows: list[dict] = []
    for line in text.splitlines():
        if line.startswith('*') or not line.strip():
            continue
        m = POINT.match(line)
        if m and line[:10].strip():
            g = m.groups()
            rows.append(dict(zip(COLS, [g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7].strip(), g[8].strip(),
                                        g[9], g[10], g[11].rstrip("' ").strip()])))
        else:
            c = MORE.match(line)
            if not c:
                raise SystemExit(f'a line the reader does not know: {line[:80]!r}')
            rows[-1]['sys_plus'] += ';' + c.group(1)
            rows[-1]['sys_minus'] += ';' + c.group(2)
            rows[-1]['comment'] += ';' + c.group(3).rstrip("' ").strip()
    with open(OUT, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=COLS)
        w.writeheader()
        w.writerows(rows)
    print(f'{len(rows)} points written to {OUT}')


if __name__ == '__main__':
    main()
