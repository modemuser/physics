"""Fetch the Particle Data Group's table of masses, widths and Monte Carlo particle numbers, as it is.

    python3 registry/data/fetch_pdg_mc.py             writes registry/data/pdg_mass_width_2026.txt

The source: https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt, "masses, widths, and MC ID numbers from 2026 edition
of RPP" (generated 11 May 2026 by the PDG), the edition of registry/data/pdg_summaries.csv. Each line gives a
particle's Monte Carlo numbers (the PDG's numbering scheme, which carries the quark content), its mass and width with
errors, its name and its charge states. The file is kept byte for byte. Read by physics.data.pdg_mc.
"""
import os, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'pdg_mass_width_2026.txt')
URL = 'https://pdg.lbl.gov/2026/mcdata/mass_width_2026.txt'


def main() -> None:
    req = urllib.request.Request(URL, headers={'User-Agent': 'physics-data/1.0'})
    with urllib.request.urlopen(req, timeout=60) as r:
        data = r.read()
    with open(OUT, 'wb') as f:
        f.write(data)
    print(f'{len(data)} bytes written to {OUT}')


if __name__ == '__main__':
    main()
