"""Fetch the Planck 2018 cosmological parameters (Paper VI, Table 2, TT,TE,EE+lowE+lensing+BAO), into one table.

    python3 registry/data/fetch_cosmology.py      writes registry/data/planck2018.csv

One plain GET of the small table astropy keeps of that column (astropy/cosmology/data/Planck18.ecsv): H0, Omega_m,
T_CMB, N_eff, the neutrino masses, Omega_b, and in its header Omega_c, n_s, sigma_8, tau, z_reion and the age t0.
Nothing is changed in the values. Read by physics.spacetime.measured.
"""
import csv, os, re, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'planck2018.csv')
URL = 'https://raw.githubusercontent.com/astropy/astropy/main/astropy/cosmology/data/Planck18.ecsv'


def main():
    req = urllib.request.Request(URL, headers={'User-Agent': 'physics-data/1.0'})
    with urllib.request.urlopen(req, timeout=60) as r:
        text = r.read().decode('utf-8')
    lines = text.splitlines()
    units = dict(re.findall(r"name: (\w+), unit: ([^,]+),", text))
    reference = re.search(r"reference: '([^']+)'", text).group(1)
    names, values = [l.split() for l in lines if not l.startswith('#')][:2]
    rows = []
    for n, v in zip(names[1:], values[1:]):
        rows.append((n, v.strip('[]'), units.get(n, '')))
    for n, v in re.findall(r"\{(\w+): ([0-9.]+)\}", text):
        rows.append((n, v, ''))
    for n, unit, v in re.findall(r"- (\w+): !astropy.units.Quantity\n#\s+unit: !astropy.units.Unit \{unit: ([^}]+)\}\n#\s+value: ([0-9.]+)", text):
        rows.append((n, v, unit))
    with open(OUT, 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['parameter', 'value', 'unit', 'reference'])
        for n, v, u in rows:
            w.writerow([n, v, u, reference])
    print(len(rows), 'parameters;', reference)


if __name__ == '__main__':
    main()
