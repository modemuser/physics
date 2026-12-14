"""Fetch Planck 2018 results VI, Table 2 (the base-LCDM parameters, 68 per cent limits, six data combinations).

    python3 registry/data/fetch_planck_table2.py      writes registry/data/planck2018_table2.csv

One GET of the paper's source from arXiv (1807.06209, about 14 MB with figures); only ms.tex is read from the
archive, in memory; the table labelled LCDMcompare is parsed: each parameter, each column, the value and its upper
and lower 68 per cent errors as printed. Nothing is changed in the values. Read by physics.spacetime.measured.
"""
import csv, io, os, re, tarfile, urllib.request

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'planck2018_table2.csv')
URL = 'https://arxiv.org/e-print/1807.06209'
COLUMNS = ['TT+lowE', 'TE+lowE', 'EE+lowE', 'TT,TE,EE+lowE', 'TT,TE,EE+lowE+lensing', 'TT,TE,EE+lowE+lensing+BAO']
NAMES = {r'\Omega_{\mathrm{b}} h^2': 'omega_b', r'\Omega_{\mathrm{c}} h^2': 'omega_c', r'100\theta_{\mathrm{MC}}': '100theta_MC',
         r'\tau': 'tau', r'\ln(10^{10} A_\mathrm{s})': 'ln10^10A_s', r'n_\mathrm{s}': 'n_s',
         r'H_0\,[{\rm km}\,{\rm s}^{-1}\,{\rm Mpc}^{-1}]': 'H0', r'\Omega_\Lambda': 'Omega_Lambda',
         r'\Omega_{\mathrm{m}}': 'Omega_m', r'\Omega_{\mathrm{m}} h^2': 'omega_m', r'\Omega_{\mathrm{m}} h^3': 'Omega_m_h3',
         r'\sigma_8': 'sigma8', r'S_8\equiv \sigma_8(\Omega_{\rm m}/0.3)^{0.5}': 'S8', r'\sigma_8 \Omega_{\mathrm{m}}^{0.25}': 'sigma8_Om^0.25',
         r'z_{\mathrm{re}}': 'z_re', r'10^9 A_{\mathrm{s}}': '10^9A_s', r'10^9 A_{\mathrm{s}} e^{-2\tau}': '10^9A_s_e^-2tau',
         r'\mathrm{Age}\,[\mathrm{Gyr}]': 'age_Gyr', r'z_\ast': 'z_star', r'r_\ast\,[\mathrm{Mpc}]': 'r_star_Mpc',
         r'100\theta_\ast': '100theta_star', r'z_{\mathrm{drag}}': 'z_drag', r'r_{\mathrm{drag}}\,[\mathrm{Mpc}]': 'r_drag_Mpc',
         r'k_{\mathrm{D}}\,[\mathrm{Mpc}^{-1}]': 'k_D_per_Mpc', r'z_{\mathrm{eq}}': 'z_eq', r'k_{\mathrm{eq}}\,[\mathrm{Mpc}^{-1}]': 'k_eq_per_Mpc',
         r'100\theta_{\rm{s,eq}}': '100theta_s_eq'}


def cell(text):
    t = text.strip()
    m = re.fullmatch(r'([-0-9.]+)\\pm\s*([0-9.]+)', t)
    if m:
        return m.group(1), m.group(2), m.group(2)
    m = re.fullmatch(r'([-0-9.]+)\^\{\+([0-9.]+)\}_\{-([0-9.]+)\}', t)
    if m:
        return m.group(1), m.group(2), m.group(3)
    return None


def main():
    req = urllib.request.Request(URL, headers={'User-Agent': 'physics-data/1.0'})
    with urllib.request.urlopen(req, timeout=120) as r:
        blob = r.read()
    with tarfile.open(fileobj=io.BytesIO(blob), mode='r:gz') as tf:
        tex = tf.extractfile('ms.tex').read().decode('utf-8', 'replace')
    i = tex.index(r'\label{LCDMcompare}')
    body = tex[i:tex.index(r'f_{2000}^{143}', i)]
    rows = []
    for line in body.splitlines():
        if not line.endswith(r'\cr') or '&' not in line:
            continue
        parts = line[:-3].split('&')
        name = NAMES.get(parts[0].strip())
        if name is None:
            continue
        for col, c in zip(COLUMNS, parts[1:]):
            v = cell(c)
            if v:
                rows.append({'parameter': name, 'latex': parts[0].strip(), 'data': col, 'value': v[0],
                             'err_plus': v[1], 'err_minus': v[2]})
    with open(OUT, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=list(rows[0]))
        w.writeheader()
        w.writerows(rows)
    print(len(rows), 'values,', len({r['parameter'] for r in rows}), 'parameters; Planck 2018 VI Table 2 (arXiv:1807.06209)')


if __name__ == '__main__':
    main()
