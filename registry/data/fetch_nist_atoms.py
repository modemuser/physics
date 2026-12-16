"""Fetch the measured electron shells from the NIST Atomic Spectra Database (ASD): the mirror of the IAEA tables for the nucleus.

    .venv/bin/python registry/data/fetch_nist_atoms.py              the ionization table and the first spectra (below)
    .venv/bin/python registry/data/fetch_nist_atoms.py "C I" "Na I" the levels of the spectra named
    .venv/bin/python registry/data/fetch_nist_atoms.py --z36        the levels of every neutral atom and singly charged ion,
                                                                    Z = 1 to 36 (run 2746)

nist_ionization_energies.csv   every ionization energy of every element and ion, H to Og (eV, with NIST's uncertainty)
nist_levels_H_I.csv            the levels of hydrogen, deuterium and hydrogen-like helium (cm^-1, with uncertainty)
nist_levels_D_I.csv, nist_levels_He_II.csv
nist_levels_He_I.csv           neutral helium (two electrons: the first closed shell)
nist_levels_Li_I.csv, nist_levels_Li_II.csv, nist_levels_Li_III.csv   lithium with three, two and one electron
nist_levels_<El>_I.csv, nist_levels_<El>_II.csv   every neutral atom and singly charged ion H to Kr (run 2746)
nist_sources.csv               for every file above: its source URL, the date it was queried and NIST's citation

Source: https://physics.nist.gov/cgi-bin/ASD/ (ie.pl and energy1.pl, CSV output). NIST writes each cell as ="..." for
spreadsheets; that wrapper is removed and nothing else is changed. A value NIST puts in brackets or parentheses
(theoretical or derived, not measured) keeps its mark in the columns Prefix and Suffix.

Citation (NIST's own form): Kramida, A., Ralchenko, Yu., Reader, J. and NIST ASD Team (2024). NIST Atomic Spectra
Database (ver. 5.12), [Online]. Available: https://physics.nist.gov/asd. National Institute of Standards and Technology,
Gaithersburg, MD. DOI: https://doi.org/10.18434/T4W30F
"""
import csv, datetime, io, os, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ASD = 'https://physics.nist.gov/cgi-bin/ASD'
IE = (ASD + '/ie.pl?spectra=H-Og&submit=Retrieve+Data&units=1&format=2&order=0&at_num_out=on&sp_name_out=on'
      '&ion_charge_out=on&el_name_out=on&seq_out=on&shells_out=on&level_out=on&ion_conf_out=on&e_out=0&unc_out=on&biblio=on')
LEVELS = (ASD + '/energy1.pl?de=0&spectrum={sp}&submit=Retrieve+Data&units=0&format=2&output=0&page_size=15'
          '&multiplet_ordered=0&conf_out=on&term_out=on&level_out=on&unc_out=1&j_out=on&lande_out=on&perc_out=on&biblio=on&temp=')
CITATION = ('Kramida, A., Ralchenko, Yu., Reader, J. and NIST ASD Team (2024). NIST Atomic Spectra Database (ver. 5.12), '
            'https://physics.nist.gov/asd, National Institute of Standards and Technology, Gaithersburg, MD. '
            'DOI: https://doi.org/10.18434/T4W30F')
SOURCES = os.path.join(HERE, 'nist_sources.csv')
FIRST = ('H I', 'D I', 'He II', 'He I', 'Li I', 'Li II', 'Li III', 'C I', 'Na I')


def clean(cell):
    cell = cell.strip()
    if cell.startswith('="') and cell.endswith('"'):
        cell = cell[2:-1]
    return cell.strip()


def record(out, url, date):
    """Write (or replace) the file's row in nist_sources.csv: file, source URL, query date, citation."""
    rows = {}
    if os.path.exists(SOURCES):
        with open(SOURCES, newline='') as f:
            rows = {r['File']: r for r in csv.DictReader(f)}
    rows[out] = {'File': out, 'Source URL': url, 'Query date': date, 'Citation': CITATION}
    with open(SOURCES, 'w', newline='') as f:
        w = csv.DictWriter(f, fieldnames=['File', 'Source URL', 'Query date', 'Citation'])
        w.writeheader()
        w.writerows(rows[k] for k in sorted(rows))


def fetch(url, out):
    txt = subprocess.run(['curl', '-s', '--max-time', '300', '-A', 'Mozilla/5.0', url], capture_output=True, text=True).stdout
    rows = [[clean(c) for c in r] for r in csv.reader(io.StringIO(txt)) if r]
    if not rows or not rows[0] or rows[0][0].startswith('<'):
        print(out, 'NOT FETCHED: NIST sent no table')
        return
    n = len(rows[0]) - (rows[0][-1] == '')                              # NIST ends the ie rows with a comma
    rows = [(r + [''] * n)[:n] for r in rows]
    with open(os.path.join(HERE, out), 'w', newline='') as f:
        csv.writer(f).writerows(rows)
    record(out, url, datetime.date.today().isoformat())
    print(out, len(rows) - 1, 'rows')


def levels(sp):
    fetch(LEVELS.format(sp=sp.replace(' ', '+')), 'nist_levels_' + sp.replace(' ', '_') + '.csv')


def z36():
    """The spectra with at least one electron, Z = 1 to 36: the neutral atom and the singly charged ion."""
    with open(os.path.join(HERE, 'nist_ionization_energies.csv'), newline='') as f:
        sym = {int(r['At. num']): r['Sp. Name'].split()[0] for r in csv.DictReader(f)
               if r['At. num'].isdigit() and r['Ion Charge'].strip() in ('0', '')}
    return [f'{sym[z]} {roman}' for z in range(1, 37) for roman in ('I', 'II') if not (z == 1 and roman == 'II')]


if __name__ == '__main__':
    args = sys.argv[1:]
    if not args:
        fetch(IE, 'nist_ionization_energies.csv')
        for sp in FIRST:
            levels(sp)
    elif args == ['--z36']:                                             # a table already here is kept as it was fetched
        for sp in z36():
            if not os.path.exists(os.path.join(HERE, 'nist_levels_' + sp.replace(' ', '_') + '.csv')):
                levels(sp)
    else:
        for sp in args:
            levels(sp)
