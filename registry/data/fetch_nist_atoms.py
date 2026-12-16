"""Fetch the measured electron shells from the NIST Atomic Spectra Database (ASD): the mirror of the IAEA tables for the nucleus.

    .venv/bin/python registry/data/fetch_nist_atoms.py      writes registry/data/nist_*.csv

nist_ionization_energies.csv   every ionization energy of every element and ion, H to Og (eV, with NIST's uncertainty)
nist_levels_H_I.csv            the levels of hydrogen, deuterium and hydrogen-like helium (cm^-1, with uncertainty)
nist_levels_D_I.csv, nist_levels_He_II.csv
nist_levels_He_I.csv           neutral helium (two electrons: the first closed shell)
nist_levels_Li_I.csv, nist_levels_Li_II.csv, nist_levels_Li_III.csv   lithium with three, two and one electron
Source: https://physics.nist.gov/cgi-bin/ASD/ (ie.pl and energy1.pl, CSV output). NIST writes each cell as ="..." for
spreadsheets; that wrapper is removed and nothing else is changed. A value NIST puts in brackets or parentheses
(theoretical or derived, not measured) keeps its mark in the columns Prefix and Suffix.
"""
import csv, io, os, subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
ASD = 'https://physics.nist.gov/cgi-bin/ASD'
IE = (ASD + '/ie.pl?spectra=H-Og&submit=Retrieve+Data&units=1&format=2&order=0&at_num_out=on&sp_name_out=on'
      '&ion_charge_out=on&el_name_out=on&seq_out=on&shells_out=on&level_out=on&ion_conf_out=on&e_out=0&unc_out=on&biblio=on')
LEVELS = (ASD + '/energy1.pl?de=0&spectrum={sp}&submit=Retrieve+Data&units=0&format=2&output=0&page_size=15'
          '&multiplet_ordered=0&conf_out=on&term_out=on&level_out=on&unc_out=1&j_out=on&lande_out=on&perc_out=on&biblio=on&temp=')


def clean(cell):
    cell = cell.strip()
    if cell.startswith('="') and cell.endswith('"'):
        cell = cell[2:-1]
    return cell.strip()


def fetch(url, out):
    txt = subprocess.run(['curl', '-s', '--max-time', '120', '-A', 'Mozilla/5.0', url], capture_output=True, text=True).stdout
    rows = [[clean(c) for c in r] for r in csv.reader(io.StringIO(txt)) if r]
    n = len(rows[0]) - (rows[0][-1] == '')                              # NIST ends the ie rows with a comma
    rows = [(r + [''] * n)[:n] for r in rows]
    with open(os.path.join(HERE, out), 'w', newline='') as f:
        csv.writer(f).writerows(rows)
    print(out, len(rows) - 1, 'rows')


fetch(IE, 'nist_ionization_energies.csv')
for sp in ('H I', 'D I', 'He II', 'He I', 'Li I', 'Li II', 'Li III', 'C I', 'Na I'):
    fetch(LEVELS.format(sp=sp.replace(' ', '+')), 'nist_levels_' + sp.replace(' ', '_') + '.csv')
