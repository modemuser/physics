"""Run 2230: Schrödinger with a potential on the walk, and the atom built by the machine (H-133, H-134).

The run is split into parts (each its own script, each writes its own out_*.txt); this file is the index and, run with
no arguments, rebuilds out.txt from the cheap parts and the saved results:

  part1_schrodinger.py   exact algebra (sympy) of the walk's kinetic term as a function of the net's Laplacian, the
                         bounds, the clock reading; the remainder measured on hydrogen-shaped states    -> out_part1.txt
  atomlib.py             the kernel K = (-Delta_net)^-1 delta (kinf.npz), the full box, and the parity-sector solver
  part2_atom.py          the atom's levels per mirror sector and Bohr radius (batch1-3.sh)              -> res/a*_L*_*.json
  part2_dipole.py        <2p_z|z|1s>                                                                    -> res/dip_*.json
  contact.py             the net's contact constant C for s states                                      -> out_contact.txt
  analyse.py             names, continuum limits, lines, graininess coefficients                        -> out_levels.txt
  h134.py                CRY-1978's fine structure against Dirac's exact levels (run 2187's files, read)  -> out_h134.txt
  fs_run.py (+ fs_bands.py, run2185_copy.py)  run 2187's solver copied for the n = 3 splitting: stopped at the memory cap
"""
import os, sys, json, glob, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable

if __name__ == "__main__":
    parts = []
    for script in ("part1_schrodinger.py", "analyse.py", "h134.py"):
        subprocess.run([PY, os.path.join(HERE, script)], cwd=HERE, check=True, stdout=subprocess.DEVNULL)
    for name in ("out_part1.txt", "out_contact.txt", "out_levels.txt"):
        parts.append(f"===== {name} =====\n" + open(os.path.join(HERE, name)).read())
    dl = []
    for f in sorted(glob.glob(os.path.join(HERE, "res", "dip_*.json")), key=lambda p: json.load(open(p))["aB"]):
        d = json.load(open(f))
        dl.append(f"a_B={d['aB']:g} L={d['L']}: <2p_z|z|1s> = {d['dip_links']:.5f} links = {d['dip_over_aB']:.5f} a_B "
                  f"(textbook {d['textbook']:.5f}); E1s/E1c = {d['E1s_ratio']:.5f}, <r>_1s/a_B = {d['r1s_over_aB']:.4f}")
    parts.append("===== dipole =====\n" + "\n".join(dl) + "\n")
    parts.append("===== out_h134.txt =====\n" + open(os.path.join(HERE, "out_h134.txt")).read())
    open(os.path.join(HERE, "out.txt"), "w").write("\n".join(parts))
    print("wrote out.txt")
