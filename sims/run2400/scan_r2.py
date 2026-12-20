import sys, time
R2 = int(sys.argv[1]) if len(sys.argv) > 1 else 52
from physics.molecules import water as W
from physics.molecules import hydrogen as molecule
ref = molecule.atom_reference()
print(f"hydrogen 1s in the same box: {ref['e_1s']:.6f} net units, size a = {ref['a']:.3f} (Hartree = 2|e_1s| if the box is right)", flush=True)
pairs = [p for p in W.bent_pairs(R2) if p[0] >= 85]
print("angles:", [p[0] for p in pairs], flush=True)
for a, b1, b2 in pairs:
    t = time.time(); r = W.water(b1, b2)
    print(f"angle {r['angle']:6.1f}  b1 {b1} b2 {b2}  E {r['energy']:.6f}  in Hartree {r['energy']/(2*abs(ref['e_1s'])):.4f}  "
          f"orbitals {[round(x, 4) for x in r['orbital_energies']]}  it {r['iterations']}  {time.time()-t:.0f}s", flush=True)
