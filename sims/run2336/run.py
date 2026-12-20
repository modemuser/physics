"""Run 2336: the filling order built by the atom's screened field, and the multiplicities it gives to Z = 56."""
from physics.atoms.field import screened as S
from physics.atoms import valence as V

print("chi'(0) =", S.chi_slope_at_zero())
print("thresholds:", [(f"{n}{S.LETTERS[l]}", round(z, 2)) for z, n, l in S.thresholds()])
print("misses Z = 1..56 (Z, modes, NIST):",
      [(z, V.multiplicity(z), V.nist_multiplicity(z)) for z in range(1, 57) if V.multiplicity(z) != V.nist_multiplicity(z)])
