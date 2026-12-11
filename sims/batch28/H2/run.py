"""H2: Recount what pairs with the Z across all readings (exact Fraction arithmetic using src/python/physics/)."""
from fractions import Fraction
from collections import Counter
import sys
sys.path.insert(0, ".")
from physics import e8, tick, labels

N_NU_EXP = 2.9963
N_NU_ERR = 0.0074

def ip_frac(u, v):
    return sum(u[i] * Fraction(e8.CARTAN[i][j]) * v[j] for i in range(8) for j in range(8))

def refl_mat(r):
    # Reflection in root r: v -> v - <v, r> r
    return [[(1 if i == j else 0) - r[i] * sum(e8.CARTAN[j][k] * r[k] for k in range(8))
             for j in range(8)] for i in range(8)]

def mat_vec(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(8)) for i in range(8))

def main():
    b = tuple(Fraction(x) for x in tick.day_vector())
    w_plus = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == "W" and labels.tick_frame_label(r).T3 == 1][0]
    t_vec = tuple(Fraction(x, 2) for x in w_plus)
    y_vec = tuple(-Fraction(x, 6) for x in b)
    q_vec = tuple(t_vec[i] + y_vec[i] for i in range(8))
    z_vec = tuple(t_vec[i] - Fraction(3, 8) * q_vec[i] for i in range(8))

    assert z_vec == tuple(Fraction(5, 8) * t_vec[i] + Fraction(1, 16) * b[i] for i in range(8))
    assert ip_frac(z_vec, z_vec) == Fraction(5, 16) and ip_frac(z_vec, q_vec) == 0

    for r in e8.ROOTS:
        lb = labels.tick_frame_label(r)
        assert ip_frac(r, t_vec) == lb.T3 and ip_frac(r, y_vec) == lb.Y and ip_frac(r, q_vec) == lb.charge

    # 1. Tick's frame neutral Q=0 roots
    L_neutral = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == "L" and labels.tick_frame_label(r).charge == 0]
    Lbar_neutral = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == "Lbar" and labels.tick_frame_label(r).charge == 0]
    movers = [r for r in e8.ROOTS if labels.tick_frame_label(r).kind == "nu^c/singlet"]
    print(f"Tick frame: |L neutral|={len(L_neutral)} (<r,z>=+1/2), |Lbar neutral|={len(Lbar_neutral)} (-1/2), |movers|={len(movers)} (0)")
    assert all(ip_frac(r, z_vec) == Fraction(1, 2) for r in L_neutral)
    assert all(ip_frac(r, z_vec) == Fraction(-1, 2) for r in Lbar_neutral)
    assert all(ip_frac(r, z_vec) == 0 for r in movers)

    # 2. Old labels neutral doublet roots (note old_label operates on the old Bourbaki frame: T3, Y from old_label!)
    old_L_like = [r for r in e8.ROOTS if labels.old_label(r).colour == (0, 0) and labels.old_label(r).T3 == Fraction(1, 2) and labels.old_label(r).Y == Fraction(-1, 2)]
    old_kinds = Counter((labels.old_label(r).kind, labels.old_label(r).generation) for r in old_L_like)
    print(f"Old frame: total neutral (T3=+1/2, Y=-1/2, colour=(0,0)) = {len(old_L_like)}: {dict(sorted(old_kinds.items(), key=lambda x: str(x[0])))}")
    old_nu_only = [r for r in old_L_like if labels.old_label(r).kind == "nu"]
    print(f"  of which kind=='nu': {len(old_nu_only)} (generations {[labels.old_label(r).generation for r in old_nu_only]}), remaining Higgs-type: {len(old_L_like) - len(old_nu_only)}")

    # 3. Map the 10 tick-L neutral roots to place pairs {0,1,2,3,4} where places 0..3 = gen 1..4, 4 = X
    ec_by_place = {labels.tick_frame_label(r).generation[1]: r for r in e8.ROOTS if labels.tick_frame_label(r).kind == "e^c"}
    assert set(ec_by_place.keys()) == {0, 1, 2, 3, 4}
    place_name = {0: "1", 1: "2", 2: "3", 3: "4", 4: "X"}

    def pair_of(r):
        return tuple(sorted(p for p, ck in ec_by_place.items() if e8.inner(r, ck) == 0))

    L_by_pair = {pair_of(r): r for r in L_neutral}
    assert len(L_by_pair) == 10

    # Reading 3: CRY-1627 one-slot split (take Higgs slot = {4, X} = (3, 4))
    h_slot = (3, 4)
    disjoint = [pr for pr in sorted(L_by_pair) if len(set(pr) & set(h_slot)) == 0]
    sharing = [pr for pr in sorted(L_by_pair) if len(set(pr) & set(h_slot)) == 1]
    print(f"\nCRY-1627 (Higgs slot {{4,X}}):")
    print(f"  1 Higgs slot: {tuple(place_name[i] for i in h_slot)}, <z>=+1/2")
    print(f"  {len(disjoint)} disjoint (neutrino slots): {[tuple(place_name[i] for i in p) for p in disjoint]}, all <z>=+1/2")
    print(f"  {len(sharing)} sharing a place with Higgs: {[tuple(place_name[i] for i in p) for p in sharing]}, all <z>=+1/2")

    # Reading 4: CRY-1632 two mirrors 1~2 (0<->1) and 3~4 (2<->3)
    # Mover reflections m_01 = refl(chi_0 - chi_1), m_23 = refl(chi_2 - chi_3)
    m01 = refl_mat(tuple(ec_by_place[0][i] - ec_by_place[1][i] for i in range(8)))
    m23 = refl_mat(tuple(ec_by_place[2][i] - ec_by_place[3][i] for i in range(8)))
    def m_pair(r):
        return (pair_of(r), pair_of(mat_vec(m01, r)), pair_of(mat_vec(m23, r)), pair_of(mat_vec(m01, mat_vec(m23, r))))
    orbits = []
    seen = set()
    for pr in sorted(L_by_pair):
        if pr in seen:
            continue
        r = L_by_pair[pr]
        orb = sorted(set(m_pair(r)))
        for p in orb:
            seen.add(p)
        orbits.append(orb)
    print("\nCRY-1632 (mirrors 1~2 and 3~4 acting on the 10 pairs):")
    for orb in orbits:
        print(f"  orbit size {len(orb)}: {[tuple(place_name[i] for i in p) for p in orb]}")
    print(f"  Total orbits = {len(orbits)} (fixed pairs {0,1} and {2,3} carry the 2 Higgs parameters a,b; remaining kept doublet combinations give 5 neutral modes total [CRY-1632: 2 without mass, 3 massive/paired]).")

    print(f"\nPDG guide N_nu = {N_NU_EXP} +- {N_NU_ERR} (S007NE):")
    rows = [
        ("Old labels: nu only (all 4 light)", 4),
        ("Old labels: nu + 6 H (algebraic neutral doublets)", 10),
        ("Tick's frame: all L neutral doublets (all light)", 10),
        ("Tick's frame: movers (nu^c/singlet, T3=Y=0)", 0),
        ("CRY-1627 one-slot: 3 disjoint neutrinos (only 3 light)", 3),
        ("CRY-1627 one-slot: 3 disjoint + 6 sharing (all 9 light)", 9),
        ("CRY-1632 two mirrors: 2 massless neutral kept (if others > M_Z/2)", 2),
        ("CRY-1632 two mirrors: all 5 kept doublet modes light", 5),
        ("CRY-1576(b) 4 frames = 1 body (literal body count)", 1),
    ]
    for label, cnt in rows:
        sig = (cnt - N_NU_EXP) / N_NU_ERR
        print(f"  {label:64s} | N_nu={cnt:2d} | {sig:+8.1f} sigma")

if __name__ == "__main__":
    main()
