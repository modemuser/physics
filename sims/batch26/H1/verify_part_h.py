from fractions import Fraction
import sys
sys.path.insert(0, ".")
from physics import e8, spacetime, frame, tick

print("--- H1/H2: n = 10..16 complement U + A_(n-10) & null links ---")
for n in range(10, 17):
    ok = spacetime.is_U_plus_A(n)
    sig = spacetime.signature(n)
    w, ww = spacetime.observer_time(n)
    v, vv = spacetime.two_ninths_vector(n)
    expected_vv = Fraction(14 - n, n - 3)
    print(f"n={n}: U+A={ok}, sig={sig}, <w,w>={ww} (expected {-(n-8)*(n-9)}), |eps5-th|^2={vv} == {expected_vv} ({vv == expected_vv})")

print("\n--- H4/H5: weights_e & turn_intertwines ---")
e = spacetime.weights_e(12)
G_e = [[spacetime.form(12, e[i], e[j]) for j in range(1, 8)] for i in range(1, 8)]
ok_e = all(G_e[i][j] == (Fraction(6, 7) if i == j else Fraction(-1, 7)) for i in range(7) for j in range(7))
k = spacetime.kappa(12)
L = spacetime.null_links(12)
ok_k = (spacetime.form(12, k, k) == 0) and all(
    tuple(Fraction(L[j][c]) for c in range(12)) == tuple(e[4 + j][c] + k[c] for c in range(12))
    for j in range(4)
)
ok_turn = all(frame.turn_intertwines(r) for r in e8.ROOTS)
print(f"weights_e Gram = delta - 1/7: {ok_e}, n_j = e_(3+j) + kappa (kappa null): {ok_k}")
print(f"e_4 - n_0 (= -kappa null?): ok={ok_k}")
print(f"turn_intertwines across all 240 roots: {ok_turn}")

print("\n--- H6: s_7, s_8 on eps5 - theta ---")
# Check s_7, s_8 (0-based 6, 7) on two_ninths_vector(n) for n=12
v12, _ = spacetime.two_ninths_vector(12)
C12 = spacetime.cartan(12)
def refl(n, idx0, v):
    alpha = [Fraction(1 if i == idx0 else 0) for i in range(n)]
    pair = sum(v[i] * C12[i][idx0] for i in range(n))
    return tuple(v[i] - pair * alpha[i] for i in range(n))

v12_s7 = refl(12, 6, v12)
v12_s8 = refl(12, 7, v12)
v12_s7s8 = refl(12, 6, refl(12, 7, v12))
v12_s8s7 = refl(12, 7, refl(12, 6, v12))
print("s7 fixes v12?", v12_s7 == v12, "s8 fixes v12?", v12_s8 == v12)
print("s7*s8 fixes v12?", v12_s7s8 == v12, "s8*s7 fixes v12?", v12_s8s7 == v12)
print("pair <v12, a_7>:", sum(v12[i]*C12[i][6] for i in range(12)), "<v12, a_8>:", sum(v12[i]*C12[i][7] for i in range(12)))

print("\n--- H8: E4 3/8 vs n=11 3/8 ---")
print("At n=11: (14-11)/(11-3) = 3/8 =", Fraction(14-11, 11-3), "=(30 - 3*2)/8^2 =", Fraction(30 - 6, 64))
# Hub weight squared in E8 is 30, E4 det = 5, E3 det = 6 -> 5/6
# Weak iso I^2 = 1/2, hypercharge Y^2 = 5/6 => (1/2) / (1/2 + 5/6) = (1/2)/(4/3) = 3/8
print("Hub formula: I^2/(I^2 + Y^2) = (1/2)/(1/2 + 5/6) =", Fraction(1, 2) / (Fraction(1, 2) + Fraction(5, 6)))
