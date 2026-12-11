import sys
sys.dont_write_bytecode = True
import json
import math

a_bound = 2.287  # CRY-582 cube side bound in l_P

# 1. Places and empty ticks (k = 1): S = c * 16 pi M^2 / a^2 = 4 pi M^2 => a_eq = 2 sqrt(c)
conventions = [
    ("1-place shell, longitudinal BCC, one side", math.sqrt(3)/4),
    ("Crossing links, 1 place/link", math.sqrt(3)/8),
    ("1-place shell, longitudinal, both sides", math.sqrt(3)/2),
    ("1-place shell, transverse psi^2 (c*4)", math.sqrt(3)),
    ("1-place shell, transverse psi^4 (c*16)", 4*math.sqrt(3)),
    ("1-cube shell (B = 4M/a), one side", 0.5),
    ("1-cube shell (B = 4M/a), both sides", 1.0),
    ("1-cube shell + transverse psi^2 (c*4)", 2.0),
]

lines = ["=== U1: TheEntropyThatFollows (working backwards from S = 4 pi M^2) ==="]
lines.append(f"CRY-582 cube-side bound: a >= {a_bound:.3f} l_P\n")
lines.append("1. Places (P_1 = 4 c * 4 pi M^2 / a^2 = c A / a^2) and empty ticks (k=1):")
table_rows = []
for name, c in conventions:
    a_eq = 2.0 * math.sqrt(c)
    passes = a_eq >= a_bound
    lines.append(f"  {name:44s}: c={c:.6f}, a_eq={a_eq:.6f} l_P, passes_2.287={passes}")
    table_rows.append({"name": name, "c": c, "a_eq": a_eq, "passes": passes})

# 2. If a >= 2.287 l_P with longitudinal BCC, required shell thickness n_places = a^2 / sqrt(3)
n_places_min = a_bound**2 / math.sqrt(3)
beta_max = (8.0 / math.sqrt(3)) / n_places_min  # since s_1 = 4M/B = n_places * sqrt(3)a/2 => B/M = 8/(sqrt(3) n_places a) -> B/(M/l_P) = 8/(sqrt(3)*n_places*a) = 8/(a^3)
B_over_M_lP = 8.0 / (a_bound**3)
lines.append(f"\n2. Keeping longitudinal BCC (c_1 = sqrt(3)/4) AND a >= {a_bound} l_P:")
lines.append(f"   required thickness n_places = a^2/sqrt(3) >= {n_places_min:.4f} places (not 1 place thick)")
lines.append(f"   required B/M <= 8 l_P / a^3 = {B_over_M_lP:.4f} / l_P (at a = {a_bound}, B/M = {B_over_M_lP:.4f})")

# 3. Other counts (at fixed a = 2.287 l_P, longitudinal BCC):
# bits: P_1 * B = 4 sqrt(3) pi M^2 B / a^2 = 4 pi M^2 => B = a^2 / sqrt(3) (constant in M!)
B_bits = a_bound**2 / math.sqrt(3)
# arrangements: P_1 * ln(B) = 4 sqrt(3) pi M^2 ln(B) / a^2 = 4 pi M^2 => B = exp(a^2 / sqrt(3)) (constant in M!)
B_arr = math.exp(a_bound**2 / math.sqrt(3))
# Also check: if B = (8/sqrt(3)) M / a (1-place shell), what a(M) would arrangements need?
# a^2 = sqrt(3) ln((8/sqrt(3)) M / a) -> grows as sqrt(ln M)
lines.append("\n3. Working backwards for bits, arrangements, marks at a = 2.287 l_P:")
lines.append(f"   bits present (Q P_1): requires B(M) = a^2/sqrt(3) = {B_bits:.4f} (CONSTANT, fails 1-place shell B ~ M/a)")
lines.append(f"   arrangements (P_1 ln B): requires B(M) = exp(a^2/sqrt(3)) = {B_arr:.4f} (CONSTANT, fails 1-place shell B ~ M/a)")
lines.append(f"   marks fed (M / mu): requires mark energy mu(M) = 1/(4 pi M) (not a fixed local unit)")

out = "\n".join(lines) + "\n"
with open("sims/batch19/TheEntropyThatFollows/out.txt", "w") as f:
    f.write(out)
with open("sims/batch19/TheEntropyThatFollows/results.json", "w") as f:
    json.dump({"table": table_rows, "n_places_min": n_places_min, "B_over_M_lP": B_over_M_lP, "B_bits": B_bits, "B_arr": B_arr}, f, indent=2)
print(out)
