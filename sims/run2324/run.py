"""Run 2324: why like charges repel, from E12's four null links."""
from physics import light
from physics.light import exchange as X

s = X.body_source()
print("<s,s> =", X.pair_form(s, s))
print("-2 <s,s>^k, k = 0..3:", [str(X.exchange_factor(k)) for k in range(4)])
print("rank of light's coupling:", X.coupling_rank(light.light_charge))
print("e-e:", X.interaction(-1, -1), " e-p:", X.interaction(-1, 1), " rank 2, any pair:", X.interaction(1, 1, 2))
