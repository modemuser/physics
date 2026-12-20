import json, time
from physics.nuclei import few_body as F
R2 = {2: 400, 3: 50, 4: 16}
xs = [round(0.60 + 0.02 * i, 2) for i in range(26)]
out = {}
for A in (2, 3, 4):
    t0 = time.time(); rows = []
    for x in xs:
        rows.append((x, F.gain(A, x, R2[A]), F.mean_inverse_distance(A, x, R2[A])))
    out[A] = rows
    print(f"A = {A}: {len(rows)} points in {time.time() - t0:.0f} s", flush=True)
json.dump({"R2": R2, "curves": out}, open("sims/run2393/curves.json", "w"), indent=1)
print("written sims/run2393/curves.json")
