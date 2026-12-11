"""Run 1700: islands E9_Phi5, E13_Phi8, E21_Phi8 in today's terms. Driver: runs the parts in order (outputs of each to part*.json) and merges into results.json.
Parts: lib.py (T_N, integer kernel, LLL, E8/link split), partAB (pocket, Gram, position, links), partD (copies, members), partD2 (T on copy sets), partC (algebra, Aut), partE (E9: A4*(5), zero roots, b), partF (plane norms, Toda), partG (Koide candidates, T on E8 roots), partH (P family, S walk, w)."""
import runpy, json, os
D = "<local-path>"
os.chdir(D)
for p in ["partAB", "partD", "partD2", "partC", "partE", "partF", "partG", "partH"]:
    runpy.run_path(D + p + ".py", run_name="__main__")
R = {}
for p in ["partAB", "partD", "partD2", "partC", "partE", "partF", "partG", "partH"]:
    R[p] = json.load(open(D + p + ".json"))
json.dump(R, open(D + "results.json", "w"), default=str, indent=1)
print("merged results.json")
