"""dump the tick frames (objects, W, x) for stage B"""
import json, os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "run.py")).read().split('\nif __name__')[0]
exec(src)
out = {}
for name, bits in (("project", LEAN), ("tower_storey", TOWER_STOREY)):
    D = build(bits); L = labels_of(D)
    for l in L: l["kind"] = kind(l); l["tl"] = tlabel(l)
    out[name] = dict(Wm=D["Wm"].tolist(), cs=[[int(v) for v in c] for c in D["cs"]], csB=[[int(v) for v in c] for c in D["csB"]], x=[str(v) for v in D["x"]],
                     labels=[dict(root=[int(v) for v in R[l["r"]]], y=[str(v) for v in l["y"]], yp=[str(v) for v in l["yp"]], f=int(l["f"]), Y=str(l["Y"]), T3=str(l["T3"]), Q=str(l["Q"]), col=l["col"], wk=l["wk"], kind=l["kind"], w=[str(v) for v in l["w"]], tl=str(l["tl"])) for l in L])
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "frames.json"), "w"))
print("ok")
