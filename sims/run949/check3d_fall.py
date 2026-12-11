"""3D vs 2D fall with the adaptive box (probe v2 check3d fall rows were wall-invalid at +-24/16)."""
from probe949 import fall2, fl
from run949 import save
out = {}
for dim in (3, 2):
    r = fall2(a=20, m=2.0, w=4, dim=dim, half=None, zhalf=40, K=500_000, modes=("full", "free"), nray=4000)
    out[f"fall{dim}d"] = r; fl(r, f"{dim}d"); save("check3d_fall", out)
