import sys; sys.path.insert(0, "<local-path>")
from lib import *
out = {"A": {}, "C": {}, "D": {}}
Pi = {}; rk = {}
for n in RUNGS:
    Pi[n], rk[n] = proj(O[n])
    print("rung", n, "rank O", rk[n], "S psd min eig approx", min(np.linalg.eigvalsh(np.array(S[n].tolist(), dtype=float))), "O^2-ish eigs<=1:",
          max(np.linalg.eigvals(np.array(O[n].tolist(), dtype=float)).real))
x = sp.symbols("x")
def fac(M):
    return str(sp.factor(M.charpoly(x).as_expr()))
def evs(M):
    return sorted([complex(z) for z in np.linalg.eigvals(np.array(M.tolist(), dtype=float))], key=lambda z: (round(z.real, 9), round(z.imag, 9)))
KR = {n: kernel_roots(S[n]) for n in RUNGS}
for n in RUNGS: print("kernel roots rung", n, len(KR[n]), describe(KR[n]))
# A
for a, b in itertools.combinations(RUNGS, 2):
    d = {}
    PP = Pi[a] * Pi[b]
    d["A1_cos2_charpoly"] = fac(PP)
    d["A1_cos2"] = [round(z.real, 12) for z in evs(PP)]
    d["A2_dim_im_intersection"] = sum(1 for z in evs(PP) if abs(z - 1) < 1e-9)
    # ker_a + ker_b dim
    Ka = sp.Matrix.hstack(*S[a].nullspace()) if S[a].nullspace() else sp.zeros(8, 0)
    Kb = sp.Matrix.hstack(*S[b].nullspace()) if S[b].nullspace() else sp.zeros(8, 0)
    d["A2_dim_ker_sum"] = sp.Matrix.hstack(Ka, Kb).rank() if (Ka.shape[1] + Kb.shape[1]) else 0
    Com = O[a] * O[b] - O[b] * O[a]
    d["A3_comm_zero"] = Com == sp.zeros(8, 8)
    d["A3_comm_frob2"] = str(sum(v ** 2 for v in (C * Com * Ci * Com.T).diagonal()) if False else sp.nsimplify((Com.T * C * Com * Ci).trace()))
    d["A4_charpoly_OaOb"] = fac(O[a] * O[b])
    d["A4_eigs"] = [round(z.real, 10) + 0j if abs(z.imag) < 1e-10 else z for z in evs(O[a] * O[b])]
    d["A4_eigs"] = [str(z) for z in d["A4_eigs"]]
    ka = set(KR[a]); kb = set(KR[b])
    d["A5_joint_blind"] = len(ka & kb); d["A5_either"] = len(ka | kb)
    out["A"]["%d,%d" % (a, b)] = d
    print("A", a, b, "cos2", d["A1_cos2"], "dim int", d["A2_dim_im_intersection"], "ker sum", d["A2_dim_ker_sum"], "comm0", d["A3_comm_zero"], "frob2", d["A3_comm_frob2"], "joint", d["A5_joint_blind"], d["A5_either"])
    print("    OaOb charpoly", d["A4_charpoly_OaOb"])
# C and D
def Sblock(Sf):
    M = sp.Matrix(4, 4, lambda i, j: (T[i].T * Sf * T[j])[0, 0])
    return M
def koide(M3):
    ev = [float(z) for z in np.linalg.eigvalsh(np.array(M3.tolist(), dtype=float))]
    ev = [max(v, 0.0) for v in ev]
    s = sum(math.sqrt(v) for v in ev)
    return ev, (sum(ev) / s ** 2 if s > 0 else None)
def sym3(M3):
    d = [M3[i, i] for i in range(3)]; o = [M3[0, 1], M3[0, 2], M3[1, 2]]
    return len(set(d)) == 1 and len(set(o)) == 1
def rec(name, Sf, extra_roots=None):
    kr = kernel_roots(Sf) if extra_roots is None else extra_roots
    gen = describe(kr)
    cyc, orb = three_cycle(kr) if kr else (None, None)
    M = Sblock(Sf); M3 = M[:3, :3]
    ev, Q = koide(M3)
    r = {"kernel_roots": len(kr), "group": gen, "J_possible": gen["maxrank"] >= 3, "three_cycle_123": cyc, "orbit_size": orb,
         "S4x4": [[str(v) for v in row] for row in M.tolist()], "block_S3_symmetric": sym3(M3), "block_eigs": ev, "koide_Q": Q}
    out["C"][name] = r
    print("C/D", name, "ker roots", len(kr), gen, "J?", r["J_possible"], "3cyc", cyc, "| S3sym", r["block_S3_symmetric"], "eigs", [round(v, 6) for v in ev], "Q", Q)
for n in RUNGS: rec("single %d" % n, S[n])
for a, b in itertools.combinations(RUNGS, 2):
    rec("sum %d+%d" % (a, b), S[a] + S[b])
    Pp = par_sum(S[a], S[b])
    assert Pp == Pp.T
    # psd check
    assert min(np.linalg.eigvalsh(np.array((S[a] - Pp).tolist(), dtype=float))) > -1e-9
    rec("par %d:%d" % (a, b), Pp)
    # union group of kernels (closure)
    cl = closure(list(KR[a]) + list(KR[b]))
    g = describe(list(cl)); cyc, orb = three_cycle(list(cl)) if cl else (None, None)
    out["C"]["union %d,%d" % (a, b)] = {"roots": len(cl), "group": g, "J_possible": g["maxrank"] >= 3, "three_cycle_123": cyc}
    print("C union", a, b, len(cl), g, "J?", g["maxrank"] >= 3, "3cyc", cyc)
for a, b, c in itertools.combinations(RUNGS, 3):
    rec("sum %d+%d+%d" % (a, b, c), S[a] + S[b] + S[c])
    rec("par %d:%d:%d" % (a, b, c), par_sum(par_sum(S[a], S[b]), S[c]))
json.dump(out, open("<local-path>", "w"), indent=1, default=str)
