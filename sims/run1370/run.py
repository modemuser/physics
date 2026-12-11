"""Run 1370: all 1120 lines of three (2240 signed triples a+b+c=0) sorted by labels. Exact. One round.
From the repo root: .venv/bin/python sims/run1370/run.py
Setup (frames, blocks, copies) copied from sims/run1368/run.py; labels from tower/charges.py, tower/sixteen.py (PUT IN)."""
import itertools, json, os, sys
from collections import Counter, defaultdict
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tower import e8, charges, sixteen, wires
pair, ROOTS, RSET, add, neg = e8.pair, e8.ROOTS, e8.ROOTSET, e8.add, e8.neg
OUT = {}
def say(k, v): OUT[k] = v; print(k, ":", v)

F_v0 = [(0,1,0,0,-1,0,0,0),(0,1,0,0,1,0,0,0),(0,1,0,2,1,0,0,0),(0,1,2,2,1,0,0,0)]
EIGHT = [(1,0,0),(-1,0,0),(1,1,0),(-1,-1,0),(1,1,1),(-1,-1,-1),(-3,-2,-1),(3,2,1)]
FIRST = [v for v in ROOTS if v[0]==0 and v[5]==0 and v[6]==0 and v[7]==0]
SECOND = [v for v in ROOTS if all(pair(v,r)==0 for r in FIRST)]
def prod(p):
    o = 1
    for x in p: o *= x
    return o
def block(v):
    if v in FIRST: return "F"
    if v in SECOND: return "S"
    p = tuple(pair(v,u) for u in F_v0)
    if sorted(abs(x) for x in p) == [0,0,0,2]: return "B0"
    assert all(abs(x)==1 for x in p)
    return "B1" if prod(p)==1 else "B2"
trip = lambda v: (v[5],v[6],v[7])
# five signs of any root (twice the pairing with the five wires of storey 5); checked on the sixteen
W5 = [wires.from_five([1 if i==j else 0 for i in range(5)]) for j in range(5)]
def sg(v): return tuple(int(2*pair(v,w)) for w in W5)
for v in sixteen.UP: assert sg(v)==wires.five_signs(v)
def sprod(v): return prod(sg(v))
# copies
COPY = {t: [v for v in ROOTS if trip(v)==t] for t in EIGHT}
assert all(len(c)==16 for c in COPY.values())
KIND = {t: sprod(COPY[t][0]) for t in EIGHT}
for t in EIGHT: assert len({sprod(v) for v in COPY[t]})==1
tower_kind = sprod(sixteen.UP[0])
TOWER = [t for t in EIGHT if KIND[t]==tower_kind]
assert len(TOWER)==4 and all(tuple(-x for x in t) not in TOWER for t in TOWER)
FAM = {}
for i,t in enumerate(sorted(TOWER, key=lambda t:(abs(t[0])+abs(t[1])+abs(t[2]),t))):
    FAM[t]=(i,1); FAM[tuple(-x for x in t)]=(i,-1)
say("tower_copies_in_order", sorted(TOWER, key=lambda t:FAM[t][0]))
# matter names: table of the tower's sixteen by label tuple
def lab(v):
    c1,c3 = charges.colour(v)
    return (int(c1),int(c3),charges.weak(v),charges.hyper_A(v),charges.electric(v))
NAME_BY_LAB = {}
for r in sixteen.table(): NAME_BY_LAB.setdefault(lab(r["root"]), set()).add(r["name"])
# matter name for a root of a copy: via the tower-kind representative (v itself or -v)
def matter_name(v):
    t = trip(v); f,s = FAM[t]
    base = v if s==1 else neg(v)
    names = NAME_BY_LAB.get(lab(base))
    # copies differ in v5..v7 but the labels use ceilings 1..4 only; check later
    return names
# kinds of a root
ROOM = [v for v in ROOTS if lab(v)[:2]==(0,0) and lab(v)[2]==0 and lab(v)[3]==0]
say("room_size_reading_A", len(ROOM))
def coloured(v): return lab(v)[:2]!=(0,0)
def sub_of(v):
    """Subtype by labels only (put in). Carriers: storey <= 5. Others: storeys 7, 8 outside the eight copies."""
    c1,c3,T3,Y,Q = lab(v); col = coloured(v)
    if e8.top(v) <= 5:
        if col and T3==0 and Y==0: return "gluon"
        if not col and abs(T3)==1 and Y==0: return "W"
        if not col and T3==0 and abs(Y)==1: return "W2"          # colourless, T3 0, hypercharge +-1
        if col and abs(T3)==F(1,2) and abs(Y)==F(5,6): return "X"  # colour, doublet, Y +-5/6
        if col and abs(T3)==F(1,2) and abs(Y)==F(1,6): return "Y"  # colour, doublet, Y +-1/6
        if col and T3==0 and abs(Y)==F(2,3): return "Dq"           # colour, weak singlet, Y +-2/3
        raise Exception("carrier unnamed "+str(lab(v)))
    if not col and abs(T3)==F(1,2) and abs(Y)==F(1,2): return "H2"   # colourless weak doublet, Y +-1/2
    if col and T3==0 and abs(Y)==F(1,3): return "T3"                  # colour triplet, weak singlet, Y +-1/3
    if not col and T3==0 and Y==0: return "S1"                        # nought of all
    raise Exception("other unnamed "+str(lab(v)))
def kind(v):
    t = trip(v)
    if e8.top(v) <= 5: return "C:"+sub_of(v)
    if t in FAM: return "M"+str(FAM[t][0])+("+" if FAM[t][1]==1 else "-")
    return "O:"+sub_of(v)
KINDOF = {v: kind(v) for v in ROOTS}
say("kind_counts_roots", dict(Counter(KINDOF[v] for v in ROOTS)))
others = [v for v in ROOTS if KINDOF[v].startswith("O:")]
say("other_roots_by_slab", dict(Counter(e8.top(v) for v in others)))
KIND2 = dict(KINDOF)
say("kind2_counts", dict(Counter(KIND2.values())))
# matter: the label table per copy (do labels of copies agree with the sixteen's table?)
agree = {t: sorted(Counter(tuple(sorted(NAME_BY_LAB.get(lab(v if FAM[t][1]==1 else neg(v)),{"?"}))) for v in COPY[t]).items()) for t in EIGHT if FAM[t][1]==1}
bad = {t:a for t,a in agree.items() if any(n==("?",) for n,_ in a)}
say("copies_with_labels_not_in_tower_table", {str(t):a for t,a in bad.items()})
MNAME = {}
for t in EIGHT:
    s = FAM[t][1]
    for v in COPY[t]:
        nm = NAME_BY_LAB.get(lab(v if s==1 else neg(v)))
        # carry an unmatched label as a tuple string
        MNAME[v] = ("/".join(sorted(nm)) if nm else "unnamed"+str(lab(v if s==1 else neg(v)))) + ("" if s==1 else "~")
# ---- the lines
roots = ROOTS
TRIPLES = []   # signed triples, unordered sets of three roots summing to nought
seen = set()
for a in roots:
    for b in roots:
        if pair(a,b)==-1:
            c = neg(add(a,b))
            key = frozenset((a,b,c))
            if key in seen: continue
            seen.add(key); TRIPLES.append(tuple(sorted(key)))
say("signed_triples", len(TRIPLES))
def lineid(tr): return min(tuple(sorted(tr)), tuple(sorted(neg(x) for x in tr)))
LINES = {lineid(tr) for tr in TRIPLES}
say("lines", len(LINES))
# check linear labels add to nought on every signed triple
def labsum(tr):
    L = [lab(v) for v in tr]
    return tuple(sum(x[i] for x in L) for i in range(5))
say("all_labels_add_to_nought", all(all(x==0 for x in labsum(tr)) for tr in TRIPLES))
# ---- classes
def tok(v): return KIND2[v]
def canon(tr):
    A = tuple(sorted(tok(v) for v in tr)); B = tuple(sorted(tok(neg(v)) for v in tr))
    return min(A,B)
def coarse(tok_):
    if tok_.startswith("C:"): return "C"
    if tok_.startswith("M"): return "M"+tok_[2]   # family only, drop sign? keep sign below
    return "O"
classes = defaultdict(list)
for tr in TRIPLES: classes[canon(tr)].append(tr)
# lines: each line has two signed triples, same canon; count lines = triples/2
cls_rows = []
for k,v in sorted(classes.items(), key=lambda kv: (-len(kv[1]), kv[0])):
    cls_rows.append({"members": list(k), "signed_triples": len(v), "lines": len(v)//2})
say("n_classes_fine", len(cls_rows))
assert sum(r["lines"] for r in cls_rows)==1120
# coarse classes: carrier / matter / other, with matter families ignored
def cclass(tr):
    t = canon(tr)
    def c(x):
        if x.startswith("M"): return "matter"
        return x
    return tuple(sorted(c(x) for x in t))
cc = Counter(); cc_lines = Counter()
for tr in TRIPLES: cc[cclass(tr)] += 1
coarse_rows = [{"members": list(k), "signed_triples": n, "lines": n//2} for k,n in sorted(cc.items(), key=lambda kv:-kv[1])]
say("coarse_classes", coarse_rows)
# merged coarse: carrier of any sort
def c3(tr):
    return tuple(sorted(("carrier" if x.startswith("C:") else "matter" if x.startswith("M") else "other") for x in canon(tr)))
c3c = Counter(c3(tr) for tr in TRIPLES)
say("carrier_matter_other", {" + ".join(k): n//2 for k,n in c3c.items()})
# ---- the matter-matter-carrier events in detail
def mm_c(tr):
    ms = [v for v in tr if KIND2[v].startswith("M")]; cs = [v for v in tr if KIND2[v].startswith("C:")]
    return ms, cs
detail = Counter(); fam_same = Counter()
SM = Counter()
for tr in TRIPLES:
    ms, cs = mm_c(tr)
    if len(ms)==2 and len(cs)==1:
        a,b = ms; c = cs[0]
        # orient so that the first is in a tower-kind copy (matter), second its antimatter side
        if FAM[trip(a)][1]==-1: a,b = b,a
        # now a with sign + if possible; if both +, or both -, keep
        sa, sb = FAM[trip(a)][1], FAM[trip(b)][1]
        fa, fb = FAM[trip(a)][0], FAM[trip(b)][0]
        if sa==1 and sb==-1:
            # a + (-a') + c = 0 : a -> a' by absorbing -c .. record names
            ap = neg(b)
            key = (KIND2[c], "same copy" if fa==fb else "different copies", MNAME[a]+" -> "+MNAME[ap])
            detail[key]+=1
        else:
            key = (KIND2[c], "pair same sign (%+d,%+d)"%(sa,sb), "same copy" if fa==fb else "different copies", MNAME[a]+" , "+MNAME[b])
            detail[key]+=1
say("matter_matter_carrier_n", sum(detail.values()))
# the signed triple (a, -a', c) and the line's negative (-a, a', -c) give the same event read backwards; each line counted twice above
mmc_rows = []
for k,n in sorted(detail.items(), key=lambda kv: (kv[0][0], kv[0][1], kv[0][2], -kv[1])):
    mmc_rows.append({"key": list(k), "signed_triples": n})
OUT["mmc_events"] = mmc_rows
# ---- standard-model events, same copy of the tower's kind
def named(v): return MNAME[v]
def ev_pairs(sub, same_copy=True):
    res = Counter()
    for tr in TRIPLES:
        ms, cs = mm_c(tr)
        if len(ms)==2 and len(cs)==1 and KIND2[cs[0]]==sub:
            a,b = ms
            if FAM[trip(a)][1]==1 and FAM[trip(b)][1]==-1 or FAM[trip(a)][1]==-1 and FAM[trip(b)][1]==1:
                if FAM[trip(a)][1]==-1: a,b = b,a
                ap = neg(b)
                if (FAM[trip(a)][0]==FAM[trip(ap)][0]) == same_copy:
                    res[(MNAME[a], MNAME[ap])]+=1
    return res
for sub in ("C:gluon","C:W","C:W2","C:X","C:Y","C:Dq"):
    r = ev_pairs(sub)
    say("events_same_copy_"+sub, {" -> ".join(k): n for k,n in sorted(r.items())})
for sub in ("C:gluon","C:W","C:W2","C:X","C:Y","C:Dq"):
    r = ev_pairs(sub, same_copy=False)
    say("events_diff_copy_"+sub, {" -> ".join(k): n for k,n in sorted(r.items())})
# ---- the half-block events
def hb(v): return block(v)   # B1 / B2 inside a copy
half = []
for t in EIGHT:
    for a in COPY[t]:
        for b in COPY[t]:
            if hb(a)=="B1" and hb(b)=="B2" and pair(a,b)==1:
                c = e8.sub(a,b)
                assert c in RSET
                half.append((t,a,b,c))
say("half_block_meetings_total_ordered_signed", len(half))
say("half_third_roots", len({h[3] for h in half}))
say("half_third_root_kinds", dict(Counter(KIND2[h[3]] for h in half)))
thirds = sorted({h[3] for h in half})
say("half_thirds_labels", [{"root":list(c),"c1c3":lab(c)[:2],"T3":str(lab(c)[2]),"Y":str(lab(c)[3]),"Q":str(lab(c)[4]),"block":block(c),"storey":e8.top(c)} for c in thirds])
say("half_thirds_each_used", dict(Counter(h[3] for h in half) .most_common(1)[0:1] and [(str(k),v) for k,v in Counter(h[3] for h in half).items()]))
# per copy: what the half-block meetings join by name
hbn = Counter()
for t,a,b,c in half:
    if FAM[t][1]==1: hbn[(MNAME[a],MNAME[b], lab(c)[2:])]+=1
say("half_block_tower_copy_by_name_and_third", {str((k[0],k[1],tuple(str(x) for x in k[2]))):n for k,n in sorted(hbn.items(), key=lambda kv:str(kv[0]))})
# does the half-block meeting join the weak doublets with singlets (left with right in the usual reading)?
def weakclass(nm):
    return "doublet" if nm.rstrip("~") in ("u","d","nu","e","u/d","nu/e") else "singlet"
wc = Counter()
for t,a,b,c in half:
    if FAM[t][1]==1: wc[(weakclass(MNAME[a]), weakclass(MNAME[b]))]+=1
say("half_block_joins_doublet_singlet_tower_copy", {str(k):n for k,n in wc.items()})
# mass pairing in a tower copy: v, massPair v: names, half blocks, and difference
mp = Counter(); mpn=Counter()
for v in sixteen.UP:
    w = sixteen.mass_pair(v)
    d = e8.sub(v,w)
    mp[(pair(d,d), pair(v,w), d in RSET, e8.scale(F(1,2),d) in RSET if all(x%2==0 for x in d) else False)] += 1
    mpn[(MNAME[v],MNAME[w], block(v), block(w))] += 1
    s = e8.add(v,w)
say("mass_pair_difference_stats_(norm,pairing,isroot,halfisroot)", {str(k):n for k,n in mp.items()})
say("mass_pair_names_tower_copy", {str(k):n for k,n in sorted(mpn.items())})
# mass partner relation to a half-block meeting: does the partner w of v pair with v to 1? (no, 0). Is w among the meet-partners?
mpmeet = Counter()
for v in sixteen.UP:
    w = sixteen.mass_pair(v)
    partners = [b for b in COPY[FAM and trip(v)] if block(b)!=block(v) and pair(v,b)==1]
    mpmeet[(w in partners, len(partners))]+=1
say("mass_partner_is_a_meeting_partner_(bool,n_partners)", {str(k):n for k,n in mpmeet.items()})
# what does the mass pairing's 'difference' d decompose to? sum of two orthogonal roots?
dec = Counter()
for v in sixteen.UP:
    w = sixteen.mass_pair(v); d = e8.sub(v,w)
    ways = [(r,) for r in ROOTS if False]
    k = sum(1 for r in ROOTS if pair(d,r)==2 and e8.sub(d,r) in RSET)
    dec[k]+=1
say("mass_difference_as_sum_of_two_roots_ways", dict(dec))

# ---- matter, matter, other
mmo = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v].startswith("O:")]
    if len(ms)==2 and len(os_)==1:
        a,b = ms; c = os_[0]
        sa,sb = FAM[trip(a)][1],FAM[trip(b)][1]
        # canonical reading: negate the whole triple if the first has sign -
        if sa==-1 and sb==-1: a,b,c = neg(a),neg(b),neg(c); sa=sb=1
        elif sa==-1: a,b = b,a; sa,sb = sb,sa
        # now a has sign +
        fa,fb = FAM[trip(a)][0],FAM[trip(b)][0]
        mmo[(KIND2[c], "signs(%+d,%+d)"%(sa,sb), "families %s"%("same" if fa==fb else "different"))]+=1
say("matter_matter_other_by_third_and_signs", {" | ".join(k):n//2 for k,n in sorted(mmo.items())})
# names: weak/colour character of the two matter members and the third (only same-sign different-family lines)
mmo_names = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v].startswith("O:")]
    if len(ms)==2 and len(os_)==1 and all(FAM[trip(v)][1]==1 for v in ms):
        a,b = sorted(ms, key=lambda v:(FAM[trip(v)][0], MNAME[v])); c = os_[0]
        mmo_names[(MNAME[a].split("/")[0], MNAME[b].split("/")[0], KIND2[c])]+=1
say("matter_matter_other_same_sign_names_per_family_pair_counted_over_all_pairs", {str(k):n for k,n in sorted(mmo_names.items())})
# Higgs-doublet-like third: the matter pair's own kinds
yuk = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v].startswith("O:")]
    if len(ms)==2 and len(os_)==1 and KIND2[os_[0]]=="O:H2":
        a,b = ms; sa,sb = FAM[trip(a)][1],FAM[trip(b)][1]
        yuk[(sa,sb, FAM[trip(a)][0]==FAM[trip(b)][0])]+=1
say("H2_third_lines_signs_samefamily", {str(k):n//2 for k,n in yuk.items()})
# the half block events per copy
perc = defaultdict(set)
for t,a,b,c in half: perc[t].add(c)
say("half_block_thirds_per_copy_count", {str(t):len(v) for t,v in perc.items()})
t0=(1,0,0)
say("half_block_thirds_tower_copy_(1,0,0)_labels", sorted([(str(sub_of(c)), block(c), e8.top(c), str(lab(c)[2]), str(lab(c)[3]), str(lab(c)[4]), lab(c)[:2]) for c in perc[t0]]))
say("half_block_third_subtypes_over_all_copies", dict(Counter(KIND2[h[3]] for h in half)))

# quark / lepton content of the same-copy carrier events (lines)
def ql(nm):
    n = nm.split("/")[0].rstrip("~")
    return "lepton" if n in ("e","nu","e^c","nu^c") else "quark"
qlc = defaultdict(Counter)
for tr in TRIPLES:
    ms, cs = mm_c(tr)
    if len(ms)==2 and len(cs)==1:
        a,b = ms
        if FAM[trip(a)][1]==-1: a,b = b,a
        ap = neg(b)
        qlc[KIND2[cs[0]]][tuple(sorted((ql(MNAME[a]),ql(MNAME[ap]))))]+=1
say("carrier_events_quark_lepton_content_lines", {k:{" - ".join(kk):n//2 for kk,n in v.items()} for k,v in sorted(qlc.items())})
# the neutral 'room' third (O:S1) joining different families: names
s1 = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v]=="O:S1"]
    if len(ms)==2 and len(os_)==1:
        a,b = ms
        if FAM[trip(a)][1]==-1: a,b = b,a
        ap = neg(b)
        s1[("same name" if MNAME[a].rstrip("~")==MNAME[ap].rstrip("~") else "different name")]+=1
say("S1_family_change_same_or_different_name_signed", dict(s1))
# H2 third: each pair is doublet x singlet, colour-compatible? count by (doublet/singlet, doublet/singlet)
h2 = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v]=="O:H2"]
    if len(ms)==2 and len(os_)==1:
        h2[tuple(sorted(weakclass(MNAME[v].rstrip("~")) for v in ms))]+=1
say("H2_lines_weak_character_of_the_two_matter_members", {" x ".join(k):n//2 for k,n in h2.items()})
t3 = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v]=="O:T3"]
    if len(ms)==2 and len(os_)==1:
        t3[tuple(sorted(weakclass(MNAME[v].rstrip("~")) for v in ms))]+=1
say("T3_lines_weak_character_of_the_two_matter_members", {" x ".join(k):n//2 for k,n in t3.items()})
# per family pair counts of the three M M O classes
fp = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]; os_ = [v for v in tr if KIND2[v].startswith("O:")]
    if len(ms)==2 and len(os_)==1:
        fp[(tuple(sorted(FAM[trip(v)][0] for v in ms)), KIND2[os_[0]])]+=1
say("MMO_lines_per_family_pair_and_third", {str(k):n//2 for k,n in sorted(fp.items())})
assert sum(r["lines"] for r in coarse_rows)==1120
# ---- beyond the standard model
beyond = Counter()
for tr in TRIPLES:
    ms = [v for v in tr if KIND2[v].startswith("M")]
    cs = [v for v in tr if KIND2[v].startswith("C:")]
    os_ = [v for v in tr if KIND2[v].startswith("O")]
    # canon kinds with signs
    if len(ms)==2 and len(cs)==1:
        a,b = ms; sa=FAM[trip(a)][1]; sb=FAM[trip(b)][1]
        if sa!=sb:
            a1,b1 = (a,b) if sa==1 else (b,a)
            ap = neg(b1)
            if FAM[trip(a1)][0]!=FAM[trip(ap)][0]:
                beyond[("matter into other copy by "+KIND2[cs[0]], "ok")]+=1
        else:
            beyond[("matter meets matter (same sign) giving "+KIND2[cs[0]], "")]+=1
say("beyond_matter_to_other_copy_or_same_sign", {str(k):n for k,n in beyond.items()})
# ---- by storey: the first storey at which a line exists
def line_storey(tr): return max(e8.top(v) for v in tr)
by_storey = defaultdict(Counter)
for tr in TRIPLES:
    by_storey[line_storey(tr)][c3(tr)] += 1
bs = {}
for s in sorted(by_storey):
    bs[s] = {" + ".join(k): n//2 for k,n in by_storey[s].items()}
say("by_storey_new_lines", bs)
bs_fine = {}
fs = defaultdict(Counter)
for tr in TRIPLES: fs[line_storey(tr)][" + ".join(canon(tr))]+=1
say("by_storey_fine", {s:{k:n//2 for k,n in c.items()} for s,c in sorted(fs.items())})
say("by_storey_totals", {s: sum(c.values())//2 for s,c in sorted(by_storey.items())})
# first storey at which each fine class appears
first = {}
for s,c in sorted(fs.items()):
    for k in c: first.setdefault(k, s)
say("first_storey_of_fine_class", {" + ".join(k) if isinstance(k,tuple) else k: s for k,s in first.items()})
# ---- by block
def blk_chi(v): return block(v)
by_block = Counter()
for tr in TRIPLES: by_block[tuple(sorted(block(v) for v in tr))]+=1
say("by_block", {" + ".join(k): n//2 for k,n in sorted(by_block.items(), key=lambda kv:-kv[1])})
# and: how the 1120 lines split by 'all in one block / two in one / one each of three' among F,S,B0,B1,B2 plus 'two fours'
def shape(tr):
    c = Counter(block(v) for v in tr)
    return "all three in one block" if len(c)==1 else "two in one block, one in another" if len(c)==2 else "one in each of three blocks"
sh = Counter(shape(tr) for tr in TRIPLES)
say("by_block_shape", {k:n//2 for k,n in sh.items()})
# in terms of the 3 classes F+S, big blocks
def shape4(tr):
    return " + ".join(sorted(("fours" if block(v) in ("F","S") else "block") for v in tr))
say("by_fours_or_blocks", {k:n//2 for k,n in Counter(shape4(tr) for tr in TRIPLES).items()})
# block vs kind cross: matter blocks
bk = Counter()
for t in EIGHT:
    for v in COPY[t]: bk[(FAM[t][0], block(v))]+=1
say("copy_family_by_block", {str(k):n for k,n in sorted(bk.items())})
say("kind_by_block", {k: dict(Counter(block(v) for v in ROOTS if KIND2[v]==k)) for k in sorted(set(KIND2.values()))})
# the classes table (fine), with plain words attached later
OUT["classes_fine"] = cls_rows
# standard model SO(10)-like list of kinds of carriers: label table
OUT["carrier_labels"] = {k: sorted({(lab(v)[:2], str(lab(v)[2]), str(lab(v)[3]), str(lab(v)[4])) for v in ROOTS if KIND2[v]==k}, key=str) for k in ("C:gluon","C:W","C:W2","C:X","C:Y","C:Dq","O:H2","O:T3","O:S1")}
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"results.json"),"w"), indent=1, default=str)
