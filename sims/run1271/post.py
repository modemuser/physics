"""Run 1271 post-check (same round): when does the share at lcm of the orders equal the product of the rings' own longest-cycle shares?"""
import json, math, os
HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, 'results.json')))
b = R['box1']['pairs']; rp = R['box1']['ring_period_counts']
lcm = lambda a, c: a * c // math.gcd(a, c)
out = {}
for k, r in b.items():
    a, c = map(int, k.split(','))
    L = r['lcm_of_orders']
    combos = [(int(pa), int(pb)) for pa in rp[str(a)] for pb in rp[str(c)] if lcm(int(pa), int(pb)) == L]
    tot = sum(rp[str(a)][str(pa)] * rp[str(c)][str(pb)] for pa, pb in combos)
    out[k] = dict(count_from_ring_tables=tot, direct=r['starts_at_lcm_of_orders'], match=tot == r['starts_at_lcm_of_orders'],
                  only_longest_pair_reaches_lcm=(len(combos) == 1), share_equals_product=r['share_equals_product'])
res = dict(all_ring_table_counts_match_direct=all(v['match'] for v in out.values()),
           share_equals_product_iff_only_longest_pair=all(v['share_equals_product'] == v['only_longest_pair_reaches_lcm'] for v in out.values()),
           pairs_with_equality=[k for k, v in out.items() if v['share_equals_product']], per_pair=out)
json.dump(res, open(os.path.join(HERE, 'results_post.json'), 'w'), indent=1)
print({k: v for k, v in res.items() if k != 'per_pair'})
