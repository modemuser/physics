import json, math
from collections import Counter, defaultdict
NAMES=['a0','a1','a2','b0','b1','b2','b3','b4','l0','l1']
def mk(valve, full, entry):
    def step(s):
        x=[(s>>i)&1 for i in range(10)]
        o=[0]*10
        o[0]= int(not(x[2] or x[9])) if full else 1-x[2]
        o[1]=1-x[0]; o[2]=1-x[1]
        if entry=='nor': o[3]=int(not(x[7] or x[2]))
        elif entry=='xnor': o[3]=1-(x[7]^x[2])
        elif entry=='xor': o[3]=x[7]^x[2]
        else: o[3]=1-x[7]  # 'not': entry reads b4 only
        o[4]=1-x[3]; o[5]=1-x[4]; o[6]=1-x[5]; o[7]=1-x[6]
        o[8]= int(not(x[9] and x[7])) if valve=='nand' else int(not(x[9] or x[7]))
        o[9]=1-x[8]
        return sum(b<<i for i,b in enumerate(o))
    return step
READERS={'a0':['a1'],'a1':['a2'],'a2':['a0','b0'],'b0':['b1'],'b1':['b2'],'b2':['b3'],'b3':['b4'],'b4':['b0','l0'],'l0':['l1'],'l1':['a0','l0']}
def readers(full,entry):
    r={k:list(v) for k,v in READERS.items()}
    if not full: r['l1'].remove('a0')
    if entry!='nor': pass  # b0 stays two-input (XOR) but never masks
    return r
TWO_IN=lambda full:{'a0':full,'b0':True,'l0':True}
def run(valve,full,entry):
    f=mk(valve,full,entry); T=[f(s) for s in range(1024)]
    S=set(range(1024)); ticks=[]; t=0
    while True:
        t+=1
        pre=defaultdict(list)
        for s in S: pre[T[s]].append(s)
        S2=set(pre)
        merged=sum(len(v)-1 for v in pre.values())
        diffsets=Counter(); node_hit=Counter()
        for img,ps in pre.items():
            if len(ps)>1:
                d=tuple(NAMES[i] for i in range(10) if len({(p>>i)&1 for p in ps})>1)
                diffsets[d]+=1
                for n in d: node_hit[n]+=1
        ticks.append(dict(tick=t,states_before=len(S),states_after=len(S2),merged=merged,
            groups=sum(1 for v in pre.values() if len(v)>1),diff_sets={'+'.join(k):v for k,v in diffsets.items()},
            node_hits=dict(node_hit)))
        if len(S2)==len(S) and t>0 and merged==0: break
        S=S2
    cyc=sorted(S)
    # cycles
    seen=set(); cycles=[]
    for s in cyc:
        if s in seen: continue
        c=[s]; seen.add(s); u=T[s]
        while u!=s: c.append(u); seen.add(u); u=T[u]
        cycles.append(len(c))
    # lead-in length: last tick with merge
    last=max(x['tick'] for x in ticks if x['merged']>0) if any(x['merged'] for x in ticks) else 0
    # total diff nodes
    allnodes=Counter()
    for x in ticks:
        for k,v in x['node_hits'].items(): allnodes[k]+=v
    # reader check: every merged pair differs only at nodes whose readers are all two-input gates; masked check
    rd=readers(full,entry); two=TWO_IN(full)
    allread_two=all(all(two.get(r,False) for r in rd[n]) for n in allnodes)
    # masked check on groups: for every group, for each differing node, each reader's output equal across the group's pairs
    return dict(valve=valve,full=full,entry=entry,starts=1024,states_on_cycles=len(cyc),
        cycle_lengths=sorted(cycles),bits_lost=round(math.log2(1024/len(cyc)),4),last_merge_tick=last,
        ticks=[x for x in ticks if x['merged']>0],differing_nodes_total=dict(allnodes),
        all_differing_nodes_read_only_by_two_input_gates=allread_two,
        states_per_tick=[1024]+[x['states_after'] for x in ticks])
out={}
for valve in ['nand','nor']:
    for full in [True,False]:
        for entry in ['nor','xnor','xor','not']:
            r=run(valve,full,entry); out[f'{valve}|{"full" if full else "oneway"}|{entry}']=r
            print(valve,full,entry,'cyc',r['states_on_cycles'],r['cycle_lengths'],'bits',r['bits_lost'],'last',r['last_merge_tick'],r['differing_nodes_total'])
json.dump(out,open('<local-path>','w'),indent=1)
# unmasked check: do merged states differ at a wire read by a reader that does NOT mask? i.e. after merge both readers outputs equal; trivial since image equal.
