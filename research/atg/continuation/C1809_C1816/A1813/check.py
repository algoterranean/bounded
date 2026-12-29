"""Actual finite frozen-core/gauge fixture. Infinite reservoirs modeled by large finite fibers."""
from pathlib import Path
from collections import defaultdict
# Reuse actual GF(2), raw codec and signature record helpers, before their prior fixture.
old=Path(__file__).resolve().parents[2]/'C1801_C1808'/'A1805'/'check.py'
ns={'__file__':str(old),'__name__':'a1805_helpers'}
exec(old.read_text().split('nodes=checks=changed=zero=one=neg=pos=0')[0],ns)
ns.update(nk=256*6,nh=8*3,d=3,S=6,block=8)
project,target,solve,parity,xor_row=(ns[x] for x in ('project','target','solve','parity','xor_row'))
a=ns['a']; rng=ns['rng']; Private=ns['Ed25519PrivateKey']; Public=ns['Ed25519PublicKey']
msg=ns['msg']; d=3; S=6; r=1; nk=256*S; nh=8*d

def keyint(sk):return int.from_bytes(sk.public_key().public_bytes_raw(),'little')
def full_k(keys):return sum(keyint(sk)<<(256*i) for i,sk in enumerate(keys))
def raw(y,width,depth):
    C=[((0,1),)]
    if (y.bit_count()+depth)&1:C.append(((0,0),))
    C += [((0,1),(0,0)) if (y>>j)&1 else ((0,0),(0,1)) for j in range(width)]
    f=tuple(a.encode(tuple(C)));assert a.parse(f)==tuple(C)
    return f

frozen=fibers=negative=positive=replies=feasible_checks=large_rank=0
for run in range(10):
    # each slot has a private finite authority reservoir for fixture choices
    pools={l:[Private.generate() for _ in range(64)] for l in range(S)}
    fixed={};prefix=[];planned=[];history=[]
    for depth in range(d):
        bad=min(pools)
        # controlled key/h rows plus one full exposed key, then 1 parity per
        # other unassigned slot. Prior constraints preserve per-slot fibers.
        obs=[(rng.getrandbits(nk),1<<(depth*8+j),rng.randrange(2)) for j in range(8)]
        obs += [(1<<(bad*256+j),0,rng.randrange(2)) for j in range(256)]
        obs += [((rng.getrandbits(256) or 1)<<(l*256),0,rng.randrange(2))
                for l in pools if l!=bad]
        # mix actual output rows, retaining composition of record read below
        for _ in range(3*len(obs)):
            i,j=rng.sample(range(len(obs)),2);obs[i]=xor_row(obs[i],obs[j])
        if history and history[-1][0]=='N':
            k,h,c=obs[0];obs[0]=(k^1,h,c)
        tr,bs=project(prefix,obs)
        assert len(bs)>128;large_rank+=1
        current_frozen=[]
        for l,pool in list(pools.items()):
            groups=defaultdict(list)
            for sk in pool:
                embedded=keyint(sk)<<(256*l)
                color=sum(parity(row&embedded)<<i for i,row in enumerate(bs))
                groups[color].append(sk)
            largest=max(groups.values(),key=len)
            if len(largest)<4:
                fixed[l]=pool[0];del pools[l];current_frozen.append(l);frozen+=1
            else:
                pools[l]=largest;fibers+=1
        assert current_frozen==[bad] and len(current_frozen)<=r, current_frozen
        representative=[fixed[l] if l in fixed else pools[l][0] for l in range(S)]
        k0=full_k(representative)
        res=sum(parity(row&k0)<<i for i,row in enumerate(bs))
        y=target(tr,bs,res)
        prefix += [(k,h,((y>>i)&1)^c) for i,(k,h,c) in enumerate(obs)]
        f=raw(y,len(obs),depth)
        slot=min(pools);sk=pools.pop(slot)[-1];fixed[slot]=sk
        w=a.mark((1,))
        if a.verify(f,w):
            recipe=('P',f,w);positive+=1
        else:
            assert not a.verify(f,a.mark((0,)))
            recipe=('N',f,(slot,sk.sign(msg(f))));negative+=1
        planned.append((obs,y,recipe));history.append(recipe)
        # Check feasibility for several actual completions from remaining fibers.
        for _ in range(5):
            sample=[fixed[l] if l in fixed else rng.choice(pools[l]) for l in range(S)]
            kv=full_k(sample)
            assert solve([(h,b^parity(k&kv)) for k,h,b in prefix],nh) is not None
            feasible_checks+=1
    for l,pool in pools.items():fixed[l]=pool[0]
    keys=[fixed[l] for l in range(S)];kv=full_k(keys)
    hv=solve([(h,b^parity(k&kv)) for k,h,b in prefix],nh);assert hv is not None
    q=(b''.join(sk.public_key().public_bytes_raw() for sk in keys),hv.to_bytes((nh+7)//8,'little'))
    history=[];records=[]
    for dep,(obs,y,recipe) in enumerate(planned):
        actual=0
        for i,(k,h,c) in enumerate(obs):
            if i==0 and history and history[-1][0]=='N':
                assert records[-1][1]==q;bit=records[-1][1][0][0]&1
                v=parity((k^1)&kv)^parity(h&hv)^c^bit
            else:v=parity(k&kv)^parity(h&hv)^c
            actual|=v<<i
        assert actual==y and raw(actual,len(obs),dep)==recipe[1]
        kind,f,data=recipe
        if kind=='P':
            rr=('P',data);assert a.verify(f,data)
        else:
            rr=('N',q,data,f);i,s=data
            Public.from_public_bytes(q[0][32*i:32*(i+1)]).verify(s,msg(f))
        history.append(recipe);records.append(rr);replies+=1
print(f'{frozen} dynamic frozen full-key cores; {fibers} cofinal-fiber analogues; {large_rank} residual-rank>128 nodes; {positive} SAT/{negative} signed UNSAT, {replies} final record replies; {feasible_checks} Cartesian completion checks')
