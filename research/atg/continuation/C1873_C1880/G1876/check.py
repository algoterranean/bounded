"""Actual toy nested byte records; independent exhaustive transport/cap checks."""
from itertools import product
import random

# Node = None (base) or (left, right, operation). Base records have exact
# allowed data (tag and pad). Parent sees only observation, not padding.
def pred(o,left,right,out):
    if o=='xor': return out==left^right
    if o=='eq': return left==right and out==left
    if o=='neq': return left!=right and out==left
    if o=='left': return out==left
    raise ValueError(o)

def base_record(i,obs,pad): return bytes((0xA0,i,obs,pad)) + bytes([0x5A])*pad
def inner_record(i,obs,l,r): return bytes((0xA1,i,obs))+l+r

def parse(nodes,auth,record,i,at=0):
    tag,j,o=record[at:at+3]
    assert j==i and o in (0,1)
    if nodes[i] is None:
        assert tag==0xA0
        p=record[at+3]
        assert (o,p) in auth[i]
        assert record[at+4:at+4+p]==bytes([0x5A])*p
        return o,at+4+p
    assert tag==0xA1
    a,b,op=nodes[i]; x,mid=parse(nodes,auth,record,a,at+3)
    y,end=parse(nodes,auth,record,b,mid)
    assert pred(op,x,y,o)
    return o,end

def check(nodes,auth,record,i,obs):
    try: return parse(nodes,auth,record,i)==(obs,len(record))
    except (AssertionError,IndexError,ValueError): return False

def exhaustive(nodes,auth):
    allrecs=[]
    for i,node in enumerate(nodes):
        if node is None: values=[(o,base_record(i,o,p)) for o,p in auth[i]]
        else:
            a,b,op=node
            values=[(o,inner_record(i,o,l,r)) for (x,l),(y,r),o in product(allrecs[a],allrecs[b],range(2)) if pred(op,x,y,o)]
        allrecs.append(values)
    return allrecs

def min_table(nodes,auth,C):
    bad=C+1; costs=[]; choices=[]
    for i,node in enumerate(nodes):
        c=[bad,bad]; choice=[None,None]
        if node is None:
            for o,p in auth[i]:
                n=min(bad,4+p)
                if n<c[o]: c[o]=n; choice[o]=p
        else:
            a,b,op=node
            for x,y,o in product(range(2),repeat=3):
                if pred(op,x,y,o):
                    n=min(bad,3+costs[a][x]+costs[b][y])
                    if n<c[o]: c[o]=n; choice[o]=(x,y)
        costs.append(c); choices.append(choice)
    return costs,choices

def lift(nodes,choices,i,o):
    opt=choices[i][o]
    assert opt is not None
    if nodes[i] is None: return base_record(i,o,opt)
    a,b,_=nodes[i]; x,y=opt
    return inner_record(i,o,lift(nodes,choices,a,x),lift(nodes,choices,b,y))

rng=random.Random(1876)
trials=0; raw=0; lifts=0; below=0; corrupted=0; no_fit=0
# A diamond shares node 2. Observations at two slots may differ.
for _ in range(40):
    auth={i: [(o,p) for o in range(2) for p in (0,2,5) if rng.randrange(3)==0] for i in range(2)}
    nodes=[None,None,(0,1,rng.choice(('xor','eq','neq','left'))),
                     (2,0,rng.choice(('xor','eq','neq','left'))),
                     (2,3,rng.choice(('xor','eq','neq','left')))]
    old=exhaustive(nodes,auth)
    for i,records in enumerate(old):
        for o,r in records:
            assert check(nodes,auth,r,i,o); raw+=1
            corrupt=bytes([r[0]^1])+r[1:]
            assert not check(nodes,auth,corrupt,i,o); corrupted+=1
    for C in [0,3,4,5,7,10,16,20,24,30,40,55,80]:
        costs,choices=min_table(nodes,auth,C)
        for i,records in enumerate(old):
            for o in range(2):
                want=min((len(r) for x,r in records if x==o),default=C+1)
                assert costs[i][o]==min(C+1,want); trials+=1
                if costs[i][o]<=C:
                    r=lift(nodes,choices,i,o)
                    assert check(nodes,auth,r,i,o) and len(r)==costs[i][o] and len(r)<=C
                    lifts+=1
                    for x,p in records:
                        if x==o: assert len(r)<=len(p); below+=1
                elif want>C and any(x==o for x,r in records): no_fit+=1

# Deep DAG with one physical record per occurrence, not aliases.
# Avoid exponential byte output: capped DP rejects.
nodes=[None]+[(i-1,i-1,'eq') for i in range(1,41)]
auth={0:[(0,0)]}; C=4096
costs,choices=min_table(nodes,auth,C)
assert costs[-1][0]==C+1 and choices[-1][0] is None
first=next(i for i,row in enumerate(costs) if row[0]>C)
r=lift(nodes,choices,first-1,0)
assert check(nodes,auth,r,first-1,0) and len(r)<=C
assert 3+2*len(r)>C
# Aliased record with same witness allowed only diagonal; two marginal
# projections cannot be combined into one record.
diagonal=[(0,0),(1,1)]
assert any(x==0 for x,y in diagonal) and any(y==1 for x,y in diagonal)
assert not any(x==0 and y==1 for x,y in diagonal)
print(f'{trials} exact minimum/saturation comparisons; {raw} checked physical old records; {corrupted} corruption rejections; {lifts} actual capped lifts; {below} minimal substitution checks; {no_fit} real semantic outputs rejected by inherited cap')
print(f'depth 40 capped without expansion; first oversize depth {first}; largest lifted prefix {len(r)} bytes; aliased diagonal marginal obstruction checked')
