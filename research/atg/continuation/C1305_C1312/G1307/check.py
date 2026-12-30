"""Finite adaptive one-hot-menu controls (synthetic programs, not native replay)."""
from itertools import product
from random import Random
rng=Random(1307)

def run(program, answer, q):
    prefix=()
    trace=[]
    for i in range(q):
        typ,g,j=program[i,prefix]
        b=answer(typ,g,j)
        trace.append((typ,g,j,b))
        prefix+=b,
    return tuple(trace)

def menu_answer(slots,free):
    groups={}; seen={}; nfree=0
    def answer(typ,g,j):
        nonlocal nfree
        if typ:
            b=free[nfree]; nfree+=1; return b
        if g not in groups: groups[g]=len(groups);seen[g]={}
        dic=seen[g]
        if j not in dic: dic[j]=int(slots[groups[g]]==len(dic)+1)
        return dic[j]
    return answer

def slots_for_trace(trace,gcap,q):
    groups={};seen={};slots=[0]*gcap;free=[]
    for typ,g,j,b in trace:
        if typ: free.append(b);continue
        if g not in groups: groups[g]=len(groups);seen[g]={}
        dic=seen[g]
        if j not in dic:
            dic[j]=len(dic)+1
            if b:slots[groups[g]]=dic[j]
    return tuple(slots),tuple(free+[0]*(q-len(free)))

programs=0;actual=0; exhaustive=0
for _ in range(70):
    q=rng.randint(1,5);gcap=rng.randint(1,3);width=4
    program={}
    for i in range(q):
        for prefix in product((0,1),repeat=i):
            typ=int(rng.random()<0.25)
            program[i,prefix]=typ,rng.randrange(gcap),rng.randrange(width+2)
    for positions in product(range(-1,width),repeat=gcap):
        nfree=[0]; bits=[rng.randrange(2) for _ in range(q)]
        def true_answer(typ,g,j):
            if typ:
                i=nfree[0];nfree[0]+=1;return bits[i]
            return int(positions[g]==j)
        tr=run(program,true_answer,q)
        slots,free=slots_for_trace(tr,gcap,q)
        assert run(program,menu_answer(slots,free),q)==tr
        actual+=1
    # Enumerate complete menu for one chosen hidden trace, not just reconstruct its index.
    positions=tuple(rng.randrange(-1,width) for _ in range(gcap)); bits=tuple(rng.randrange(2) for _ in range(q));nf=[0]
    def ans(typ,g,j):
        if typ:
            i=nf[0];nf[0]+=1;return bits[i]
        return int(positions[g]==j)
    tr=run(program,ans,q)
    found=False
    for slots in product(range(q+1),repeat=gcap):
        for free in product((0,1),repeat=q):
            exhaustive+=1
            if run(program,menu_answer(slots,free),q)==tr:found=True;break
        if found:break
    assert found
    programs+=1
print(f'adaptive programs={programs}; real one-hot transcript reconstruction checks={actual}; enumerated branches={exhaustive}')
