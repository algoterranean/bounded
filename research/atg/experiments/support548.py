"""Finite controls for certified Horn choice-support cap, not full PV stage."""
import itertools as it
import random

def closure(rules, seed):
    seen=set(seed)
    while True:
        old=len(seen)
        for body,head in rules:
            if set(body)<=seen:
                if head is None:return None
                seen.add(head)
        if len(seen)==old:return seen

def controls(groups, rules, cap):
    rows=list(it.chain.from_iterable(groups))
    owner={r:j for j,g in enumerate(groups) for r in g}
    vs=set(rows)|{h for _,h in rules}|set(it.chain.from_iterable(b for b,_ in rules))
    fs={v:[] for v in vs|{None}}
    def cons(U):return len({owner[x] for x in U})==len(U)
    def add(v,A):
        if not any(B<=A for B in fs[v]):fs[v].append(A)
    def conflict(U):return any(B<=U for B in fs[None])
    for n in range(cap+1):
        for tup in it.combinations(rows,n):
            A=frozenset(tup)
            if not cons(A): continue
            S=closure(rules,A)
            if S is None:add(None,A)
            else:
                for v in S:add(v,A)
    for v in rows:
        A=frozenset([v])
        if not conflict(A) and not any(B<=A for B in fs[v]):return False,0
    for body,h in rules:
        for tup in it.product(*(fs[v] for v in body)):
            U=frozenset().union(*tup)
            if cons(U) and not conflict(U) and not any(B<=U for B in fs[h]):
                return False,0
    count=0
    for T in it.product(*groups):
        T=frozenset(T)
        S=closure(rules,T)
        assert (S is None)==conflict(T)
        if S is not None:
            assert S=={v for v in vs-{None} if any(B<=T for B in fs[v])}
        count+=1
    return True,count

def main():
    rng=random.Random(548)
    yes=[0]*5; cnt=0
    for _ in range(280):
        groups=[list(range(i*3,i*3+rng.choice([2,3]))) for i in range(4)]
        rows=list(it.chain.from_iterable(groups))
        vars=rows+list(range(20,27))
        rules=[]
        for __ in range(17):
            b=tuple(rng.sample(vars,rng.randrange(4)))
            h=rng.choice([None]+list(range(20,27)))
            rules.append((b,h))
        for k in range(1,5):
            ok,n=controls(groups,rules,k)
            yes[k]+=ok;cnt+=n
        assert controls(groups,rules,4)[0]
    groups=[[0,1],[2,3],[4,5]]
    rules=[((0,),20),((2,),21),((4,),22),((20,21),23),((23,22),None)]
    assert not controls(groups,rules,2)[0]
    assert controls(groups,rules,3)[0]
    print('L548 support controls 280 stages caps passed',yes[1:],'complete choice checks',cnt,'triple obstruction 1')
if __name__=='__main__':main()
