"""Finite literal polarity and activation-choice Horn certificate controls."""
from itertools import product
import random

def horns(cs,n):
    out=[]
    for mask in product((0,1),repeat=n):
        if all(sum((v>0)^mask[abs(v)-1] for v in c)<=1 for c in cs):out.append(mask)
    return out
tri=[(-1,-2,3),(-1,-3,2),(-2,-3,1)]
assert horns(tri,3)==[(0,0,0)]
assert horns([(-3,1),(-3,2),(3,-1,-2)],3)==[(0,0,0)]
assert horns([(-1,3),(-2,3),(-3,1,2)],3)==[(1,1,1)]
assert horns([(1,2),(-1,-2)],2)==[(0,1),(1,0)]
assert horns([(-1,2),(1,-2)],2)==[(0,0),(1,1)]
def gate(op,x,y=None):
    if op=='not':return not x
    if op=='and':return x and y
    if op=='or':return x or y
    if op=='xor':return x!=y
    if op=='iff':return x==y
    raise ValueError
for op in ('xor','iff'):
    cnf=[tuple(-(i+1) if bit else i+1 for i,bit in enumerate((a,b,c)))
         for a,b,c in product((False,True),repeat=3) if gate(op,a,b)!=c]
    assert not horns(cnf,3)

def closure(H):
    T=set();change=True
    while change:
        change=False
        for c in H:
            if all(-v in T for v in c if v<0):
                head=[v for v in c if v>0]
                if not head:return None
                x,=head
                if x not in T:T.add(x);change=True
    return T

def sat(cs,T):return all(any((v>0)==(abs(v) in T) for v in c) for c in cs)
def one_case(seed):
    rng=random.Random(seed);n=5
    # Three E-pair atoms and two actual-shaped predicate atoms.
    H=tri+[(-1,-4,5),(-1,-5,4)]
    nodes=[];memo={}
    def add(expr):
        if expr in memo:return memo[expr]
        if expr[0]!='atom':
            for arg in expr[1:]:add(arg)
        memo[expr]=len(nodes);nodes.append(expr);return memo[expr]
    def make(depth):
        if depth==0 or rng.randrange(4)==0:return ('atom',rng.randrange(1,n+1))
        op=rng.choice(['not','and','or','xor','iff'])
        return (op,make(depth-1)) if op=='not' else (op,make(depth-1),make(depth-1))
    roots=[make(3) for _ in range(rng.randrange(1,5))]
    for r in roots:add(r)
    def flag(expr,sign):return n+1+2*memo[expr]+int(sign)
    unresolved={}
    for expr in nodes:
        g0,g1=flag(expr,False),flag(expr,True);H.append((-g0,-g1))
        if expr[0]=='atom':
            H.extend([(-g0,-expr[1]),(-g1,expr[1])]);continue
        for sign in (False,True):
            g=flag(expr,sign);args=expr[1:]
            patterns=[tuple(flag(a,x) for a,x in zip(args,row))
                      for row in product((False,True),repeat=len(args)) if gate(expr[0],*row)==sign]
            if len(patterns)==1:H.extend((-g,x) for x in patterns[0])
            elif not patterns:H.append((-g,))
            else:unresolved[g]=patterns
    structural=tri+[(-1,-4,5),(-1,-5,4)]
    H.extend((flag(r,True),) for r in roots)
    def evalexpr(e,T):return e[1] in T if e[0]=='atom' else gate(e[0],*(evalexpr(a,T) for a in e[1:]))
    brute=any(sat(structural,T) and all(evalexpr(r,T) for r in roots)
              for bits in product((False,True),repeat=n)
              for T in [{i+1 for i,x in enumerate(bits) if x}])
    count=0
    def rec(C,fixed):
        nonlocal count
        count+=1
        T=closure(C)
        if T is None:return None
        for g,rows in unresolved.items():
            if g in T and g not in fixed:
                for row in rows:
                    found=rec(C+[(-g,x) for x in row],fixed|{g})
                    if found is not None:return found
                return None
        assert sat(structural,T) and all(evalexpr(r,T) for r in roots)
        return T
    model=rec(H,set())
    assert (model is not None)==brute
    return count,brute
n=satcnt=0
for seed in range(220):
    a,b=one_case(seed);n+=a;satcnt+=b
print(f'L540 activation controls 7 polarity gate/triple cases, 220 exact projected CNFs ({satcnt} SAT), {n} active-choice closure nodes')
