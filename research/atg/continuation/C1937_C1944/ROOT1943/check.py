"""Actual finite raw-marker and explicit-roster freshness controls.
No crypto/type proof or production native codec asserted."""
from itertools import product
import random
# Raw grammar shape: bit marker is a redundant signed literal; variable id unary.
def literal(x): return ("+" if x>0 else "-")+"1"*abs(x)+"0"
def clause(xs): return "(" + "".join(literal(x) for x in xs) + ")"
def key(w): return clause((1,))+clause((-1,))+"".join(clause((1,-1,1 if b==0 else -1)) for b in w)
def parse(f):
    # Decode exact literal bytes, no tautology normalization.
    return [[(1 if lit[0]=="+" else -1)*len(lit[1:]) for lit in chunk.split("0") if lit]
            for chunk in f.replace("(","").split(")") if chunk]
def sat(f,w):
    return all(any(w[abs(x)-1] == (x>0) for x in cl) for cl in parse(f))
rng=random.Random(1943)
distinct=checked=fresh=0
for r in range(1,11):
    keys={key(w) for w in product((0,1),repeat=r)}
    assert len(keys)==2**r
    distinct+=len(keys)
    for f in keys:
        assert all(not sat(f,w) for w in [(False,), (True,)])
        checked+=1
for count in range(1,300):
    r=count.bit_length()+1
    seq=[key(tuple(int(b) for b in f"{x:0{r}b}")) for x in range(count+1)]
    old=[seq[rng.randrange(count+1)] for _ in range(count)]
    f=next(g for g in seq if g not in old)
    assert f not in old and len(f)<=len(key((0,)*r))
    fresh+=1
# Illustrative exact inequality on astronomical numeric N; never construct N rows.
ineq=0
for stages,k,logn in product((1,5,20),range(1,9),(32,64,128,256,512,1024,2048)):
    N=2**logn; r=N.bit_length()+1
    f_len=len(key((0,)*r))
    H=(N+stages-1)//stages
    if N>stages*(f_len+2)**k:
        assert H>(f_len+2)**k
        ineq+=1
print({"distinct_raw_keys":distinct,"contradictory_controls":checked,"fresh_explicit_rosters":fresh,"fixed_power_inequalities":ineq})
