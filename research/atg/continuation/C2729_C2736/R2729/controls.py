"""Historical raw label/prime-field design control with varying public widths.
The finite C fixtures use actual raw CNF and actual archived gate evaluation;
not a full bounded-arithmetic proof or asymptotic compiler."""
from pathlib import Path
from itertools import product, combinations
import importlib.util,math,random
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('old',P/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
def pair(a,b):return (1,)*len(a)+(0,)+a+b+(1,)
def cone(words):
    if not words:return (1,)
    return pair(words[0],cone(words[1:]))
def read(words):
    if words==(1,):return []
    assert words[-1]==1
    j=words.index(0); tail=words[j+1:-1]
    return [tail[:j]]+read(tail[j:])
def fixed(L,w):return (1,)*len(w)+(0,)*(L-len(w))+w+(0,)*(L-len(w))
def unpack(L,w):return w[L:L+sum(w[:L])]
def label(n,C,x):return cone([(1,)*n,C,x])
def isprime(p):return p>=2 and all(p%i for i in range(2,math.isqrt(p)+1))
def evalpoly(bits,i,p):
    v=0
    for b in reversed(bits):v=(v*i+b)%p
    return v
N,A=2,2
fixtures=[]
for n in (2,3,4):
    for F in ([frozenset([1])],[frozenset([-1])]):
        C=tuple(old.raw(F))
        for x in ((0,)*n,(1,)*n):fixtures.append((n,C,x))
B=max(len(t[1]) for t in fixtures);L=2*(2*N**A+B)+7
codes={t:fixed(L,label(*t)) for t in fixtures}
for t,c in codes.items():
    n,C,x=t
    assert len(c)==2*L and read(unpack(L,c))==[(1,)*n,C,x]
    assert len(label(*t))==2*(n+len(C)+len(x))+7
assert len(set(codes.values()))==len(codes)
p=next(p for p in range(2*L+1,4*L+3) if isprime(p))
blocks={t:tuple(i*p+evalpoly(c,i,p) for i in range(p)) for t,c in codes.items()}
overlap=[]
for t,u in combinations(fixtures,2):
    z=len(set(blocks[t])&set(blocks[u])); assert z<=2*L
    overlap.append(z)
# Actual historical parity checker for first three selected bits. Fix outside
# and vary terminal block; every prior exact evaluation is a function of its
# paid intersection, despite its public width potentially differing.
F=[old.forbid(z) for z in product((0,1),repeat=3) if not sum(z)%2]
raw=old.raw(F);gate=old.cnf_gate(F,3)
rng=random.Random(2729)
checks=0
for T in fixtures:
    w=[rng.randrange(2) for i in range(p*p)]; tables={}
    others=[t for t in fixtures if t!=T]
    for t in others:tables[t]={}
    for _ in range(30):
        # Random varying block only, all inactive seed positions fixed.
        for i in blocks[T]:w[i]=rng.randrange(2)
        for t in others:
            selected=tuple(w[i] for i in blocks[t][:3]); v=old.sat(old.parse_raw(raw),selected)
            assert old.gate_val(gate,selected)==v
            ker=tuple(w[i] for i in sorted(set(blocks[T])&set(blocks[t])))
            assert tables[t].setdefault(ker,v)==v
            checks+=1
print(f"PASS {len(fixtures)} actual raw labels (public n=2,3,4), width {2*L}, prime {p}, "
      f"{len(overlap)} block intersections max={max(overlap)}, {checks} actual archived/raw evaluator and overlap comparisons")
