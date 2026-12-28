from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1610)
def W(n,q):return list(product(range(q),repeat=n))
def mv(A,x,q):return tuple(sum(a*b for a,b in zip(r,x))%q for r in A)
def add(a,b,q):return tuple((x+y)%q for x,y in zip(a,b))
def sub(a,b,q):return tuple((x-y)%q for x,y in zip(a,b))
fibres=quot=sections=surj=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    q=p**h
    for _ in range(50):
        n=2;k=2
        D=[rng.choice(W(n,q)) for _ in range(2)]
        M=[rng.choice(W(n,q)) for _ in range(k)]
        K=[u for u in W(n,q) if not any(mv(D,u,q))]
        im={mv(M,u,q) for u in K}
        z0=rng.choice(W(n,q));e=mv(D,z0,q)
        Z=[z for z in W(n,q) if mv(D,z,q)==e]
        assert {add(z0,u,q) for u in K}==set(Z);fibres+=1
        b=rng.choice(W(k,q));Y={add(mv(M,z,q),b,q) for z in Z}
        assert Y=={add(add(mv(M,z0,q),b,q),v,q) for v in im}
        if len(im)==q**k:assert len(Y)==q**k;surj+=1
        for z in Z:
            y=add(mv(M,z,q),b,q);rep=min(add(y,v,q) for v in im)
            u=next(u for u in K if mv(M,u,q)==sub(rep,y,q))
            new=add(z,u,q)
            assert mv(D,new,q)==e and add(mv(M,new,q),b,q)==rep;sections+=1
            assert rep==min(Y);quot+=1
# Original marked raw residue-fibre controls, actual witness shifts preserving core.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
raw=actualmoves=0
for _ in range(80):
    q=4;D=[rng.choice(W(2,q))];M=[rng.choice(W(2,q))]
    # One old Boolean x and two residue variables z encoded in true raw Boolean slots.
    rhs=(rng.randrange(4),rng.randrange(4))
    def dec(x,z):return (x,)+tuple((v>>j)&1 for v in z for j in range(2))
    def und(w):return w[0],tuple(w[1+2*i]+2*w[2+2*i] for i in range(2))
    def pred(w):
        x,z=und(w)
        return x==1 and mv(D,z,q)==(rhs[x],)
    F=[tuple((j,1-a) for j,a in enumerate(w)) for w in W(5,2) if not pred(w)]
    F.append(((4,0),(4,1)));R=Nw.encode_formula(F)
    witnesses=[w for w in W(5,2) if Nw.raw_verify(R,w)]
    assert set(witnesses)=={w for w in W(5,2) if pred(w)};raw+=1
    ker=[u for u in W(2,q) if not any(mv(D,u,q))]
    for w in witnesses:
        x,z=und(w)
        for u in ker:
            new=add(z,u,q)
            assert Nw.raw_verify(R,dec(x,new));actualmoves+=1
print(f"local ring fibres {fibres}; quotient checks {quot}; actual module sections {sections}; full-surjectivity cases {surj}; original raw fibre formulas {raw}; genuine witness-preserving moves {actualmoves}")
