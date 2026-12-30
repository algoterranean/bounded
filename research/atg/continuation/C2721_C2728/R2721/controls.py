"""Finite actual circuit/source calibration of NW proof-slicing argument.
Does not instantiate an unknown global bounded-arithmetic proof."""
from itertools import product
from pathlib import Path
from collections import Counter
import importlib.util
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('old',P/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
p=3
# Polynomials f_(a,b)(i)=a+b*i over F3; two groups of disjoint blocks.
labels=list(product(range(p),range(2)))
J={t:tuple(i*p+(t[0]+t[1]*i)%p for i in range(p)) for t in labels}
for t,u in product(labels,repeat=2):
    assert t==u or len(set(J[t])&set(J[u]))<=1
# Different group XORs of prescribed C truths mean every seed must mismatch.
def Ctruth(t):return t==(0,1)
# Target H = parity on actual raw width-three CNF; actual historical gate code.
even=[z for z in product((0,1),repeat=p) if not sum(z)%2]
Hclauses=[old.forbid(z) for z in even]
Hraw=old.raw(Hclauses)
Hcode=old.cnf_gate(Hclauses,p)
def H(z):
    h=bool(sum(z)%2)
    assert h==old.sat(old.parse_raw(Hraw),z)==old.gate_val(Hcode,z)
    return h

def view(w,t):return tuple(w[i] for i in J[t])
def Dval(w,t):return H(view(w,t))
# At x=encoded slope (two values) a D_C indexed by C's constant offset
# has an actual gate implementation of all its public input behavior.
# Historical CNF on one public bit whose value comes from block.
def dgate(w,a):
    clauses=[old.forbid((b,)) for b in (0,1) if not Dval(w,(a,b))]
    return old.cnf_gate(clauses,1)
def hreply(w,t):
    # Actual literal C side constant, actual D side deterministic H.
    # Pair of dummy nondet bits; mismatch uses opposite polarity.
    # h = first counterexample to universal coC=1,D=0, or dummy if none.
    return (0,0) if not Ctruth(t) or Dval(w,t) else (0,0)
def err(w,t):return Dval(w,t)!=Ctruth(t)
W=list(product((0,1),repeat=p*p))
phys=0
for w in W:
    for a in range(p):
        dc=dgate(w,a)
        for b in (0,1):
            assert old.gate_val(dc,(b,))==Dval(w,(a,b));phys+=1
    assert any(err(w,t) for t in labels)
# An adaptive sequence of complete legal comparison choices, permutes later
# labels using actual prior D outputs (not an arbitrary error matrix).
def order(w):
    first=(0,0)
    R=[t for t in labels if t!=first]
    if Dval(w,first):R.reverse()
    return [first]+R
S=W[:]; path=[]
for j in range(len(labels)):
    scores=Counter(order(w)[j] for w in S)
    t=max(scores,key=scores.get); B=[w for w in S if order(w)[j]==t]
    assert len(S)<=len(labels)*len(B)
    E=[w for w in B if err(w,t)]
    path.append(t)
    if 3*len(E)>=2*len(B):
        break
    S=[w for w in B if not err(w,t)]
    assert len(B)<3*len(S)
assert B and 3*len(E)>=2*len(B)
assert len(W)<=(3*len(labels))**len(labels)*len(B)
assert all(t!=path[-1] for t in path[:-1])
# Slice fixed outside terminal block; exact prior teacher values and errors
# depend only on intersection. Check every full witness/output row.
T=path[-1]; outside=[i for i in range(p*p) if i not in J[T]]
U=list(product((0,1),repeat=p))
best=0; tablechecks=0
for A in product((0,1),repeat=len(outside)):
    def inject(u):
        w=[0]*(p*p)
        for i,b in zip(outside,A):w[i]=b
        for i,b in zip(J[T],u):w[i]=b
        return tuple(w)
    tables=[]
    for t in path[:-1]:
        inds=sorted(set(J[t])&set(J[T])); table={}
        for u in U:
            w=inject(u);key=tuple(w[i] for i in inds);value=(hreply(w,t),err(w,t))
            assert table.setdefault(key,value)==value;tablechecks+=1
        assert len(table)<=2**len(inds)
        tables.append((inds,table))
    for r in (0,1):
        hits=0
        for u in U:
            w=inject(u); ok=True
            # Only prior errors consulted, plus actual label selection.
            for j,t in enumerate(path):
                if order(w)[j]!=t:ok=False;break
                if j<len(path)-1:
                    inds,tab=tables[j]
                    _,e=tab[tuple(w[i] for i in inds)]
                    if e:ok=False;break
            assert ok==(w in B)
            pred=(not Ctruth(T)) if ok else bool(r)
            hits+=pred==H(u)
        best=max(best,hits)
assert 6*best>=3*len(U)+len(B)/len(W)*len(U)
print(f"PASS {len(W)} seeds, {phys} actual archived gate checks, "
      f"{tablechecks} overlap-table consistency checks, terminal bucket {len(B)}, "
      f"errors {len(E)}, depth {len(path)}, best sliced predictor {best}/{len(U)}")
