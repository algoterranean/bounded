"""Finite controls for E445 elimination-width proof and reverse native layout.
No EF lower bound or arbitrary streaming theorem follows from these tests.
"""
from itertools import product, permutations
from random import Random
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline" / "Track_A"))
from checks import table, read_table, cnf, run, V

r = Random(445)

def sat(C,n):
    return any(all(any(bool(a[abs(x)-1])==(x>0) for x in c) for c in C)
               for a in product(range(2),repeat=n))

def dp(C,n,order):
    # Canonical distinct non-tautological active clauses and actual derivation IDs.
    C=[frozenset(c) for c in C if not any(-x in c for x in c)]
    lines=list(dict.fromkeys(C)); active={c:i for i,c in enumerate(lines)}
    proof=[]
    adj={v:set() for v in order}
    for c in lines:
        A={abs(x) for x in c}
        for v in A: adj[v]|=A-{v}
    width=0
    for x in order:
        nei=adj[x];width=max(width,len(nei))
        plus=[c for c in active if x in c]
        minus=[c for c in active if -x in c]
        assert all({abs(y) for y in c}-{x}<=nei for c in plus+minus)
        nxt={c:i for c,i in active.items() if x not in c and -x not in c}
        for a,b in product(plus,minus):
            c=(a-{x})|(b-{-x})
            if any(-y in c for y in c):continue
            if c not in nxt:
                ia,ib=active[a],active[b]
                assert lines[ia]==a and lines[ib]==b
                assert c==(lines[ia]-{x})|(lines[ib]-{-x})
                proof.append((len(lines),ia,ib,x))
                nxt[c]=len(lines);lines.append(c)
        for v in nei:
            adj[v]|=nei-{v}
            adj[v].discard(x)
        del adj[x]
        active=nxt
    return frozenset() in active,width,len(proof)

dp_cases=0
for n in range(1,5):
    for _ in range(80):
        C=[]
        for j in range(r.randrange(1,12)):
            vs=r.sample(range(1,n+1),r.randrange(0,n+1))
            C.append([x if r.randrange(2) else -x for x in vs])
        order=list(range(1,n+1));r.shuffle(order)
        unsat,w,proof=dp(C,n,order)
        assert unsat== (not sat(C,n))
        assert proof<=n*3**(2*w+2)
        dp_cases+=1

native_cases=0
F=cnf([[1]])
assert V(F,"1")
for W in range(2,5):
    low=2; end=low+W; high=end+W; q=high+W+3
    def make(P,Q):
        def tr(s,i,a,b):
            if s==0:return 1,a,b,2,1,1,0
            if s==1:return (q if i==3 else high),a,b,1,1,1,0
            if high<=s<high+W:return low+P[s-high],a,b,1,1,1,0
            if low<=s<low+W:return end+Q[s-low],a,b,1,1,1,0
            return q+1,a,b,1,1,1,0
        return table(q,tr)
    Pset=list(permutations(range(W)))
    width=(q+1).bit_length()
    cut=q+1+36*high*(width+12)
    # Same prefix for any first matching P, same suffix for any second matching Q.
    pref={Q:make(Pset[0],Q)[:cut] for Q in Pset}
    suf={P:make(P,Pset[0])[cut:] for P in Pset}
    assert len(set(pref.values()))==len(Pset)
    assert len(set(suf.values()))==len(Pset)
    for P,Q in product(Pset,repeat=2):
        e=make(P,Q)
        assert e[:cut]==pref[Q] and e[cut:]==suf[P]
        assert run(e,F)==(False,"",5)
        _,rules=read_table(e)
        s=0;s=rules[36*s][0] # actual left-sentinel first step
        data=int(F[0])+1
        s=rules[(s*4+data)*9][0] # dispatch, data scan; blank work
        for _ in range(2):
            s=rules[(s*4+data)*9][0]
        assert s==end+Q[P[0]]
        native_cases+=1
print(f"E445 controls passed: {dp_cases} finite elimination proofs/queries, {native_cases} actual reversed-layout native runs")
