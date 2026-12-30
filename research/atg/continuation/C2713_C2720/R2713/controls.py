"""Actual historical raw CNF and repeated Teacher-reply source controls."""
from pathlib import Path
from itertools import product
import importlib.util
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('repeat_source',P/'C2649_C2656/G2652/controls.py')
src=importlib.util.module_from_spec(spec);spec.loader.exec_module(src)
old=src.old

def low(n,r):
    if n==0: yield (); return
    for t in low(n-1,r): yield (0,)+t
    if r:
        for t in low(n-1,r-1): yield (1,)+t

def tails(n,r):
    yield from low(n,r)
    for x in low(n,r): yield tuple(1-a for a in x)

def constant(f,a,i): return 0
def previousParity(f,a,i): return sum(a.values())%2
def unit(f,a,i):
    for c in old.parse_raw(f):
        if len(c)==1:
            l=next(iter(c))
            if abs(l)==i+1:return int(l>0)
    return previousParity(f,a,i)
predictors=[constant,previousParity,unit]
class Encode:
    def __init__(self,f,z,p):
        self.f=f; self.z=z; self.p=p; self.a={}; self.e=[]
        self.v=max((abs(l) for c in old.parse_raw(f) for l in c),default=0)
    def bit(self,i):
        if i>=self.v:return 0
        if i not in self.a:
            b=self.z[i]; self.e.append(b^self.p(self.f,self.a,i)); self.a[i]=b
        return self.a[i]
class Decode:
    def __init__(self,f,e,p):
        self.f=f;self.e=e;self.p=p;self.a={}; self.j=0; self.v=len(e)
    def bit(self,i):
        if i>=self.v:return 0
        if i not in self.a:
            self.a[i]=self.e[self.j]^self.p(self.f,self.a,i);self.j+=1
        return self.a[i]
rows=maskcases=accepts=misses=exact=0
for F in old.Fs:
    f=old.raw(F)
    v=max((abs(l) for c in old.parse_raw(f) for l in c),default=0)
    actual=[z for z in src.Z if old.W(f,z)]
    for p in predictors:
        known=[]
        for z in actual:
            enc=Encode(f,z,p)
            w,d=src.replay(f,enc)
            assert w is not None and old.W(f,w)
            e=tuple(enc.e+[0]*(v-len(enc.e)))
            dec=Decode(f,e,p)
            assert src.replay(f,dec)==(w,d)
            known.append(e);exact+=1
        for r in range(v+1):
            masks=list(tails(v,r)); acc=[]
            for e in masks:
                maskcases+=1
                w,d=src.replay(f,Decode(f,e,p))
                if w is not None:
                    assert old.W(f,w)
                    acc.append(w)
            assert not acc or actual
            if any(sum(e)<=r or v<=sum(e)+r for e in known):assert acc
            if not acc and actual:
                assert all(r<sum(e) and sum(e)+r<v for e in known)
                misses+=1
            accepts+=bool(acc)
        rows+=1
# Exhaustive weighted mask enumeration semantics, independently of source.
count=0
from math import comb
for n in range(12):
    for r in range(n+1):
        L=list(low(n,r));T=list(tails(n,r))
        assert len(L)==sum(comb(n,i) for i in range(r+1))
        assert len(T)==2*len(L)
        assert set(T)=={x for x in product((0,1),repeat=n) if sum(x)<=r or n<=sum(x)+r}
        count+=len(T)
print(f"PASS {rows} actual predictor/formula pairs, {exact} exact honest replay masks, "
      f"{maskcases} guessed masks, {accepts} accepted runs, {misses} positive budget misses; "
      f"{count} exact tail masks counted")
