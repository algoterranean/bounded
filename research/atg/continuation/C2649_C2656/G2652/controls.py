"""Same actual D witness across multiple C-side demands; adaptive
physical bit probe enumeration with verification, including invalid paths."""
from pathlib import Path
from itertools import product
import importlib.util
P=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('old',P/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
U=old.U; u0=U[0]; x0,x1,x2=old.x0,old.x1,old.x2
Z=old.Z
# symbolic field code: repeated copies refer to one common Z coordinate.
class Unknown:
    def __init__(self,known):self.known=known;self.reads=[]
    def bit(self,i):
        self.reads.append(i)
        if i not in self.known:raise Need(i)
        return self.known[i]
class Need(Exception): pass
class Copy:
    def __init__(self,o):self.o=o
    def bit(self,i):return self.o.bit(i)

def S(f,h):
    v=max((abs(l) for c in old.parse_raw(f) for l in c),default=0)
    if not h:return ('univ',0,x0)  # actual C-side counterexample
    # successful known witness can avoid all D demand
    if old.W(f,Z[0]):return ('ex',1,x2,u0,Z[0])
    if len(h)==1:return ('univ',1,x1)  # first genuine D-side demand
    if len(h)==2:
        a=h[1][1].bit(0) # select different outer C depending on actual unknown witness
        return ('univ',a,x1)  # second demand, both C have value 1 for every u
    a=h[1][1].bit(0)
    order=list(range(v))
    if a:order.reverse()
    bits=[0]*4
    for i in order:bits[i]=h[2][1].bit(i)  # same z, distinct field copy
    return ('ex',1,x2,u0,tuple(bits))

def replay(f,z):
    h=[];demands=0
    for _ in range(4):
        p=S(f,h)
        if p[0]=='ex':
            # Explicit final W on actual candidate; rejects inconsistent guesses.
            return p[4] if old.success(f,p) else None,demands
        _,ci,x=p
        reject=[u for u in U if not old.C(ci,x,u)]
        if reject:
            h.append((reject[0],Z[0]))
        else:
            h.append((u0,Copy(z)));demands+=1
    raise AssertionError("unexpected exhaustion")

def search(f,k):
    # enumerate possible answer prefixes, one branch per new coordinate.
    # Entire source re-run deterministically per partial map.
    pending=[{}]; leaves=0; querynodes=0; outs=[]; rawreads=0
    while pending:
        a=pending.pop(); z=Unknown(a)
        try:
            w,demands=replay(f,z);leaves+=1;rawreads+=len(z.reads)
            if w is not None:
                assert old.W(f,w);outs.append(w)
        except Need as e:
            i=e.args[0]
            if len(a)<k:
                pending.extend([dict(a,**{}) | {i:0},dict(a,**{}) | {i:1}]);querynodes+=1
            else:leaves+=1
    assert leaves<=1<<k and querynodes<1<<k
    return outs,leaves,querynodes,rawreads

n=sat=unsat=direct=repeat=checks=leaves=nodes=cost=low=0
for F in old.Fs:
    f=old.raw(F);dc=old.Dcode(f)
    actual=[z for z in Z if old.W(f,z)]
    sat+=bool(actual);unsat+=not actual
    for z in actual:
        o=Unknown(dict(enumerate(z)));w,d=replay(f,o)
        assert w is not None and old.W(f,w)
        assert all(old.gate_val(dc,x+w) for x in U)
        checks+=len(U)
        assert d in (0,2)
        direct+=d==0; repeat+=d==2
    for k in range(5):
        out,l,t,r=search(f,k)
        leaves+=l;nodes+=t;cost+=r
        assert not out or bool(actual)
        if k==4:assert bool(out)==bool(actual)
        if k==1 and actual and not out:low+=1
    n+=1
assert repeat and direct and low
print("same-witness actual source rows",n,"SAT",sat,"UNSAT",unsat,
      "verified true replays direct",direct,"double-demand",repeat,
      "literal D gate checks",checks,"all budget leaves",leaves,
      "adaptive query nodes",nodes,"completed-path raw reads",cost,
      "positive low-budget misses",low)

# Arithmetic ledger: exact exception bound in finite powers, independent of
# any empirical hardness hypothesis.
ledger=0
for h in range(4,50):
    for k in range(h//4+1):
        H=2**h; B=2**(h-1); P=2**k; r=(H-B+P-1)//P
        assert B+r*P>=H and r>=2**(h//2)
        ledger+=1
print("exponential exception ledger",ledger)
