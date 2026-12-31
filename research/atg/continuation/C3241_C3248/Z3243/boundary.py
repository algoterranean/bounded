"""Native raw SAT queries on arbitrary nonmonotone finite Boolean sequences.
Finite exhaustive SAT checking only on small literal fixtures; not P=NP or
an implementation of the hierarchy collapse."""
from pathlib import Path
import sys,itertools,random
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
checks=raw_calls=max_steps=0

def test(t,f):
    global checks,raw_calls,max_steps
    def oracle(i):
        global raw_calls
        # Concrete nontrivial raw fixture, exact width includes unused holes.
        d=1+i%4
        F=[[(j,bool(i>>j&1))]for j in range(d)]
        if not f(i):F.append([(0,not bool(i&1))])
        raw=N.encode_formula(F)
        r=any(N.raw_verify(raw,b)for b in itertools.product((0,1),repeat=d))
        assert r==f(i)
        raw_calls+=1;return r
    assert oracle(0) and not oracle(t)
    l,r=0,t;steps=0
    while r>l+1:
        m=(l+r)//2
        if oracle(m):l=m
        else:r=m
        steps+=1
    assert r==l+1 and oracle(l) and not oracle(r)
    assert steps<=t.bit_length()
    checks+=1;max_steps=max(max_steps,steps)

for t in range(1,10):
    for a in itertools.product((False,True),repeat=t-1):
        v=(True,)+a+(False,)
        test(t,v.__getitem__)
for t in (11,37,255,2**20-1,2**40-33):
    for seed in range(8):
        def f(i):
            if i==0:return True
            if i==t:return False
            return bool(((i*(seed+12345))^(i>>7)^(i<<3)).bit_count()%2)
        test(t,f)
print('raw SAT nonmonotone boundary fixtures',checks,'actual queries',raw_calls,'max binary search steps',max_steps)
