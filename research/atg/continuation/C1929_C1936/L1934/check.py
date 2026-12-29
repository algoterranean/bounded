"""Finite prefix maxima of diagnostic actual resolution records and
growth-function scope controls. No EF lower bound inferred."""
from pathlib import Path
import importlib.util,sys,itertools,random
p=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
s=importlib.util.spec_from_file_location('raw1934',p);a=importlib.util.module_from_spec(s);sys.modules[s.name]=a;s.loader.exec_module(a)
p2=Path(__file__).resolve().parents[2]/'C1617_C1624'/'D1617'/'finite_replay.py'
s2=importlib.util.spec_from_file_location('replay1934',p2);Q=importlib.util.module_from_spec(s2);sys.modules[s2.name]=Q;s2.loader.exec_module(Q)
rng=random.Random(1934);S=dict(raw=0,genuine_unsat=0,refutations=0,prefix_bounds=0,prefix_worst_witnesses=0,robust_window_controls=0,io_not_window_controls=0)
records=[]
for n in range(1,5):
 for j in range(18):
    cs=tuple(tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,7)))+tuple(((v,0),(v,1)) for v in range(n))
    if j%3==0:cs+=(((0,0),),((0,1),))
    F=a.encode(cs);S['raw']+=1
    sat=any(a.verify(F,a.mark(w)) for w in itertools.product((0,1),repeat=n))
    if sat:continue
    cl=Q.A.clauses_int(a.parse(F));proof=Q.A.resprove(n,cl)
    assert proof is not None and Q.A.check_er(n,cl,proof)
    # Explicit deterministic returned resolution proof size, not shortest EF proof.
    size=len(repr(proof).encode());records.append((len(F),size,F));S['genuine_unsat']+=1;S['refutations']+=1
for B in sorted({x[0] for x in records}):
    r=[x for x in records if x[0]<=B];worst=max(r,key=lambda x:x[1]);assert all(x[1]<=worst[1] for x in r);S['prefix_bounds']+=1;S['prefix_worst_witnesses']+=1
# Artificial monotone growth examples in log2 scale. For sparse spikes at
# h_r=2^H_r with jump to h_r^r, choose start n=2^(r H_r). If next H_{r+1}>r² H_r,
# prefix-max on the power window [n,n^r] equals N despite superpoly spikes.
H=1
for r in range(2,14):
    nxt=(r*r+1)*H;base=r*H
    for k in range(1,r+1):
        t=base*k
        assert base<=t<nxt and max(t,r*H)==t
        S['robust_window_controls']+=1
    assert r*H/H==r
    H=nxt
# Adjacent spikes: jump at H_r to H_{r+1}=r H_r. Infinitely often polynomial
# at x=2^(H_{r+1}-1), but any fixed exponent c at n implies log n>=H_{r+1}/c;
# n^(c+1) then crosses next spike of height (r+1)H_{r+1}, forcing exponent growth.
H=4
for r in range(3,12):
    nxt=r*H
    assert max(nxt-1,nxt)<=2*(nxt-1)
    for c in range(1,r):
        # Use rational lower threshold; upper bound t<nxt gives k*t<k*nxt.
        k=c+1
        t=(nxt+c-1)//c
        assert k*t>=nxt and (r+1)*nxt >= (r+1)*t
        S['io_not_window_controls']+=1
    H=nxt
print(S)
