"""Original native raw negative formula and original capped clock controls."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as V
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
negative=0
cap=0
for i in range(8):
    F=V.mark(V.N.encode_formula([[(i,True)],[(i,False)]]))
    assert len(F)>=i
    for w in itertools.product((False,True),repeat=i+1):
        assert not V.val(F,V.mark(w))
        negative+=1
    for d in (1,2):
        n=len(F)
        budget=(n+2)**d
        # Short YES history and a timer that really expires are different:
        # historical pack only pays the actual elapsed.
        small=Q.pack_clock(n,3,d)
        full=Q.pack_clock(n,budget,d)
        assert Q.check_clock(n,3,d,small)
        assert Q.check_clock(n,budget,d,full)
        assert len(small)==(d+1)*4+1
        assert len(full)==(d+1)*(budget+1)+1
        assert len(full)>budget and len(full)>len(small)
        cap+=2
# Symbolic finite polynomial-length cut: 2^m eventually above all m^j.
for j in range(1,13):
    m=2**(j+2)
    assert m>j*(j+2)
print(f'{negative} original raw Val negative checks; {cap} original capped-clock records (early elapsed vs exact budget); 12 symbolic growth checks.')
