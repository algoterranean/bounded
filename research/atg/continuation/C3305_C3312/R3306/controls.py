"""Actual native delayed terminal controls; mock concrete proof flag only,
not a PA proof checker/self-referential machine compiler."""
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
F=tuple(N.encode_formula([[(0,True)]])); cap=len(F)+2
def delay_machine(q):
    rows=[]
    for s in range(q):
        for a in range(4):
            for _ in range(3**5):
                rows.append(N.Row(s+1,(0,)*5+(1,)+(1,)*5))
    E=N.serialize(rows,q,5)
    parsed=N.parse(E,5);assert parsed==(q,tuple(rows))
    return E,parsed
checks=0
for q in (1,cap-1,cap+1,cap+3):
    E,p=delay_machine(q);m=N.Machine(F,5,q,lambda s,a,w:p[1][N.scan_index(s,a,w)])
    hist=[Q.snap(m)]
    while m.s<q:m.step();hist.append(Q.snap(m))
    assert m.t==q and all(h[1]<q for h in hist[:-1])
    if q<=cap:
        rec=Q.build(E,F,hist,1,(1,))
        assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark((1,)),rec,p)
        checks+=1
    else:
        assert len(hist[:cap+1])==cap+1 and all(h[1]<q for h in hist[:cap+1])
        checks+=1
print('actual native delay/terminal controls',checks,'raw',len(F),'cap',cap)
# At length n, enumerate <=log2(n+2)-bit proof words, polynomial budget.
# Entire proof check mocked only as fixed concrete witness of size p.
count=0
for n in range(1,513):
    k=(n+2).bit_length()-1
    assert 2**(k+1)-1<=2*(n+2)
    for p in range(1,11):
        assert (p<=k)==(2**p<=n+2)
        count+=1
print('bounded proof scan arithmetic',count,'all candidates <=2(n+2)')
