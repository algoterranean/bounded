"""Finite actual marked CNF batch table control, not an asymptotic verifier compiler."""
from pathlib import Path
import itertools, sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def parity_row(x):
    n=len(x)
    rows=[[(i,b)] for i,b in enumerate(x)]
    vals=list(x)
    prev=0
    if n==1:
        return rows,tuple(vals),0
    for j in range(1,n):
        nxt=len(vals)
        for a,b in itertools.product((False,True),repeat=2):
            rows.append([(prev,not a),(j,not b),(nxt,a!=b)])
        vals.append(vals[prev]!=vals[j])
        prev=nxt
    return rows,tuple(vals),prev
rows_checked=0; rejected=0; radix_checked=0
for n in range(1,6):
    blocks=[]; full=[]; projection=[]; offset=0
    for x in itertools.product((False,True),repeat=n):
        rows,w,out=parity_row(x)
        F=N.encode_formula(rows)
        assert N.raw_verify(F,w)
        blocks += [[(j+offset,b) for j,b in r] for r in rows]
        full += list(w)
        projection.append((offset,len(w),out,x,F))
        offset+=len(w)
    F=N.encode_formula(blocks)
    assert N.raw_verify(F,full)
    for off,width,output,x,sub in projection:
        w=tuple(full[off:off+width])
        assert N.raw_verify(sub,w) and w[output]==(sum(x)%2==1)
        bad=list(full);bad[off+output]=not bad[off+output]
        assert not N.raw_verify(F,bad)
        rows_checked+=1; rejected+=1
        v=0
        for b in x:v=2*v+int(b)
        m=(1<<n)+v
        assert (1<<n)<=m<(1<<(n+1)) and tuple(int(b)==1 for b in bin(m)[3:])==x
        radix_checked+=1
    print(n, 'actual rows',len(projection),'bitwidth',offset,'raw bits',len(F))
print('row projections',rows_checked,'batch corruption rejects',rejected,'radix roundtrips',radix_checked)
