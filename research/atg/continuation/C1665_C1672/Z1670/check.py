"""Fresh actual convention tests; not full ordinary PV proof replay."""
import sys
from pathlib import Path
from itertools import product
from random import Random
p=Path(__file__).resolve().parents[2]/"recovered"/"C1139_corrected_bound_bridge"
sys.path.insert(0,str(p))
from native_wrapper1130 import Machine,Row,scan_index,SCAN_D,encode_formula,raw_verify,serialize,parse,bits,width
rng=Random(1670)
def hot(k,i):return tuple(int(j==i) for j in range(k))
def snapshot(M,H):
    return hot(M.q+2,M.s)+hot(len(M.F)+2,M.h)+tuple(b for j in range(5) for b in hot(H+1,M.head[j]))+tuple(b for j in range(5) for p in range(H+1) for b in bits(M.tapes[j].get(p,0),2))
def unhot(a):
    assert sum(a)==1;return a.index(1)
def value(a):
    out=0
    for b in a:out=2*out+b
    return out
def normalize(row,q,n,T,H):
    z=q+n+4; out=list(row[:z])
    for j in range(5):
        old=row[z+j*(T+1):z+(j+1)*(T+1)]
        out+=list(old)+[0]*(H-T)
    off=z+5*(T+1)
    for j in range(5):
        old=row[off+2*j*(T+1):off+2*(j+1)*(T+1)]
        out+=list(old)+[0]*(2*(H-T))
    return tuple(out)
ranks=rankrows=records=compares=mutations=codebits=0
for _ in range(120):
    q=rng.randrange(1,5);n=rng.randrange(0,9);F=tuple(rng.randrange(2) for _ in range(n))
    rows=tuple(Row(rng.randrange(q+2),tuple(rng.randrange(3) for _ in range(11))) for _ in range(q*SCAN_D))
    E=serialize(rows,q,5);assert parse(E,5)==(q,rows);codebits+=len(E)
    b=width(q);r=[bits(i,b) for i in range(q+2)]
    for i in range(q+1):
        a,c=r[i],r[i+1];p=next(j for j in range(b) if a[j]!=c[j])
        assert a[:p]==c[:p] and (a[p],c[p])==(0,1)
        assert all(a[j]==1 and c[j]==0 for j in range(p+1,b))
        assert value(c)==value(a)+1
        rankrows+=1
    assert r[-1][0]==1;ranks+=1
    table=lambda s,a,w:rows[scan_index(s,a,w)]
    M=Machine(F,5,q,table);M.run(25)
    if M.s<q:continue
    T=M.t;H=T+rng.randrange(1,8)
    small=Machine(F,5,q,table);big=Machine(F,5,q,table)
    W=[]
    for i in range(T+1):
        sr=snapshot(small,T);br=snapshot(big,H)
        assert len(sr)==q+n+4+15*(T+1)
        assert all(h<=i for h in small.head)
        assert normalize(sr,q,n,T,H)==br
        W.extend(sr);compares+=len(br)
        if i<T:small.step();big.step()
    assert small.s==big.s==M.s>=q
    for _ in range(H-T):big.step()
    assert big.s==M.s
    packed=tuple(x for row in r for x in row)+tuple(W)+(1,)
    assert len(packed)==(q+2)*b+(T+1)*(q+n+4+15*(T+1))+1
    # Alter one actual row bit; explicit array first mismatch finds that row.
    i=rng.randrange(T+1);w=q+n+4+15*(T+1);bad=list(W);bad[i*w]^=1
    idx=next(j for j in range(T+1) if bad[j*w:(j+1)*w]!=W[j*w:(j+1)*w])
    assert idx==i;mutations+=1;records+=1
rawcells=searches=prefixes=0
for _ in range(300):
    m=rng.randrange(1,6)
    f=[[(m-1,1),(m-1,0)]]+[
        [(rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,4))]
        for __ in range(rng.randrange(0,6))]
    F=encode_formula(f)
    words=list(product((0,1),repeat=m))
    dec=lambda W:any(raw_verify(W,w) for w in words)
    prefix=();K=F
    if not dec(F):continue
    for i in range(m):
        U0=encode_formula([[(i,0)]]);U1=encode_formula([[(i,1)]])
        assert len(U0)==len(U1)==3*(i+5)
        for w in words:
            assert raw_verify(K+U0,w)==(raw_verify(K,w) and w[i]==0)
            assert raw_verify(K+U1,w)==(raw_verify(K,w) and w[i]==1)
            rawcells+=2
        assert dec(K)
        b=0 if dec(K+U0) else 1
        K+=U0 if b==0 else U1;prefix+=(b,)
        assert dec(K);prefixes+=1
    assert raw_verify(F,prefix);searches+=1
assert raw_verify((),())
print('actual code bits',codebits,'rank headers',ranks,'binary pivot rows',rankrows,'genuine terminal layouts',records,'normalized row bit comparisons',compares,'first mismatch controls',mutations)
print('actual raw unit augmentation truth comparisons',rawcells,'open decision-prefix steps',prefixes,'successful final witness searches',searches)
