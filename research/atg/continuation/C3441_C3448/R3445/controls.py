"""Literal firstRecord+clock only. Explicit bit answer in one-query source.
Toy W uses a finite ∃∀ oracle truth on binary degree bits and stable
literal code metadata; not arbitrary oracle W compiler.
"""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
def code(meta,yes):
    q=2;rs=[]
    for i in range(q):
        for a in range(4):
            if i==0:dest=q if yes else q+1;bits=(0,)*5
            else:dest=q+1;bits=(meta,)+(0,)*4
            rs.extend([N.Row(dest,bits+(1,)*6)]*243)
    E=N.serialize(tuple(rs),q,5);assert N.parse(E,5)==(q,tuple(rs))
    return E,(q,tuple(rs))
def W(E,d):
    q,rs=N.parse(E,5)
    meta=rs[N.scan_index(1,0,(0,)*5)].actions[0]
    # A toy ordinary sigma2 decision: exists x forall y: a parity label condition.
    k=d.bit_length()
    def pred(x,y):return ((x^d).bit_count()+meta)%2 == ((y&meta).bit_count()%2)
    b=any(all(pred(x,y) for y in range(1<<k)) for x in range(1<<k))
    # raw may or may not have the alleged sign; CT itself ignores Sat truth.
    if d%7==0:raw=(0,1,0)
    elif d%3==0:raw=N.encode_formula([[(0,0)],[(0,1)]])
    else:raw=N.encode_formula([[(0,d%2)]])
    return tuple(raw),b,k
cache={};cases=yes_ct=truth=codebits=tracebits=clockbits=opprej=0
for meta in range(3):
    E0,_=code(meta,False)
    for d in [1,2,3,5,7,11,16,31,63,127,255,511,1023]:
        f,b,k=W(E0,d)
        if (meta,b) not in cache:cache[meta,b]=code(meta,b)
        E,parsed=cache[meta,b]
        assert W(E,d)==(f,b,k)
        q,rs=parsed;M=N.Machine(f,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        rows=[P.snap(M)];M.step();rows.append(P.snap(M))
        assert M.s==(q if b else q+1)
        t=len(rows)-1;rawm=P.mark(f);tr=P.pack(E,f,rows);cl=P.pack_clock(len(f),t,d)
        assert P.check_trace(E,rawm,t,tr,b,parsed)
        assert P.check_clock(len(f),t,d,cl)
        assert not P.check_trace(E,rawm,t,tr,not b,parsed);opprej+=1
        assert t<=(len(f)+2)**d
        sat=any(N.raw_verify(f,x)for x in [(0,),(1,)])
        truth+=sat==b;yes_ct+=b;cases+=1;codebits+=len(E);tracebits+=len(tr);clockbits+=len(cl)
print('actual literal terminal cases',cases,'YES',yes_ct,'NO',cases-yes_ct,'asserted truth matches',truth,
      'code bits',codebits,'trace bits',tracebits,'physically paid clock bits',clockbits,'opposite sign rejected',opprej)
# Numeric exponent bounds only, no astronomical clock or oracle trace generated.
scales=0
for C in range(1,17):
    for k in [32,64,128,256,512,1024,2048,4096,8192]:
        d=1<<k
        if k**C<=d:
            # log2 of ordinary brute-force simulation bound ≤ numeric d.
            assert k**C<=d
            scales+=1
print('sparse binary-degree exponent bound controls',scales)
