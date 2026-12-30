from itertools import product
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2961_C2968/A2966'))
import controls as old
def enc(ws):
    z=(1,)
    for w in reversed(ws):
        z=(1,)*len(w)+(0,)+tuple(w)+z+(1,)
    return z
def dec(w):
    items=[]
    while w!=(1,):
        if not w or not w[-1]:return
        raw=w[:-1]
        try:n=raw.index(0)
        except ValueError:return
        raw=raw[n+1:]
        if n>len(raw):return
        items.append(raw[:n]);w=raw[n:]
    return items
def packet(t,d,v,rows,k,a):return enc([(1,)*t,(1,)*d,(v,),enc([enc(r) for r in rows]),k,a])
def check(E,F,u,c,z):
    p=dec(z)
    if p is None or len(p)!=6:return False
    t,d,v,rows,k,a=p
    if not all(t) or not all(d) or len(v)!=1:return False
    r=dec(rows)
    if r is None:return False
    rr=[dec(x) for x in r]
    if any(x is None or len(x)!=4 for x in rr):return False
    return old.check(E,F,u,c,len(t),len(d),v[0],list(map(tuple,rr)),k,a)
valid=tamper=bits=0
for yes,F in [(True,tuple(old.N.encode_formula([]))),(False,tuple(old.N.encode_formula([[]])))]: 
    for move in (0,1,2):
        q=3;R=tuple((min(s+1,q)+int(s==2 and not yes),h,move) for s,h in product(range(q),range(4)))
        E=old.dense(q,0,R);rs=old.hist(old.parse(E),F,3);W=old.NQ.pack_clock(len(F),3,2)
        z=packet(3,2,int(yes),rs,W,())
        assert check(E,F,(1,1,1),(),z)
        valid+=1;bits+=len(z)
        for bad in (z[:-1],z+(0,),packet(4,2,int(yes),rs,W,()),packet(3,2,1-int(yes),rs,W,()),packet(3,2,int(yes),rs[:-1],W,())):
            assert not check(E,F,(1,1,1),(),bad);tamper+=1
roundtrip=0
for bits0 in product((0,1),repeat=10):
    ws=[bits0[:0],bits0[:3],bits0[3:7],bits0[7:],(0,0,0)]
    z=enc(ws)
    assert dec(z)==ws and len(z)==2*sum(map(len,ws))+2*len(ws)+1
    roundtrip+=1
print('raw-framed actual signed packets',valid,'literal certificate bits',bits,'reject malformed/tamper',tamper,'framing controls',roundtrip)
