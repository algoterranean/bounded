"""Actual marked IPS packet, adaptive memoized approximate teacher controls."""
from pathlib import Path
import random,sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3049_C3056/Z3051'))
import ips as I
N=I.N
rng=random.Random(3057)

def pack(F,n,G):
    raw=N.encode_formula(F); g=I.code(G)
    m=len(G)+(len(raw)+2).bit_length()+3
    h=I.getirr(m)
    return raw,I.enc([g,I.bits(h,m+1)])
def open_packet(F,n,raw,pkt):
    p=I.dec(pkt)
    if not p or len(p)!=2:return None
    g,h=p
    G=I.parser(g,n+len(F)+n)
    m=len(h)-1;f=I.val(h)
    if G is None or m<len(G)+(len(raw)+2).bit_length()+3 or not I.irr(f,m):
        return None
    return G,m,f
def goodpoint(F,n,ctx,x):
    G,m,f=ctx
    return I.evalg(G,list(x)+[0]*(len(F)+n),f)==0 and I.evalg(G,list(x)+I.pols(F,x,f),f)==1

S=[[(0,True)]]
U=[[(0,True)],[(0,False)]]
# For SAT formula x, one actual z_0-input circuit: first identity always
# holds, second succeeds only x=0, not a formal IPS refutation.
sraw,spkt=pack(S,1,[(2,1,0)])
uraw,upkt=pack(U,1,I.builder(U,1))
sctx=open_packet(S,1,sraw,spkt);uctx=open_packet(U,1,uraw,upkt)
assert N.raw_verify(sraw,(1,)) and not N.raw_verify(sraw,(0,))
assert sctx and uctx
_,m,_=sctx
bad_accepts=sum(goodpoint(S,1,sctx,(x,)) for x in range(1<<m))
assert bad_accepts==1
print('SAT invalid IPS false-positive extension points',bad_accepts,'of',1<<m)

class Teacher:
    def __init__(self,K):
        self.memo={};self.calls=0;self.tests=0;self.K=K
    def query(self,F,n,raw,tag,payload):
        key=(raw,tag,payload)
        if key in self.memo:return self.memo[key]
        self.calls+=1
        if tag=='W':
            out=('admit',()) if N.raw_verify(raw,payload) else ('bad-syntax',())
        else:
            ctx=open_packet(F,n,raw,payload)
            out=('bad-syntax',())
            if ctx:
                _,m,_=ctx;out=('admit',())
                for _ in range(self.K):
                    x=tuple(rng.getrandbits(m) for j in range(n));self.tests+=1
                    if not goodpoint(F,n,ctx,x):
                        out=('point',x);break
        self.memo[key]=out
        return out

cnt=tests=hits=0
for j in range(128):
    T=Teacher(4)
    bad=T.query(S,1,sraw,'I',spkt)
    oldtests=T.tests
    assert T.query(S,1,sraw,'I',spkt)==bad and T.tests==oldtests
    if bad[0]=='point':
        assert not goodpoint(S,1,sctx,bad[1]);hits+=1
    assert T.query(U,1,uraw,'I',upkt)==('admit',())
    assert T.query(S,1,sraw,'I',spkt[:-1])==('bad-syntax',())
    assert T.query(S,1,sraw,'W',(0,))==('bad-syntax',())
    assert T.query(S,1,sraw,'W',(1,))==('admit',())
    assert T.query(U,1,uraw,'W',(1,))==('bad-syntax',())
    assert T.calls==6
    cnt+=T.calls;tests+=T.tests
assert hits==128
print('mock adaptive runs',128,'unique teacher queries',cnt,
      'fresh actual extension tests',tests,'memo reuse',128,'literal refuting points',hits)
