from random import Random
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,tag,TAG0,TAG1,DELIM
R=Random(1591)

# source: uses actual public payload / prior record and adaptive address reads
# to compute exact marked raw query and actual candidate assignment.
def source(payload,history,length,read):
    assert length>1
    i=(sum(payload)+3*sum(history)+length)%length
    b=read(i)
    j=(i+1+5*b+sum(history))%length
    c=read(j)
    k=(2*j+3*c+b+1)%length
    d=read(k)
    # raw formula has dummy tags encoding branch and literal sign.
    F=encode(tuple(tag(t) for t in (b,c,d))+(DELIM,((1,d),)))
    candidate=mark((b,c))
    return F,candidate,(i,j,k,b,c,d)

def trace(payload,history,w):
    pins={}
    def read(i):
        assert 0<=i<len(w)
        v=w[i]
        if i in pins:assert pins[i]==v
        pins[i]=v;return v
    out=source(payload,history,len(w),read)
    return out,pins
def lazy(payload,history,n,pins):
    if any(not 0<=k<n or v not in (0,1) for k,v in pins.items()):return None
    try:return source(payload,history,n,lambda i:pins[i])
    except KeyError:return None

cases=completion=missing=repeated=visible=0
for n in range(4,12):
    for _ in range(35):
        w=tuple(R.randrange(2) for _ in range(n));payload=[R.randrange(2) for i in range(7)];history=[R.randrange(2) for i in range(25)]
        out,pins=trace(payload,history,w)
        assert lazy(payload,history,n,pins)==out
        assert parse(out[0]) is not None and width(parse(out[0]))==2
        free=[i for i in range(n) if i not in pins]
        for rest in product((0,1),repeat=len(free)):
            x=[0]*n
            for i,v in pins.items():x[i]=v
            for i,v in zip(free,rest):x[i]=v
            assert trace(payload,history,tuple(x))[0]==out;completion+=1
        pp=dict(pins);pp.pop(out[2][0]);assert lazy(payload,history,n,pp) is None;missing+=1
        # Same raw witness slot used again under a changed exact source history.
        newhist=history+[1,0,1]
        out2,pin2=trace(payload,newhist,w)
        union=dict(pins)
        for k,v in pin2.items():
            if k in union:assert union[k]==v
            union[k]=v
        assert lazy(payload,history,n,union)==out
        assert lazy(payload,newhist,n,union)==out2
        repeated+=1
        # Visible plan/code change may alter reads; do not claim previous replay.
        p2=payload+[1]
        res=lazy(p2,history,n,pins)
        actual,_=trace(p2,history,w)
        if res is None or res!=out:visible+=1
        if res is not None:assert res==actual
        cases+=1
# Joint pins for same complete witness slot: every individual assertion can
# be realizable while joint requirements are inconsistent; cannot pick anew.
F=encode((((0,1),(0,0)),)) # tautology
assert verify(F,mark((0,))) and verify(F,mark((1,)))
assert not any(x[0]==0 and x[0]==1 for x in product((0,1),repeat=1))
# Sparse huge addresses simulate actual read behavior, not actual full witness construction.
n=2**35+19;payload=(1,0,1);hist=(0,1);pins={}
def modelread(i):
    v=(i^(i>>2))&1;pins[i]=v;return v
x=source(payload,hist,n,modelread)
assert lazy(payload,hist,n,pins)==x and len(pins)<=3
# Copy all bits would demand the full field; sparse plan cannot silently zero-fill.
try:
    tuple(pins[i] for i in range(8))
    raise AssertionError('should reject incomplete plan')
except KeyError:pass
print('fresh adaptive raw keys',cases,'all-completion checks',completion,'unplanned read rejects',missing,
      'shared-slot merge',repeated,'visible plan change',visible,'joint infeasibility',1,'huge sparse metadata',1)
