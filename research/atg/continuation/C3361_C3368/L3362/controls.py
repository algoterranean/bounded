"""Actual standard external full O serialized code bits, not row objects only."""
from pathlib import Path
import sys,itertools,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full as F
N=F.N; K=F.Full();q=K.q;b=N.width(q)
assert K.ids[('fb_restore',)]==15 and K.ids[('fb_backmeta',)]==17 and K.ids[('fb_inputback',)]==19
def sc(s,a,w):
    r=a
    for t in w:r=3*r+t
    return s*972+r
def rowaddr(r):return q+1+r*(b+22)
def actaddr(r,j):return rowaddr(r)+b+2*j
def val(s):
    out=0
    for bit in s:out=2*out+bit
    return out
# Materialize every bit in exactly the same serialization as A3329.
raw=bytearray(b'\x01'*q+b'\x00'); dest={}; acts={}
for s in range(q):
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        r=K.row(s,a,w)
        assert 0<=r.dest<q+2 and len(r.actions)==11 and all(0<=t<=2 for t in r.actions)
        if r.dest not in dest:dest[r.dest]=bytes(N.bits(r.dest,b))
        if r.actions not in acts:acts[r.actions]=bytes(y for t in r.actions for y in N.bits(t,2))
        raw.extend(dest[r.dest]);raw.extend(acts[r.actions])
raw.append(1)
digest=hashlib.sha256(raw).hexdigest()
assert len(raw)==q+2+q*972*(b+22)
author=Path(R/'C3329_C3336/A3329/full.log').read_text().splitlines()[0].split()[-1]
assert digest==author
print("all source code rows valid destination and trits",q*972,flush=True)
print('actual full O serialized code bits and digest',q,b,len(raw),digest,flush=True)
checks=0
for s in (15,17):
    for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
        r=sc(s,a,w);i=rowaddr(r)
        target=val(raw[i:i+b]);wr=val(raw[actaddr(r,4):actaddr(r,4)+2]);mv=val(raw[actaddr(r,10):actaddr(r,10)+2])
        x=w[4]
        if s==15:assert (target,wr,mv)==((17,2,0) if x==2 else (15,1,2))
        else:assert (target,wr,mv)==((19,2,2) if x==2 else (17,x,0))
        checks+=1
print('actual serialized finite phase bit certificates',checks,flush=True)
