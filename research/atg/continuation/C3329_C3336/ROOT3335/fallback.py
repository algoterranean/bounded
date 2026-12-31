"""Actual fixed native bounded-exhaustive phase, no host Val per step.
Each phase starts fresh with paid unary cap on tape4 and blank others.
Native NO carries status tape0[0]=1 iff all witness words exhausted;
0 means continue next candidate phase. YES is always genuine Val.
"""
from pathlib import Path
from itertools import product
from array import array
from functools import lru_cache
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N
YES,NO='YES','NO'
START=('start',)
def symbolic(st,a,w):
    W=list(w);M=[1]*5;im=1;k=st[0]
    def ret(d):return d,tuple(W)+(im,)+tuple(M)
    # Tape 2 candidate, sentinels 2. Tape 3 unary n, head marks current
    # payload width. Tape 4 preloaded unary candidate budget. Tape 0 status.
    if k=='start':
        W[2]=2;M[2]=2;W[3]=2;M[3]=2;W[0]=0;im=2
        return ret(('measure',))
    if k=='measure':
        if a==3:
            W[3]=2;M[3]=0; W[2]=2
            return ret(('lenback',))
        if a not in (1,2):return ret(NO) # malformed interface
        W[3]=1;M[3]=2;im=2;return ret(st)
    if k=='lenback':
        if w[3]==2:return ret(('consume_start',))
        M[3]=0;return ret(st)
    if k=='consume_start':
        # cap head at right sentinel, current candidate head right sentinel
        M[4]=0;return ret(('consume',))
    if k=='consume':
        if w[4]==2:return ret(NO) # stage budget spent: status stays 0
        if w[4]==1:
            W[4]=0;M[4]=2;return ret(('capback',))
        M[4]=0;return ret(st)
    if k=='capback':
        if w[4]==2:return ret(('verify',('seal',)))
        M[4]=2;return ret(st)
    if k=='verify':
        old=st[1]
        dest,im,ow,om=N.verify_step(old,a,w[2])
        if ow is not None:W[2]=ow
        M[2]=om
        if dest==YES:return ret(YES)
        if dest==NO:
            # old scanner guarantees head is left marker in all token
            # modes except stroke; empty checks cell1. Reset accordingly.
            away=(old[0]=='empty' or (old[0]=='tok' and old[1]=='stroke'))
            if away:
                M[2]=0;return ret(('rewleft',))
            M[2]=2;return ret(('carry',))
        return ret(('verify',dest))
    if k=='rewleft':
        if w[2]==2:
            M[2]=2;return ret(('carry',))
        M[2]=0;return ret(st)
    if k=='carry':
        if w[2]==1:
            W[2]=0;M[2]=2;return ret(st)
        if w[2]==0:
            W[2]=1;M[2]=2;return ret(('toright',))
        # Overflow entire current width; now at old right sentinel.
        M[3]=2;return ret(('checkwidth',))
    if k=='checkwidth':
        if w[3]==2:
            W[0]=1;return ret(NO) # all words of length <=n exhausted
        if w[3]!=1:return ret(NO)
        # Grow candidate width by one zero, preserve little-endian order.
        W[2]=0;M[2]=2;return ret(('newmarker',))
    if k=='newmarker':
        W[2]=2;return ret(('consume_start',))
    assert k=='toright'
    if w[2]==2:return ret(('consume_start',))
    M[2]=2;return ret(st)
@lru_cache(None)
def states():
    S=[START];seen={START}
    scans=list(product(range(4),product(range(3),repeat=5)))
    for st in S:
        for a,w in scans:
            d,_=symbolic(st,a,w)
            if not isinstance(d,str) and d not in seen:S.append(d);seen.add(d)
    return tuple(S)
class Table:
    def __init__(self):
        S=states();self.q=len(S);ids={v:i for i,v in enumerate(S)}
        self.dst=array('H');self.act=bytearray()
        h=hashlib.sha256();h.update(b'\x01'*self.q+b'\x00')
        widths=N.width(self.q); ac={};dc={}
        for st in S:
            for a,w in product(range(4),product(range(3),repeat=5)):
                d,acts=symbolic(st,a,w)
                dest=self.q if d==YES else self.q+1 if d==NO else ids[d]
                self.dst.append(dest);self.act.extend(acts)
                if dest not in dc:dc[dest]=bytes(N.bits(dest,widths))
                if acts not in ac:ac[acts]=bytes(y for v in acts for y in N.bits(v,2))
                h.update(dc[dest]);h.update(ac[acts])
        h.update(b'\x01');self.digest=h.hexdigest()
        self.nbits=self.q+2+len(self.dst)*(widths+22)
    def row(self,z,a,w):
        i=N.scan_index(z,a,w)
        return N.Row(self.dst[i],tuple(self.act[11*i:11*i+11]))
def word_from_tape(mem):
    out=[];j=1
    while mem.get(j,0)!=2:
        out.append(mem.get(j,0));j+=1
    return tuple(out)
def stage(F,s,table):
    M=N.Machine(F,5,table.q,table.row)
    M.tapes[4]={0:2,**{j:1 for j in range(1,s+1)},s+1:2}
    M.head[4]=s+1
    # Conservative physical bound, validated below; proof by loop scans
    # in NOTE, not full PA theorem. Actual raw F length may be zero.
    bound=100*(s+1)*(s+(len(F)+2)**2+10)
    M.run(bound)
    assert M.s>=table.q,(M.t,bound,states()[M.s])
    status=('YES' if M.s==table.q else
            'EXHAUSTED' if M.tapes[0].get(0,0)==1 else 'CONTINUE')
    a=word_from_tape(M.tapes[2]) if status=='YES' else None
    return status,a,M.t
def candidates(n,s):
    remaining=s
    for k in range(n+1):
        for v in range(1<<k):
            if not remaining:return
            remaining-=1
            yield tuple((v>>i)&1 for i in range(k))
def spec(F,s):
    for a in candidates(len(F),s):
        if N.raw_verify(F,a):return 'YES',a
    return ('EXHAUSTED' if s>=(1<<(len(F)+1))-1 else 'CONTINUE'),None
