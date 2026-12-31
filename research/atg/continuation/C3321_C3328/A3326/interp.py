"""Fixed physical PaperI five-work-tape stage interpreter for arbitrary
paid historical TWO-work-tape output program. A genuine transition machine
after preloading expanded code and cap; no host source interpreter per step.
"""
from pathlib import Path
import sys,itertools,collections
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C1201'))
import native_wrapper1130 as N

YES,NO='YES','NO'
def expanded(E):
    p=N.parse(E,2)
    if p is None:return None
    q,rs=p;out=[2] # unique sentinel
    for r in rs:
        tag=0 if r.dest<q else 1 if r.dest==q else 2
        d=r.dest if tag==0 else 0
        for v in [tag]+[1]*d+[2]+list(r.actions):
            out.extend((v//2,v%2))
    return tuple(out)
def read(cont):return ('read',cont)
def skip(mode,n):return read(('skiptag',mode,n))
def selected():return read(('tag',))
START=('start',)
def symbolic(st,a,w):
    """Dest symbolic, literal writes, input/head moves only."""
    W=list(w);M=[1]*5;im=1
    def ret(d):return d,tuple(W)+(im,)+tuple(M)
    def go(c):return ret(read(c))
    k=st[0]
    if k=='start':
        M[4]=0;return ret(('clock',))
    if k=='clock':
        if w[4]==2:return ret(NO) # cap exhausted
        if w[4]==1:W[4]=0;M[4]=2;return ret(('clockback',))
        M[4]=0;return ret(st)
    if k=='clockback':
        if w[4]==2:
            # scratch at clock/state separator, code at sentinel.
            if w[3]!=2:return ret(NO)
            M[4]=2;M[3]=2;return ret(('statecheck',))
        M[4]=2;return ret(st)
    if k=='statecheck':
        if w[4]==1:return ret(skip('block',36))
        if w[4]!=0:return ret(NO)
        idx=N.scan_index(0,a,w[:2])
        return ret(skip('target',idx)if idx else selected())
    if k=='erase':
        tag=st[1]
        if w[4]==2:M[4]=2;return go(('dest',tag))
        W[4]=0;M[4]=0;return ret(st)
    if k=='rewstate':
        tag=st[1]
        if w[4]==2:return go(('act',tag,0))
        M[4]=0;return ret(st)
    if k=='rewcode':
        if w[3]==2:return ret(START)
        M[3]=0;return ret(st)
    if k=='verify':
        d,im,ow,om=N.verify_step(st[1],a,w[2])
        if ow is not None:W[2]=ow
        M[2]=om
        return ret(d if isinstance(d,str) else ('verify',d))
    if k=='read':
        if w[3] not in (0,1):return ret(NO)
        M[3]=2;return ret(('low',w[3],st[1]))
    assert k=='low'
    if w[3] not in (0,1):return ret(NO)
    token=2*st[1]+w[3];M[3]=2
    if token>2:return ret(NO)
    cont=st[2];mode=cont[0]
    if mode=='skiptag':return go(('skipdest',cont[1],cont[2]))
    if mode=='skipdest':
        if token==1:return go(cont)
        if token!=2:return ret(NO)
        return go(('skipact',cont[1],cont[2],0))
    if mode=='skipact':
        _,why,left,i=cont
        if i<5:return go(('skipact',why,left,i+1))
        if left>1:return ret(skip(why,left-1))
        if why=='block':M[4]=2;return ret(('statecheck',))
        return ret(selected())
    if mode=='tag':
        # Code now points to selected destination. Erase old unary state
        # to scratch separator (the scratch head was on first trailing zero).
        M[4]=0;return ret(('erase',token))
    if mode=='dest':
        tag=cont[1]
        if token==1:
            if tag:return ret(NO)
            W[4]=1;M[4]=2;return go(cont)
        if token!=2:return ret(NO)
        W[4]=0;M[4]=0;return ret(('rewstate',tag))
    assert mode=='act'
    _,tag,i=cont
    if i in (0,1):W[i]=token
    elif i==2:im=token
    elif i in (3,4):M[i-3]=token
    else:
        if token:W[2]=token-1;M[2]=2
        if tag==1:return ret(('verify',('seal',)))
        if tag==2:return ret(NO)
        return ret(('rewcode',))
    return go(('act',tag,i+1))

# Finite compilation: symbolic control graph independent of program q, cap
# and input. Enumerate only state destinations (all actual scan tuples).
@__import__('functools').lru_cache(None)
def states():
    S=[START];seen={START}
    scans=list(itertools.product(range(4),itertools.product(range(3),repeat=5)))
    for st in S:
        # Destination depends on a subset of the scan, but exhaustive
        # finite enumeration audits all impossible scans too.
        for a,w in scans:
            d,_=symbolic(st,a,w)
            if not isinstance(d,str)and d not in seen:S.append(d);seen.add(d)
    return tuple(S)
class Fixed:
    def __init__(self):
        self.states=states();self.q=len(self.states);self.ids={v:i for i,v in enumerate(self.states)}
    def row(self,z,a,w):
        d,acts=symbolic(self.states[z],a,w)
        return N.Row(self.q if d==YES else self.q+1 if d==NO else self.ids[d],acts)

def stage(E,F,cap,ik=None):
    code=expanded(E)
    if code is None:return False,0,None
    I=ik or Fixed();M=N.Machine(F,5,I.q,I.row)
    # Executable stage interface: paid loader state, not historical blank
    # initialization. Source work tapes blank, input head0. Unique code
    # sentinel, unary cap slots, clock/state separator and state=0.
    M.tapes[2][0]=2;M.head[2]=1
    M.tapes[3]=dict(enumerate(code));M.head[3]=0
    M.tapes[4]={0:2,**{j:1 for j in range(1,cap+1)},cap+1:2}
    M.head[4]=cap+1
    limit=(cap+1)*(4*len(code)+4*cap+100)+20*(len(F)+cap+2)**2+100
    M.run(limit)
    assert M.s>=M.q,(M.t,limit,I.states[M.s])
    return M.s==M.q,M.t,M
if __name__=='__main__':
    I=Fixed();print('fixed stage states/table rows',I.q,I.q*972,flush=True)
    F=N.encode_formula([[(0,1)]])
    for b in (0,1):
        E=N.constant_output([b])
        for cap in (0,1,2):
            yes,t,M=stage(E,F,cap,I);print(b,cap,yes,t,flush=True)

class Packed:
    """Materialized actual finite host transition table, compact storage.
    Execution lookup uses only the precompiled row and scanned symbols."""
    def __init__(self,I):
        from array import array
        import hashlib
        self.q=I.q;self.dst=array('H');self.act=bytearray();H=hashlib.sha256()
        H.update(b'\x01'*self.q+b'\x00')
        hcache={};cache={}
        for z in range(I.q):
            for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
                row=I.row(z,a,w);self.dst.append(row.dest);self.act.extend(row.actions)
                if row.dest not in hcache:hcache[row.dest]=bytes(N.bits(row.dest,N.width(self.q)))
                if row.actions not in cache:cache[row.actions]=bytes(y for x in row.actions for y in N.bits(x,2))
                H.update(hcache[row.dest]);H.update(cache[row.actions])
        H.update(b'\x01');self.digest=H.hexdigest()
        self.bits=self.q+2+len(self.dst)*(N.width(self.q)+22)
    def row(self,z,a,w):
        i=N.scan_index(z,a,w);return N.Row(self.dst[i],tuple(self.act[11*i:11*i+11]))
