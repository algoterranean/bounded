"""Fixed rectangular native W_e code, no source-dependent BFS state numbering."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3337_C3344/A3337'))
from witness import N,START,YES,NO,local,put,tok,Wrapper

def static_tags():
    # Actual finite grammar of witness.local, in fixed source-independent order.
    z=[START]
    z += [('width',i,p) for i in range(3) for p in range(2**i)]
    z += [(k,) for k in (
        'widthback','widthend','inputback','copy','qback','round','metaback','count',
        'toquery','toend','strokeBack','stroke','seal','wipe','qbackcall','call_start',
        'flipStart','flipEnd','flipWrite','flipBack')]
    for bits,nxt in ((tok(0)+tok(3),('strokeBack',)),
                     (tok(4),('stroke',)),
                     (tok(5)+tok(1),('seal',))):
        z += [put(bits[i:],nxt) for i in range(len(bits))]
    z += [('revtoken',i,p,mode) for mode in ('close','term','stroke')
          for i in range(3) for p in range(2**i)]
    z += [('flipSeek',n) for n in range(1,4)]
    assert len(set(z))==len(z) and z[0]==START
    return tuple(z)

STATIC=static_tags()
S=len(STATIC)
# Lookup is a fixed finite union of equality tests, not source-dependent dictionary.
def static_id(z):
    try:return STATIC.index(z)
    except ValueError:return None

def static_closure():
    c=0
    for z,a,w,v in product(STATIC,range(4),range(3),range(3)):
        if z==('call_start',):continue
        d,act=local(z,a,w,v)
        assert d in (YES,NO) or static_id(d) is not None,(z,d)
        assert len(act)==6 and all(0<=x<3 for x in act)
        c+=1
    return c

class Rect:
    """source QueryKernel; codec has core_count(q), encode_core(q,z), decode_core(q,i).
    Valid core closure is supplied separately by D; invalid rectangular slots reject.
    """
    def __init__(self,source,codec):
        self.source=source;self.codec=codec;self.p=source.q0
        self.q=S+codec.core_count(self.p);self.b=N.width(self.q)
        self.length=self.q+2+36*self.q*(self.b+12)
        assert self.q>S and self.encode(START)==0
    def encode(self,z):
        if z==YES:return self.q
        if z==NO:return self.q+1
        if z[0]=='call':
            j=self.source.encode_core(z[1])
            assert 0<=j<self.q-S,(z,j)
            return S+j
        i=static_id(z)
        assert i is not None,z
        return i
    def decode(self,i):
        assert 0<=i<self.q
        if i<S:return STATIC[i]
        x=self.source.decode_core(i-S)
        return None if x is None else ('call',x)
    def row(self,s,a,w):
        assert 0<=s<self.q and 0<=a<4 and len(w)==2 and all(0<=x<3 for x in w)
        z=self.decode(s)
        if z is None:return N.Row(self.q+1,tuple(w)+(1,1,1,0))
        d,act=Wrapper.step(self,z,a,*w)
        if len(act)!=6 or any(x<0 or x>=3 for x in act):raise AssertionError((z,act))
        return N.Row(self.encode(d),act)
    def row_number(self,i):
        s,r=divmod(i,36);a,r=divmod(r,9);w,v=divmod(r,3)
        return self.row(s,a,(w,v))
    def row_bits(self,i):
        r=self.row_number(i)
        return N.bits(r.dest,self.b)+tuple(t for a in r.actions for t in N.bits(a,2))
    def bit(self,i):
        """Exact marked code bit at physical offset i from left; no other rows generated."""
        assert 0<=i<self.length
        if i<self.q:return 1
        if i==self.q:return 0
        if i==self.length-1:return 1
        row,j=divmod(i-self.q-1,self.b+12)
        rr=self.row_number(row)
        if j<self.b:return (rr.dest>>(self.b-1-j))&1
        a,k=divmod(j-self.b,2)
        return (rr.actions[a]>>(1-k))&1
    def wire(self):
        return (1,)*self.q+(0,)+tuple(b for i in range(36*self.q) for b in self.row_bits(i))+(1,)
    def decode_literal(self,s,a,w):
        """Read actual generated literal code bits for one physical transition."""
        i=N.scan_index(s,a,w);base=self.q+1+i*(self.b+12)
        raw=tuple(self.bit(base+j) for j in range(self.b+12))
        def val(bits):
            x=0
            for b in bits:x=2*x+b
            return x
        return N.Row(val(raw[:self.b]),tuple(val(raw[self.b+2*j:self.b+2*j+2]) for j in range(6)))
