"""Explicit rectangular ordinal grammar for the actual D3340 QueryKernel.
No reachable-state BFS, no sorting/deduplicating transition payloads.
Row-dependent labels retain the literal source row ordinal at choose.
"""
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3337_C3344/D3340'))
from query_kernel import QueryKernel,START,N
SIDES=('L','D','R')
SIGNS=(N.YES,N.NO)
class RowActions(tuple):
    def __new__(cls,ac,rid):
        z=super().__new__(cls,ac);z.rid=rid;return z

def tern(a):
    n=0
    for v in a:n=3*n+v
    return n

def untern(n,k):
    a=[0]*k
    for i in reversed(range(k)):n,a[i]=divmod(n,3)
    assert n==0
    return tuple(a)

# Index the disjoint partial-read contexts: i<5 and acc has exactly i trits.
# 1+3+9+27+81=121. Every q source-state slot has 121 contexts.
def rindex(ctx,i):
    _,s,acc=ctx
    assert len(acc)==i and 0<=i<5
    return 121*s+(3**i-1)//2+tern(acc)

def unrindex(j):
    s,t=divmod(j,121)
    for i in range(5):
        if t<3**i:return ('r',s,untern(t,i)),i
        t-=3**i
    raise AssertionError(j)

def windex(ctx,i):
    _,d,ac=ctx
    assert 0<=i<5
    return 5*ac.rid+i

def names(q):
    r=121*q; w=5*972*q; c=243*q; u=972*q
    return (
      ('init',17),('boundary',q),('right',q),('append',15*q),
      ('beginread',r),('choose',c),
      ('rew_boundary',1),('rew_read',r),('rew_choose',c),
      ('skip_r',15*r),('at_r',r),('rback',r),('rhigh',r),('rlow',2*r),
      ('beginwrite',w),('skip_w',15*w),('at_w',w),
      ('wback',w),('whigh',w),('wlow',w),('wmark',w),('move',30*w),
      ('skip_set',15*w),('set',w),('after',w),('rew_after',w),('finish',u))

def old_count(q):return sum(n for _,n in names(q))
def core_count(q):return 3*old_count(q)+2*(q+2)+14

def old_index(q,z):
    t=z[0]
    if t in ('init','boundary','right'):k=z[1]
    elif t=='append':k=15*z[1]+z[2]-1
    elif t=='beginread':
        _,s,i,acc=z;k=rindex(('r',s,acc),i)
    elif t=='choose':k=243*z[1]+tern(z[2])
    elif t=='rew':
        nxt=z[1];u=nxt[0]
        if u=='boundary':assert nxt==('boundary',0);t,k='rew_boundary',0
        elif u in ('beginread','choose','after'):
            p,j=old_key(q,nxt)
            t={'beginread':'rew_read','choose':'rew_choose','after':'rew_after'}[p];k=j
        else:raise AssertionError(z)
    elif t=='skip':
        _,n,nxt=z;u=nxt[0];_,ctx,i=nxt
        if u=='set':t,k='skip_set',15*windex(ctx,i)+n
        elif u=='at':
            t='skip_r' if ctx[0]=='r' else 'skip_w'
            k=15*(rindex(ctx,i)if ctx[0]=='r'else windex(ctx,i))+n
        else:raise AssertionError(z)
    elif t=='beginwrite':k=5*z[2].rid+z[3]
    elif t=='finish':k=z[2].rid
    else:
        ctx,i=z[1:3]
        if t=='at':t='at_r' if ctx[0]=='r'else 'at_w'
        k=rindex(ctx,i)if ctx[0]=='r'else windex(ctx,i)
        if t=='rlow':k=2*k+z[3]
        if t=='move':k=30*k+15*(z[3]//2)+z[4]
    return t,k
old_key=old_index

def encode_old(q,z):
    t,k=old_key(q,z);off=0
    for a,n in names(q):
        if a==t:
            assert 0<=k<n,(z,t,k,n)
            return off+k
        off+=n
    raise AssertionError(z)

def destination_index(q,d):
    if d in SIGNS:return q+SIGNS.index(d)
    assert d[0]=='boundary' and 0<=d[1]<q
    return d[1]

def encode_core(q,z):
    n=old_count(q);off=3*n;t=z[0]
    if t=='core':return SIDES.index(z[1])*n+encode_old(q,z[2])
    if t=='arrive':return off+(z[1]//2)*(q+2)+destination_index(q,z[2])
    off+=2*(q+2)
    if t in ('clear_find','clear_left'):
        return off+6*(t=='clear_left')+2*SIDES.index(z[1])+SIGNS.index(z[2])
    if t=='qrew':return off+12+SIGNS.index(z[1])
    raise AssertionError(z)

class IndexedKernel(QueryKernel):
    def __init__(self,E):
        super().__init__(E) # exact whole-code grammar guard
        self.rows=RowWindows(E,self.q0) # direct physical source-bit extraction
    def wctx(self,j):
        rid,i=divmod(j,5);row=self.rows[rid]
        return ('w',row.dest,RowActions(row.actions,rid)),i
    def decode_old(self,j):
        for t,n in names(self.q0):
            if j<n:break
            j-=n
        else:raise IndexError(j)
        if t in ('init','boundary','right'):return t,j
        if t=='append':s,i=divmod(j,15);return t,s,i+1
        if t=='rew_boundary':return 'rew',('boundary',0)
        if t in ('choose','rew_choose'):
            s,a=divmod(j,243);z=('choose',s,untern(a,5))
            return ('rew',z)if t=='rew_choose'else z
        if t in ('beginread','rew_read'):
            ctx,i=unrindex(j);z=('beginread',ctx[1],i,ctx[2])
            return ('rew',z)if t=='rew_read'else z
        if t in ('skip_r','skip_w','skip_set'):
            j,k=divmod(j,15)
            ctx,i=unrindex(j)if t=='skip_r'else self.wctx(j)
            return 'skip',k,('set'if t=='skip_set'else 'at',ctx,i)
        if t=='rlow':
            j,h=divmod(j,2);ctx,i=unrindex(j);return t,ctx,i,h
        if t in ('at_r','rback','rhigh'):
            ctx,i=unrindex(j);return ('at'if t=='at_r'else t),ctx,i
        if t=='finish':
            ctx,i=self.wctx(5*j);return t,ctx[1],ctx[2]
        if t=='move':
            j,k=divmod(j,30);mv,k=divmod(k,15);ctx,i=self.wctx(j)
            return t,ctx,i,2*mv,k
        ctx,i=self.wctx(j)
        if t=='beginwrite':return t,ctx[1],ctx[2],i
        if t=='rew_after':return 'rew',('after',ctx,i)
        return ('at'if t=='at_w'else t),ctx,i
    def decode_core(self,j):
        q=self.q0;n=old_count(q)
        if not 0<=j<core_count(q):raise IndexError(j)
        if j<3*n:
            s,k=divmod(j,n);return 'core',SIDES[s],self.decode_old(k)
        j-=3*n
        if j<2*(q+2):
            mv,k=divmod(j,q+2);d=('boundary',k)if k<q else SIGNS[k-q]
            return 'arrive',2*mv,d
        j-=2*(q+2)
        if j<12:
            t,k=divmod(j,6);s,b=divmod(k,2)
            return ('clear_find'if t==0 else 'clear_left'),SIDES[s],SIGNS[b]
        return 'qrew',SIGNS[j-12]
    def encode_core(self,z):return encode_core(self.q0,z)
    def step(self,z,a,w,v):
        # Exact original QueryKernel step, except attaching the *literal*
        # source scan-row ordinal at choose. All physical actions unchanged.
        d,act=super().step(z,a,w,v)
        if (z[0]=='core' and z[2][0]=='choose' and isinstance(d,tuple)
            and d[0]=='core' and d[2][0]=='beginwrite'):
            _,side,old=z;_,s,acc=old
            virt=0 if side=='L'else 3 if side=='R'else v+1
            rid=N.scan_index(s,virt,acc);r=self.rows[rid]
            d=('core',side,('beginwrite',r.dest,RowActions(r.actions,rid),0))
        return d,act
    def ordinal_row(self,i,a,w,v):
        q=core_count(self.q0)
        d,act=self.step(self.decode_core(i),a,w,v)
        return N.Row(q+SIGNS.index(d)if d in SIGNS else self.encode_core(d),act)

def decode_core(kernel,i):return kernel.decode_core(i)

def source_row_window(E,q,rid):
    """Literal bit-window extraction from actual historical marked E.
    E is assumed N.parse-valid; this does not infer validity from one row."""
    assert 0<=rid<972*q
    dwidth=N.width(q); size=dwidth+22
    start=q+1+rid*size
    bits=E[start:start+size]
    assert len(bits)==size
    def val(xs):
        z=0
        for b in xs:z=2*z+b
        return z
    return N.Row(val(bits[:dwidth]),tuple(val(bits[dwidth+2*j:dwidth+2*j+2])for j in range(11)))

class RowWindows:
    """Actual row lookup without deduplicating or enumerating target labels."""
    def __init__(self,E,q):self.E,self.q=E,q
    def __len__(self):return 972*self.q
    def __getitem__(self,rid):
        if not 0<=rid<len(self):raise IndexError(rid)
        return source_row_window(self.E,self.q,rid)
