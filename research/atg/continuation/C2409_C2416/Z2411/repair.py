"""Actual threshold pack CNFs and a fixed native variable-duration clock example.
Toy source control only, not a positive PCM model or global compatibility proof.
"""
from pathlib import Path
import sys
from itertools import product,combinations
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P

def threshold(Fs,k):
    """Fs semantic literal CNF tuples + exact native raw witness widths."""
    l=len(Fs);widths=[max((i+1 for c in F for i,b in c),default=0) for F in Fs]
    bases=[];p=l
    for d in widths:bases.append(p);p+=d
    start=p;end=start+k*l
    def s(j,i):return start+j*l+i
    C=[]
    # mask i=1 implies every source clause (source variables shifted).
    for i,F in enumerate(Fs):
        C.extend(((i,0),)+tuple((bases[i]+j,b) for j,b in c) for c in F)
    # k ordered distinct chosen indices, each requiring positive mask.
    for j in range(k):
        C.append(tuple((s(j,i),1) for i in range(l)))
        C.extend(((s(j,i),0),(s(j,h),0)) for i,h in combinations(range(l),2))
        C.extend(((s(j,i),0),(i,1)) for i in range(l))
        if j:
            C.extend(((s(j-1,i),0),(s(j,h),0)) for i in range(l) for h in range(i+1))
    # Force exact width; one dummy variable when no other variable allocated.
    end=max(end,1)
    C.append(((end-1,0),(end-1,1)))
    return Q.mark(N.encode_formula(tuple(C))),widths,bases,start,end
def pack(Fs,k,mask,ws,chosen):
    G,widths,bases,start,end=threshold(Fs,k);l=len(Fs)
    assert len(mask)==len(ws)==l and len(chosen)==k
    a=list(mask)
    for d,w in zip(widths,ws):assert len(w)==d;a.extend(w)
    for i in chosen:a.extend(int(h==i) for h in range(l))
    return G,Q.mark(a+[0]*(end-len(a)))
def project(Fs,k,a):
    G,widths,bases,start,end=threshold(Fs,k)
    assert Q.val(G,a)
    w=Q.unmark(a);l=len(Fs);mask=tuple(w[:l])
    ws=tuple(tuple(w[b:b+d]) for b,d in zip(bases,widths))
    assert all(not mask[i] or Q.val(Q.mark(N.encode_formula(F)),Q.mark(ws[i])) for i,F in enumerate(Fs))
    assert sum(mask)>=k
    return mask,ws

# Same literal physical machine, doubles unary storage once per raw bit.
# All input bits are treated identically; actual trace time exponential in length.
def compile_delay():
    states=[('start',),('i1',),('i2',)]+[(s,r) for r in (0,1) for s in ('copy','second','lefts','leftd')]
    idx={s:i for i,s in enumerate(states)};q=len(states)
    def local(s,a,w):
        wr=list(w);mv=[1]*5;im=1
        def ret(d):return N.Row(q+1 if d=='N' else idx[d],tuple(wr)+(im,)+tuple(mv))
        if s==('start',):
            wr[0]=wr[1]=2;mv[0]=mv[1]=2;im=2;return ret(('i1',))
        if s==('i1',):
            wr[0]=1;mv[0]=2;return ret(('i2',))
        if s==('i2',):
            wr[0]=2;mv[0]=0;return ret(('copy',0))
        tag,r=s;d=1-r
        if tag=='copy':
            if a==3:return ret('N')
            if w[r]==1:
                wr[r]=0;wr[d]=1;mv[d]=2;return ret(('second',r))
            if w[r]==2:
                wr[r]=0;wr[d]=2;mv[r]=mv[d]=0;return ret(('lefts',r))
            return ret('N')
        if tag=='second':
            wr[d]=1;mv[d]=mv[r]=2;return ret(('copy',r))
        if tag=='lefts':
            if w[r]==2:mv[r]=2;return ret(('leftd',r))
            mv[r]=0;return ret(s)
        if tag=='leftd':
            if w[d]==2:mv[d]=2;im=2;return ret(('copy',d))
            mv[d]=0;return ret(s)
        raise AssertionError(s)
    rs=tuple(local(s,a,w) for s in states for a in range(4) for w in product(range(3),repeat=5))
    E=N.serialize(rs,q,5)
    assert N.parse(E,5)==(q,rs)
    return E,(q,rs)
def delay(k):return 5*(2**k)+3*k-1
def run_delay(E,ep,k,d,full=True):
    F=Q.mark((1,)*k);raw=tuple(Q.unmark(F));q,rs=ep
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)] if full else None
    while M.s<q:
        M.step()
        if full:rows.append(P.snap(M))
        assert M.t<=delay(k)
    assert M.s==q+1 and M.t==delay(k)
    if not full:return M.t
    z=Q.packet(P.build(E,raw,rows,d,None))
    # k=0 empty CNF is ambient SAT; exclude it from dummy claim against valid
    # challenge, but dummy historical Q is valid on all queried raws.
    assert Q.qcheck(E,Q.mark((1,)*d),F,bytearray(),z,ep)
    return z,M.t
