"""Historical Q: native five-tape period descriptors plus first-occurrence fallback.
All control transitions are physical; the reconstruction of a satisfying
assignment is external FP as allowed by historical Q, not a machine oracle.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2297_C2304/L2302'))
import portfolio as old
Q,N,P=old.Q,old.N,old.P
Y='Y'; BAD='N'
# s-mode 0 outside clause;1 inside;2 first-stroke required;3 further stroke.
def tok(i,m=0,sg=0,h=0,c=0,k=0,t=0): return ('tok',i,m,sg,h,c,k,t)
def actions(w,im=1,ms=1,v=None,b=None):
    a=list(w)
    if v is not None:a[0]=v
    if b is not None:a[1]=b
    return tuple(a)+(im,ms,ms,1,1,1)
def advance(A,s,a,w):
    C=len(A); tag=s[0]; v,o=w[:2]
    if tag=='init':
        return tok(0),actions(w,2,b=2)
    if tag=='inputrew':
        i=s[1]
        return (tok(i),actions(w,2)) if a==0 else (s,actions(w,0))
    if tag=='nameend':
        i,sg,h=s[1:]
        if i==C: # first pass: record an assignment bit only if unset
            dest=('namerew',i,0)
            return dest,actions(w,v=(sg+1 if v==0 else v))
        assert i==C+1
        return ('namerew',i,int(h or v==sg+1)),actions(w)
    if tag=='namerew':
        i,h=s[1:]
        return (tok(i,1,h=h),actions(w)) if o==2 else (s,actions(w,ms=0))
    _,i,m,sg,h,c,k,t=s
    def fail():
        return (('inputrew',i+1),actions(w,0)) if i<C else (BAD,actions(w))
    if a==0:return fail()
    if a==3:
        if k or m!=0:return fail()
        if i==C:return ('inputrew',C+1),actions(w,0)
        return Y,actions(w)
    b=a-1;k+=1;t=2*t+b
    if k<3:return tok(i,m,sg,h,c,k,t),actions(w,2)
    if m==0:
        if t!=0:return fail()
        return tok(i,1),actions(w,2)
    if m==1:
        if t==1:
            if i!=C and not h:return fail()
            return tok(i),actions(w,2)
        if t in (2,3):return tok(i,2,int(t==2),h),actions(w,2)
        return fail()
    if m in (2,3):
        if t==4:
            if i<C:return tok(i,3,sg,h,(c+1)%len(A[i])),actions(w,2)
            return tok(i,3,sg,h),actions(w,2,2)
        if t==5 and m==3:
            if i<C:return tok(i,1,h=int(h or A[i][(c-1)%len(A[i])]==sg)),actions(w,2)
            return ('nameend',i,sg,h),actions(w,2)
        return fail()
    raise AssertionError(s)

def compile_desc(A):
    A=tuple(tuple(v) for v in A)
    assert all(v and all(b in (0,1) for b in v) for v in A)
    start=('init',); names=[start]; ids={start:0}
    # Only the first two work symbols can affect destinations.
    for s in names:
        for a in range(4):
            for v in range(3):
                for o in range(3):
                    d,_=advance(A,s,a,(v,o,0,0,0))
                    if d not in (Y,BAD) and d not in ids:
                        ids[d]=len(names);names.append(d)
    rs=[];q=len(names)
    # Repeated rows may be shared by reference but serialized literally.
    from itertools import product
    for s in names:
        for a in range(4):
            for w in product(range(3),repeat=5):
                d,acts=advance(A,s,a,w);rs.append(N.Row(q if d==Y else q+1 if d==BAD else ids[d],acts))
    rs=tuple(rs); E=N.serialize(rs,q,5);assert N.parse(E,5)==(q,rs)
    degree=2+(2*len(A)+12).bit_length()
    return E,(q,rs),Q.mark((1,)*degree)
def parse_raw(raw):
    # The host computes a witness by exact syntax only (and checks Q).
    if len(raw)%3:return None
    toks=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw),3)]
    out=[]; j=0
    while j<len(toks):
        if toks[j]!=0:return None
        j+=1; clause=[]
        while j<len(toks) and toks[j]!=1:
            if toks[j] not in (2,3):return None
            sg=int(toks[j]==2);j+=1;c=0
            while j<len(toks) and toks[j]==4:c+=1;j+=1
            if not c or j==len(toks) or toks[j]!=5:return None
            j+=1;clause.append((c-1,sg))
        if j==len(toks):return None
        j+=1;out.append(tuple(clause))
    return tuple(out)
def spec(A,F):
    raw=Q.unmark(F)
    if raw is None:return None
    cnf=parse_raw(raw)
    if cnf is None:return None
    n=max((v+1 for cl in cnf for v,s in cl),default=0)
    first={}
    for cl in cnf:
        for v,s in cl:first.setdefault(v,s)
    gens=[tuple(p[i%len(p)] for i in range(n)) for p in A]+[tuple(first.get(i,0) for i in range(n))]
    return next((w for w in gens if Q.val(F,Q.mark(w))),None)
def run(E,ep,u,A,F,full=True):
    raw=Q.unmark(F)
    if raw is None:
        assert Q.qcheck(E,u,F,bytearray(),bytearray(),ep)
        return bytearray(),None,0
    q,rs=ep; M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);rows=[P.snap(M)]
    bound=(2*len(A)+12)*(len(raw)+2)
    while M.s<q:
        M.step();rows.append(P.snap(M));assert M.t<=bound
    witness=spec(A,F)
    assert (M.s==q)==(witness is not None),(F,A,M.s,witness)
    if not full:return None,witness,M.t
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u)),witness))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return z,witness,M.t
def enc(cnf):return old.enc(cnf)

def diagonal(A):
    # Distinct location per explicit periodic pattern; first occurrence
    # deliberately has opposite sign in a tautological clause.
    n=max(1,len(A)); ws=tuple(1-A[i][i%len(A[i])] if i<len(A) else 1 for i in range(n))
    cnf=tuple(((i,1-b),(i,b)) for i,b in enumerate(ws))+tuple(((i,b),) for i,b in enumerate(ws))
    return enc(cnf),ws

def code_escape(E,ep=None):
    """Only actual code is inspected; never read period descriptors."""
    if ep is None:ep=N.parse(E,5)
    assert ep is not None
    q,rs=ep;assert q==E.index(0)
    b=q.bit_length()
    for j in range(q+1):
        w=N.bits(j,b)
        F=enc(tuple(((i,1-v),(i,v)) for i,v in enumerate(w))+tuple(((i,v),) for i,v in enumerate(w)))
        raw=Q.unmark(F); S=N.Machine(raw,5,q,lambda s,a,z:rs[N.scan_index(s,a,z)])
        S.run((2*q+12)*(len(raw)+2))
        if S.s==q+1:
            assert Q.val(F,Q.mark(w))
            return F,w,j+1,S.t
    raise ValueError('not a compiled descriptor port, or coverage invariant failed')
