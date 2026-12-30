from itertools import product
from random import Random
from pathlib import Path
import importlib.util,sys
rng=Random(1555)
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def mv(A,x):return tuple(sum(a*b for a,b in zip(row,x))%2 for row in A)
def mm(A,B):return [[sum(x*y for x,y in zip(row,col))%2 for col in zip(*B)] for row in A]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def madd(A,B):return [[x^y for x,y in zip(a,b)] for a,b in zip(A,B)]
def rank(A):
    A=[list(x) for x in A]
    if not A:return 0
    r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[r],A[i]=A[i],A[r]
        for k in range(r+1,len(A)):
            if A[k][j]:A[k]=list(xor(A[k],A[r]))
        r+=1
        if r==len(A):break
    return r
def basis(V):
    B=[]
    for v in V:
        if rank(B+[v])>len(B):B.append(tuple(v))
    return B
def cols2rows(B,d):return [list(x) for x in zip(*B)] if B else [[] for _ in range(d)]
resid=controlled=0
for n,k in [(1,1),(2,1),(2,2),(3,2),(3,3)]:
  for _ in range(60):
    # arbitrary actual affine feedback with a full-row-rank combined L
    while True:
        L=[[rng.randrange(2) for _ in range(n+k)] for _ in range(n)]
        if rank(L)==n:break
    A=madd([r[:n] for r in L],eye(n));C=[r[n:] for r in L]
    words=list(product(range(2),repeat=n+k))
    K=cols2rows([next(v for v in words if mv(L,v)==tuple(int(i==j) for i in range(n))) for j in range(n)],n+k)
    assert mm(L,K)==eye(n)
    N=cols2rows(basis([v for v in words if not any(mv(L,v))]),n+k)
    ell=rng.randrange(1,4);s=rng.randrange(1,n+k+1)
    B=[[rng.randrange(2) for _ in range(ell)] for _ in range(n)]
    J=[[rng.randrange(2) for _ in range(n+k)] for _ in range(s)]
    c=tuple(rng.randrange(2) for _ in range(n))
    tab={y:tuple(rng.randrange(2) for _ in range(ell)) for y in product(range(2),repeat=s)}
    phi=lambda y:tab[y]
    y0=mv(mm(J,K),c);G=mm(mm(J,K),B);H=mm(J,N)
    hvals={mv(H,t):t for t in product(range(2),repeat=k)}
    def T(m,b):return xor(xor(xor(mv(A,m),mv(C,b)),c),mv(B,phi(mv(J,m+b))))
    full={v for v in words if T(v[:n],v[n:])==v[:n]}
    recovered=set()
    for y in tab:
        rhs=xor(c,mv(B,phi(y)))
        target=xor(xor(y,y0),mv(G,phi(y)))
        for t in product(range(2),repeat=k):
            if mv(H,t)!=target:continue
            v=xor(mv(K,rhs),mv(N,t));assert mv(J,v)==y
            assert T(v[:n],v[n:])==v[:n]
            recovered.add(v)
    assert recovered==full
    if all(g in hvals for g in zip(*G)):
        target=mv(G,phi(y0));t=hvals[target]
        v=xor(mv(K,xor(c,mv(B,phi(y0)))),mv(N,t))
        assert v in full;controlled+=1
    resid+=1

# Independent-row determinant criterion and Rado rank conditions.
hall=shared=0
for n in range(1,6):
    for _ in range(75):
        opts=[[tuple(rng.randrange(2) for j in range(n)) for _ in range(2)] for i in range(n)]
        H=all(rank([v for i in range(n) if S[i] for v in opts[i]])>=sum(S)
              for S in product((0,1),repeat=n))
        D=any(rank([opts[i][b[i]] for i in range(n)])==n for b in product((0,1),repeat=n))
        assert H==D;hall+=1
# Shared b cannot be chosen independently: both rows always identical.
opts=[[(1,0),(0,1)],[(1,0),(0,1)]]
assert rank(opts[0]+opts[1])==2 and all(rank([opts[i][b] for i in range(2)])<2 for b in (0,1))
shared+=1

# Original raw formula compiler and true conditional witness transport control.
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
def width(f):return 1+max((i for cl in f for i,p in cl),default=-1)
def val(f,w):return all(any(w[i]==p for i,p in cl) for cl in f)
def tag(b):return ((0,0),(0,1)) if b else ((0,1),(0,0))
def T(m,b):
    y=xor(m,b);return xor(xor(xor(m,b),(1,1)),(y[0]&y[1],0))
b=(0,1);m=(1,0);assert T(m,b)==m

def formula(X,i,m,b):
    prefix=tuple(tag(x) for x in (1,0,1,i));cs=list(prefix)
    yes=T(m,b)[i]
    idx=[j for j in range(len(X)) if b[j]==yes]
    off=1
    if yes:
        blocks={}
        for j in idx:
            blocks[j]=(off,width(X[j]))
            cs += [tuple((off+v,p) for v,p in cl) for cl in X[j]]
            off+=width(X[j])
        cs.append(((off-1,0),(off-1,1)))
        return cs,(blocks,{},off),prefix
    tags={j:off+i for i,j in enumerate(idx)};off+=len(idx)
    cs.append(tuple((tags[j],1) for j in idx));blocks={}
    for j in idx:
        blocks[j]=(off,width(X[j]))
        cs += [((tags[j],0),)+tuple((off+v,p) for v,p in cl) for cl in X[j]]
        off+=width(X[j])
    cs.append(((off-1,0),(off-1,1)))
    return cs,(blocks,tags,off),prefix
Fs=[(),((),),(((0,1),),),(((0,0),),),(((0,1),),((0,0),))]
rawcontrols=conditional=projection=0
# Construct actual raw keys and verify conditional positive/negative
# transport, including arbitrary b that is not the actual SAT vector.
for X in product(Fs,repeat=2):
    ws=[list(w for w in product((0,1),repeat=width(f)) if val(f,w)) for f in X]
    true=tuple(int(bool(w)) for w in ws)
    for bb in product((0,1),repeat=2):
      for mmask in product((0,1),repeat=2):
        for i in range(2):
            cs,(blocks,tags,N),prefix=formula(X,i,mmask,bb)
            raw=Nw.encode_formula(cs);tw=T(mmask,bb)[i]
            ans=[w for w in product((0,1),repeat=N) if Nw.raw_verify(raw,w)]
            assert all(val(cs,w) for w in ans)
            rawcontrols+=1
            if bb==true:
                assert bool(ans)==bool(tw);conditional+=1
                if tw:
                    w=[0]*N
                    for j,(s,l) in blocks.items():w[s:s+l]=ws[j][0]
                    assert Nw.raw_verify(raw,w)
            if not tw:
                for w in ans:
                    j=next(j for j in tags if w[tags[j]])
                    s,l=blocks[j];assert not bb[j] and Nw.raw_verify(Nw.encode_formula(X[j]),w[s:s+l]);projection+=1

# Native prefix classifier fixed BEFORE any positive X witness used.
trie=[{}];end={}
for i in range(2):
    _,_,prefix=formula((Fs[0],Fs[1]),i,m,b)
    p=Nw.encode_formula(prefix);s=0
    for e in p:
        if e not in trie[s]:trie[s][e]=len(trie);trie.append({})
        s=trie[s][e]
    end[s]=m[i]
q=len(trie)
def row(s,a,w):
    if s in end:return Nw.Row(q if end[s] else q+1,(0,)*5+(1,)+(1,)*5)
    if a==0:return Nw.Row(0,(0,)*5+(2,)+(1,)*5)
    if a==3 or a-1 not in trie[s]:return Nw.Row(q+1,(0,)*5+(1,)+(1,)*5)
    return Nw.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
assert all(t.dest<=q+1 and len(t.actions)==11 and max(t.actions)<3 for t in rows)
def actual(s,a,w):return rows[Nw.scan_index(s,a,w)]
runs=0
for X in product(Fs,repeat=2):
    ws=[list(w for w in product((0,1),repeat=width(f)) if val(f,w)) for f in X]
    if tuple(int(bool(w)) for w in ws)!=b:continue
    for i in range(2):
        cs,(blocks,tags,N),prefix=formula(X,i,m,b);raw=Nw.encode_formula(cs)
        mach=Nw.Machine(raw,5,q,actual);mach.run(len(raw)+2)
        assert mach.s==(q if m[i] else q+1) and 0<mach.t<=len(raw)+2
        if m[i]:
            w=[0]*N
            for j,(s,l) in blocks.items():w[s:s+l]=ws[j][0]
            assert Nw.raw_verify(raw,w)
        else:
            assert not any(Nw.raw_verify(raw,w) for w in product((0,1),repeat=N))
        runs+=1
print(f"PASS {resid} exact parametric residual controls ({controlled} controllable); {hall} independent-row Hall tests, {shared} shared-bit barrier; {rawcontrols} actual marked raw compiler cases, {conditional} true-condition transports, {projection} negative branch projections; {len(rows)} native rows, {runs} actual first terminals")
