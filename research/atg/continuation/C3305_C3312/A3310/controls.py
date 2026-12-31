from lazy import *
from seed import compile_seed,target_refutation,check_er_native
# Every actual original occurrence checked on small rectangular dense formula.
nc=0
for k,d in [(1,(2,2,1)),(2,(2,1,2)),(3,(1,2,3)),(4,(1,1,1))]:
    t=tuple(i%2 for i in range(d[0]*d[1]*d[2]));R=Reduction(t,d,k,0b11);O=Dense(t,d,k)
    rows=parse_raw(tuple(R.raw)+(1,))
    assert len(rows)==O.q and max(abs(l)for A in rows for l in A)==O.n
    assert all(O.row(i)[0]==A for i,A in enumerate(rows));nc+=O.q
print('full actual small original occurrence oracle matches',nc,flush=True)

# Generic adapter to already created source seed for a complete small target
# refutation. This genuinely tests demand proof traversal and ordinary checker.
class Existing:
    def __init__(self,S,seed,T,mp,refs):
        self.P=State(S);rs,term=decode(seed)
        for r in rs:self.P.emit(r)
        self.mp=mp;self.refs=refs
    def literal(self,l):return self.mp[l-1]if l>0 else -self.mp[-l-1]
    def ref(self,i):return self.refs[i]
for t in ((1,0,0,1),(0,1,1,0),(1,1,1,0)):
    S,seed,T,mp,refs,P,R=compile_seed(t,(2,2,1));O=Dense(t,(2,2,1),1);p=target_refutation(T,R)
    L=Existing(S,seed,T,mp,refs);out=convert(O,L,p)
    assert out and check_er_native(S,out[0])and check_er_native(T,p)
    TT=State(T);VV=LazyCheck(O);rr,end=decode(p)
    for r in rr:
        assert TT.emit(r)==VV.emit(r) and TT.n==VV.n
        assert TT.db[O.q:]==VV.db
    assert VV.get(end)==TT.db[end]==frozenset()
    print('actual complete refutation input/output',len(p),len(out[0]),'initial rows accessed',len(out[1].used),'target original rows',O.q,flush=True)
    assert convert(O,Existing(S,seed,T,mp,refs),p[:-1])is None

# Real huge target, actual finite proof PREFIX. Uses two exact original
# output units and one actual gate row, plus a fresh extension and its
# two actual resolution steps; no fake final empty clause.
F=U.N.encode_formula([[(0,1),(1,1)],[(0,0),(1,1)]])
L=STLifting(F);O=L.O;R=L.R;a,b,c=R.dim
i=max((i for i,e in enumerate(R.normalized)if e[0]=='add'),key=lambda i:len(L.C.get(((3*i+2)*b+3*i+2)*c+c-1,[])))
j=max(i for i,e in enumerate(R.normalized)if e[0]=='const'and e[2]==0)
u=((3*i+2)*b+3*i+2)*c+c-1;v=((3*j+2)*b+3*j+2)*c+c-1
A=next(iter(O.row(O.unit(u))[0]));B=next(iter(O.row(O.unit(v))[0]))
z=O.n+1;q=O.q
p=[('e',z,A,B),('s',q+2,O.unit(u),-A,{z,-B}),('s',q+3,O.unit(v),-B,{z})]
# Read a real distinct coordinate zero-cell gate row and its exact source image.
zero=next(i for i,b in enumerate(R.T)if not b and i not in L.C)
g=2+zero*O.Q;C=O.row(g)[0]
p.append(('w',g,C))
end=q+4 # z
word=encode_proof(p,end)
out=convert(O,L,word,False);assert out
P=State(L.Fraw);rs,term=decode(out[0])
for r in rs:P.emit(r)
assert P.db==L.P.db and P.db[term]==L.P.db[out[2]]
assert len(L.cells)==3 and len(out[1].used)==3
print('actual huge original D3218 initial vars/rows',O.n,O.q,'proof prefix bits',len(word),'cells charged',len(L.cells),'initial rows accessed',len(out[1].used),'source ER records',len(rs),'source seed bits',len(out[0]),'terminal nonempty',len(P.db[term]),flush=True)
# Reject malformed target proof locally, without allocating huge original.
T=LazyCheck(O)
for bad in [('e',O.n+2,A,B),('w',O.q+1,{A}),('s',O.unit(u),O.unit(v),A,set())]:
    try:T.emit(bad);raise AssertionError
    except ValueError:pass
print('malformed actual huge target records rejected',3,flush=True)
