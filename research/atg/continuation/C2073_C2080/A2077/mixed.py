import sys,itertools,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2049_C2056/A2053/check.py';s=importlib.util.spec_from_file_location('a2053',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
T=A.T;N=T.N;Q=T.Q;P=T.P;raw=A.raw
S,q,rs=T.compile_source(('guard_start',),T.guard_step)
def norm(C):
 F=N.encode_formula(C);M=N.Machine(F,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);M.run(602*(len(F)+2)**2);assert M.s==q
 K=tuple(M.out);assert K==N.encode_formula(T.spec(C)[0]);return K,M.t
def mixed_image(B,proj,cap):
 recog=A.recognize(B)
 if recog is None:return None,0,0
 used,owner,dom,E=recog;width=raw.width(B);cat=A.xsum(1<<v for v in owner)
 majority=A.xsum(1<<v for v,(_,_,b) in owner.items() if b==0)
 rows=[];off=0
 for j,row in enumerate(proj):
  v,r=A.reduce(E,row&~cat,0);rows.append(v);off|=(r^((row&majority).bit_count()&1))<<j
 cols=[sum(((v>>k)&1)<<j for j,v in enumerate(rows)) for k in range(width)]
 U=A.basis(cols);rank=len(U)
 if rank>cap:return None,rank,0
 Piv={}
 for v in U:A.add(Piv,v)
 rem=lambda x:A.reduce(Piv,x,0)[0]
 cosets={rem(off)}
 for i in range(len(dom)):
  opts={rem(sum(((r>>v)&1)<<j for j,r in enumerate(proj))) for v,(k,_,_) in owner.items() if k==i}
  assert opts
  cosets={a^b for a in cosets for b in opts}
  if len(cosets)>(1<<(cap-rank)):return None,rank,len(cosets)
 X={c^A.xsum(v for j,v in enumerate(U) if (m>>j)&1) for c in cosets for m in range(1<<rank)}
 assert len(X)==len(cosets)*(1<<rank)
 return X,rank,len(cosets)
def exact(n):
 return tuple([((i,1),(j,1)) for i,j in itertools.combinations(range(n),2)]+[tuple((i,0) for i in range(n))])
n=6;J=exact(n);C=tuple(tuple((v,b^(v%2)) for v,b in c) for c in J)
K1,t1=norm(C);assert A.section(raw.mark(K1),1)[0]=='reject'
B=J+tuple(((i,1),(j,1)) for i,j in itertools.combinations(range(n,n+3),2))
K2,t2=norm(B);X,r,k=mixed_image(B,[1<<j for j in range(n)],3);assert X is not None and (r,k)==(0,n)
menu=[T.forward(C,tuple(((x>>i)&1)^(i%2) for i in range(n))) for x in X]
assert all(N.raw_verify(K1,w) for w in menu)
cnt=0
for a in itertools.product((0,1),repeat=raw.width(B)):
 if raw.holds(B,a):
  x=sum(a[i]<<i for i in range(n));assert x in X;cnt+=1
print('mixed exact-one first/second native source steps',t1,t2,'first global rank',A.section(raw.mark(K1),1)[2],'projected ordinary rank',r,'categorical cosets',k,'valid carrier assignments',cnt,'menu',len(menu))
B=exact(3)+(((3,1),(4,0)),((3,0),(4,1)))
proj=[(1<<0)|(1<<3),(1<<1)|(1<<4),1<<2]
X,r,k=mixed_image(B,proj,2);assert X is not None
actual={sum((sum(a[i] for i in range(5) if (v>>i)&1)%2)<<j for j,v in enumerate(proj)) for a in itertools.product((0,1),repeat=5) if raw.holds(B,a)}
assert actual==X
print('mixed coset compression',r,k,'exact vectors',len(X),'naive product',2*3)
