import sys,itertools,importlib.util,random
from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2049_C2056/A2053/check.py';s=importlib.util.spec_from_file_location('a2053',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
T=A.T;N=A.N;raw=A.raw
def reuse(K0,z0,K,cap):
 if not raw.verify(K0,raw.mark(z0)):return 'invalid-prior',None,0,0
 C0=A.decode(K0);C=A.decode(K)
 if C0 is None or C is None or tuple(map(len,C0))!=tuple(map(len,C)):return 'shape',None,0,0
 want=[set() for _ in range(raw.width(C))];j=0
 for c0,c in zip(C0,C):
  for (_,b0),(v,b) in zip(c0,c):
   tau=z0[j]==b0;want[v].add(b if tau else 1-b);j+=1
 fixed={i:next(iter(s)) for i,s in enumerate(want) if len(s)==1}
 free=[i for i,s in enumerate(want) if len(s)!=1];ix={v:i for i,v in enumerate(free)}
 R=[]
 for c in C:
  if any(v in fixed and fixed[v]==b for v,b in c):continue
  R.append(tuple((ix[v],b) for v,b in c if v in ix))
 st,a,w,t=A.finder(tuple(R),cap)
 if st!='sat':return 'repair-'+st,None,len(free),w
 x=tuple(fixed[v] if v in fixed else a[ix[v]] if ix[v]<len(a) else 0 for v in range(raw.width(C)))
 z=T.forward(C,x)
 assert raw.verify(K,raw.mark(z))
 return 'sat',z,len(free),w
def K(C):return raw.encode(T.spec(C)[0])
for m in (4,8,12):
 edges=list(itertools.combinations(range(m),2))
 prev=tuple(((j,1),(j,1)) for j in range(len(edges)));old=K(prev);st,z0,w,t=A.section(old,0);assert st=='sat'
 for conflict in (False,True):
  C=tuple(tuple((v,(v%2)^(int(conflict and j==0))) for v in e) for j,e in enumerate(edges))
  new=K(C);st,z,w,t=A.section(new,1);assert st=='reject'
  st,z,c,r=reuse(old,z0,new,0);assert st=='sat'
  assert c==2*conflict
  print('signed clique',m,'global rank',w,'conflicts',c,'residual rank',r,'normalized witness',len(z))
old=K((((0,1),(1,1)),((2,1),(3,1))))
st,z0,w,t=A.section(old,0);assert st=='sat'
new=K((((0,1),(1,1)),((0,0),(1,1))))
st,z,c,r=reuse(old,z0,new,4);assert st=='repair-unsat'
assert A.section(new,4)[0]=='sat'
print('frozen failure not global UNSAT',c,r)
S,q,rows=T.compile_source(('guard_start',),T.guard_step)
prev=tuple(((j,1),(j,1)) for j in range(3));C=tuple(tuple((v,v%2) for v in e) for e in itertools.combinations(range(3),2))
old,h,ok=T.src_run(S,N.encode_formula(prev));assert ok;old=raw.mark(old)
new,hh,ok=T.src_run(S,N.encode_formula(C));assert ok;new=raw.mark(new)
st,z0,w,t=A.section(old,0);assert st=='sat'
st,z,c,r=reuse(old,z0,new,0);assert st=='sat' and A.section(new,0)[0]=='reject'
Q=T.Q;P=T.P;q=1;rows=tuple(N.Row(q,(1,1,1,1,1,1,1,1,1,1,1)) for _ in range(972));E=N.serialize(rows,q,5);u=Q.mark((1,))
def packet(k,z):
 F=tuple(k[:-1]);fm=Q.mark(F);M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)];M.step();tr.append(P.snap(M))
 p=Q.packet(P.build(E,F,tr,1,z));assert Q.qcheck(E,u,fm,Q.mark(()),p)
 return p
p0=packet(old,z0);P0=Q.decode(E,Q.mark(old[:-1]),u,p0,N.parse(E,5));assert tuple(Q.unmark(P0.assignment))==z0
st,z1,c1,r1=reuse(old,tuple(Q.unmark(P0.assignment)),new,0);assert z1==z
p1=packet(new,z1)
print('actual guarded source normalized steps',len(h)-1,len(hh)-1,'full outer packet bits',len(p0),len(p1),'actual prior witness replay selected',len(z1))
def normalize_lift(K0,z0,K):
 if not raw.verify(K0,raw.mark(z0)):return None
 C0=raw.parse(K0);C=raw.parse(K)
 if C0 is None or C is None:return None
 if raw.encode(T.spec(C0)[0])==K:z=T.forward(C0,z0)
 elif raw.encode(T.spec(C)[0])==K0:z=T.backward(C,z0)
 else:return None
 assert raw.verify(K,raw.mark(z));return z
F=N.encode_formula((((0,1),),));Kx,h,ok=T.src_run(S,F);assert ok
K2,hh,ok=T.src_run(S,Kx);assert ok
Kx=raw.mark(Kx);K2=raw.mark(K2)
st,z,w,t=A.section(Kx,0);assert st=='sat'
st,z2,w2,t2=A.section(K2,0);assert st=='reject';print('second global cap result',st,w2)
z2=normalize_lift(Kx,z,K2);assert z2 is not None
zz=normalize_lift(K2,z2,Kx);assert zz is not None
print('physical normalization ancestry steps',len(h)-1,len(hh)-1,'raw bits',len(Kx),len(K2),'witness',len(z),len(z2),len(zz))
def reuse_release(K0,z0,K,cap,release):
 if not raw.verify(K0,raw.mark(z0)):return None
 C0=A.decode(K0);C=A.decode(K)
 if C0 is None or C is None or tuple(map(len,C0))!=tuple(map(len,C)):return None
 want=[set() for _ in range(raw.width(C))];j=0
 for c0,c in zip(C0,C):
  for (_,b0),(v,b) in zip(c0,c):
   tau=z0[j]==b0;want[v].add(b if tau else 1-b);j+=1
 fixed0={i:next(iter(s)) for i,s in enumerate(want) if len(s)==1}
 h=min(len(fixed0),release//max(1,raw.width(C).bit_length()));tries=0
 for k in range(h+1):
  for rel in itertools.combinations(sorted(fixed0),k):
   fixed={i:b for i,b in fixed0.items() if i not in rel}
   free=[i for i in range(raw.width(C)) if i not in fixed];ix={v:i for i,v in enumerate(free)}
   R=[]
   for c in C:
    if any(v in fixed and fixed[v]==b for v,b in c):continue
    R.append(tuple((ix[v],b) for v,b in c if v in ix))
   st,a,w,t=A.finder(tuple(R),cap);tries+=1
   if st!='sat':continue
   x=tuple(fixed[v] if v in fixed else a[ix[v]] if ix[v]<len(a) else 0 for v in range(raw.width(C)))
   z=T.forward(C,x);assert raw.verify(K,raw.mark(z));return z,rel,tries,w
 return None
old=K((((0,1),(1,1)),((2,1),(3,1))));st,z0,w,t=A.section(old,0);assert st=='sat'
new=K((((0,1),(1,1)),((0,0),(1,1))))
assert reuse_release(old,z0,new,0,0) is None
r=reuse_release(old,z0,new,2,2);assert r is not None
print('release budget recovery',r[1:],'actual normalized assignment',r[0])
