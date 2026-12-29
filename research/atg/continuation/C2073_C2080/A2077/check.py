import sys,itertools,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2049_C2056/A2053/check.py';s=importlib.util.spec_from_file_location('a2053',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
sys.path.insert(0,str(base/'C2017_C2024/G2020'));import proof as R
T=A.T;N=T.N;Q=T.Q;P=T.P;raw=A.raw
S,q,rs=T.compile_source(('guard_start',),T.guard_step)
def norm(C,physical=True):
 F=N.encode_formula(C)
 if physical:
  M=N.Machine(F,2,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);M.run(602*(len(F)+2)**2);assert M.s==q
  K=tuple(M.out);assert K==N.encode_formula(T.spec(C)[0]);return K,M.t
 return N.encode_formula(T.spec(C)[0]),0
C=tuple(tuple((v,v%2) for v in pair) for pair in itertools.combinations(range(4),2))
K1,psteps=norm(C);first=raw.mark(K1);C=A.decode(first);assert C is not None
assert A.section(first,1)[0]=='reject'
n=raw.width(C)
def xor_clauses(V,r):
 return [tuple((v,1-b) for v,b in zip(V,z)) for z in itertools.product((0,1),repeat=len(V)) if sum(z)%2!=r]
def carrier(label,extra):
 B=list(C)
 for v in range(1,n):B.extend(xor_clauses((0,v),(v%2) if label else 0))
 B.extend(((i,1),(j,1)) for i,j in itertools.combinations(range(n,n+extra),2))
 return tuple(B)
def affine(C):
 pool={}
 for i,c in enumerate(C):pool.setdefault(tuple(sorted(c)),[]).append(i)
 used=set();E={};groups=0
 for c in C:
  V=sorted(v for v,b in c)
  if not 1<=len(V)<=3 or len(set(V))!=len(V):continue
  for r in (0,1):
   inds=[]
   for d in xor_clauses(V,r):
    j=next((j for j in pool.get(tuple(sorted(d)),()) if j not in used and j not in inds),None)
    if j is None:break
    inds.append(j)
   else:
    used.update(inds);groups+=1
    if not A.add(E,A.xsum(1<<v for v in V),r):return None,groups
 return E,groups
def project_image(B,indices,cap):
 E,g=affine(B)
 if E is None:return 'inconsistent',[],0,0,g
 width=raw.width(B);rows=[A.reduce(E,1<<i,0) for i in indices]
 off=sum(r<<j for j,(v,r) in enumerate(rows));cols=[]
 for k in range(width):cols.append(sum(((v>>k)&1)<<j for j,(v,r) in enumerate(rows)))
 basis=A.basis(cols);rank=len(basis)
 if rank>cap:return 'reject',[],rank,width-len(E),g
 X=[off^A.xsum(v for j,v in enumerate(basis) if (m>>j)&1) for m in range(1<<rank)]
 return 'ok',[tuple((x>>j)&1 for j in range(len(indices))) for x in X],rank,width-len(E),g
menu=[];keys=[]
for label in (0,1):
 B=carrier(label,4);K2,steps=norm(B);Fraw=N.encode_formula(B)
 fw,out=R.forward(B);bw,bout=R.backward(B)
 assert R.actual_receipt(Fraw,K2,fw,out) and R.actual_receipt(Fraw,K2,bw,bout,True)
 status,X,r,d,g=project_image(B,list(range(n)),1);assert status=='ok' and r==1
 witnesses=[T.forward(C,a) for a in X if raw.holds(C,a)]
 assert bool(witnesses)==bool(label)
 for z in witnesses:assert raw.verify(first,raw.mark(z))
 menu+=witnesses;keys.append((B,K2))
 count=0
 for a in itertools.product((0,1),repeat=raw.width(B)):
  if N.raw_verify(Fraw,a):
   assert tuple(a[:n]) in X;z=T.forward(B,a);assert N.raw_verify(K2,z)
   old=T.backward(B,z);assert tuple(old[:n]) in X
   if label:assert raw.verify(first,raw.mark(T.forward(C,old[:n])))
   count+=1
 print('label',label,'actual source steps',steps,'receipt lines',len(fw.lines),len(bw.lines),'ambient free dimension',d,'projection rank',r,'actual carrier witnesses',count,'valid menu',len(witnesses))
assert len(menu)==1
q=1;rows=tuple(N.Row(q,(1,1,1,1,1,1,1,1,1,1,1)) for _ in range(972));E=N.serialize(rows,q,5);u=Q.mark((1,))
def packet(F,z):
 M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)];M.step();tr.append(P.snap(M))
 p=Q.packet(P.build(E,F,tr,1,z));assert Q.qcheck(E,u,Q.mark(F),Q.mark(()),p);return p
p1=packet(K1,menu[0]);lab=int(Q.decode(E,Q.mark(K1),u,p1,N.parse(E,5)).yes);assert lab==1
B,K2=keys[lab];w2=T.forward(B,(0,1,0,1)+(1,)*4);p2=packet(K2,w2)
v2=tuple(Q.unmark(Q.decode(E,Q.mark(K2),u,p2,N.parse(E,5)).assignment));project=T.backward(B,v2)[:n];w3=T.forward(C,project)
assert Q.qcheck(E,u,Q.mark(K1),Q.mark(w3),p1)
print('full Q first/second',len(p1),len(p2),'first prefix steps',psteps,'return witness bits',len(w3))
B=carrier(1,12);K2,_=norm(B,False);status,X,r,d,g=project_image(B,list(range(n)),1)
assert status=='ok' and r==1 and d==13 and A.section(raw.mark(K2),1)[0]=='reject'
print('large carrier spec-only',len(K2),'ambient free',d,'projected rank',r,'menu vectors',len(X))
