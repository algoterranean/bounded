from outer import *
from itertools import product
from pathlib import Path
base=Path(__file__).resolve().parents[2]
# Actual D1994 append-tautology full physical wrapper. In this case original
# width is ZERO, target width is ONE; separate genuine YES witness differs.
sys.path.insert(0,str(base/'C1993_C2000/D1994'))
import virtual_wrapper as V
rows=tuple(N.Row(1,(1,2,1,2,1,2,2,0,2,0,2)) for _ in range(972))
H=N.serialize(rows,1,5)
C=V.Compiler(H);E=C.compile();ep=N.parse(E,5);hp=N.parse(H,5)
F=();K=V.SUFFIX
m=N.Machine(K,5,1,lambda s,a,w:rows[N.scan_index(s,a,w)])
old=[P.snap(m)]
while m.s<1:m.step();old.append(P.snap(m))
m=N.Machine(F,5,C.q,C.literal_row);new=[P.snap(m)];ck=0
while m.s<C.q:
 st=C.states[m.s]
 if st[0]=='read1':
  assert V.virtual(m,st[1])==old[ck][1:];ck+=1
 s=m.s;a=N.read_input(F,m.h);w=tuple(d.get(i,0) for d,i in zip(m.tapes,m.head))
 literal=ep[1][N.scan_index(s,a,w)]
 expect=P.step(new[-1],literal,F)
 m.step();new.append(P.snap(m));assert new[-1]==expect
assert V.virtual(m,1)==old[-1][1:] and ck==len(old)-1
v=mark((1,));u=mark((1,)*21);fm=mark(F);km=mark(K)
w=mark(())
tgt=packet(P.build(H,K,old,1,(0,)))
assert val(km,mark((0,))) and val(fm,w)
f=lambda x:mark((0,))
g=lambda x: mark(())
z=transported(E,u,fm,w,tgt,H,v,km,new,f,g,ep,hp)
assert z is not None and qcheck(E,u,fm,w,z,ep)
cert=decode(E,fm,u,z,ep)
assert cert.assignment==mark(()) and decode(H,km,v,tgt,hp).assignment==mark((0,))
assert qcheck(E,u,fm,bytearray(),z,ep) # YES independent of submitted candidate
print('actual full wrapper',C.q,'states',len(E),'literal bits',len(new),'physical rows',len(tgt),'target packet bits',len(z),'old packet bits','YES witness widths',1,0)
del C,E,ep,z,cert,new
# NEW D2010 native chain P physically transforms nontrivial long raw clauses.
# Target literal runs and actual Q witness transport; no large composite
# rectangular trace claimed for generic P in this control.
sys.path.insert(0,str(base/'C2009_C2016/D2010'))
import chain_source as D
p,pq,pr=D.compile_source(('start',),D.chain_step)
count=fw=bw=reject=0
for clauses in ((((0,1),),),(((0,1),(1,0),(2,1),(3,0)),),(((0,1),(0,0),(1,1)),)):
 F=N.encode_formula(clauses);K,ph=D.source_run(p,F);assert D.rawparse(K)==D.expected(clauses)
 n=D.width(clauses);n1=D.width(D.rawparse(K));fm=mark(F);km=mark(K)
 f=lambda x:mark(D.lift(clauses,unmark(x)))
 g=lambda x:mark(unmark(x)[:n])
 for a in product((0,1),repeat=n):
  w=mark(a)
  w2=forward_challenge(fm,km,w,f)
  if val(fm,w):
   assert val(km,w2) and g(w2)==w;fw+=1
  else: assert not val(km,w2);reject+=1
 for a in product((0,1),repeat=n1):
  if val(km,mark(a)):assert val(fm,g(mark(a)));bw+=1
 # Real fixed target YES, actual physical chronology, old genuine assignment field.
 w=next(mark(a) for a in product((0,1),repeat=n) if val(fm,mark(a)))
 R=N.Machine(K,5,1,lambda s,a,w:rows[N.scan_index(s,a,w)]);hist=[P.snap(R)];R.step();hist.append(P.snap(R))
 rec=P.build(H,K,hist,1,unmark(f(w)));packet1=packet(rec)
 assert qcheck(H,v,km,f(w),packet1,hp)
 assert g(decode(H,km,v,packet1,hp).assignment)==w
 count+=1
 print('native source chain',len(F),len(K),'source steps',len(ph)-1,'old/new witness widths',n,n1,'target Q bits',len(packet1))
print('native chain',pq,'states, actual target Q cases',count,'forward',fw,'backward',bw,'invalid old challenges mapped dummy',reject)
