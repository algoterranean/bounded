from proof import *
import itertools,random
import copy
# Exact physical source and actual packed-Q target checker.
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as Q
p,pq,pr=S.compile_source(('start',),S.sparse_step);assert N.parse(p,2)==(pq,tuple(pr))
r=random.Random(2020)
stats=dict(fixtures=0,forward_lines=0,backward_lines=0,forward_goals=0,backward_goals=0,ext_checks=0,actual_positive=0,actual_negative=0,source_rows=0,q_records=0,corrupt=0)
def solve(F,n):
 return [w for w in itertools.product((0,1),repeat=n) if N.raw_verify(F,w)]
def target(K,yes,assignment):
 rows=tuple(N.Row(1 if yes else 2,(1,0,2,1,0,2,2,0,1,2,1)) for _ in range(972))
 E=N.serialize(rows,1,5)
 parsed=N.parse(E,5)
 M=N.Machine(K,5,1,lambda s,a,w:rows[N.scan_index(s,a,w)])
 h=[Q.P.snap(M)];M.step();h.append(Q.P.snap(M))
 rec=Q.P.build(E,K,h,1,assignment)
 z=Q.packet(rec);u=Q.mark((1,));F=Q.mark(K)
 return E,u,F,z,parsed
samples=[(),((),),(((0,1),),),(((0,1),),((0,0),)),(((2,1),(2,0),(2,1)),),(((4,1),(0,0),(3,1),(1,0)),),(((1,1),),((1,0),(3,1)),((3,0),))]
for _ in range(55):
 n=r.randrange(1,6);samples.append(tuple(tuple((r.randrange(n),r.randrange(2)) for _ in range(r.randrange(0,5))) for k in range(r.randrange(0,5))))
for i,C in enumerate(samples):
 F=N.encode_formula(C)
 M=N.Machine(F,2,pq,lambda s,a,w:pr[N.scan_index(s,a,w)])
 M.run(600*(len(F)+2)**2);assert M.s==pq;K=tuple(M.out)
 n,L,Fc,G,fd,bd,_,_,_=transform(C)
 assert S.rawparse(K)==S.spec(C)[0]
 f,fo=forward(C);b,bo=backward(C)
 assert actual_receipt(F,K,f,fo) and actual_receipt(F,K,b,bo,True)
 stats['fixtures']+=1;stats['forward_lines']+=len(f.lines);stats['backward_lines']+=len(b.lines);stats['forward_goals']+=len(fo);stats['backward_goals']+=len(bo);stats['source_rows']+=M.t+1
 # Explicitly validate definition clauses of both deterministic maps on all
 # original witnesses, even false ones; on actual positives image clauses hold.
 for w in itertools.product((0,1),repeat=n):
  z=S.forward(C,w);allw=w+z
  def sat(cl,ww):return any(bool(ww[abs(x)-1])==(x>0) for x in cl)
  assert all(sat(c,allw) for c in fd)
  assert N.raw_verify(F,w)==N.raw_verify(K,z);stats['ext_checks']+=1
 if 2*L<=10:
  for z in itertools.product((0,1),repeat=2*L):
   w=S.backward(C,z)
   # Copies may disagree on an arbitrary z. Backward definitions use the
   # FIRST representative; valid G forces all copies equal.
   ww=[0]*n;seen=set()
   for j,v in enumerate(transform(C)[-1]):
    if v not in seen:ww[v-1]=z[j];seen.add(v)
   assert all(sat(c,tuple(ww)+z) for c in bd)
   if N.raw_verify(K,z):
    assert N.raw_verify(F,tuple(ww));assert tuple(ww)==w
 if i<12:
  good=solve(F,n)
  yes=bool(good);w=good[0] if yes else None
  zz=S.forward(C,w) if yes else None
  E,u,km,z,pE=target(K,yes,zz)
  # Genuine target Q and every old challenge, valid old challenge lifted.
  for cand in [Q.mark(a) for a in itertools.product((0,1),repeat=n)]+[bytearray()]:
   w2=Q.forward_challenge(Q.mark(F),km,cand,lambda a:Q.mark(S.forward(C,Q.unmark(a))))
   assert Q.qcheck(E,u,km,w2,z,pE)
   if yes:
    rec=Q.decode(E,km,u,z,pE)
    assert N.raw_verify(F,S.backward(C,Q.unmark(rec.assignment)));stats['actual_positive']+=1
   else:
    assert not Q.val(Q.mark(F),cand);stats['actual_negative']+=1
  stats['q_records']+=1
  # Deliberately NO on true SAT fixture: invalid old challenge passes, genuine
  # old Val challenge mapped forward fails against the SAME actual target packet.
  if yes:
   E,u,km,z,pE=target(K,False,None)
   assert Q.qcheck(E,u,km,bytearray(),z,pE)
   assert not Q.qcheck(E,u,km,Q.mark(zz),z,pE)
   stats['q_records']+=1
 # Actual tampered lines/goal indexes rejected by independent receipt checker.
 if fo:
  for out in [fo[:-1],[-1]+fo[1:]]:
   assert not actual_receipt(F,K,f,out);stats['corrupt']+=1
 if f.lines:
  for malformed in (b"",b"[]",b"[[[]],[[null]],[]]",b'[[[999999999999]],[["input",0]],[]]'):
   assert not verify_bytes(F,K,malformed);stats["corrupt"]+=1
  ff=copy.deepcopy(f);ff.lines[-1]=ff.lines[-1]|{0};assert not actual_receipt(F,K,ff,fo);stats['corrupt']+=1
print(stats)
