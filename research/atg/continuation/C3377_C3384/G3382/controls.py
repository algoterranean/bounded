from pathlib import Path
import itertools,sys,importlib.util
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3382',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
def encode(ws):
 z=bytearray([1])
 for w in reversed(ws):z=bytearray([1]*len(w)+[0])+bytearray(w)+z+bytearray([1])
 return z
def code(yes,t):
 q=t
 rows=[]
 for i in range(q):
  row=N.Row(i+1 if i+1<q else q+int(not yes),(0,)*5+(1,)*6)
  rows.extend([row]*N.SCAN_D)
 return N.serialize(rows,q,5)
def run(E,F,B):
 pa=N.parse(E,5);q,rs=pa
 M=N.Machine(F,5,q,lambda z,a,w:rs[N.scan_index(z,a,w)])
 hist=[Q.snap(M)]
 while M.s<q and M.t<B:M.step();hist.append(Q.snap(M))
 return pa,M,hist
formula=[(),N.encode_formula([[(0,True)]]),N.encode_formula([[(0,False)]]),N.encode_formula([[(0,True)],[(0,False)]]),N.encode_formula([[]])]
cases=records=compare=fail=bits=0
for F in formula:
 witnesses=[w for m in range(3) for w in itertools.product(range(2),repeat=m) if N.raw_verify(F,w)]
 truth=bool(witnesses)
 for yes in [False,True]:
  for t in [1,2,3]:
   E=code(yes,t);pa,M,hist=run(E,F,4)
   w=witnesses[0] if truth else ()
   rec=Q.build(E,F,hist,2,w)
   # Actual old six fields (elapsed unary, degree unary, sign, trace, clock, assignment).
   packed=encode([[1]*rec.t,[1]*rec.d,[int(rec.yes)],rec.trace,rec.clock,rec.assignment])
   assert len(packed)==2*(rec.t+rec.d+1+len(rec.trace)+len(rec.clock)+len(rec.assignment))+13
   assert rec.t<=len(packed)
   bits+=len(packed)
   for ch in [(),(0,),(1,)]:
    passed=Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(ch),rec,pa)
    if not passed:fail+=1;continue
    records+=1
    for B in [len(packed),len(packed)+11]:
     _,M2,_=run(E,F,B);assert M2.t==rec.t and (M2.s==pa[0])==rec.yes
     compare+=1
   cases+=1
print('literal Q supplied-fuel',cases,'cases',records,'accepted records',fail,'rejected',compare,'sign/elapsed comparisons',bits,'six-field bits')
