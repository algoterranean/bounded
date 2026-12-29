from packed_q import *
import importlib.util,sys,dataclasses
# Actual K_lex transform gives real marked witness transport on same old raw grammar.
p=HERE.parents[1]/'C1985_C1992/G1988/check.py'
g={'__file__':str(p),'__name__':'lex_support'}
exec(p.read_text().split('S=dict(fixtures=')[0],g)
a=g['a'];kn=g['normalize'];fw=g['forward'];bw=g['back']
def physical(E,F,cap=500):
 q,rr=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:rr[N.scan_index(s,a,w)])
 R=[snap(M)]
 while M.s<q:
  M.step();R.append(snap(M));assert M.t<=cap
 return R
def machine(q,yes):
 rows=[]
 for s in range(q):
  for a0 in range(4):
   for w in __import__('itertools').product(range(3),repeat=5):
    dst=s+1 if s+1<q else q if yes else q+1
    rows.append(N.Row(dst,tuple((j+s)%3 for j in range(5))+(2,)+(2,0,1,2,1)))
 return N.serialize(rows,q,5)
stats=dict(trace_records=0,rows=0,clock=0,corrupt=0,lex=0,native_wrapper=0)
for q in (1,2,3,5):
 for yes in (False,True):
  E=machine(q,yes);F=N.encode_formula((((0,1),),));R=physical(E,F)
  c=build(E,F,R,2,(1,) if yes else None);p=N.parse(E,5)
  assert check_q(E,mark(F),mark((1,)*c.d),mark((0,)),c,p)
  assert check_q(E,mark(F),mark((1,)*c.d),mark((1,)),c,p)==yes
  assert len(c.trace)==shape(q,len(F),q)
  for field,k in [('trace',0),('trace',len(c.trace)-2),('clock',0),('clock',len(c.clock)-2)]:
   b=bytearray(getattr(c,field));b[k]^=1
   assert not check_q(E,mark(F),mark((1,)*c.d),mark((0,)),dataclasses.replace(c,**{field:b}),p);stats['corrupt']+=1
  assert not check_q(E,mark(F),mark((1,)*c.d),mark((0,)),dataclasses.replace(c,t=10**9),p);stats['corrupt']+=1
  assert not check_q(E,mark(F),mark((1,)*(c.d+1)),mark((0,)),c,p);stats['corrupt']+=1
  stats['trace_records']+=1;stats['rows']+=len(R);stats['clock']+=c.d+1
# Actual K_lex target records with separate genuine YES assignment and old
# raw original challenge/witness mapping. Does not physically execute K_lex
# in a wrapper: target E really executes on H, original witness projected.
for n in (2,4,6):
 F=a.encode(tuple([tuple((j,1) for j in range(n))]+[((0,1),(j,1)) for j in range(1,n)]))
 H,I=kn(F);w=a.mark((1,)*n);z=fw(I,w)
 assert a.verify(H,z) and bw(I,z)==w
 E=machine(2,True);R=physical(E,a.unmark(H));c=build(E,a.unmark(H),R,2,a.unmark(z))
 assert check_q(E,H,mark((1,)*c.d),w,c)
 assert N.raw_verify(a.unmark(F),a.unmark(bw(I,c.assignment)))
 stats['lex']+=1
# D1994 actual physically emitted wrapper from a tiny target, full historical
# sparse-to-rectangular packed conversion and exact clock fields.
p=HERE.parents[1]/'C1993_C2000/D1994/virtual_wrapper.py'
sys.path.insert(0,str(p.parent))
sp=importlib.util.spec_from_file_location('virtual_wrapper',p);V=importlib.util.module_from_spec(sp);sys.modules[sp.name]=V;sp.loader.exec_module(V)
E=machine(1,True);C=V.Compiler(E);wire=C.compile();parsed=N.parse(wire,5);assert parsed is not None
F=N.encode_formula((((0,1),),));K=F+V.SUFFIX;target=physical(E,K)
M=N.Machine(F,5,C.q,C.literal_row);R=[snap(M)]
while M.s<C.q:
 M.step();R.append(snap(M));assert M.t<10000
d=1;dp=2*(len(V.SUFFIX)+1).bit_length()*d+11
c=build(wire,F,R,dp,(1,));tc=build(E,K,target,d,(1,))
assert check_q(E,mark(K),mark((1,)*tc.d),mark((1,)),tc) and check_q(wire,mark(F),mark((1,)*c.d),mark((1,)),c,parsed)
# Physical row corruption: valid shape and marker, wrong input head one-hot.
b=bytearray(c.trace);start=(C.q+2)*N.width(C.q)+(C.q+2);b[start]=0;b[start+1]=1
assert not check_q(wire,mark(F),mark((1,)*c.d),mark((1,)),dataclasses.replace(c,trace=b),parsed)
stats['corrupt']+=1;stats['native_wrapper']=1
print('actual wrapper states',C.q,'code bits',len(wire),'first terminal',c.t,'packed trace bits',len(c.trace),'packed clock bits',len(c.clock),'target trace bits',len(tc.trace))
print(stats)
# Small byte-for-Bool fixtures consumed by independent ACTUAL Lean PaperI codec.
from pathlib import Path
out=Path('/tmp/G2004-fixture');out.mkdir(exist_ok=True)
E=machine(2,True);F=N.encode_formula((((0,1),),));R=physical(E,F);rec=build(E,F,R,2,(1,))
for k,v in [('E',bytearray(E)),('F',mark(F)),('T',rec.trace),('K',rec.clock)]: (out/k).write_bytes(v)
print('Lean-crosscheck fixture',rec.q,rec.n,rec.t,rec.d,len(rec.trace),len(rec.clock))
