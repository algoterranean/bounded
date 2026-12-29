"""Actual historical Q copy-template on literal guarded disjunctions.
The selected schedule is the R1436 canonical first-A/frozen-fallback
shape; no hypothetical winning W is physically instantiated."""
from pathlib import Path
from itertools import product
import random,sys
root=Path(__file__).resolve().parents[2]
p=root/'C2209_C2216/ROOT2215/check.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2215)')[0],env)
Q,N,parser,bits,B=map(env.get,('Q','N','parser','bits','B'))
sys.path.insert(0,str(root/'C2209_C2216/Z2211'))
import closure as C
P=Q.P
def mark(x):return bytes(Q.mark(x))
def frame(x):return bytes(Q.frame(x))
def width(x):return C.width(x)
# Actual ROOT2215 universal count formula, fixed A per T,m class as in
# L2222; literal tautologies pay every primary and gate coordinate.
T,m=5,1
circ,raw,v,out=parser(T,m)
raw=tuple(raw)+N.encode_formula(tuple(((j,0),(j,1)) for j in range(circ.n+len(circ.g))))
A=mark(raw);awidth=width(A);assert awidth==circ.n+len(circ.g)
G0=C.enc(((),));Gstar=C.enc((((0,0),(0,1)),))
raws=[C.orF(G0,A),C.orF(Gstar,A)]
gwidths=[width(G0),width(Gstar)]
assert all(width(F)==1+g+awidth for F,g in zip(raws,gwidths))
# Same actual one-state always-YES physical candidate. Unmarked inactive
# guard is tested; every active physical history constructed exactly.
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);u=Q.mark((1,))
assert Q.qcheck(E,u,b'',b'',b'',ep)
histories=[]
for F in raws:
 rF=Q.unmark(F)
 M=N.Machine(rF,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
 h=[P.snap(M)];M.step();h.append(P.snap(M))
 assert M.s==1 and M.t==1
 histories.append(h)
def actual_replies(a):
 assert N.raw_verify(raw,a)
 replies=[]
 for F,g,h in zip(raws,gwidths,histories):
  wa=(1,)+(0,)*g+tuple(a)
  assert Q.val(F,mark(wa))
  rec=P.build(E,Q.unmark(F),h,1,wa)
  z=bytes(Q.packet(rec));assert Q.qcheck(E,u,F,b'',z,ep)
  fld=Q.fields(z)
  assert tuple(Q.unmark(fld[-1]))==wa
  replies.append((z,fld))
 return replies
# Full chosen explicit framed transcript includes inactive dummy, first
# active query, fixed fallback, and repeat fallback. Same queried pair
# repeats same physically complete reply without re-running W.
schedule=[-1,0,1,1]
def transcript(replies):
 t=bytearray()
 pos=[];fieldpos=[];answerpos=[]
 for idx in schedule:
  F,z=(b'',b'') if idx<0 else (raws[idx],replies[idx][0])
  t.extend(frame(F));t.extend(frame(b'')) # fixed invalid challenge
  base=len(t)+len(z)+1 # payload start of whole framed actual reply
  t.extend(frame(z))
  if idx<0:continue
  fld=replies[idx][1]
  off=sum(2*len(f)+1 for f in fld[:-1])+len(fld[-1])+1
  a0=base+off+1+gwidths[idx]
  pos.extend((a0+i,i) for i in range(awidth))
  answerpos.append(a0)
  fieldpos.append((idx,base,off))
 t.append(1)
 return bytes(t),pos,answerpos,fieldpos
Flist=[tuple(N.encode_formula((((0,1),),))),tuple(N.encode_formula((((0,0),),)))]
ref=None;fixed=None;patterns=None;const_fields=None
packets=recordbits=transcripts=sectionbits=rawchecks=0;mat=[]
for F in Flist:
 row=[]
 for w in product((0,1),repeat=m):
  truth=int(Q.val(Q.mark(F),Q.mark(w)));a0=circ.assignment(F+w+bits(3,1)+bits(3,0))
  valid=[]
  baselinebit=None
  for x in range(1,5):
   a=circ.assignment(F+w+bits(3,x)+bits(3,0))
   ok=N.raw_verify(raw,a);assert ok==bool(B(truth,x,0));rawchecks+=1
   if not ok:continue
   reps=actual_replies(a)
   packets+=len(reps);recordbits+=sum(len(z) for z,_ in reps)
   t,pos,answerpos,_=transcript(reps)
   transcripts+=1;sectionbits+=len(t)
   phys=tuple(tuple(bytes(f) for f in fld[:-1]) for _,fld in reps)
   if ref is None:
    ref=t;fixed=bytearray(t);patterns=pos;const_fields=phys
   assert pos==patterns and phys==const_fields
   # All bits outside the fixed coordinate copy layout remain literally
   # the same even across changed F,w,x and verifier gate truth.
   predicted=bytearray(fixed)
   for j,i in patterns:predicted[j]=a[i]
   assert bytes(predicted)==t
   for a0off in answerpos:assert t[a0off:a0off+awidth]==bytes(a)
   if x==1:
    baselinebit=t[answerpos[0]+v]
    assert baselinebit==truth
   valid.append(x)
  assert baselinebit==truth and len(valid)==2+2*truth
  D0=baselinebit;C0=baselinebit*len(valid)
  assert (C0-2*D0)%4==2*truth
  row.append(baselinebit)
 mat.append(row)
assert mat==[[0,1],[1,0]]
# Affine charts on the *fixed record layout* pull back exactly to original
# A assignment coordinates and a fixed parity of constants.
rng=random.Random(2226);checks=0
for _ in range(30):
 js=[rng.randrange(len(ref)) for _ in range(8)]+[p for p,_ in rng.sample(patterns,4)]
 mp=dict(patterns);offset=sum(ref[j] for j in js if j not in mp)%2
 for F in Flist:
  for w in product((0,1),repeat=m):
   a=circ.assignment(F+w+bits(3,1)+bits(3,0))
   got=sum(a[mp[j]] if j in mp else ref[j] for j in js)%2
   expect=(offset+sum(a[mp[j]] for j in js if j in mp))%2
   assert got==expect;checks+=1
print('actual frozen-schedule guarded-OR source-shaped packets',packets,'packet bits',recordbits,
      'framed complete diagnostic transcripts',transcripts,'total transcript bits',sectionbits,
      'copy locations',len(patterns),'raw checks',rawchecks)
print('fixed physical fields and affine projected copy checks',checks,
      'baseline fixed gate chart matrix',mat,'mod4 exact support')
