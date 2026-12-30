from outer import *
from itertools import product
from dataclasses import replace
def machine(q,yes):
 rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(1,0,2,0,1,2,2,0,1,2,1))
       for s in range(q) for a in range(4) for W in product(range(3),repeat=5)]
 return N.serialize(rows,q,5)
def physical(E,F):
 q,r=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:r[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:M.step();R.append(P.snap(M))
 return R
def make(E,F,d,y):
 R=physical(E,F)
 return P.build(E,F,R,d,y)
ct=dict(packets=0,challenge=0,guard=0,corrupt=0,numeric=0)
F=N.encode_formula([[(0,1)]])
for q in (1,2,3):
 for yes in (False,True):
  E=machine(q,yes);ep=N.parse(E,5);U=mark((1,)*2);Fm=mark(F)
  rec=make(E,F,2,(1,) if yes else None);z=packet(rec)
  assert decode(E,Fm,U,z,ep)==rec
  for w in (mark((0,)),mark((1,)),mark(()),bytearray(),mark((1,0))):
   expect=P.check_q(E,Fm,U,w,rec,ep)
   assert qcheck(E,U,Fm,w,z,ep)==expect
   # Numeric bridge on actual finite small code/record.
   vals=tuple(wordnum(x) for x in (E,U,Fm,w,z))
   assert qnum(*vals)==expect
   ct['challenge']+=1;ct['numeric']+=1
  for bad in (z[:-1],z+b'\x01',z[:1]+b'\x02'+z[2:],
              packet(replace(rec,t=10**90)),
              packet(replace(rec,trace=rec.trace[:-1])),
              packet(replace(rec,clock=rec.clock[:-1])),
              packet(replace(rec,yes=not yes))):
   assert not qcheck(E,U,Fm,bytearray(),bad,ep);ct['corrupt']+=1
  assert not qcheck(E,mark((1,)),Fm,bytearray(),z,ep)
  assert not qcheck(E,mark((0,0)),Fm,bytearray(),z,ep)
  # Exact guard for empty canonical F, legal e,u required. Fm=mark(())
  # differs: marked empty raw formula is genuine SAT and needs a record.
  assert qcheck(E,U,bytearray(),bytearray(),bytearray(),ep)
  assert not qcheck(E,mark(()),bytearray(),bytearray(),bytearray(),ep)
  assert not qcheck(bytearray(),U,bytearray(),bytearray(),bytearray())
  assert not qcheck(E,U,mark(()),bytearray(),bytearray(),ep)
  ct['guard']+=4;ct['packets']+=1
# Malformed marked raw words still need actual history, no guard exemption.
E=machine(1,False);ep=N.parse(E,5);U=mark((1,))
for F in ((1,), (0,0,0), (0,0,1), (1,1,1,1,1,1)):
 z=packet(make(E,F,1,None));Fm=mark(F)
 assert qcheck(E,U,Fm,mark((1,)),z,ep)
 assert not qcheck(E,U,Fm,mark((1,)),bytearray(),ep)
 ct['guard']+=2
print(ct)
