from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,unmark,TAG0,TAG1,DELIM,tag
MAGIC=(0,1,1,0,0,1)
def witness(F):
 for a in product((0,1),repeat=width(parse(F))):
  w=mark(a)
  if verify(F,w):return w
 return None
def make(F,I):
 clauses=parse(F);assert len(I)==len(clauses)
 hdr=[tag(x) for x in (*MAGIC,*I)]+[DELIM]
 body=[tuple((j+1,b) for j,b in c) for i,c in enumerate(clauses) if I[i]]
 return encode(tuple(hdr+body))
def decode(F,G):
 cs=parse(G);bits=[]
 if cs is None:return None
 for c in cs:
  if c==DELIM:break
  if c==TAG0:bits.append(0)
  elif c==TAG1:bits.append(1)
  else:return None
 else:return None
 if tuple(bits[:len(MAGIC)])!=MAGIC:return None
 I=tuple(bits[len(MAGIC):])
 if len(I)!=len(parse(F)) or make(F,I)!=tuple(G):return None
 return I
def lift(F,I,B):
 j=I.index(0);a=unmark(B[j]);G=make(F,I);n=width(parse(G));a0=(0,)+a
 return mark((a0+(0,)*max(0,n-len(a0)))[:n])
checks=0;lifts=0
# minimally UNSAT chain: x0, ¬xi∨x(i+1), ¬xlast
for v in range(1,9):
 clauses=(((0,1),),)+tuple(((i,0),(i+1,1)) for i in range(v-1))+(((v-1,0),),)
 F=encode(clauses);assert witness(F) is None
 B=[witness(encode(clauses[:j]+clauses[j+1:])) for j in range(len(clauses))];assert all(w is not None for w in B)
 for I in product((0,1),repeat=len(clauses)):
  G=make(F,I);assert decode(F,G)==I;checks+=1
  if 0 in I:
   assert verify(G,lift(F,I,B));lifts+=1
  else:assert witness(G) is None
print('canonical actual raw masks',checks,'marked near-bank lifts',lifts)
# monotone gadget controls over mask truths, sharing no negative witness assumption
count=0
for bits in product((0,1),repeat=3):
 for op in ('and','or'):
  for q in ('and','or'):
   def f(a,b,s):return a&b if s=='and' else a|b
   mid=f(bits[0],bits[1],op);root=f(mid,bits[2],q)
   if root:
    if q=='and':assert mid and bits[2]
    else:assert mid or bits[2]
   count+=1
print('finite monotone support controls',count)
