from pathlib import Path
from itertools import product
import random
cont=Path(__file__).resolve().parents[2]
p=(cont/'C2177_C2184/ROOT2183/check.py').resolve();D={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2183)')[0],D)
enc,dec,width,mark,Q=[D[k] for k in ('enc','dec','width','mark','Q')]
def vals(F):return list(product((0,1),repeat=width(F)))
def bad(C,x):return not any(x[i]==b for i,b in C)
def tt_make(F):
 C=dec(F);r=[]
 for x in vals(F):
  bads=[j for j,c in enumerate(C) if bad(c,x)]
  if not bads:return None
  r.append(bads[0])
 return tuple(r)
def tt_check(F,rec):
 if rec is None:return False
 n=width(F);C=dec(F)
 if not rec or len(rec).bit_length()!=n+1 or len(rec)&(len(rec)-1):return False
 return all(isinstance(j,int) and 0<=j<len(C) and bad(C[j],x) for j,x in zip(rec,product((0,1),repeat=n)))
# Each row tuple: (kind, parent indices or literal pivot, clause).
def rw_check(F,proof):
 C=tuple(map(frozenset,dec(F)));n=width(F);seen=[]
 for kind,args,out in proof:
  out=frozenset(out)
  if any(not 0<=i<n or b not in (0,1) for i,b in out):return False
  if kind=='input':
   if len(args)!=1 or not 0<=args[0]<len(C) or C[args[0]]!=out:return False
  elif kind=='weak':
   if len(args)!=1 or not 0<=args[0]<len(seen) or not seen[args[0]]<=out:return False
  elif kind=='res':
   if len(args)!=3:return False
   i,j,p=args
   if not 0<=i<len(seen) or not 0<=j<len(seen) or not 0<=p<n:return False
   a,b=seen[i],seen[j]
   if (p,1) in a and (p,0) in b:want=(a-{(p,1)})|(b-{(p,0)})
   elif (p,0) in a and (p,1) in b:want=(a-{(p,0)})|(b-{(p,1)})
   else:return False
   if want!=out:return False
  else:return False
  seen.append(out)
 return bool(seen) and not seen[-1]
def trans(F,rec):
 assert tt_check(F,rec)
 C=dec(F);n=width(F);proof=[('input',(i,),list(c)) for i,c in enumerate(C)]
 layer=[]
 for x,j in zip(product((0,1),repeat=n),rec):
  layer.append(len(proof));proof.append(('weak',(j,),[(i,1-b) for i,b in enumerate(x)]))
 for p in reversed(range(n)):
  nxt=[]
  for i,j in zip(layer[::2],layer[1::2]):
   c=sorted((frozenset(proof[i][2])-{(p,1)})|(frozenset(proof[j][2])-{(p,0)}))
   nxt.append(len(proof));proof.append(('res',(i,j,p),c))
  layer=nxt
 assert rw_check(F,proof)
 return proof
rng=random.Random(2271)
cases=[(),((),),(((0,1),),((0,0),))]
for _ in range(100):
 n=rng.randrange(1,5)
 cases.append(tuple(tuple((rng.randrange(n),rng.randrange(2)) for i in range(rng.randrange(0,4))) for j in range(rng.randrange(0,7))))
sat=unsat=vals_count=mutation=rows=0
for cs in cases:
 F=enc(cs);valid=[x for x in vals(F) if Q.val(F,mark(x))];vals_count+=len(vals(F))
 rec=tt_make(F)
 assert (rec is None)==bool(valid)
 if valid:
  sat+=1;assert not tt_check(F,())
 else:
  unsat+=1;assert tt_check(F,rec)
  P=trans(F,rec);rows+=len(P)
  assert not tt_check(F,rec[:-1]);mutation+=1
  assert not rw_check(F,P+[('input',(-1,),[])]);mutation+=1
  assert not rw_check(F,P+[('res',(len(P),0,0),[])]);mutation+=1
print('historical raw tagged controls',sat,'SAT',unsat,'UNSAT',vals_count,'Val',rows,'proof rows',mutation,'rejects')
for n in (1,2,4,8,12):
 F=enc((((0,1),),((0,0),))+tuple(((i,0),(i,1)) for i in range(1,n)))
 assert width(F)==n
 P=[('input',(0,),[(0,1)]),('input',(1,),[(0,0)]),('res',(0,1,0),[])]
 assert rw_check(F,P)
 # Actual TT exhaustive size is 2^n regardless of easy refutation.
 rec=tt_make(F);assert len(rec)==2**n and tt_check(F,rec)
 print('literal contradiction width',n,'raw bits',len(F),'RW rows',len(P),'TT entries',len(rec))
