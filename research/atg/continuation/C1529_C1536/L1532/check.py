from pathlib import Path
import sys, random,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,unmark
def compile_wrap(C,m,y,types,B):
    n=m+y
    body=list(C);off=n
    spans=[]
    for j,t in enumerate(types):
        f=parse(B[t]);k=width(f)
        spans.append((off,k))
        for cl in f:body.append(((j,0),)+tuple((off+a,b) for a,b in cl))
        off+=k
    if off:body.append(((off-1,0),(off-1,1)))
    return encode(tuple(body)),spans,off
def compile_res(C,m,y,types,mask):
    body=list(C)+[((j,0),) for j,t in enumerate(types) if not mask[t]]
    n=m+y
    if n:body.append(((n-1,0),(n-1,1)))
    return encode(tuple(body))
def lift(C,m,y,types,B,bank,v):
    F,spans,n=compile_wrap(C,m,y,types,B)
    a=list(unmark(v))+[0]*(n-(m+y))
    for j,t in enumerate(types):
        if a[j]:
            off,k=spans[j];assert verify(B[t],bank[t]);a[off:off+k]=unmark(bank[t])
    w=mark(a);assert verify(F,w);return w
def project(C,m,y,types,B,mask,w):
    F,spans,n=compile_wrap(C,m,y,types,B);assert verify(F,w)
    a=unmark(w)
    for j,t in enumerate(types):
        if a[j] and not mask[t]:
            off,k=spans[j];v=mark(a[off:off+k]);assert verify(B[t],v);return ('omitted',t,v)
    R=compile_res(C,m,y,types,mask);v=mark(a[:m+y]);assert verify(R,v);return ('residual',v)
rng=random.Random(1532)
B=[encode((((0,1),),)),encode((((0,0),(0,1)),))]
bank=[mark((1,)),mark((0,))]
cases=proj=omit=sections=0
for m in range(1,5):
 for y in range(0,3):
  for _ in range(16):
   C=tuple(tuple((rng.randrange(m+y),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(0,5)))
   types=tuple(rng.randrange(2) for _ in range(m))
   for mask in itertools.product((0,1),repeat=2):
    R=compile_res(C,m,y,types,mask);cases+=1
    for bits in itertools.product((0,1),repeat=m+y):
     v=mark(bits)
     if not all(any(bits[a]==b for a,b in cl) for cl in C):continue
     w=lift(C,m,y,types,B,bank,v)
     result=project(C,m,y,types,B,mask,w);proj+=1
     if result[0]=='omitted':omit+=1
     if verify(R,v):
      assert result==('residual',v)
      assert verify(compile_wrap(C,m,y,types,B)[0],lift(C,m,y,types,B,bank,v));sections+=1
     else:assert result[0]=='omitted'
# Actual nested wrapper with a repeated mandatory positive basis type.
# Normalize support residual z=true, drop that fixed slot and renumber
# remaining actual support bits; resulting core is exactly previous raw CNF.
core=encode((((0,1),),));w=mark((1,));depth=0;paths=[]
for _ in range(16):
 C=(((0,1),),)+tuple(tuple((j+1,b) for j,b in cl) for cl in parse(core))
 y=width(parse(core));v=mark((1,)+unmark(w))
 F,spans,n=compile_wrap(C,1,y,(0,),B)
 rr=compile_res(C,1,y,(0,),(1,1));assert verify(rr,v)
 fw=lift(C,1,y,(0,),B,bank,v)
 assert project(C,1,y,(0,),B,(1,1),fw)==('residual',v)
 # formula normalization is actual syntax; width tautology in R is
 # redundant and removed along with fixed unit z.
 cs=parse(rr)
 assert cs[0]==((0,1),)
 prev=encode(tuple(tuple((j-1,b) for j,b in cl) for cl in cs[1:-1]))
 assert prev==core
 assert verify(prev,mark(unmark(v)[1:]))
 assert len(prev)<len(F)
 paths.append((C,y,core,F));core,w=F,fw;depth+=1
for C,y,prev,F in reversed(paths):
 res=project(C,1,y,(0,),B,(1,1),w)
 assert res[0]=='residual'
 w=mark(unmark(res[1])[1:]);assert verify(prev,w)
print('actual residual instances',cases,'actual projections',proj,'omitted branch projections',omit,'sections',sections)
print('actual strictly decreasing nested residual chain',depth)
