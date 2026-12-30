from pathlib import Path
from itertools import product
import sys,random
from hierarchy_controls import qcap,tcap,exact_trace,exact_orb
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw,fixture,transplant,check_er_native,parse_raw
def C(n):return ('c',n)
def lengths(x,j):
    for _ in range(j):x=x.bit_length()
    return x
def cross(A,B):return product(A,B)
def lencore(t):
    tag=t[0]
    if tag=='c':return [C(t[1].bit_length())]
    if tag=='var':return [('var',t[1],t[2]+1)]
    if tag=='pow2':return [('add',t[1],C(1))]
    if tag in ('fast','tower'):
        return lencore(t[2])+[('add',(tag,t[1],t[2],t[3]+1),C(1))]
    if tag=='subc':
        k=t[2];xs=lencore(t[1])
        return [C(j) for j in range(k.bit_length()+2)]+[y for x in xs for y in (x,('subc',x,1))]
    if tag=='divc':
        k=t[2]
        return [C(0)] if not k else [('subc',x,j) for x in lencore(t[1]) for j in range(k.bit_length()+2)]
    A=lencore(t[1]);B=lencore(t[2])
    if tag=='add':return [z for a,b in cross(A,B) for z in (('max',a,b),('add',('max',a,b),C(1)))]
    if tag=='mul':return [C(0)]+[z for a,b in cross(A,B) for z in (('add',a,b),('subc',('add',a,b),1))]
    assert tag in ('min','max')
    return [(tag,a,b) for a,b in cross(A,B)]
def norm(t):
    tag=t[0]
    if tag in ('c','var'):return [t]
    if tag=='choose':return norm(t[2])+norm(t[3])
    A=norm(t[1])
    if tag=='len':return [b for a in A for b in lencore(a)]
    if tag=='pow2':return [(tag,a) for a in A]
    if tag in ('fast','tower'):return [(tag,a,b,t[3]) for a,b in cross(A,norm(t[2]))]
    if tag in ('subc','divc'):return [(tag,a,t[2]) for a in A]
    return [(tag,a,b) for a,b in cross(A,norm(t[2]))]
def exact(t,e,test):
    tag=t[0]
    if tag=='c':return t[1]
    if tag=='var':return lengths(e[t[1]],t[2])
    if tag=='choose':return exact(t[2] if test(t[1]) else t[3],e,test)
    a=exact(t[1],e,test)
    if tag=='len':return a.bit_length()
    if tag in ('fast','tower'):
        x=exact(t[2],e,test);r=t[3]
        if a>8 and tag=='fast':raise OverflowError
        n=exact_trace(a,x)[1] if tag=='fast' else a
        if n-r>10:raise OverflowError
        return exact_orb(x,max(0,n-r))
    if tag=='pow2':
        if a>4096:raise OverflowError
        return 1<<a
    if tag=='subc':return max(0,a-t[2])
    if tag=='divc':return a//t[2] if t[2] else 0
    b=exact(t[2],e,test)
    if tag=='add':return a+b
    if tag=='mul':return a*b
    if tag=='min':return min(a,b)
    if tag=='max':return max(a,b)
def powcap(x,c):
    if x>=c.bit_length():return c
    return min(c,1<<x)
def cap(t,c,e):
    tag=t[0]
    if tag=='c':return min(c,t[1])
    if tag=='var':return min(c,lengths(e[t[1]],t[2]))
    if tag=='subc':return min(c,max(0,cap(t[1],c+t[2],e)-t[2]))
    if tag=='divc':
        k=t[2];return cap(t[1],c*k,e)//k if k else 0
    if tag in ('fast','tower'):
        r=t[3];L=c.bit_length()+r+2
        k=cap(t[1],L,e);x=cap(t[2],max(c,L) if tag=='fast' else c,e)
        return qcap(c,r,k,x)[0] if tag=='fast' else tcap(c,r,k,x)
    a=cap(t[1],c,e)
    if tag=='pow2':return powcap(a,c)
    b=cap(t[2],c,e)
    if tag=='add':return min(c,a+b)
    if tag=='mul':return min(c,a*b)
    if tag=='min':return min(a,b)
    if tag=='max':return max(a,b)
rng=random.Random(2612)
def term(k):
    if not k or rng.random()<.2:return rng.choice([C(rng.randrange(10)),('var',rng.randrange(2),rng.randrange(2))])
    tag=rng.choice(['add','mul','pow2','min','max','subc','divc','len','choose','fast','tower'])
    a=term(k-1)
    if tag in ('pow2','len'):return tag,a
    if tag in ('subc','divc'):return tag,a,rng.randrange(6)
    if tag=='choose':return tag,rng.randrange(4),a,term(k-1)
    if tag in ('fast','tower'):return tag,a,term(k-1),rng.randrange(4)
    return tag,a,term(k-1)
checks=terms=candidates=0
for _ in range(1700):
    t=term(4);e=[rng.randrange(10),rng.randrange(10)];testvals=[bool(rng.randrange(2)) for _ in range(4)];test=lambda x:testvals[x]
    try:v=exact(t,e,test)
    except OverflowError:continue
    N=norm(t);c=rng.randrange(2,1000)
    assert min(c,v) in {cap(a,c,e) for a in N}
    candidates+=len(N);terms+=1
for a in range(90):
 for b in range(90):
    assert (a+b).bit_length() in {max(a.bit_length(),b.bit_length()),max(a.bit_length(),b.bit_length())+1}
    assert (a*b).bit_length() in {0,a.bit_length()+b.bit_length(),a.bit_length()+b.bit_length()-1}
    assert (max(0,a-b)).bit_length() in {a.bit_length(),a.bit_length()-1,*range(b.bit_length()+2)}
    if b:assert (a//b).bit_length() in {max(0,a.bit_length()-j) for j in range(b.bit_length()+2)}
    checks+=4 if b else 3
def seed_atom(d,j,C):
    if j==0:return powcap(powcap(d,C),C)
    if j==1:return min(C,powcap(d,C)+1)
    return min(C,lengths(d+1,j-2))
for d in range(1,10):
  N=1<<(1<<d)
  for j in range(8):
   for c in [2,3,10,30,1000]:
    assert seed_atom(d,j,c)==min(c,lengths(N,j));checks+=1
print('normalized terms',terms,'finite candidate evaluations',candidates,'actual exact length/seed controls',checks)
# Real marked raw formula and witness; branch proof checks may be arbitrarily
# expensive but are not evaluated by the retrieval procedure.
F=raw([frozenset([1]),frozenset([-2,3])]);w=bytes([1,0,0,1])
G=[frozenset([1]),frozenset([-1])];p=transplant(G,4,fixture(G,4))
assert check_er_native(raw(G),p)
def number(word):return sum(x<<i for i,x in enumerate(word))
def bits(v):return bytes((v>>i)&1 for i in range(v.bit_length()))
def val(f,w):
    ff=parse_raw(f)
    return bool(w) and w[-1]==1 and len(w)-1==max((abs(l) for c in ff for l in c),default=0) and all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in ff)
assert val(F,w)
tower=C(2)
for _ in range(12):tower=('pow2',tower)
def hidden(n):return ('choose',123,('len',('tower',C(1),C(n-1),0)),('len',('fast',tower,tower,0)))
tf=hidden(number(F));tw=hidden(number(w));capF=1<<(len(F)+2)
found=False
for a,b in product(norm(tf),norm(tw)):
    if cap(a,capF,[])==number(F):
        v=cap(b,capF,[])
        if v<capF and val(F,bits(v)):found=True
assert found
P=hidden(number(p));capP=1<<(len(p)+1)
assert any(v<capP and check_er_native(raw(G),bits(v)) for v in [cap(x,capP,[]) for x in norm(P)])
for name,data in [('positive.raw.bits',F),('positive.witness.bits',w),('negative.raw.bits',raw(G)),('negative.er.bits',p)]:Path(name).write_bytes(data)
print('literal marked Val and native ER receipt recovered through length/select normalization, 12 tower stages and variable-level hierarchy, no predicate evaluation')
