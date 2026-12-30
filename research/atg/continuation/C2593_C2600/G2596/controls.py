"""Paid capped Herbrand term evaluator and actual historical raw/receipt fixtures."""
import random,sys
from pathlib import Path
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw, fixture, transplant, check_er_native, parse_raw
def clip(x,C):return min(x,C)
def mul(a,b,C):return min(C,a*b)
def cap_pow(a,b,C):
    assert C>=2
    a=min(C,a);b=min(C,b);r=1
    while b:
        if b&1:r=mul(r,a,C)
        b//=2
        if b:a=mul(a,a,C)
    return min(C,r)
def cap(t,C,e):
    tag=t[0]
    if tag=='c':return min(C,t[1])
    if tag=='var':return min(C,e[t[1]])
    if tag=='subc':
        k=t[2];return min(C,max(0,cap(t[1],C+k,e)-k))
    if tag=='divc':
        k=t[2];return cap(t[1],C*k,e)//k
    if tag=='test':
        k=t[2];chosen=t[3] if cap(t[1],k+2,e)<=k else t[4]
        return cap(chosen,C,e)
    a=cap(t[1],C,e);b=cap(t[2],C,e)
    if tag=='pow':return cap_pow(a,b,C)
    if tag=='add':return min(C,a+b)
    if tag=='mul':return mul(a,b,C)
    if tag=='min':return min(a,b)
    if tag=='max':return max(a,b)
    raise ValueError(tag)
def exact(t,e):
    tag=t[0]
    if tag=='c':return t[1]
    if tag=='var':return e[t[1]]
    a=exact(t[1],e)
    if tag=='subc':return max(0,a-t[2])
    if tag=='divc':return a//t[2]
    if tag=='test':return exact(t[3] if a<=t[2] else t[4],e)
    b=exact(t[2],e)
    if tag=='pow':
        if a>=2 and a.bit_length()*b>4096:raise OverflowError()
        return a**b
    if tag=='add':return a+b
    if tag=='mul':return a*b
    if tag=='min':return min(a,b)
    if tag=='max':return max(a,b)
def C(x):return ('c',x)
def binary(t):return bytes((t>>j)&1 for j in range(t.bit_length()))
def number(w):return sum(b<<j for j,b in enumerate(w))
def val(raw_word,marked):
    if not marked or marked[-1]!=1:return False
    try:F=parse_raw(raw_word)
    except ValueError:return False
    w=marked[:-1]
    return len(w)==max((abs(l) for c in F for l in c),default=0) and all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in F)
rng=random.Random(2596)
def term(k):
    if not k or rng.random()<.25:return rng.choice([C(rng.randrange(7)),('var',rng.randrange(3))])
    tag=rng.choice(['pow','add','mul','min','max','subc','divc','test'])
    a=term(k-1)
    if tag=='subc':return tag,a,rng.randrange(20)
    if tag=='divc':return tag,a,rng.randrange(1,20)
    if tag=='test':return tag,a,rng.randrange(20),term(k-1),term(k-1)
    return tag,a,term(k-1)
q=0
for i in range(4000):
    t=term(4);e=[rng.randrange(7) for _ in range(3)]
    try:y=exact(t,e)
    except OverflowError:continue
    c=rng.randrange(2,100)
    assert cap(t,c,e)==min(c,y)
    q+=1
for a in range(8):
 for b in range(8):
  for c in range(2,12):assert cap_pow(a,b,c)==min(c,a**b)
print('exact capped-term controls',q,'primitive repeated square',8*8*10)
# Terms with genuine gigantic alternative branches. The source and witness
# all use original historical physical marked words, not a proxy.
tower=C(2)
for i in range(9):tower=('pow',C(2),tower)
F=raw([frozenset([1]),frozenset([-2,3])]);w=bytes([1,0,0,1])
assert val(F,w)
f=number(F);v=number(w)
def hide(x):return ('add',C(x),('mul',tower,C(0)))
candidates=[(tower,tower),(hide(f),hide(v)),(C(f+1),C(v))]
def retrieve(raw_word,pairs,e):
    n=len(raw_word);bound=1<<(n+2);f=number(raw_word)
    for a,b in pairs:
        if cap(a,bound,e)!=f:continue
        y=cap(b,bound,e)
        if y>=bound:continue
        w=binary(y)
        if val(raw_word,w):return w
    return None
assert retrieve(F,candidates,[1,2,3])==w
# Exact historical native ER receipt term through the same evaluator.
G=[frozenset([1]),frozenset([-1])]
proof=transplant(G,4,fixture(G,4))
assert check_er_native(raw(G),proof)
receipt=number(proof);K=1<<(len(proof)+1)
assert binary(cap(hide(receipt),K,[]))==proof
assert check_er_native(raw(G),binary(cap(hide(receipt),K,[])))
# Sharp countercontrols: variable difference and modulus do not commute.
for K in range(2,100):
 assert (K+1)-K==1 and min(K,K+1)-min(K,K)==0
 assert (K+1)//K==1 # division can be large operand sensitive (e.g. 2K/K=2)
 assert (K+1)%K==1 and min(K,K+1)%min(K,K)==0
 assert (2*K)//K==2 and min(K,2*K)//min(K,K)==1
print('actual marked raw output and receipt controls 2; giant hidden towers 9; variable-op countercontrols',98*3)
Path('positive.raw.bits').write_bytes(F);Path('positive.witness.bits').write_bytes(w)
Path('negative.raw.bits').write_bytes(raw(G));Path('negative.er.bits').write_bytes(proof)
