"""Actual toy old raw CNFs, private issuer, checked MIN/NEG fields,
normalized safety/demand challenge transcripts and first-difference transport.
Issuer uses tiny exhaustive fixtures only; no general SAT or model claim."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature
HERE=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)
rng=random.Random(1884)
key=Ed25519PrivateKey.generate();pk=key.public_key()
def msg(F,nonce,pad): return b'G1884-N'+struct.pack('>I',len(F))+bytes(F)+nonce+pad
def issue(F,pad=b''):
    nonce=rng.randbytes(16)
    return nonce+key.sign(msg(F,nonce,pad))+pad
def accept(F,c):
    if P.parse(F) is None or not isinstance(c,bytes) or len(c)<80:return False
    try:pk.verify(c[16:80],msg(F,c[:16],c[80:]));return True
    except InvalidSignature:return False
def capped(F,c):return accept(F,c) and 8*len(c)<=(256+len(F)+2)**2
def smaller(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b)
    C.append(tuple((n+i,1) for i in range(n))) # selector OR; empty contradiction if n=0
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def branch(F,w,z):
    x=P.unmark(z);y=P.unmark(w)
    j=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:j]==y[:j] and x[j]==0 and y[j]==1
    G=P.encode(tuple(P.parse(F))+tuple(((i,b),) for i,b in enumerate(x[:j+1])))
    assert P.verify(G,z)
    return j,G
def lift_less(F,w,z):
    x=P.unmark(z);y=P.unmark(w);n=len(x)
    j,_=branch(F,w,z);v=P.mark(x+tuple(int(k==j) for k in range(n)))
    assert P.verify(smaller(F,w),v)
    return v
def demand(F,d):
    if P.parse(F) is None:return d==('dummy',)
    if d[0]=='N':return capped(F,d[1])
    if d[0]=='M':return P.verify(F,d[1]) and capped(smaller(F,d[1]),d[2])
    return False
def good(ch,d):
    if ch[0]=='D':return demand(ch[1],d)
    if ch[0]=='S':return not(P.verify(ch[1],ch[2]) and accept(ch[1],ch[3]))
    return True
def models(F):
    n=P.width(P.parse(F))
    return [P.mark(x) for x in product((0,1),repeat=n) if P.verify(F,P.mark(x))]
def teach(F):
    m=models(F)
    if not m:return ('N',issue(F))
    w=m[0];G=smaller(F,w);assert not models(G)
    return ('M',w,issue(G))
negative=minimum=equiv=less_projs=bad_min=responses=branch_checks=0
for _ in range(100):
    n=rng.randrange(1,5)
    C=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(1,6))]
    C.append(((n-1,0),(n-1,1))) # exact old raw width
    F=P.encode(tuple(C));m=models(F);d=teach(F)
    assert good(('D',F),d);responses+=1
    target=F if d[0]=='N' else smaller(F,d[1]);c=d[-1]
    negative+=d[0]=='N';minimum+=d[0]=='M'
    for w in product((0,1),repeat=P.width(P.parse(target))):
        v=P.mark(w)
        assert good(('S',target,v,c),('dummy',))
        equiv+=1
    # Adaptive query generated from actual returned fields; safe target genuinely UNSAT.
    d2=teach(target);assert d2[0]=='N' and good(('D',target),d2);responses+=1
    # wrong raw literal is not accepted just because signature bytes are genuine
    for F2 in (F,smaller(F,m[-1]) if m else P.encode(((),))):
        if F2!=target:assert not accept(F2,c)
    if len(m)>1:
        # Deliberately unsafe issuer signs Less of a non-minimum. Demand is locally
        # accepted but a later actual global-safety challenge defeats it.
        w=m[-1];G=smaller(F,w);bad=('M',w,issue(G))
        assert good(('D',F),bad)
        for z in m[:-1]:
            v=lift_less(F,w,z)
            assert not good(('S',G,v,bad[-1]),('dummy',))
            p=P.unmark(v)[:n]
            assert P.mark(p)==z
            j,_=branch(F,w,z);assert P.unmark(w)[j]==1
            branch_checks+=1;less_projs+=1
        bad_min+=1

# The global safety checker has no cap: a genuinely signed excessive negative
# record can invalidate safety even if it is unusable for demand.
F=P.encode((((0,0),(0,1)),));w=P.mark((0,))
pad=b'X'*(((256+len(F)+2)**2)//8+1)
c=issue(F,pad)
assert accept(F,c) and not capped(F,c)
assert not good(('S',F,w,c),('dummy',))
assert not good(('D',F),('N',c))
assert good(('D',(2,)),('dummy',)) # malformed old raw word
print(f'actual capped NEG records {negative}, MIN records {minimum}; {responses} adaptive demand responses; {equiv} actual safe-challenge checks')
print(f'{bad_min} deliberately unsafe MIN records; {less_projs} exact smaller assignment lifts; {branch_checks} genuine rejected-zero branch transports; oversized uncapped safety violation and malformed dummy checked')
print('Ed25519 issuer uses exhaustive tiny raw fixtures only; no general negative proof or model existence asserted')
