"""Actual SAT-to-SAT guard reduction, semiprime circuit fixture and physical Q."""
from pathlib import Path
import itertools,collections
base=Path(__file__).resolve().parents[2]
p=base/'C2929_C2936/G2932/controls.py';ctx={'__file__':str(p)}
src=p.read_text().split('# Two-copy actual source relation')[0]
src=src.replace('def literal_code(y):','def literal_code(y,flip=False):').replace('dst=q if a==1 else q+1','dst=q if (a==1)!=flip else q+1')
exec(src,ctx)
N,Q,packet,legal=(ctx[k] for k in ('N','Q','packet','legal'))
p=base/'C2977_C2984/G2980/controls.py';s=p.read_text()
ns={"itertools":itertools}
exec(s[s.index('def lle(v,L):'):s.index('def build(n,L,targets):')],ns)
Builder,lle=ns['Builder'],ns['lle']
def header(n):
    b=tuple(v=='1' for v in bin(n)[2:])
    return [[(0,not v),(0,v)] for v in (True,)*len(b)+(False,)+b]
def payload(rows):
    bits=[]
    for c in rows:
        if c==[(0,True),(0,False)]:bits.append(False)
        elif c==[(0,False),(0,True)]:bits.append(True)
        else:break
    k=0
    while k<len(bits) and bits[k]:k+=1
    if k<1 or len(bits)<2*k+1:return 1
    a=bits[k+1:2*k+1]
    if not a[0]:return 1
    return int(''.join('1' if v else '0' for v in a),2)
def width(rows):return max((i for c in rows for i,b in c),default=-1)+1
# Actual semiprime guard uses binary multiplier and local primality/sorted
# tests for small 4-bit factors. It is not a general AKS implementation.
def guard15():
    B=Builder(4,1);a=range(4);b=range(4,8)
    out=B.mult(list(a),list(b));B.rows += [[(j,v)] for j,v in zip(out,lle(15,8))]
    primes={2,3,5,7,11,13}
    for I in (a,b):
        for x in range(16):
            if x not in primes:B.rows.append([(j,not v) for j,v in zip(I,lle(x,4))])
    # sorted condition, fixed finite comparator truth table
    for x in primes:
        for y in primes:
            if x>y:B.rows.append([(j,not v) for j,v in zip(range(8),lle(x,4)+lle(y,4))])
    return B
B=guard15();G=B.rows;guard=N.encode_formula(G)
true=B.lift(((3,5),));assert N.raw_verify(guard,true)
for x,y in itertools.product(range(16),repeat=2):
    w=B.lift(((x,y),));assert N.raw_verify(guard,w)==(x==3 and y==5)
counts=collections.Counter({'guard_Val':256})
def reduce(rows):
    n=payload(rows);w=width(rows)
    # For this finite fixture only payload15 or default1 is implemented.
    if n==1:return rows,()
    assert n==15
    return rows+[[(i+w,b) for i,b in c] for c in G],true
# Genuine tautological header, arbitrary small source constraints preserved.
for suffix in ([],[[(1,True)]],[[(1,False),(1,True)]],[[]],[[(1,True)],[(1,False)]]):
    A=header(15)+suffix;assert payload(A)==15
    F=N.encode_formula(A);R,r=reduce(A);T=N.encode_formula(R)
    for w in itertools.product((False,True),repeat=width(A)):
        ww=w+r
        assert N.raw_verify(T,ww)==N.raw_verify(F,w)
        counts['native_lift']+=1
        if N.raw_verify(T,ww):
            assert N.raw_verify(F,ww[:len(w)]) and N.raw_verify(guard,ww[len(w):])
            counts['native_project']+=1
# Actual physical same-sign Q example with known easy raw source.
A=header(15);F=N.encode_formula(A);R,r=reduce(A);T=N.encode_formula(R)
w=(False,);ww=w+r
assert N.raw_verify(F,w) and N.raw_verify(T,ww)
# First bit header1 has negative-first tautology; flip code returns YES.
ctx['code'],ctx['parsed']=ctx['literal_code']((1,1,1,1),True)
cF=packet(F,w);cT=packet(T,ww)
assert cF.yes and cT.yes and legal(F,cF,()) and legal(T,cT,())
assert tuple(Q.unmark(cT.assignment))[:1]==w
counts['physical_YES']+=2
# Ordinary standard coordinate: target dummy accepted by actual NO, but
# actual factor witness rejects it. Does NOT simulate omitted-witness model.
ctx['code'],ctx['parsed']=ctx['literal_code']((1,1,1,1),False)
nF=packet(F);nT=packet(T)
assert not nF.yes and not nT.yes and legal(F,nF,()) and legal(T,nT,())
assert not legal(F,nF,w) and not legal(T,nT,ww)
counts['physical_NO_dummy']+=2;counts['actual_valid_challenge_reject']+=2
# Bad/missing header default1, empty guard with known witness.
for A in ([],[[(0,True)]],[[]]):
    assert payload(A)==1 and reduce(A)==(A,())
    counts['default_payload']+=1
print('base raw bits',len(F),'guard raw bits',len(guard),'combined raw bits',len(T))
print(dict(counts))
