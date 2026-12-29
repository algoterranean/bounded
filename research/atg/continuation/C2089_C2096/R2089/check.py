from pathlib import Path
import itertools,sys,importlib.util
p=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
spec=importlib.util.spec_from_file_location('raw',p)
raw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=raw;spec.loader.exec_module(raw)
C=[(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((1,1),(0,1)),),((),),(((1,1),),)]
F=[raw.encode(c) for c in C]
def width(f):return raw.width(raw.parse(f))
def vals(f):
    return [raw.mark(a) for a in itertools.product((0,1),repeat=width(f)) if raw.verify(f,raw.mark(a))]
V={f:vals(f) for f in F}
def default(f):return raw.mark((0,)*width(f))
def q1(pub):
    f=F[pub%len(F)]
    w=V[f][-1] if V[f] and pub%3==0 else default(f)
    return f,w
def sgn(pub,f):
    f1,w1=q1(pub)
    if f==f1:return int(raw.verify(f1,w1))
    # Arbitrary timed classifier stand-in: sometimes intentionally incorrect.
    if pub%5==0 and f==F[3]:return 0
    if pub%7==0 and f==F[1]:return 1
    return 1
def pack(pub,f,s,v):return (f,s,v,(pub%2,*f,s,pub//2%2)) # synthetic core
def q2(pub,z1):
    i=(pub+z1[1]+sum(z1[2] or ())+sum(z1[3]))%len(F)
    f=F[i] if pub%4 else z1[0]
    w=V[f][-1] if V[f] and pub%3==1 else default(f)
    return f,w
def q3(pub,z1,z2):
    k=(pub+sum((i+1)*v for i,v in enumerate((*z2[0],*(z2[2] or ()),*z2[3]))))%len(F)
    f=z2[0] if pub%6==0 else (z1[0] if pub%6==1 else F[k])
    w=V[f][-1] if V[f] and pub%5==1 else default(f)
    return f,w
def reply(pub,f,w,bits,seen):
    if (f,w) in seen:return seen[(f,w)] # identical full pair consistency
    s=sgn(pub,f)
    if s:
        v=raw.mark(bits[:width(f)])
        if not raw.verify(f,v):return None
        return pack(pub,f,s,v)
    if raw.verify(f,w):return None
    return pack(pub,f,s,None)
def context(pub):
    f1,w1=q1(pub);s1=sgn(pub,f1)
    z1=pack(pub,f1,s1,w1 if s1 else None)
    assert (raw.verify(f1,z1[2]) if s1 else not raw.verify(f1,w1))
    return (f1,w1,z1)
def second(pub,bits):
    f1,w1,z1=context(pub);f2,w2=q2(pub,z1)
    z2=reply(pub,f2,w2,bits,{(f1,w1):z1})
    return f2,w2,z2
def continuation(pub,bits):
    f1,w1,z1=context(pub);f2,w2,z2=second(pub,bits[:2])
    if z2 is None:return False
    f3,w3=q3(pub,z1,z2)
    z3=reply(pub,f3,w3,bits[2:],{(f1,w1):z1,(f2,w2):z2})
    return z3 is not None
ROWS=list(itertools.product((0,1),repeat=4))
# Construct explicit AND/OR gate DAG for tiny truth table, then Tseitin.
# Real theorem uses symbolic ordinary bounded machine simulation, not this
# exponential toy DNF method.
def compile_table(good):
    clauses=[];gates=[];terms=[]
    for bits in good:
        q=4+len(gates);L=tuple((i,b) for i,b in enumerate(bits))
        gates.append(('and',L));terms.append((q,1))
        clauses.extend(((q,0),l) for l in L)
        clauses.append(((q,1),)+tuple((i,1-b) for i,b in L))
    q=4+len(gates)
    gates.append(('or',tuple(terms)))
    clauses.extend(((q,1),(i,1-b)) for i,b in terms)
    clauses.append(((q,0),)+tuple(terms))
    clauses.append(((q,1),))
    # ensure all input coords present for constant-false formulas, via tautologies
    clauses.extend(((i,0),(i,1)) for i in range(4))
    return raw.encode(tuple(clauses)),gates
def extend(bits,gates):
    a=list(bits)
    for op,L in gates:
        a.append(int((all if op=='and' else any)(a[i]==b for i,b in L)))
    return a
rows=flipped=unsat=transfer=late=0
for pub in range(100):
    good=[bits for bits in ROWS if continuation(pub,bits)]
    J,gates=compile_table(good)
    assert compile_table(good)[0]==J
    unsat+=not good
    for bits in ROWS:
        a=extend(bits,gates)
        assert raw.verify(J,raw.mark(a))==(bits in good)
        rows+=1
        if bits in good:
            for i in range(4,len(a)):
                aa=a.copy();aa[i]^=1
                assert not raw.verify(J,raw.mark(aa))
                flipped+=1
    f1,w1,z1=context(pub)
    f2,w2=q2(pub,z1)
    if f2!=f1 and sgn(pub,f2)==1:
        vals2=[b for b in itertools.product((0,1),repeat=2) if raw.verify(f2,raw.mark(b[:width(f2)]))]
        property_transfer=all(any(continuation(pub,b+t) for t in itertools.product((0,1),repeat=2)) for b in vals2)
        if property_transfer:
            assert bool(vals2)==bool(good)
            transfer+=1
    for b in itertools.product((0,1),repeat=2):
        f2,w2,z2=second(pub,b)
        if z2 is None:continue
        f3,w3=q3(pub,z1,z2)
        if f3 not in (f1,f2) and sgn(pub,f3)==1:
            for t in itertools.product((0,1),repeat=2):
                assert continuation(pub,b+t)==raw.verify(f3,raw.mark(t[:width(f3)]))
                late+=1
print('actual raw Tseitin continuation contexts',100,'unsat',unsat,'witness rows',rows,'wrong gate-bit rejected',flipped)
print('early transfer equivalences',transfer,'late actual fresh YES specializations',late)
