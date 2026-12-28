"""Finite controls for the literal Paper I marked raw CNF convention.

A formula is a sequence of three-bit tokens then a true marker.
The independent checker enumerates the grammar's windows and literal
relations; it does not use the serialized list of CNF clauses.
"""
from itertools import product

def gate_cnf(z,g):
    op,*a=g
    if op=='in': return []
    if op=='const': return [[(z,a[0])]]
    if op=='not':
        x,=a
        return [[(z,1),(x,1)],[(z,0),(x,0)]]
    x,y=a
    if op=='and':
        return [[(z,0),(x,1)],[(z,0),(y,1)],[(z,1),(x,0),(y,0)]]
    assert op=='or'
    return [[(z,1),(x,0)],[(z,1),(y,0)],[(z,0),(x,1),(y,1)]]

def compile_circuit(gs,out):
    assert 0<=out<len(gs)
    m=len(gs)-1
    return [c for z,g in enumerate(gs) for c in gate_cnf(z,g)] + [[(out,1)],[(m,1),(m,0)]]

def bitword(f):
    tokens=[]
    for c in f:
        tokens.append(0)
        for name,p in c:
            assert name>=0
            tokens.extend([2 if p else 3]+[4]*(name+1)+[5])
        tokens.append(1)
    return tuple((x>>j)&1 for x in tokens for j in (2,1,0))+(1,)

def unpack(w):
    if not w or w[-1]!=1 or (len(w)-1)%3: return None
    ts=tuple(4*w[i]+2*w[i+1]+w[i+2] for i in range(0,len(w)-1,3))
    if any(x>5 for x in ts): return None
    return ts

def relation_windows(w):
    ts=unpack(w)
    if ts is None: return None
    # Literal predicate: sign at i, n+1 strokes, terminator at i+n+2.
    lits=[]
    for i,t in enumerate(ts):
        if t not in (2,3): continue
        j=i+1
        while j<len(ts) and ts[j]==4: j+=1
        if i+1<j<len(ts) and ts[j]==5:
            lits.append((i,j,j-i-2,int(t==2)))
    # Clause predicate: ends are 0,1 and interior covered by full literals.
    clauses=[]
    for lo,u in enumerate(ts):
        if u!=0: continue
        for hi in range(lo+1,len(ts)):
            if ts[hi]!=1: continue
            ls=tuple(l for l in lits if lo<l[0] and l[1]<hi)
            if all(any(i<=z<=j for i,j,_,_ in ls) for z in range(lo+1,hi)):
                clauses.append((lo,hi,ls))
    if any(not any(lo<=z<=hi for lo,hi,_ in clauses) for z in range(len(ts))):
        return None
    return clauses

def verifier_relation(w,marked_a):
    if w==(1,) and marked_a==(1,): return True
    if not marked_a or marked_a[-1]!=1: return False
    clauses=relation_windows(w)
    if clauses is None: return False
    names=[n for _,_,ls in clauses for _,_,n,_ in ls]
    if not names or len(marked_a)!=max(names)+2: return False
    return all(any(marked_a[n]==p for _,_,n,p in ls) for _,_,ls in clauses)

def parser(w):
    ts=unpack(w)
    if ts is None: return None
    f=[]; i=0
    while i<len(ts):
        if ts[i]!=0: return None
        i+=1; c=[]
        while i<len(ts) and ts[i]!=1:
            if ts[i] not in (2,3):return None
            p=int(ts[i]==2);i+=1; start=i
            while i<len(ts) and ts[i]==4:i+=1
            if i==start or i==len(ts) or ts[i]!=5:return None
            c.append((i-start-1,p));i+=1
        if i==len(ts):return None
        f.append(c);i+=1
    return f

def verifier_parser(w,a):
    f=parser(w)
    if f is None or not a or a[-1]!=1:return False
    if not f:return a==(1,)
    ns=[n for c in f for n,p in c]
    return bool(ns and len(a)==max(ns)+2 and all(any(a[n]==p for n,p in c) for c in f))

def gate_value(v,z,g):
    op,*x=g
    if op=='in':return v[z]
    if op=='const':return x[0]
    if op=='not':return 1-v[x[0]]
    if op=='and':return v[x[0]]&v[x[1]]
    assert op=='or'
    return v[x[0]]|v[x[1]]

def evaluate(gs,assignment):
    v=list(assignment)
    for z,g in enumerate(gs):v[z]=gate_value(v,z,g)
    return tuple(v)

def gate_options(z):
    yield ('in',)
    yield ('const',0);yield ('const',1)
    for i in range(z):yield ('not',i)
    for i in range(z):
        for j in range(z):
            yield ('and',i,j);yield ('or',i,j)

count={'circuits':0,'assignments':0,'forward':0,'wrong_width':0,'mutations':0,'edge_cases':0}
for n in range(1,4):
    for gs in product(*(tuple(gate_options(z)) for z in range(n))):
        for out in range(n):
            f=compile_circuit(gs,out)
            w=bitword(f)
            assert len(w)<=3*(3*n+2)*(3*(n-1)+11)+1
            clauses=relation_windows(w)
            assert clauses is not None
            assert [[(i[2],i[3]) for i in ls] for _,_,ls in clauses]==f
            assert parser(w)==f
            count['circuits']+=1
            for a in product(range(2),repeat=n):
                ma=a+(1,)
                expected=a[out]==1 and all(a[z]==gate_value(a,z,g) for z,g in enumerate(gs))
                assert verifier_relation(w,ma)==expected==verifier_parser(w,ma)
                count['assignments']+=1
                v=evaluate(gs,a)
                assert all(v[z]==gate_value(v,z,g) for z,g in enumerate(gs))
                assert verifier_relation(w,v+(1,))==bool(v[out])
                count['forward']+=1
                assert not verifier_relation(w,ma+(1,))
                assert not verifier_relation(w,ma[:-1])
                count['wrong_width']+=2
# Cross-check malformed input/possible alternate valid syntax against parser.
samples=[
    [],[[]],[[(0,1)]],[[(0,1),(0,0)]],[[(2,1)],[(0,0)]],
    compile_circuit((('in',),('not',0),('and',0,1)),2)]
for f in samples:
    w=bitword(f)
    for wf in (w,(),w[:-1],w+(0,),*(w[:i]+(1-w[i],)+w[i+1:] for i in range(len(w)))):
        for n in range(5):
            for a in product(range(2),repeat=n):
                ma=a+(1,)
                assert verifier_relation(wf,ma)==verifier_parser(wf,ma)
                count['mutations']+=1
for f in ([],[[]],[[ (0,1) ]],[[],[(0,1)]],[[ (3,1),(3,0) ]]):
    w=bitword(f)
    for n in range(5):
        for a in product(range(2),repeat=n):
            assert verifier_relation(w,a+(1,))==verifier_parser(w,a+(1,))
            count['edge_cases']+=1
print(count)
