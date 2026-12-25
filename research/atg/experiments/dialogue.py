"""PI-25 to PI-27. Local controls, not the full asymptotic compiler."""
from itertools import product
from math import isqrt
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V,table,run

def record(F,a):
    n=len(F)
    t=1
    while t*t<n:
        t*=2
    tokens=[F[j:j+3] for j in range(0,n,3)]
    clauses,mx=parse(F)
    named={abs(i) for C in clauses for i in C}
    out=[i if i in named and a[i-1]=='1' else 0 for i in range(1,t+1)]
    for j in range(1,t+1):
        k=j*t-1
        size=0
        if k<len(tokens) and tokens[k]=='100':
            lo=hi=k
            while tokens[lo-1]=='100':
                lo-=1
            while tokens[hi+1]=='100':
                hi+=1
            size=hi-lo+1
        out.append(size if size>t and a[size-1]=='1' else 0)
    assert len(out)==2*t
    b=''.join('1' if i in out else '0' for i in range(1,mx+1))
    assert V(F,b)==V(F,a)
    assert all((a[i-1]==b[i-1]) if i in named else b[i-1]=='0' for i in range(1,mx+1))
    return sum(i>t for i in out)

def timing():
    # Trie h=4 has only one satisfiable input, the empty conjunction.
    calls=0
    for layers in product((0,1),repeat=2):
        q=1+2*(2**5-1)
        def step(s,i,x,y):
            if not s:
                return (1,x,y,2,1,1,0)
            if i==3:
                return (q if s==1 else q+1,x,y,1,1,1,0)
            node,pt=divmod(s-1,2)
            depth=(node+1).bit_length()-1
            if depth>=4 or i==0:
                return (q+1,x,y,1,1,1,0)
            if depth in (0,2):
                pt^=layers[depth//2]
            return (1+2*(2*node+i)+pt,x,y,2,1,1,0)
        e=table(q,step)
        assert run(e,'')==(True,'',2)
        for n in range(1,7):
            for bits in product('01',repeat=n):
                assert run(e,''.join(bits))==(False,'',min(n,4)+2)
                s=1
                for bit in bits[:3]:
                    s=step(s,int(bit)+1,0,0)[0]
                if n>=3:
                    assert (s-1)%2==layers[0]^layers[1]
                calls+=1
    return calls

def schedule():
    times=[2,5,26,677]
    for n in range(4097):
        assert sum(isqrt(n)<v<=n+1 for v in times)<=1
    return len(times)

def relevance():
    # Relevance by tests of weight <=2d, on every depth-2 tree on six variables.
    count=0
    for i,j,k in product(range(6),repeat=3):
        for leaves in product((0,1),repeat=4):
            def value(x):
                bit=(x>>i)&1
                return leaves[2*bit+((x>>(j if bit else k))&1)]
            def support(weights):
                return {v for v in range(6) for x in weights if value(x)!=value(x^(1<<v))}
            assert support(range(64))==support([x for x in range(64) if x.bit_count()<=4])
            count+=1
    return count

def route():
    tests=0
    L=4
    for d0,d1 in product(range(L),repeat=2):
        shifts=next(sh for sh in product(range(L),repeat=2) if all(
            (i+sh[0])%L!=d0 or (i+sh[1])%L!=d1 for i in range(L)))
        for base in range(1<<(2*L)):
            for target in range(1<<L):
                out=base
                for i in range(L):
                    a=(i+shifts[0])%L
                    b=(i+shifts[1])%L+L
                    if ((out>>a)^(out>>b)^(target>>i))&1:
                        out^=1<<(b if a==d0 else a)
                assert ((base^out)&((1<<d0)|(1<<(L+d1))))==0
                for i in range(L):
                    a=(i+shifts[0])%L
                    b=(i+shifts[1])%L+L
                    assert ((out>>a)^(out>>b)^(target>>i))&1==0
                tests+=1
    return tests

cases=large=0
for length in range(4):
    for C in product((-3,-2,-1,1,2,3),repeat=length):
        F=cnf([C])
        for bits in product('01',repeat=parse(F)[1]):
            record(F,''.join(bits))
            cases+=1
for i in (8,9,13,16,17,32,33,65,129,257,513,1025):
    for pad in range(40):
        F=cnf([[1,-1]]*pad+[[i]])
        large+=record(F,'0'*(i-1)+'1')
        cases+=1
assert large>0
print(json.dumps(dict(records=cases,large_fields=large,native_nonempty=timing(),
    scheduled_layers=schedule(),trees=relevance(),shift_cases=route()),indent=2))
