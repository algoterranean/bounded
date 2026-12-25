"""Exhaustive v1 checks for PI-42 and PI-45. Small instances only."""
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import V, cnf, parse

def bits(n):
    return product((0,1),repeat=n)

def forbid(ids,row):
    return [-v if b else v for v,b in zip(ids,row)]

def gate(g,x,y,b):
    return [[g,*forbid([x,y],(i,j))] for i,j in bits(2) if i^j!=b]

def string(row):
    return ''.join(map(str,row))

def sums(u):
    p=[0]
    for b in u:
        p.append(p[-1]^b)
    return tuple(p)

def separate(k,u):
    clauses=[]
    for j in range(2):
        g=1 if not j else -1
        x=2+(k+1)*j
        clauses.append([g,-x])
        for i,b in enumerate(u[j*k:(j+1)*k]):
            clauses.extend(gate(g,x+i,x+i+1,b))
        clauses.extend([[-g,-x+i] for i in range(0,-k-1,-1)])
    return cnf(clauses)

def solutions(f):
    clauses,m=parse(f)
    for row in bits(m):
        if all(any(row[abs(i)-1]==(i>0) for i in c) for c in clauses):
            assert V(f,string(row))
            yield row

def shared(r,u):
    # For small r the one even-parity check defines a distance-two code.
    clauses=[forbid(list(range(1,r+1)),row) for row in bits(r) if sum(row)%2]
    clauses.append([-(r+1)])
    for i in range(r):
        for j in range(2):
            clauses.extend(gate((i+1)*(1-2*j),r+i+1,r+i+2,u[2*i+j]))
    return cnf(clauses)

a=b=c=d=0
for k in range(1,4):
    lengths=set()
    for u in bits(2*k):
        f=separate(k,u)
        lengths.add(len(f))
        zero=(0,)*(k+1)
        assert set(solutions(f))=={(0,)+sums(u[:k])+zero,(1,)+zero+sums(u[k:])}
        a+=1
    assert len(lengths)==1
for r in (2,3,4):
    code=[z for z in bits(r) if sum(z)%2==0]
    sizes=set()
    for u in bits(2*r):
        f=shared(r,u)
        sizes.add(len(f))
        fields={z:sums(u[2*i+j] for i,j in enumerate(z)) for z in code}
        assert set(solutions(f))=={z+p for z,p in fields.items()}
        b+=1
        for planted in code:
            for z in code:
                diff=[i for i in range(r) if z[i]!=planted[i]]
                assert (not diff) or len(diff)>=2
                for i in diff:
                    v=list(u)
                    v[2*i+z[i]]^=1
                    def path(y):
                        return sums(v[2*h+j] for h,j in enumerate(y))
                    assert path(planted)==fields[planted] and path(z)[-1]!=fields[z][-1]
                    c+=1
    assert len(sizes)==1
for k in range(1,6):
    for u in bits(k):
        for v in bits(k):
            assert sums(a^b for a,b in zip(u,v))[-1]^sums(v)[-1]==sums(u)[-1]
            d+=1
for gap in range(77,4097):
    j=next(j for j in range(8) if (gap-11*j)%8==0)
    assert gap>=11*j and gap==11*j+8*((gap-11*j)//8)
print('choice controls',a,b,c,d,4097-77)
