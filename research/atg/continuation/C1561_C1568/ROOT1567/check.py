from itertools import product
from random import Random
R=Random(1567)

def mm(A,B,q):
    return [[sum(a*b for a,b in zip(row,col))%q for col in zip(*B)] for row in A]
def mv(A,x,q):
    return tuple(sum(a*b for a,b in zip(row,x))%q for row in A)
def ident(m): return [[int(i==j) for j in range(m)] for i in range(m)]
def random_unimod(m,q):
    C=ident(m); K=ident(m)
    for _ in range(10):
        if m<2:break
        i,j=R.sample(range(m),2); a=R.randrange(q)
        E=ident(m); E[i][j]=a
        Ei=ident(m); Ei[i][j]=(-a)%q
        C=mm(E,C,q); K=mm(K,Ei,q)
    assert mm(C,K,q)==ident(m) and mm(K,C,q)==ident(m)
    return C,K

smith=points=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    q=p**h
    for m in range(1,5):
        for _ in range(30):
            rows=R.randrange(1,5); t=R.randrange(min(m,rows)+1)
            ss=sorted(R.randrange(h) for i in range(t))
            D=[[p**ss[i] if i==j and i<t else 0 for j in range(m)] for i in range(rows)]
            U,Ui=random_unimod(rows,q); C,Ci=random_unimod(m,q)
            A=mm(mm(U,D,q),Ci,q)
            z=tuple(R.randrange(q) for _ in range(m))
            rhs=mv(D,z,q) if R.randrange(3)!=0 else tuple(R.randrange(q) for _ in range(rows))
            b=mv(U,rhs,q)
            sols=[x for x in product(range(q),repeat=m) if mv(A,x,q)==b]
            consistent=all(rhs[i]%p**ss[i]==0 for i in range(t)) and all(v==0 for v in rhs[t:])
            if consistent:
                parts=[tuple((rhs[i]//p**ss[i]+j*p**(h-ss[i]))%q for j in range(p**ss[i])) for i in range(t)]
                parts.extend([tuple(range(q)) for i in range(m-t)])
                decoded={mv(C,y,q) for y in product(*parts)}
                assert len(decoded)==p**(h*(m-t)+sum(ss))
                assert decoded==set(sols)
                points+=len(decoded)
            else: assert not sols
            smith+=1

# Actual Tseitin clause verification for deterministic functional extension.
# Each gate has 2 inputs and defines a fresh output via the full local truth table.
# This uses standard Boolean clauses, independent of the generator evaluation.
def gate(op,a,b):
    return (a&b) if op==0 else ((a^b) if op==1 else (a|b))
def clauses_for(op,i,j,l):
    out=[]
    for a,b,c in product((0,1),repeat=3):
        if c!=gate(op,a,b):out.append(tuple(v+1 if x==0 else -(v+1) for v,x in [(i,a),(j,b),(l,c)]))
    return out
def val(clauses,v):
    return all(any(v[abs(j)-1]==(1 if j>0 else 0) for j in clause) for clause in clauses)
gates_checked=extension=positive=negative=0
for n in range(2,7):
    for _ in range(25):
        r=R.randrange(0,3); d=n+r
        gates=[]; cls=[]
        for l in range(d,d+R.randrange(20,81)):
            i,j=R.sample(range(l),2); op=R.randrange(3)
            gates.append((op,i,j,l)); cls+=clauses_for(op,i,j,l)
            for a,b,c in product((0,1),repeat=3):
                bits=[0]*(l+1);bits[i]=a;bits[j]=b;bits[l]=c
                assert val(clauses_for(op,i,j,l),bits)==(gate(op,a,b)==c)
                gates_checked+=1
        size=gates[-1][-1]+1
        # a final acyclic circuit may be constrained arbitrarily on gate variables.
        checks=[(R.randrange(size),R.randrange(2)) for _ in range(3)]
        if R.randrange(4)==0: checks.extend([(0,0),(0,1)])
        cls.extend([(i+1 if b else -(i+1),) for i,b in checks])
        count=0
        for seed in product((0,1),repeat=d):
            v=list(seed)
            for op,i,j,l in gates:
                assert len(v)==l
                v.append(gate(op,v[i],v[j]))
            assert val(cls,v)==all(v[i]==b for i,b in checks)
            count+=val(cls,v)
            extension+=1
        assert len(gates)>r
        if count:positive+=1
        else:negative+=1

budgets=0
for n in [1,2,4,8,20,50]:
  d=64*(n+2)**2
  for L in [0,1,2,17,256,4096,65536]:
    N=L+n+(d+1).bit_length()+2
    M=2**(2*(n+1))*(L+2)**3
    # exact integer checking, no floating log approximations
    assert (M+1)**4 <= (L+2)**(d//2)
    assert 16*N**5 <= (L+2)**(d//2)
    assert 16*N**5*(M+1)**4 <= (L+2)**d
    budgets+=1
print('Smith charts',smith,'enumerated lifts',points,'gate local controls',gates_checked,
      'functional extension seeds',extension,'SAT cases',positive,'UNSAT cases',negative,'exact clock bounds',budgets)
