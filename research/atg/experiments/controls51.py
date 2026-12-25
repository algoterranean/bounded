"""Local diagnostics from the Cycle 51–56 reports. Run with Python 3.10+."""
# R51
from itertools import product
count=0
for a,b,c,d in product(range(4),repeat=4):
    # G has two copies of each basis column. Neighbors form a cycle.
    columns=[1,1,2,2]
    for i in range(4):
        j=next(k for k in range(4)
               if columns[k]!=columns[i] and k!=(i+1)%4)
        def residual(k,y):
            return ((a,b,c,d)[k] ^ (3*((y>>((k+1)%4))&1))
                    ^ (columns[k]*((y>>k)&1)))
        y=next(y for y in (0,1<<i) if residual(i,y)&columns[i])
        assert any(len({0,residual(i,z),residual(j,z)})==3
                   for z in (y,y^(1<<j)))
        count+=1
print("R51 cyclic",count)

# A51
from itertools import product
lits=(-3,-2,-1,1,2,3)
clauses=[t for k in (1,2) for t in product(lits,repeat=k)]
count=0
for F in product(clauses,repeat=2):
    H={i for i in (1,2) if all(any(abs(v)==i for v in row) for row in F)}
    keys=[]
    pure=set()
    for j,row in enumerate(F):
        h=frozenset(v for v in row if abs(v) in H)
        lo=set(row)-h
        if lo:
            keys.extend((j,v,h) for v in lo)
        else:
            pure.add(h)
    for b in product((0,1),repeat=3):
        def hit(t):return any(b[abs(v)-1]==(v>0) for v in t)
        decoded=all(hit(h) or any(hit((v,)) for i,v,_ in keys if i==j)
                    for j,_,h in keys) and all(map(hit,pure))
        assert decoded==all(map(hit,F))
        count+=1
print(count)

# X51
for g in range(77,100000):
    t=(3*g)%8
    assert 0<=t<=7 and 11*t<=g and (g-11*t)%8==0
print(100000-77)

# X52
from itertools import product
count=0
for a,b in product(range(128),repeat=2):
    success=0
    fourier=[0]*4
    for x in range(64):
        u=((a&(x+64)).bit_count()%2)^int((x&7).bit_count()>=2)
        v=((b&(x+64)).bit_count()%2)^int((x>>3).bit_count()>=2)
        success+=int(not (u or v))
        fourier[0]+=1
        fourier[1]+=(-1)**u
        fourier[2]+=(-1)**v
        fourier[3]+=(-1)**(u^v)
    assert 4*success==sum(fourier)
    count+=1
print(count)

# X53
from math import isqrt
cases=0
for j in (1,2,4,8,16):
    b=1+isqrt(j-1)
    for left in range(1,j+1):
        for size in range(j,2*j):
            z=j
            right=left+size-1
            assert left<=z<=right and z-left<j
            for start in range(left,right+1):
                for length in range(1,right-start+2):
                    step=(1<<(length.bit_length()-1)) if length<=b else b
                    p=((start+step-1)//step)*step
                    assert start<=p<start+length and z-2*j<=p<=z+2*j
                    cases+=1
print(cases)

# E53
from itertools import product
total=0
for B in range(1,5):
    for v in product(range(3),repeat=B):
        u=max(range(3),key=v.count)
        w=tuple((x-u)%3 for x in v)
        assert w.count(0)==max(map(w.count,range(3)))
        for t in product(range(3),repeat=B):
            if t.count(0)==max(map(t.count,range(3))):
                assert v.count(u)-v.count(0)<=2*sum(a!=b for a,b in zip(v,t))
                total+=1
print(total)

# Z53
from math import comb
total=0
for p in (2,3,5,7):
    for a in range(1,5):
        for t in range(101):
            digits=[comb(t,p**i)%p for i in range(a)]
            assert sum(v*p**i for i,v in enumerate(digits))==t%(p**a)
            for s in range(min(p**a,60)):
                flag=1
                for i,y in enumerate(digits):
                    flag=flag*(1-pow(y-(s//p**i)%p,p-1,p))%p
                assert flag==int(t%(p**a)==s)
                total+=1
print(total)

# E54
from itertools import permutations
count=0
for target in permutations(range(8)):
    a=list(range(8))
    for j in range(3):
        a=[i for bit in (0,1) for i in a if (target[i]>>j)&1==bit]
    assert [target[i] for i in a]==list(range(8))
    count+=1
print(count)

# X54
from itertools import product
from math import isqrt
import re
literal = re.compile(r'[+-]s+;')
def code(F):
    return ''.join('('+''.join(('+' if z>0 else '-')+'s'*abs(z)+';' for z in row)+')' for row in F)
def signed(F):
    return frozenset(frozenset(row) for row in F)
def recover(F,b):
    s=code(F)
    keep=set()
    stream=''
    for start in range(0,len(s),b):
        t=s[start:start+b]
        keep.update(re.findall(r'\([^()]*\)',t))
        t=re.sub(r'\([^()]*\)','',t)
        # Split around each delimiter, retaining delimiter order.
        for f in re.split(r'([()])', t):
            z=list(literal.finditer(f))
            if not z:
                stream+=f
                continue
            c=isqrt(b-1)+1
            support=set()
            for m in z:
                run=range(m.start()+1,m.end()-1)
                if len(run)<=c or any(i%c==0 for i in run):
                    support.add(m.group())
            stream+=f[:z[0].start()]+''.join(sorted(support))+f[z[-1].end():]
    stream+=''.join(sorted(keep))
    rows=re.findall(r'\([^()]*\)',stream)
    assert ''.join(rows)==stream
    return signed([[(1 if m[0]=='+' else -1)*(len(m)-2) for m in literal.findall(row)] for row in rows])
clauses=[c for k in range(3) for c in product((-3,-2,-1,1,2,3), repeat=k)]
total=0
for k in range(3):
    for F in product(clauses, repeat=k):
        for b in range(1,15):
            assert recover(F,b)==signed(F)
            total+=1
print(total)

# X55
from itertools import product
count=0
m=5
for E in product(range(m), repeat=3):
    for Y in product(range(2), repeat=m):
        for z in product(range(2), repeat=len(E)):
            target=tuple(z[E.index(i)] if i in E else Y[i] for i in range(m))
            guess=tuple(target[j] for j in E)
            got=tuple(guess[E.index(i)] if i in E else Y[i] for i in range(m))
            assert got==target
            count+=1
print(count)

# G56: arbitrary orders, fixed truth tables, disjoint corrected batches.
from itertools import permutations
cases=0
for target in product((0,1),repeat=6):
    for order in permutations(range(6)):
        guesses=[0]*6
        known=[]
        for t in range(3):
            bad=[i for i in order if guesses[i]!=target[i]]
            if len(bad)<2:
                break
            for i in bad[:2]:
                guesses[i]^=1
                known.append((i,guesses[i]))
        assert len({i for i,y in known})==len(known)
        assert all(target[i]==y for i,y in known)
        assert len(known)>=6 or sum(a!=b for a,b in zip(guesses,target))<2
        cases+=1
print("correction",cases)
