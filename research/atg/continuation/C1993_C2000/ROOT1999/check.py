"""Finite schematic relative program stage search and clock bounds."""
from itertools import product
lits=(-2,-1,1,2)
clauses=[()]+[(i,) for i in lits]+[(i,j) for i in lits for j in lits if i<j]
forms=[()] + [(c,) for c in clauses]+[(c,d) for c in clauses for d in clauses]
words=list(product((0,1),repeat=2))
def val(f,w):return all(any(w[abs(x)-1]==(x>0) for x in c) for c in f)
def proof(f):return tuple(not val(f,w) for w in words)
def check(f,r):
    if r is None:return False
    t,z=r
    return val(f,z) if t=='+' else z==proof(f) and all(z)
def program(i,p,f):
    if 1<=i<=4:return ('+',words[i-1]),i+len(p)+len(f)
    if i==5:return ('-',proof(f)),20+len(p)+len(f)
    return None,1
def stage(p,f):
    for s in range(1,1000):
        for i in range(s+1):
            out,t=program(i,p,f)
            if t<=s and check(f,out):return s,out
    raise AssertionError
counts=[0,0]
for f in forms:
    for plen in (1,8,23):
        s,out=stage(tuple([0]*plen),f)
        assert check(f,out)
        assert (out[0]=='+')==any(val(f,w) for w in words)
        assert s<=20+plen+len(f)
        counts[out[0]=='-']+=1
clock=0
# Check explicit bounds for finite seed thresholds relative to fixed external exponent.
for N in (32,64,128,256,512,1024):
    a=(N+2).bit_length()+2
    for n in (0,1,3,15,64,200,1024):
        for k in range(1,12):
            assert N+n+2 <= (n+2)**a
            if a*k<=N:
                assert (N+n+2)**k <= (n+2)**N
                clock+=1
print(dict(positive_stages=counts[0],negative_stages=counts[1],clock_checks=clock))
