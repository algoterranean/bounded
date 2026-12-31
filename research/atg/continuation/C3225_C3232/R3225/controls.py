from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
from outer import N,mark,unmark,val
sys.path.insert(0,str(R/'C3137_C3144/Z3139'))
from st_tensor import parse_raw

# Ordinary deliberately weak, complete sound CR verifier: exact exhaustive
# table of a falsified clause index for each Boolean assignment (not EF).
def setup(F):
    f=unmark(F)
    if f is None:raise ValueError("unmarked")
    n,C=parse_raw(f)
    return n,C,max(1,(len(C)-1).bit_length())
def flen(F):
    n,C,b=setup(F)
    return (1<<n)*b+1
def check(F,p):
    try:n,C,b=setup(F)
    except ValueError:return False
    a=unmark(p)
    # The exponential integer is represented in O(n) bits, not an
    # exponential word; reject nonconforming sizes before enumerating.
    if a is None or len(a)!=(1<<n)*b:return False
    for m,w in enumerate(product((0,1),repeat=n)):
        i=sum(a[m*b+j]<<j for j in range(b))
        if i>=len(C) or any(w[v]==t for v,t in C[i]):return False
    return True
def produce(F):
    n,C,b=setup(F);out=[]
    for w in product((0,1),repeat=n):
        i=next((i for i,c in enumerate(C)if not any(w[v]==t for v,t in c)),None)
        if i is None:return None
        out += [(i>>j)&1 for j in range(b)]
    return mark(out)
def Fwidth(n):
    return mark(N.encode_formula([[(0,True)],[(0,False)]]+[
        [(i,True),(i,False)] for i in range(1,n)]))
checked=rows=mut=0
for n in range(1,11):
    F=Fwidth(n);p=produce(F);assert p is not None and check(F,p)
    assert len(p)==flen(F) and all(not val(F,mark(w))for w in product((0,1),repeat=n))
    assert not check(F,p[:-1]);bad=bytearray(p);bad[0]^=1;assert not check(F,bad)
    checked+=1;rows+=1<<n;mut+=2
sat=mark(N.encode_formula([[(0,True)]]))
assert produce(sat) is None and not check(sat,mark([0,0])) and val(sat,mark([1]))
# Two explicit families and a polynomially recognizable infinite even mask.
# Fwidth(n) proof length >n^k eventually, Fwidth(floor(log2(n))) length
# polynomial in n; pad raw syntax through actual unary variable indices.
masktests=0
for n in range(2,151):
    f1=Fwidth(n.bit_length()-1 if n%2==0 else n)
    f2=Fwidth(n if n%2==0 else n.bit_length()-1)
    if n%2==0:
        assert flen(f1)<=n**3
        for k in (1,2,3,4):
            if n>=64:assert flen(f2)>n**k
    else:assert flen(f2)<=n**3
    masktests+=1
print("actual exhaustive CR proof words",checked,"actual false assignments",rows,"malformed/false proof rejects",mut+1)
print("actual visible-stream width/length mask controls",masktests,"fixed systems weak exhaustive only")
