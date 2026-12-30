"""Actual historical raw Val of charged 2-adic tensor coordinate+error relation."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def valuation(x):
    assert x>0
    return (x & -x).bit_length()-1

def build(w,loss):
    assert 0<=loss<w
    clauses=[]; gates=[]; nv=2*w
    def gate(a,b,f):
        nonlocal nv
        c=nv;nv+=1;gates.append((a,b,c,f))
        for x,y in product((0,1),repeat=2):
            clauses.append([(a,not x),(b,not y),(c,bool(f(x,y)))])
        return c
    xor=lambda a,b:a^b
    AND=lambda a,b:a&b
    OR=lambda a,b:a|b
    carry=nv;nv+=1;clauses.append([(carry,False)])
    for i in range(w):
        z=gate(i,w+i,xor)
        out=gate(z,carry,xor)
        clauses.append([(out,False)])
        carry=gate(gate(i,w+i,AND),gate(z,carry,AND),OR)
    # Overflow deliberately ignored: this is modulus 2^w, not equality.
    for i in range(w-loss):clauses.append([(w+i,False)])
    raw=N.encode_formula(clauses)
    def assignment(x,y):
        assert 0<=x<2**w and 0<=y<2**w
        bits=[(x>>i)&1 for i in range(w)]+[(y>>i)&1 for i in range(w)]+[0]
        for a,b,c,f in gates:
            assert c==len(bits);bits.append(f(bits[a],bits[b]))
        return bits
    return raw,assignment

checks=0; actual_hits=[]; strict_error_hits=[]; max_raw=0
for m in range(1,11):
    r=3;t=m+1;s=m+2;loss=t//2;w=t*s+loss;q=w-loss
    F,assign=build(w,loss);max_raw=max(max_raw,len(F))
    X=abs(5**m-5**r)
    if X:assert valuation(X)==2+valuation(abs(m-r))
    x=pow(X,t,1<<w);y=(-x)%(1<<w)
    for yy in (y,0,y^1,y^(1<<(w-1))):
        W=assign(x,yy)
        ok=N.raw_verify(F,W)
        expected=((x+yy)%(1<<w)==0 and yy%(1<<q)==0)
        assert ok==expected
        checks+=1
        bad=W[:];bad[-1]^=1
        assert not N.raw_verify(F,bad);checks+=1
    if N.raw_verify(F,assign(x,y)):
        actual_hits.append(m)
        assert X==0 or valuation(X)*t>=q
        if y:strict_error_hits.append(m)
assert actual_hits==[1,3] and strict_error_hits==[1]
print('native charged modular sum/guard checks',checks,'max raw bits',max_raw,
      'actual binomial tensor hits',actual_hits,'nonzero-error cancellation hits',strict_error_hits)
# Independent small integer arithmetic controls of the general precision lemma.
count=0
for p in (2,3,5):
    for x in range(1,41):
        v=0;z=x
        while z%p==0:v+=1;z//=p
        for t,q in product(range(1,5),range(1,8)):
            e=(-pow(x,t,p**q))%(p**q)
            if e%(p**q)==0:assert q<=t*v
            count+=1
print('exact elementary local valuation tests',count)
