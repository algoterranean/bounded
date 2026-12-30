"""Independent small exhaustive fixtures: set resolution and packed references."""
from itertools import product
def mask(S):return sum(1<<j for j in S)
def bits(m):return {j for j in range(m.bit_length()) if (m>>j)&1}
def expected(a,b,p):return bits(a)-{p}|(bits(b)-{p^1})
def formed(a,b,c,p):
    return ((a>>p)&1) and ((b>>(p^1))&1) and all(
        ((c>>j)&1)==bool((j!=p and (a>>j)&1) or (j!=p^1 and (b>>j)&1))
        for j in range(a.bit_length()+b.bit_length()+c.bit_length()))
def packed(s,rows,r,i):
    w=s.bit_length(); B=1<<w
    field=lambda x,j:(x//B**j)%B
    x,y=field(r,1),field(r,2)
    if not(i<=w and x<i and y<i):return False
    row=lambda j:rows//B**(4*j)%B**4
    return formed(field(row(x),0),field(row(y),0),field(r,0),field(r,3))
n=0
for a,b,c,p in product(range(16),range(16),range(16),range(4)):
    x=bool(formed(a,b,c,p));y=p in bits(a) and p^1 in bits(b) and bits(c)==expected(a,b,p)
    assert x==y
    n+=1
print(n,"literal set comparisons")
s=255;B=1<<s.bit_length()
for a,b,p in product(range(16),range(16),range(4)):
    prefix=a+b*B**4
    c=mask(expected(a,b,p))
    r=c+B**2+p*B**3
    assert bool(packed(s,prefix,r,2))==bool(formed(a,b,c,p))
    assert not packed(s,prefix,r+B,1)
print(16*16*4,"packed prior-row pairs, plus rejected future refs")
