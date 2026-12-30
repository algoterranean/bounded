"""Exact independent quadratic-signature tensor span and Boolean Möbius controls."""
import itertools
def rank(values):
    p={}
    for a in values:
        while a:
            j=a.bit_length()-1
            if j in p:a^=p[j]
            else:p[j]=a;break
    return len(p)
def tens(a,b,w):
    z=0
    while a:
        low=a&-a;a^=low;z^=b<<((low.bit_length()-1)*w)
    return z
r=3;L=1<<r
def aug(x):
    f=sum(int(bool(x&1) and bool(x>>(j+1)&1))<<j for j in range(r))
    return 1|sum(((f&m).bit_count()%2)<<m for m in range(1,L))
base=[aug(x) for x in range(1<<(r+1))]
for t in (1,2,3):
    m=(r+1)*t;table=[]
    for x in range(1<<m):
        a=1
        for j in range(t):a=tens(a,base[(x>>(j*(r+1)))&15],L)
        table.append(a)
    coeff=table.copy()
    for j in range(m):
        for x in range(1<<m):
            if x>>j&1:coeff[x]^=coeff[x^(1<<j)]
    # exact Möbius transform is involutive over F2.
    rev=coeff.copy()
    for j in range(m):
        for x in range(1<<m):
            if x>>j&1:rev[x]^=rev[x^(1<<j)]
    assert rev==table
    q=rank(table);c=rank(coeff);d=rank(coeff[1:]);h=rank([v^table[0] for v in table])
    assert q==c==(r+1)**t and d==h==q-1
    print('copies',t,'actual labels',len(table),'physical tensor width',L**t,'aug rank',q,'affine dim',d,'Möbius exact')
