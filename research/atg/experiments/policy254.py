from random import Random
from itertools import product
rng=Random(254)
def raw(cs):
    return ''.join('000'+''.join(('010' if v else '011')+'100'*i+'101' for i,v in c)+'001' for c in cs)
def parse(s,p):
    if len(s)%3: return None
    ts=[s[i:i+3] for i in range(0,len(s),3)]
    cs=[]; q=0; m=0
    while q<len(ts):
        if ts[q]!='000': return None
        q+=1;c=[];pos=0
        while q<len(ts) and ts[q]!='001':
            if ts[q] not in ('010','011'): return None
            a=ts[q]=='010'; q+=1;pos+=a
            if pos>1: return None
            i=0
            while q<len(ts) and ts[q]=='100': i+=1;q+=1
            if not (1<=i<=p) or q==len(ts) or ts[q]!='101': return None
            q+=1;m=max(m,i);c.append((i,a))
        if q==len(ts): return None
        q+=1;cs.append(c)
    return cs,m
def valid(cs,x): return all(any(bool(x[i-1])==b for i,b in c) for c in cs)
def union(cs,p):
    x=[0]*p
    for steps in range(p+1):
        bad=next((c for c in cs if not valid([c],x)),None)
        if bad is None:return x
        positives=[i for i,b in bad if b]
        if not positives:return None
        assert len(positives)==1 and not x[positives[0]-1]
        x[positives[0]-1]=1
    raise AssertionError('bound')
for p in range(1,8):
    for _ in range(600):
        cs=[]
        for j in range(rng.randrange(12)):
            c=[(rng.randrange(1,p+1),False) for i in range(rng.randrange(5))]
            if rng.randrange(2):c.append((rng.randrange(1,p+1),True))
            cs.append(c)
        assert parse(raw(cs),p)[0]==cs
        result=union(cs,p)
        assert (result is not None)==any(valid(cs,x) for x in product((0,1),repeat=p))
        if result is not None:assert valid(cs,result)
        assert parse(raw([[(1,True),(1,True)]]),p) is None
    high=[[(p,True)]]
    outputs=[x for x in product((0,1),repeat=p) if valid(high,x)]
    assert len(outputs)==2**(p-1)
    f0=[[(1,False)],[(p,True),(p,False)]]
    f1=[[(1,True)],[(p,True),(p,False)]]
    assert valid(f0,[0]*p) and valid(f1,[1]+[0]*(p-1))
    assert union(f0+f1,p) is None
print('A254: 4200 raw Horn/learning tests; 7 all-output and shared-anchor cases')
