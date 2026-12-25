"""Finite dictionary equivalence and structural pathwidth sanity checks."""
from itertools import product,combinations
import random

def check(records,d,slots):
    # slots are active sorted entries only; unused slots uniquely fixed dummy.
    if len(slots)>d or any(a[0]>=b[0] for a,b in zip(slots,slots[1:])):return False
    seen=[False]*len(slots)
    for key,pay in records:
        hits=[j for j,(k,p) in enumerate(slots) if k==key]
        if len(hits)!=1:return False
        j=hits[0];seen[j]=True
        if slots[j][1]!=pay:return False
    return all(seen)

def brute(records,d,K,r,P):
    keys=list(product(range(K),repeat=r))
    ans=0
    for s in range(min(d,len(keys))+1):
        for kk in combinations(keys,s):
            for pp in product(range(P),repeat=s):
                ans+=check(records,d,list(zip(kk,pp)))
    return ans

def expected(records,d):
    tab={}
    for k,p in records:
        if k in tab and tab[k]!=p:return 0,None
        tab[k]=p
    if len(tab)>d:return 0,None
    return 1,sorted(tab.items())
num=0
for r in (0,1):
  opts=list(product(list(product(range(2),repeat=r)),range(2)))
  for m in range(1,5):
    for recs in product(opts,repeat=m):
      for d in range(1,m+1):
        want,slots=expected(recs,d)
        assert brute(recs,d,2,r,2)==want
        if want:assert check(recs,d,slots)
        num+=1
rnd=random.Random(508)
for _ in range(500):
  K=rnd.randrange(1,8);r=rnd.randrange(0,4);m=rnd.randrange(1,25);d=rnd.randrange(1,m+1)
  rs=[(tuple(rnd.randrange(K) for _ in range(r)),rnd.randrange(K)) for _ in range(m)]
  if rnd.randrange(2):
    tab={};rs=[(k,tab.setdefault(k,p)) for k,p in rs]
  want,slots=expected(rs,d)
  if want:
    assert check(rs,d,slots)
    assert not check(rs,d,slots[:-1])
  # Independent symbol split: coverage/agreement checked separately.
  a,b=rs[:m//2],rs[m//2:]
  for seq in (a,b):
    if seq:
      w,s=expected(seq,len(seq))
      if w:assert check(seq,len(seq),s)

# Literal high-level path decomposition retaining d slots and witness frontier.
def graph(m,d,r):
    factors=[];bags=[]
    D=[tuple(('D',j,x) for x in range(r+2)) for j in range(d)] # key,payload,active
    perm=set().union(*map(set,D))
    W=[('W',0,j) for j in range(d)]
    bags.append(perm|set(W))
    for j in range(d-1):factors.append(set(D[j]+D[j+1]))
    rec_payload=[]
    for i in range(m):
        rec=tuple(('R',i,x) for x in range(r+1));rec_payload.append(rec[-1])
        cover=('C',i,0)
        for j in range(d):
            match=('M',i,j);cw=('C',i,j+1);nw=('W',i+1,j)
            bag=perm|set(rec)|set(W)|{cover,match,cw,nw}
            bags.append(bag)
            factors.extend((set(rec[:-1]+D[j][:-2]+(D[j][-1],match)),
                            {rec[-1],D[j][-2],match},
                            {cover,match,cw},{W[j],match,nw}))
            W[j]=nw;cover=cw
    bags.append(perm|set(W))
    for j in range(d):factors.append({D[j][-1],W[j]})
    for f in factors:assert any(f<=b for b in bags)
    names=set.union(*bags)
    for x in names:
        loc=[i for i,b in enumerate(bags) if x in b]
        assert loc==list(range(loc[0],loc[-1]+1))
    edges={frozenset((a,b)) for f in factors for a,b in combinations(f,2)}
    assert all(frozenset((p,D[j][-2])) in edges for p in rec_payload for j in range(d))
    assert max(map(len,bags))<=d*(r+3)+(r+1)+4
for m in range(1,10):
    for d in range(1,m+1):
        for r in range(4):graph(m,d,r)
print(f'L508 dictionary controls {num} exhaustive capacity/count cases, 500 random lists, 180 exact streamed decompositions and payload bicliques')
