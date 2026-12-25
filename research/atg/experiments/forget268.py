"""Finite field-weight DP controls only."""
from itertools import product
L=((0,0),(0,1),(1,0))
def count(n, fixed, queries, deadlines, mode):
    masks=tuple(tuple(j for j,v in enumerate(L) if all(v[b]==u for (i,b),u in fixed.items() if i==f)) for f in range(n))
    if any(not m for m in masks): return 0,0
    layer={(0,masks):1}; maxw=1
    for t,(f,b) in enumerate(queries,1):
      nxt={}
      for (state,ms),wt in layer.items():
       assert ms[f] is not None
       for val in (0,1):
        mask=tuple(i for i in ms[f] if L[i][b]==val)
        if not mask:continue
        curr=list(ms);curr[f]=mask
        # deterministic state: parity or pair equality (two-step pair).
        if mode=='parity': s=state^val
        elif t%2:s=2*state+val
        else:s=int(state//2 or state%2!=val)
        mult=wt
        for j,tf in enumerate(deadlines):
         if tf==t:
          mult*=len(curr[j]);curr[j]=None
        key=(s,tuple(curr));nxt[key]=nxt.get(key,0)+mult
      layer=nxt;maxw=max(maxw,len(layer))
    return sum(v for (s,ms),v in layer.items() if s==0),maxw

checks=0
for n in range(2,7,2):
 for mode in ('parity','eq'):
  qs=[(i,1) for i in range(n)] if mode=='parity' else [(x,1) for i in range(n//2) for x in (i,i+n//2)]
  deadlines=[max(t for t,(f,b) in enumerate(qs,1) if f==i) for i in range(n)]
  for j in range(1+2*n):
   for prefix in product((0,1),repeat=min(j,4)):
    fixed={(i//2,i%2):b for i,b in enumerate(prefix)}
    expect=0
    for src in product(L,repeat=n):
     if any(src[i][b]!=v for (i,b),v in fixed.items()):continue
     bits=[src[f][b] for f,b in qs]
     expect+= (sum(bits)%2==0 if mode=='parity' else all(bits[i]==bits[i+1] for i in range(0,n,2)))
    observed,w=count(n,fixed,qs,deadlines,mode)
    assert observed==expect,(n,mode,fixed,observed,expect)
    assert w<=4
    checks+=1
print('G268 forgetful-field controls',checks)
