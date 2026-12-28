"""Reconstruction of finite algebraic/rank and raw-validation controls."""
from itertools import product
from pathlib import Path
import sys, random, math
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import raw_verify, encode_formula
R=random.Random(1244)
def span(rows):
    S={0}
    for row in rows:S|={x^row for x in S}
    return S
def lin(rows,x):return sum(((r&x).bit_count()%2)<<j for j,r in enumerate(rows))
def lift(rows,t):
    x=0
    for j,r in enumerate(rows):
        if t>>j&1:x^=r
    return x
def bits(x,n):return tuple((x>>i)&1 for i in range(n))
def unit_formula(w):return encode_formula([((j,bool(b)),) for j,b in enumerate(w)])
rankchecks=validchecks=0
for ell in range(2,11):
  for k in range(1,min(ell,5)+1):
    for _ in range(10):
      A=[]
      while len(A)<k:
        x=R.randrange(1<<ell)
        if x not in span(A):A.append(x)
      m=min(ell,k+1)
      while True:
        h=[R.randrange(1<<ell) for _ in range(m)]
        if len({lin(h,s) for s in span(A)})==1<<k:break
      vals={lin(A,lift(h,t)) for t in range(1<<m)}
      assert vals==set(range(1<<k));rankchecks+=1<<m
      for b in vals:
        w=bits(R.randrange(16),4); f=unit_formula(w);bad=(1-w[0],)+w[1:]
        assert raw_verify(f,w) and not raw_verify(f,bad)
        got=False
        for t in range(1<<m):
          x=lift(h,t);candidate=w if lin(A,x)==b else bad
          ok=raw_verify(f,candidate);assert ok==(lin(A,x)==b)
          got|=ok;validchecks+=1
        assert got
print(f'{rankchecks} transpose-rank image controls; {validchecks} genuine raw witness-coset controls.')
checks=0
for B in range(5,10):
  for u in range(1,B//3+1):
    for _ in range(9):
      p=2; U=p*u;M=[R.randrange(1<<B) for _ in range(U)];off=R.randrange(1<<U)
      while True:
        H=[R.randrange(1<<B) for _ in range(U)]
        if len(span([x^y for x,y in zip(H,M)]))==1<<U:break
      masks=[R.randrange(p) for _ in range(1<<B)]
      hits=[a for a in range(1<<B) if lin(H,a)==lin(M,a)^off]
      assert len(hits)==1<<(B-U)
      for a in hits:
        j=masks[a];expected=bits((lin(M,a)^off)>>(j*u),u);candidate=bits(lin(H,a)>>(j*u),u)
        f=unit_formula(expected);assert raw_verify(f,candidate);checks+=1
print(f'{checks} concatenated-map arbitrary-branch raw validator controls.')
for N in range(1,5001):
  p=1/N;assert 1-(1-p)**N>0.5
print('5000 finite inverse-density amplification checks (floating arithmetic only).')
