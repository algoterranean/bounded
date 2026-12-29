from pathlib import Path
import sys,itertools
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw
def enc(C):return bytes(raw.encode(tuple(tuple(c) for c in C)))
def mark(w):return bytes(raw.mark(tuple(w)))
yes=enc((((0,1),),)); no=enc((((0,0),),((0,1),)))
wit=mark((1,)); bad=mark((0,))
assert Q.val(yes,wit) and not Q.val(yes,bad)
assert all(not Q.val(no,mark((b,))) for b in (0,1))
# Tiny actual verified raw bracket families, no generic claims about checker.
steps=brackets=0
for L in range(1,13):
 for midbits in itertools.product((0,1),repeat=L-1):
  flags=(1,)+midbits+(0,)
  # negative receipt here a literal contradictory unit formula (sound fixture)
  formulas=[yes if b else no for b in flags]
  lo,hi=0,L
  while hi-lo>1:
   mid=(lo+hi)//2
   if Q.val(formulas[mid],wit):lo=mid
   else:
    assert formulas[mid]==no and not Q.val(formulas[mid],bad)
    hi=mid
   steps+=1
  assert hi==lo+1 and Q.val(formulas[lo],wit) and formulas[hi]==no
  brackets+=1
# Explicit pairs of independent short advice selectors. Local safety
# fixture admits only contradictions and witness extraction on mutation.
menu=conflicts=0
for m in range(1,35):
 for a in range(m+2):
  f=yes if a%3==0 else no
  for b in range(m+2):
   w=wit if b%2 else bad
   r=(f==no)
   assert not(r and Q.val(f,w))
   # inject deliberately unsafe receipt to test extractor
   if f==yes and b%2:conflicts+=1
   menu+=1
# Abstract finite-support diagonal; not an ESNL certificate family.
diagonal=0
for m in range(1,101):
 selectors=[(j*j+2*m*j+1)%(m+2)+1 for j in range(m+1)]
 b=next(i for i in range(1,m+3) if i not in selectors)
 vals=lambda i:i<b
 assert vals(0) and not vals(m+2)
 assert all(not (vals(i-1) and not vals(i)) for i in selectors)
 diagonal+=len(selectors)
print('actual raw mixed brackets',brackets,'midpoint checks',steps,'short-advice pair checks',menu,'injected conflict candidates',conflicts,'abstract selector avoidance controls',diagonal)
