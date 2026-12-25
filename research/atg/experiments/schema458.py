"""Finite exact sparse-opening core controls, no universal-family lower bound."""
import itertools
# formula tuple, atom strings
def neg(a):return ('not',a)
def OR(a,b):return ('or',a,b)
def AND(a,b):return ('and',a,b)
def IMP(a,b):return ('imp',a,b)
def isatom(a):return isinstance(a,str)
def dag(a):
 if isatom(a):return {a}
 return {a}.union(*(dag(x) for x in a[1:]))
def ev(a,vals):
 if isatom(a):return vals[a]
 op,*kids=a
 x=[ev(u,vals) for u in kids]
 return not x[0] if op=='not' else (x[0] or x[1]) if op=='or' else (x[0] and x[1]) if op=='and' else ((not x[0]) or x[1])
def abstract(a,X):
 if a not in X or isatom(a): return ('leaf',a)
 return (a[0],*(abstract(u,X) for u in a[1:]))
def leaves(a):
 if a[0]=='leaf':return {a}
 return set().union(*(leaves(x) for x in a[1:]))
def ev_abs(a,vals):
 if a[0]=='leaf':return vals[a]
 op,*kids=a;x=[ev_abs(u,vals) for u in kids]
 return not x[0] if op=='not' else (x[0] or x[1]) if op=='or' else (x[0] and x[1]) if op=='and' else ((not x[0]) or x[1])
def taut(a):
 ls=sorted(leaves(a),key=repr)
 return all(ev_abs(a,dict(zip(ls,bs))) for bs in itertools.product((0,1),repeat=len(ls)))
def core(a):
 allc=[u for u in dag(a) if not isatom(u)]
 for k in range(len(allc)+1):
  for X in itertools.combinations(allc,k):
   if taut(abstract(a,set(X))):return k
 return None
tests=0
for n in range(1,5):
 ats=[f'x{i}' for i in range(n)]
 # balanced chain of independent excluded middles
 F=OR(ats[0],neg(ats[0]))
 for x in ats[1:]:F=AND(F,OR(x,neg(x)))
 K=core(F);assert K==3*n-1;tests+=1
 # arbitrarily large shared subtree in one excluded middle
 A=ats[0]
 for x in ats[1:]:A=AND(A,OR(x,neg(x)))
 assert core(OR(A,neg(A)))==2;tests+=1
# schematic modus ponens target B=Q→P from axiom P→(Q→P) and P=x→x;
# simple actual substituted tautological scheme H=a→a, compound image class retained.
def sub(a,s):
 if isatom(a):return s.get(a,a)
 return (a[0],*(sub(u,s) for u in a[1:]))
schemes=[IMP('p','p'),IMP('p',IMP('q','p')),IMP(AND('p','q'),'p'),OR('p',neg('p'))]
maps=[{'p':AND('x','y'),'q':OR('x','z')},{'p':OR('x',neg('y')),'q':'y'},{'p':'z','q':AND('x','y')}]
schemesn=0
for H,S in itertools.product(schemes,maps):
 F=sub(H,S);X={sub(t,S) for t in dag(H) if not isatom(t)}
 assert taut(abstract(F,X)) and core(F)<=len(X)
 schemesn+=1
print('PI200 exact independent/shared core checks',tests,'schematic image abstraction checks',schemesn)
