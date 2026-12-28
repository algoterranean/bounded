from itertools import product,combinations
# signed literal ±(index+1), b index0, x index1, H variables2,3
def sat(F,a):
 return all(any(a[abs(l)-1] == (l>0) for l in c) for c in F)
def witnesses(F):
 return [a for a in product([False,True],repeat=4) if sat(F,a)]
clauses=[()] + [(l,) for l in (-4,-3,3,4)] + list(combinations((-4,-3,3,4),2))
count=0;true=0;false=0;transport=0
for r in range(4):
 for H in combinations(clauses,r):
  F=tuple((1,)+C for C in H)+((1,-1),(2,-2))
  G=F+((-1,),);G0=G+((-2,),);G1=G+((2,),)
  w=(True,False,False,False)
  assert sat(F,w)
  # actual DFA language {F,G}; ordinary native compiler is inherited
  accept=lambda x:x in (F,G)
  assert accept(F) and accept(G) and not accept(G0) and not accept(G1)
  assert len(set((F,G,G0,G1)))==4
  g=witnesses(G);g0=witnesses(G0);g1=witnesses(G1)
  assert bool(g)==bool(witnesses(H))
  # Q universal failure for a key iff actual YES and no witness OR
  # actual NO and supplied witness valid.
  qfail=lambda K,a:(accept(K) and not witnesses(K)) or (not accept(K) and sat(K,a))
  if g:
   true+=1
   assert not any(qfail(G,a) for a in product([False,True],repeat=4))
   for a in g:
    K=G1 if a[1] else G0
    assert sat(K,a) and qfail(K,a)
    transport+=1
  else:
   false+=1
   assert all(qfail(G,a) and not qfail(G0,a) and not qfail(G1,a) for a in product([False,True],repeat=4))
  count+=1
print(count,'local selector controls;',true,'SAT parents;',false,'UNSAT parents;',transport,'actual witness transport controls')
