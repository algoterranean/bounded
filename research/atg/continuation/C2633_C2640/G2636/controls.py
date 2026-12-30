"""Concrete archived raw gate/assignment control for adaptive common-reply search."""
from pathlib import Path
from itertools import product
import sys,random,importlib.util
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2585_C2592/G2588'))
from selector import raw,parse_raw
spec=importlib.util.spec_from_file_location('gate2559',BASE/'C2553_C2560/ROOT2559/controls.py')
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
def sat(F,w):return all(any((w[abs(l)-1]==1)==(l>0) for l in c) for c in F)
def val(raw_word,w):
    F=parse_raw(raw_word)
    return len(w)==max((abs(l) for c in F for l in c),default=0) and sat(F,w)
def literal_clause(bits):
    # forbids exactly this complete input/witness assignment
    return frozenset((i+1)*(-1 if b else 1) for i,b in enumerate(bits))
U=list(product((0,1),repeat=2));Z=[(0,),(1,)]
x0,x2,x1=(0,0),(0,1),(1,0)
u0,u1,u2,u3=U
q0=(u0,(0,));q1=(u1,(0,))
all_replies=list(product(U,Z))
# Actual Boolean base C_A(x,u) rejects at root two witness choices.
# C_B selected later has off-support x2 rejecting witness solely u2.
Aclauses=[literal_clause(x0+u0),literal_clause(x0+u1),literal_clause(x1+u0)]
Bclauses=[literal_clause(x2+u2),literal_clause(x1+u0)]
Craw=[raw(Aclauses),raw(Bclauses)]
def val_c(cid,x,u):return val(Craw[cid],x+u)
Fraw=[raw([frozenset([1])]),raw([frozenset([1]),frozenset([1,-1])])]
def W(f,z):return val(Fraw[f],z)
# Real ordinary gate compiler for the old four-input predicate and the
# one-bit witness D_F ignoring public x. Finite archived 0/NOT/AND/OR bytes.
def cnf_gate(clauses,N,offset=0):
    gates=[]
    def g(op,a,b):
        k=N+len(gates);gates.append((op,a,b));return k
    zero=g(0,0,0);one=g(1,zero,zero);out=one
    for clause in clauses:
        y=zero
        for l in clause:
            i=offset+abs(l)-1
            a=i if l>0 else g(1,i,i)
            y=g(3,y,a)
        out=g(2,out,y)
    return G.code(N,gates,out)
def num(v):return sum(b<<i for i,b in enumerate(v))
Cgate=[cnf_gate(c,4) for c in (Aclauses,Bclauses)]
Dgate=[cnf_gate(parse_raw(f),3,2) for f in Fraw]
gate_checks=0
for ci in range(2):
 for x in U:
  for u in U:
   _,gs,out=G.parse(Cgate[ci]);assert bool(G.truth_row(Cgate[ci],num(x+u),len(gs))[out])==val_c(ci,x,u);gate_checks+=1
for f in range(2):
 for x in U:
  for z in Z:
   _,gs,out=G.parse(Dgate[f]);assert bool(G.truth_row(Dgate[f],num(x+z),len(gs))[out])==W(f,z);gate_checks+=1

# Student actual outer source: initially proposes C_A and fixed legal D_F
# response; for off-support reply, starts another C_B node, again D_F.
# A supported first reply leads to valid existential leaf of existing
# C_A node; otherwise one further universal leaf in C_B, then existential.
def prop(f,h):
    if not h:return ('univ',0,x0)
    supported=q1 if f==0 else q0
    if h[0]==supported:return ('ex',0,x1,u0,(1,))
    if len(h)==1:return ('univ',1,x2)
    return ('ex',1,x1,u0,(1,))
def success(f,p):
    return p[0]=='ex' and not val_c(p[1],p[2],p[3]) and W(f,p[4])
def legal(f,p,r):
    if p[0]=='ex':return not success(f,p)
    u,z=r;return not val_c(p[1],p[2],u) or W(f,z)
def support(f,h,r):return int(not h and r==(q1 if f==0 else q0))
# One distinct nonzero column per covered first-history row.
# Exact factorization A=identity, B row selectors (columns all paid pairs).
M=[[support(f,(),r) for r in all_replies] for f in range(2)]
Gcols=[q0,q1]
assert all(not W(f,z) for f in range(2) for u,z in Gcols)
for f in range(2):
    assert any(support(f,(),r) for r in Gcols)
    for r in Gcols:
        assert legal(f,prop(f,()),r)
def all_paths_win(f,h=(),q=3):
    p=prop(f,h)
    if success(f,p):return 1
    assert q>0
    return sum(all_paths_win(f,h+(r,),q-1) for r in all_replies if legal(f,p,r))
def explore(f,h=(),q=3):
    p=prop(f,h)
    if success(f,p):return True
    if q==0:return False
    return any(explore(f,h+(r,),q-1) for r in Gcols if legal(f,p,r))
def greedy(f,h=(),q=3):
    p=prop(f,h)
    if success(f,p):return True
    if q==0:return False
    r=next((r for r in Gcols if legal(f,p,r)),None)
    return False if r is None else greedy(f,h+(r,),q-1)
paths=sum(all_paths_win(f) for f in range(2))
assert not greedy(0) and explore(0) and explore(1)
assert all(not legal(0,prop(0,(q0,)),r) for r in Gcols)
print('actual gate checks',gate_checks,'all actual legal terminating game paths',paths,
      'two outer coC codes, F0 greedy misses despite valid support path, exhaustive dictionary succeeds')
# Verify exact modulo ring factor matrix and basis-column zero propagation for
# weighted thin support on matching actual histories. No coefficient uniformity.
rng=random.Random(2636);ring_checks=0
for mod in [2,4,8,9,25,27]:
    for _ in range(90):
        # scaled diagonal row/column support; nonzero weights may vanish mod p.
        a,b=rng.randrange(1,mod),rng.randrange(1,mod)
        matrix=[[a*int(r==q1)%mod for r in all_replies],[b*int(r==q0)%mod for r in all_replies]]
        assert all(any(row[all_replies.index(r)] for r in Gcols) for row in matrix)
        for f,row in enumerate(matrix):
            assert all(not x or legal(f,prop(f,()),r) for x,r in zip(row,all_replies))
            ring_checks+=len(row)
print('actual weighted thin-reply factor controls',ring_checks)
