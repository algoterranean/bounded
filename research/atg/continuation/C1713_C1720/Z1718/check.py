"""Small actual raw-CNF/pinned ER controls for common-target proof DAG.
Predicate compilation is a width-1/2 explicit truth-table fixture, not a general Tseitin compiler."""
from pathlib import Path
import importlib.util,sys
from itertools import product
P=Path(__file__).resolve().parents[2]/'C1513_C1520'/'A1518'/'proofkeys.py'
spec=importlib.util.spec_from_file_location('z1718_proofkeys',P)
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
enc,parse,mark,verify,width=A.encode,A.parse,A.mark,A.verify,A.width
def cnf(v,pred):
    clauses=[tuple((i,1-b) for i,b in enumerate(w)) for w in product((0,1),repeat=v) if not pred(w)]
    if v:clauses.append(((v-1,0),(v-1,1)))
    return enc(tuple(clauses))
def allw(F):return [w for w in product((0,1),repeat=width(parse(F))) if verify(F,mark(w))]
J=cnf(1,lambda w:w[0]==1)
def bad(v,H):return cnf(v,lambda w:not H(w))
def counter(F,Hs,T):
    return cnf(width(parse(F)),lambda w:verify(F,mark(w)) and all(H(w) for H in Hs) and not verify(J,mark(T(w))))
def proof(F):
    C=A.clauses_int(parse(F));v=width(parse(F))
    pi=A.resprove(v,C);assert pi is not None and A.check_er(v,C,pi);return pi
def node(F,Hs,T,refs):
    C=counter(F,Hs,T);return (F,Hs,T,refs,proof(C))
def check(D):
    for i,(F,Hs,T,refs,pi) in enumerate(D):
        if len(Hs)!=len(refs):return False
        C=counter(F,Hs,T)
        if not A.check_er(width(parse(C)),A.clauses_int(parse(C)),pi):return False
        for H,j in zip(Hs,refs):
            if not 0<=j<i or D[j][0]!=bad(width(parse(F)),H):return False
    return True
def descend(D,i,w):
    trace=[]
    assert check(D)
    for _ in range(len(D)+1):
        F,Hs,T,refs,pi=D[i]
        assert verify(F,mark(w))
        trace.append(i)
        failed=next((j for j,H in enumerate(Hs) if not H(w)),None)
        if failed is None:
            assert verify(J,mark(T(w)));return T(w),trace
        i=refs[failed]
        assert verify(D[i][0],mark(w))
    raise AssertionError('cycle')
# Both ambient source and target satisfiable; relative descent meaningful.
H1=lambda w:not w[0]
leaf=node(bad(1,H1),[],lambda w:(w[0],),[])
parent=node(J,[H1],lambda w:(0,),[0])
D=[leaf,parent]
assert check(D)
yes,path=descend(D,1,(1,));assert yes==(1,) and path==[1,0]
# Several independent root keys, shared child, distinct false premise instances.
H2=lambda w:w[0]==0
D.append(node(J,[lambda w:True,H2],lambda w:(0,),[0,0])) # bad(True) wrong child, repair below
# Insert genuine Bad(True) proof leaf before parents; false premise uses root leaf.
tr=cnf(1,lambda w:False)
D=[leaf,node(tr,[],lambda w:(0,),[]),parent]
D[2]=node(J,[lambda w:True,H2],lambda w:(0,),[1,0])
assert check(D)
cases=0
for _ in range(80):
    for i,(F,*_) in enumerate(D):
        for w in allw(F):
            out,path=descend(D,i,w);assert verify(J,mark(out));cases+=1
mutations=0
F,Hs,T,refs,pi=D[2]
for badref in ([2,0],[1,2],[0,0],[1,1],[4,0]):
    badD=D[:2]+[(F,Hs,T,badref,pi)]
    assert not check(badD);mutations+=1
# All checked premise proofs are genuine; cyclic parent even with local valid proof rejected.
print('actual relative descent controls',cases,'checked actual ER rows',sum(len(z[-1]) for z in D),'bad/cyclic reference rejects',mutations)
