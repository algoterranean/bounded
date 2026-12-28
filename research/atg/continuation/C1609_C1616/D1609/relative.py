"""Uniform relative-certificate verifier fixture, pinned raw + ER checker.
Small proof-search branch is a finite toy grammar, not general EF compiler."""
from pathlib import Path
import importlib.util,sys
from itertools import product
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("relative_fixture",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
enc,parse,mark,verify,width=A.encode,A.parse,A.mark,A.verify,A.width

def proof_branch(anchor,L):
    # Fixture proof grammar: empty clause directly appears, with one-bit
    # proof word. At L=0 no positive proof payload possible. For L>=1
    # one candidate "1" checked by actual clause membership. This is only
    # a toy sound refutation proof grammar.
    if L==0:return enc(((),))
    cs=parse(anchor)
    return enc((((0,1),),) if () in cs else ((),((0,0),(0,1))))
def target(anchor,L):
    B=proof_branch(anchor,L);a,b=parse(anchor),parse(B);na,nb=width(a),width(b)
    # branch selector x0; branch0 anchor, branch1 proof key
    cs=[((0,1),)+tuple((j+1,s) for j,s in c) for c in a]
    cs += [((0,0),)+tuple((j+1+na,s) for j,s in c) for c in b]
    n=1+na+nb;cs.append(((n-1,0),(n-1,1)))
    return enc(cs)
def verifier(anchor,F,L,B,T,pi):
    if B!=target(anchor,L):return False
    try:n,C=A.counterexample(F,(B,),(False,),T)
    except ValueError:return False
    return A.check_er(n,C,pi)
# Actual SAT anchor x=1, proof branch false. Relative certificate
# from SAT source F=anchor to B is valid despite F genuinely SAT.
anchor=enc((((0,1),),))
F=anchor;B=target(anchor,0);assert width(parse(B))==2
# out single select bit then two target assignment bits: select=1,
# branch0 selector=0, original x copied.
T={"g":[["1"],["0"]],"o":[2,3,1]}
n,C=A.counterexample(F,(B,),(False,),T)
pi=A.resprove(n,C);assert pi is not None and verifier(anchor,F,0,B,T,pi)
w=mark((1,));assert verify(F,w)
out=A.evalc(T,(1,));assert out[0] and verify(B,mark(out[1:]))
assert not verifier(anchor,F,1,B,T,pi) # exact explicit fuel target changed
badT={"g":T["g"],"o":[2,3,3]}
assert not verifier(anchor,F,0,B,badT,pi)
# Model-relative soundness: no absolute UNSAT inference from accepted proof.
# Actual genuine UNSAT anchor with no bounded proof branch -> target false.
D=enc(((),))
B0=target(D,0);B1=target(D,1)
def allw(F):return [mark(a) for a in product((0,1),repeat=width(parse(F))) if verify(F,mark(a))]
assert not allw(B0) and allw(B1)
print(dict(relative_ER_steps=len(pi),actual_SAT_source_accepts_relative=True,
           wrong_explicit_fuel_rejected=True,wrong_transport_rejected=True,
           proof_branch_fuel0=len(allw(B0)),proof_branch_fuel1=len(allw(B1))))
# Explicit exhaustive resolution fuel fixture: complete-assignment blocking
# clauses contain every variable. Pair adjacent branches resolve one bit
# each, recursively derive empty clause. No search oracle in proof checker.
for v in range(1,5):
    C=[frozenset(-(j+1) if bit else j+1 for j,bit in enumerate(a))
       for a in product((0,1),repeat=v)]
    rows=list(C);ids=list(range(len(C)));p=[]
    for j in reversed(range(1,v+1)):
        out=[]
        for k in range(0,len(ids),2):
            a,b=ids[k:k+2]
            assert j in rows[a] and -j in rows[b]
            rows.append((rows[a]-{j})|(rows[b]-{-j}))
            p.append(["r",a,b,j]);out.append(len(rows)-1)
        ids=out
    assert rows[ids[0]]==frozenset() and A.check_er(v,C,p)
    print("fuel fixture width",v,"assignments",1<<v,"resolution rows",len(p))
