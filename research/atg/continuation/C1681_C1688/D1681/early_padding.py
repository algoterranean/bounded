"""Actual raw banked PHP, relative-Res toy proof target, guarded early-Q padding."""
from pathlib import Path
from itertools import product,combinations
import importlib.util,sys
HERE=Path(__file__).resolve().parents[2]
def load(name,p):
    s=importlib.util.spec_from_file_location(name,p)
    m=importlib.util.module_from_spec(s);sys.modules[name]=m;s.loader.exec_module(m);return m
Q=load("early1681",HERE/"C1617_C1624"/"D1617"/"finite_replay.py")
Bk=load("bank1681",HERE/"C1665_C1672"/"A1669"/"check.py")
A=Q.A;enc,mark,parse,verify,width=Q.enc,Q.mark,Q.parse,Q.verify,Q.width
def php(m):
    n=m*(m-1)
    var=lambda p,h:1+p*(m-1)+h
    C=[frozenset(var(p,h) for h in range(m-1)) for p in range(m)]
    C += [frozenset((-var(p,h),-var(q,h))) for h in range(m-1)
          for p,q in combinations(range(m),2)]
    return C,n
def raw(Cs):return enc(tuple(tuple((abs(l)-1,int(l>0)) for l in sorted(c)) for c in Cs))
bankrows=0;anchors=[]
for m in (2,3,4):
    G,n=php(m)
    C,B,*_=Bk.bank(G,n)
    F=raw(C);anchors.append((m,len(F),len(C)))
    for i,w0 in enumerate(B):
        w=mark(w0)
        assert not verify(F,w)
        Fdelete=raw(C[:i]+C[i+1:])
        # Deletion may remove last name in an exceptional small board;
        # exact full-width bank check above used original full namespace.
        n0=width(parse(Fdelete))
        assert verify(Fdelete,mark(w0[:n0]))
        bankrows+=1
# A real Resolution proof, toy bounded proof-branch codec for ONE
# designated proof. Shows target may be SAT despite negative anchor;
# cannot make negative C absolute without proof-hard anchor.
D=enc((((0,0),),((0,1),)))
cl=A.clauses_int(parse(D));pi=A.resprove(1,cl)
assert pi and all(row[0]=="r" for row in pi) and A.check_er(1,cl,pi)
P=enc((((0,1),),)) # bit selecting the checked proof above
B=Q.OR((D,P));assert not Q.allw(D)
bw=mark((0,1,0,1));assert verify(B,bw)
F=enc((((0,0),(0,1)),))
T={"g":[["1"],["0"]],"o":[2,3,2,3,2]}
n,C=A.counterexample(F,(B,),(False,),T)
rho=A.resprove(n,C);assert rho and A.check_er(n,C,rho)
for w0 in ((0,),(1,)):
    out=A.evalc(T,w0);assert out[0] and verify(B,mark(out[1:]))
    assert out[2]==1 and out[-1]==1 and A.check_er(1,cl,pi)
# Actual early padded source on recognized all-YES native code. Universal
# winning fallback W0 is hypothetical; finite recognized branch uses
# actual contradiction when first Q passes, taut when first Q fails.
X=enc((((0,0),),((0,1),))) # genuine first negative
Taut=F
E,run,_=Q.literal_lookup(((X,1),))
assert run(X)[0] is True and run(Taut)[0] is True
controls=0;drop=0
for a in product((0,1),repeat=2):
    q1=verify(X,a)
    assert not q1
    # Invalid-first guard releases later dummy taut obligation.
    G=Taut if not q1 else X
    assert G==Taut
    for b in ((),mark((0,)),mark((1,))):
        q2=verify(G,b);assert not(q1 and q2)
        controls+=1;drop+=int(q2)
assert drop>0
print(dict(actual_bank_anchors=anchors,exact_bank_rows=bankrows,
           actual_resolution_rows=len(pi),relative_ER_rows=len(rho),
           SAT_source_relative_transport_controls=2,
           actual_padded_code_bits=len(E),physical_runs=2,
           early_source_controls=controls,passing_when_first_dropped=drop))
