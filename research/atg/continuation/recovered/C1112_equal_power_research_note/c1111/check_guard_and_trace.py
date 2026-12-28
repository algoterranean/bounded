"""Finite model/theory guard controls and schematic self-code compiler checks."""
from itertools import product,combinations
import json
from random import Random
rng=Random(1111)
def setmasks(n):return range(1<<n)
def Th(A,n):
    return {f for f in setmasks(n) if A&~f==0}
def cn(T,n):
    U=(1<<n)-1
    A=U
    for f in T:A&=f
    return Th(A,n)
def check_lattice():
    check=synergy=sign=0
    for n in range(1,5):
        U=(1<<n)-1
        for B in setmasks(n):
            for g in setmasks(n):
                BG=B&g; Bnot=B&(U^g);Base=Th(B,n);Top=Th(BG,n)
                for M in setmasks(n):
                    if M&~B or BG&~M:continue
                    T=Th(M,n)
                    G=cn(T|{U^g},n)
                    assert Top&G==T
                    assert all((f in G)==((g|f) in T) for f in setmasks(n))
                    check+=1
                for C in setmasks(n):
                    if C&~Bnot:continue
                    S=Th(C,n);F=Top&S
                    assert cn(F|{U^g},n)==S
                    assert all((((U^g)|f) in F)==(f in Top) for f in setmasks(n))
                    check+=1
                points=[1<<i for i in range(n) if Bnot>>i&1]
                maxes=[Top&Th(x,n) for x in points]
                for T,S in combinations(maxes,2):
                    assert T!=S and cn(T|S,n)==Top
                    synergy+=1
                # Every finite collection of Boolean bits on countermodel set
                # can be lifted to true guarded formulas, with opposite pairs.
                if points and BG:
                    for f in setmasks(n):
                        A=cn(Base|{g|f},n);C=cn(Base|{g|(U^f)},n)
                        assert A<=Top and C<=Top
                        assert cn(A|C,n)==Top
                        sign+=1
    return check,synergy,sign

def check_traces():
    # finite configurations, all maps on 3 states with 2 absorbing.
    total=0
    for a,b in product(range(3),repeat=2):
        step=[a,b,2]
        for init in range(3):
            run=[init]
            for _ in range(10):run.append(step[run[-1]])
            for n in range(11):
                for t in range(n+1):
                    assert run[:t+1]==[run[i] for i in range(t+1)]
                    if t in range(n+1) and run[t]==2:assert all(c==2 for c in run[t:n+1])
                    total+=1
    return total
# Schematic syntactic self-description via source-text parameterization.
# Does not enumerate actual proofs or purport to construct native TM proofs.
TEMPLATE = '''TEMPLATE={template!r}
ARG={arg!r}
def own_source():
    return TEMPLATE.format(template=TEMPLATE,arg=ARG)
def nh():
    return "NH("+repr(own_source())+")"
def outcome(events):
    target=nh()
    for item in events:
        if item == target:return "HALT"
        if item == "NOT "+target:return "TRAP"
    return "SEARCH"
'''
def self_code(arg):return TEMPLATE.format(template=TEMPLATE,arg=arg)
def check_selfcode():
    tests=0
    for k in range(16):
        src=self_code({'branch':k,'token':str(k)*7})
        ns={};exec(compile(src,'<selfcode-test>','exec'),ns)
        assert ns['own_source']()==src
        nh=ns['nh']()
        for seq in product((nh,'NOT '+nh,'unrelated'),repeat=4):
            decisive=next((x for x in seq if x!='unrelated'),None)
            assert ns['outcome'](seq)==( 'HALT' if decisive==nh else 'TRAP' if decisive=='NOT '+nh else 'SEARCH')
            tests+=1
    return tests
if __name__=='__main__':
    a,b,c=check_lattice();d=check_traces();e=check_selfcode()
    print(f"PASS: {a} interval map controls, {b} maximal-pair joins, {c} guarded pairs, {d} finite trace checks, {e} schematic self-code event checks.")
