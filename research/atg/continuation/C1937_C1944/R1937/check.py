from itertools import product
import random
rng=random.Random(1937)
def val(f,w):return all(any(bool(w[abs(x)-1])==(x>0) for x in c) for c in f)
def rawN(f):return max((abs(x) for c in f for x in c),default=0)
# Diagnostic literal branch core: two nondeterministic 0/1/STOP steps followed by
# a deterministic finite verifier of UNSAT on tiny raw CNFs. Exact branch path replay.
def path(f,choices,T):
    n=rawN(f);hist=[('guess',0,())];used=0;guess=()
    while hist[-1][0]=='guess':
        if used>=len(choices) or len(hist)>T:return False,hist
        b=choices[used];used+=1
        if b==2:hist.append(('verify',0,guess));break
        guess+= (b,);hist.append(('guess',used,guess))
        if used>=2:hist.append(('verify',0,guess));break
    valid=guess==(1,0)
    for w in product((0,1),repeat=n):
        if len(hist)>T:return False,hist
        hist.append(('verify',w,guess))
        if val(f,w):valid=False;break
    hist.append(('accept' if valid else 'reject',0,guess));return valid,hist

def det_unsat(f,B=2,T=128):
    count=0
    for seq in product(range(3),repeat=B):
        ok,h=path(f,seq,T);count+=1
        if ok:return True,count,h
    return False,count,None

def restrict(f,p):return f+tuple(((i+1) if b else -(i+1),) for i,b in enumerate(p))
files=branches=accept=prefixes=0
for _ in range(150):
    f=tuple(tuple(rng.choice((-1,1))*rng.randint(1,4) for _ in range(rng.randint(1,5))) for _ in range(rng.randint(1,12)))
    expected=not any(val(f,w) for w in product((0,1),repeat=rawN(f)))
    actual,c,h=det_unsat(f);branches+=c;files+=1
    assert actual==expected
    if actual:
        accept+=1;assert h and h[-1][0]=='accept'
    else:
        p=()
        for _ in range(rawN(f)):
            bad,c,_h=det_unsat(restrict(f,p+(0,)));branches+=c
            p+=(1 if bad else 0,);prefixes+=1
        assert val(f,p)
# Numeric bound checks: T^overhead, branch fanout, count, input-size substitutions.
capchecks=0
for N in range(0,9):
    b=N+2
    for d in range(1,5):
        for B in range(0,7):
            for g in range(2,6):
                T=(b**3)**d; S=g**B
                D=16*(d+g*(B+1)+B+g+1)
                budget=(S+1)*(T+B+g+d+N+10)**3*(N+2)**3
                assert budget<=b**D;capchecks+=1
print(f'{files} genuine toy raw CNFs, {branches} literal branch-sequence simulations, {accept} genuine accepting paths, {prefixes} deterministic SAT self-reduction steps')
print(f'{capchecks} numerical enumeration/history overhead comparisons')
print('Toy branch core verifies tiny CNFs exhaustively; general native simulator/tableau EFA argument is paper-level, not a tested full universal machine compiler.')
