from itertools import product
def val(F,bs):return all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
def prefix(F,p):return F+[((i+1) if b else -(i+1),) for i,b in enumerate(p)]
def run(F,m,T):
    for t,bs in enumerate(product((0,1),repeat=m),1):
        if t>T:return None,None
        if val(F,bs):return True,t
    return False,1<<m
def trial(F,m,T):
    p=[]
    b,_=run(prefix(F,p),m,T)
    if b is None:return False,p
    assert b
    for i in range(m):
        b,_=run(prefix(F,p+[0]),m,T)
        if b is None:return False,p+[0]
        p.append(0 if b else 1)
        b,_=run(prefix(F,p),m,T)
        if b is None:return False,p
        assert b
    assert val(F,p)
    return True,p
trials=timeouts=0
for m in range(1,6):
    for target in product((0,1),repeat=m):
        F=[((i+1) if b else -(i+1),) for i,b in enumerate(target)]
        cap=1<<m
        for B in (0,1,m,cap//2,cap,cap+3):
            good,p=trial(F,m,min(B,cap));trials+=1
            if not good:
                _,elapsed=run(prefix(F,p),m,cap)
                assert elapsed>B and elapsed<=cap
                timeouts+=1
            else:assert val(F,p)
shells=0
for m,a in product(range(2,40),range(1,6)):
    for N in (m**a,(m+1)**a-1,(m**a+(m+1)**a)//2):
        assert m**a<=N<(m+1)**a
        for raw in (1,m,m**a): assert raw<=N
        shells+=1
print(f'{trials} actual finite prefix trials; {timeouts} clipped actual timeout witnesses; {shells} padded exact length shells')
