from itertools import product
def f(m,x): return (x*x+3*x)%(1<<m)
def raw(m,y,p):
    F=[]
    for bs in product((0,1),repeat=m):
        x=sum(b<<i for i,b in enumerate(bs))
        if f(m,x)!=y or tuple(bs[:len(p)])!=tuple(p):
            F.append(tuple(i+1 if b==0 else -(i+1) for i,b in enumerate(bs)))
    return F
def val(F,bs):
    return all(any(bs[abs(l)-1]==(l>0) for l in c) for c in F)
def run(F,m,T):
    for t,bs in enumerate(product((0,1),repeat=m),1):
        if t>T: return None,None
        if val(F,bs): return True,t
    return False,1<<m
def trial(m,y,T):
    p=[]
    F=raw(m,y,p); verdict,_=run(F,m,T)
    if verdict is None:return F
    assert verdict
    for _ in range(m):
        F=raw(m,y,p+[0]); v,_=run(F,m,T)
        if v is None:return F
        p.append(0 if v else 1)
        F=raw(m,y,p); v,_=run(F,m,T)
        if v is None:return F
        assert v
    assert f(m,sum(b<<i for i,b in enumerate(p)))==y
    return None
timeouts=checks=0
for m in range(1,7):
    T=1<<m
    for B in range(T+2):
        b=min(B,T)
        for y in sorted({f(m,x) for x in range(1<<m)}):
            F=trial(m,y,b); checks+=1
            if F is not None:
                _,t=run(F,m,T)
                assert B<t<=T
                timeouts+=1
paths=0
for m,q,d in product(range(2,10),range(1,6),range(1,12)):
    cap=(m**q+2)**d; N=(q+2)*d+1
    t=1; steps=0
    while t<=cap and steps<N:
        t=m*t+1;steps+=1
    assert steps<=N and t>cap and m**N>cap
    paths+=1
print(f'{checks} actual tiny clipped inversion trials; {timeouts} checked actual timeout witnesses; {paths} exact capped geometric path contradictions')
