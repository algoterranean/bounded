from itertools import product

# Diagnostic exact raw truth-table CNFs for an elementary finite inversion
# relation. This is not a cryptographic claim or a scalable Cook compiler.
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
    # Genuine finite sequential candidate scan with a concrete counted step for
    # each assignment validation. A timeout is not a guessed wrong SAT result.
    for t,bs in enumerate(product((0,1),repeat=m),1):
        if t>T: return None,None
        if val(F,bs): return True,t
    return False,1<<m
def trial(m,y,T):
    p=[]; audits=[]
    prefix=raw(m,y,p); verdict,_=run(prefix,m,T)
    if verdict is None: return False,(prefix,0)
    audits.append(verdict)
    for j in range(m):
        F=raw(m,y,p+[0]); b,_=run(F,m,T)
        if b is None: return False,(F,j)
        p.append(0 if b else 1)
        P=raw(m,y,p); b,_=run(P,m,T)
        if b is None: return False,(P,j)
        audits.append(b)
    assert all(audits)
    return f(m,sum(b<<i for i,b in enumerate(p)))==y,None

trials=success=timeouts=0
for m in range(1,7):
    for y in sorted({f(m,x) for x in range(1<<m)}):
        for T in sorted({0,1,m,1<<m,(1<<m)//2}):
            good,timeout=trial(m,y,T); trials+=1
            if good:
                assert timeout is None; success+=1
            else:
                assert timeout is not None
                _,elapsed=run(timeout[0],m,1<<m)
                assert elapsed>T; timeouts+=1
rosters=0
for m in range(1,130):
    b=m.bit_length()-1
    L=[tuple(v) for d in range(b+1) for v in product((0,1),repeat=d)]
    assert len(L)==(1<<(b+1))-1 and len(L)<2*m
    for item in L: assert len(item)<=b
    rosters+=1
print(f'{trials} actual finite trials; {success} verified inversions; {timeouts} actual timed-out raw cases with elapsed checked; {rosters} exhaustive log-code rosters')
