"""Differential controls for formed prefixWord's division-address law.

Mirror of the checked code's standard row predicate, not extracted Lean.
"""
def cap(b,t,i):
    u=1
    for _ in range(i):
        u=min(t,b*u)
    return u

def direct(b,t,d):
    w=[]
    u=1
    for _ in range(d+1):
        w.extend(j==u for j in range(t+1))
        u=min(t,b*u)
    return w+[True]

def indexed(b,t,d):
    area=(d+1)*(t+1)
    return [k==area or (k//(t+1)<=d and k%(t+1)==cap(b,t,min(k//(t+1),d)))
            for k in range(area+1)]
cases=bits=rows=steps=0
for b in range(11):
    for t in range(1,66):
        for d in range(10):
            W=indexed(b,t,d)
            assert W==direct(b,t,d)
            assert len(W)==(d+1)*(t+1)+1 and W[-1]
            cases+=1;bits+=len(W)
            old=None
            for i in range(d+1):
                got=[j for j in range(t+1) if W[i*(t+1)+j]]
                assert got==[cap(b,t,i)]
                rows+=1
                if old is not None:
                    assert got[0]==min(t,b*old)
                    steps+=1
                old=got[0]
print(f"prefix cases={cases}, exact bit comparisons={bits}, one-hot rows={rows}, clipped adjacent transitions={steps}")
