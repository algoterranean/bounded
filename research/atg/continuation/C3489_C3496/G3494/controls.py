"""Finite differential controls for the literal old one-hot clock rectangle."""
def pack(b,t,d):
    x=1
    out=[]
    for _ in range(d+1):
        out.extend(j==x for j in range(t+1))
        x=min(t,b*x)
    return out+[True]

def valid(b,t,d,w):
    if len(w)!=(d+1)*(t+1)+1 or not w[-1] or t<1:
        return False
    x=[]
    for i in range(d+1):
        hits=[j for j in range(t+1) if w[i*(t+1)+j]]
        if len(hits)!=1:
            return False
        x+=hits
    return x[0]==1 and x[-1]==t and all(x[i+1]==min(t,b*x[i]) for i in range(d))

def pad(t,d,D,w):
    a=(D+1)*(t+1)
    out=[False]*(a+1)
    out[-1]=True
    for i in range(D+1):
        for j in range(t+1):
            k=i*(t+1)+j
            out[k]=w[k] if i<=d else j==t
    return out

cases=pads=crops=bad=bits=0
for b in range(1,9):
    for t in range(1,51):
        for d in range(9):
            w=pack(b,t,d)
            actual=valid(b,t,d,w)
            assert actual==(t<=b**d)
            cases+=1
            if not actual: continue
            for D in (d,d+1,d+4):
                z=pad(t,d,D,w)
                assert z==pack(b,t,D) and valid(b,t,D,z)
                pads+=1;bits+=len(z)
            i=next(i for i in range(d+1) if w[i*(t+1)+t])
            z=w[:(i+1)*(t+1)]+[True]
            assert z==pack(b,t,i) and valid(b,t,i,z)
            assert all(not z[j*(t+1)+t] for j in range(i))
            assert i==0 or t>b**(i-1)
            crops+=1;bits+=len(z)
            for k in {0,len(z)//2,len(z)-1}:
                v=z.copy();v[k]=not v[k]
                assert not valid(b,t,i,v)
                bad+=1
print(f"clock cases={cases}, extensions={pads}, earliest crops={crops}, exact bit comparisons={bits}, corrupted certificates rejected={bad}")
