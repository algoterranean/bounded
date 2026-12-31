"""Finite checks of literal capped row construction and both base comparisons."""
def rows(b,t,d):
    r=[1]
    for _ in range(d):
        r.append(min(t,b*r[-1]))
    return r

def pack(t,r):
    return [j==x for x in r for j in range(t+1)]+[True]

def append(t,w,r):
    return w[:-1]+[j==r for j in range(t+1)]+[True]

def valid(b,t,d,w,terminal=False):
    if len(w)!=(d+1)*(t+1)+1 or not w[-1]:
        return False
    vals=[]
    for i in range(d+1):
        hits=[j for j in range(t+1) if w[i*(t+1)+j]]
        if len(hits)!=1: return False
        vals+=hits
    return vals[0]==1 and all(vals[i+1]==min(t,b*vals[i]) for i in range(d)) and (not terminal or vals[-1]==t)

cases=steps=checks=bitchecks=forward=back=0
for b in range(1,9):
    for c in range(b,b*b+1):
        for t in [1,2,3,4,5,7,15,31,50,127]:
            for d in range(8):
                a=rows(b,t,d)
                z=rows(c,t,d)
                y=rows(b,t,2*d)
                assert all(a[i]<=z[i]<=y[2*i] for i in range(d+1))
                checks+=2*(d+1)
                w=pack(t,a[:1]); assert valid(b,t,0,w)
                for i in range(d):
                    w=append(t,w,a[i+1])
                    assert w==pack(t,a[:i+2]) and valid(b,t,i+1,w)
                    steps+=1;bitchecks+=len(w)
                if a[-1]==t:
                    assert valid(c,t,d,pack(t,z),True);forward+=1
                if z[-1]==t:
                    assert valid(b,t,2*d,pack(t,y),True);back+=1
                cases+=1
print(f"base/time/degree cases={cases}, bounded row comparisons={checks}, actual one-hot append controls={steps}, exact bit comparisons={bitchecks}, same-degree forward terminal transfers={forward}, doubled-degree reverse terminal transfers={back}")
