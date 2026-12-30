from itertools import product, combinations

def bits(q): return list(product((0,1),repeat=q))
def below(a,b):return all(x<=y for x,y in zip(a,b))
def raw(f):
    z=[]
    for cl in f:
        z += [0,0,0]
        for j,p in cl:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])
def sat(f):
    n=max((j+1 for cl in f for j,_ in cl),default=0)
    return any(all(any(w[j]==p for j,p in c) for c in f) for w in bits(n))
def min_support(xs,t):
    return [x for x in xs if t[x] and not any(y!=x and below(y,x) and t[y] for y in xs)]
def cnf_dnf(inputs,supports):
    if not supports:return [[]]
    off=len(supports)
    # each term has its own selector; clause (OR selectors)
    clauses=[[(j,1) for j in range(len(supports))]]
    # ignore formula blocks not selected by a DNF term. Shared renamed block per input.
    for i,f in enumerate(inputs):
        q=max((j+1 for cl in f for j,_ in cl),default=0)
        for j,t in enumerate(supports):
            if t[i]:
                clauses.extend([[(j,0)]+[(off+k,p) for k,p in cl] for cl in f])
        off+=q
    return clauses

mono=anti=raw_checks=0
examples=[[],[[]],[[(0,1)]],[[(0,0)],[(0,1)]],[[(0,0),(0,1)]],[[(0,0)]]]
for q in range(1,4):
    xs=bits(q)
    for tt in bits(len(xs)):
        t=dict(zip(xs,tt))
        decreasing=[(x,y,i) for x in xs for i in range(q) if x[i]==0 for y in [x[:i]+(1,)+x[i+1:]] if t[x]>t[y]]
        monotone=all(t[x]<=t[y] for x in xs for y in xs if below(x,y))
        assert monotone == (not decreasing)
        if not monotone:
            x,y,i=decreasing[0]
            assert tuple(t[x[:i]+(b,)+x[i+1:]] for b in (0,1))==(1,0)
            anti+=1
            continue
        sup=min_support(xs,t);mono+=1
        for x in xs:assert bool(t[x])==any(below(s,x) for s in sup)
        for fs in product(examples,repeat=q):
            out=cnf_dnf(fs,sup)
            assert raw(out)[-1]==1
            assert sat(out)==bool(t[tuple(int(sat(f)) for f in fs)])
            raw_checks+=1
print('monotone truth tables',mono,'nonmonotone restrictions',anti,'raw CNF cases',raw_checks)
