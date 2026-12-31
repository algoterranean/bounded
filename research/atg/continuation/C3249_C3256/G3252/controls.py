from student3252 import *
cases=0;totalQ=0;predictions=0;overlaps=0
for n in (4,5):
 J=[(i,(i+1)%n)for i in range(n)]+[(0,2)];m=len(J)
 assert len(set(tuple(sorted(j))for j in J))==m
 images={tuple(bit(x,J,i)for i in range(m))for x in product((0,1),repeat=n)}
 b=next(b for b in product((0,1),repeat=m)if b not in images)
 for B in (1,2,3):
    traces={}
    for x in product((0,1),repeat=n):
        tr,q=student(x,J,b,B,honest(J));traces[x]=tr;totalQ+=q
        assert bit(x,J,tr[-1])!=b[tr[-1]]
    P,T,C=prefix_mass(list(traces.values()),m)
    assert P[-1]not in P[:-1]
    diff,a,t,c=choose_fill(traces,J,P,n)
    assert diff*2**n>= (T-C)*2**len(J[P[-1]])
    U=list(product((0,1),repeat=2));V=[u for u in U if traces[fill_seed(n,J,P[-1],a,u)][:len(P)]!=P]
    base=int(sum((u[0]^u[1])for u in V)*2>=len(V))
    # Explicit advice tables only for coordinates strictly before terminal.
    tables={}
    for i in set(P[:-1]):
        overlap=len(set(J[i])&set(J[P[-1]]));overlaps=max(overlaps,overlap)
        tables[i]={}
        for u in U:
            x=fill_seed(n,J,P[-1],a,u);key=tuple(x[j]for j in J[i])
            tables[i][key]=honest(J)(i,x)
        assert len(tables[i])<=2**overlap
    ht=0
    for u in U:
        got=predictor(J,b,B,P,a,base,tables,u,n);predictions+=1
        ht+=got==(u[0]^u[1])
    assert 2*ht>=len(U)+diff
    cases+=1
    print('actual block student',n,B,'max probes',max(map(len,traces.values())),'selected trace length',len(P),'terminal/continue mass',T,C,'slice gap',diff,'prediction correct',ht,'of',len(U),flush=True)
print('native cases',cases,'genuine passing block Q',totalQ,'actual prefix-table predictor evaluations',predictions,'max overlap',overlaps,flush=True)

# A single flipped target bit makes exactly that coordinate condition false.
# Every other disjoint block admits its real complete literal witness.
checks=0
n=5;J=[(i,(i+1)%n)for i in range(n)]+[(0,2)]
for x in product((0,1),repeat=n):
 b=tuple(bit(x,J,i)for i in range(len(J)))
 for i in range(len(J)):
    bad=tuple(v^(j==i)for j,v in enumerate(b))
    ids=list(range(len(J)));F,a=coord_bundle(x,J,bad,ids)
    assert not N.raw_verify(F,a)
    assert sum(bit(x,J,j)!=bad[j]for j in ids)==1
    small,wa=coord_bundle(x,J,bad,[j for j in ids if j!=i])
    assert N.raw_verify(small,wa)
    checks+=1
print('actual sole-coordinate sensitivity and proper deletion Val',checks,flush=True)
