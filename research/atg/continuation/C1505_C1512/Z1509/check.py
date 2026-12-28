from fractions import Fraction as Q
from math import log,prod,ceil,comb
from itertools import product

ps=(2,3,5,7,11,13,17,19,23,29,31,37)
n,q,R,t,m=12,20,32,1000,125000
a,b=Q(1,1000),Q(1,8)
assert m*a/t==b
def powrate(S,c,x):
    """Exactly exp(1000*g(S,c,x)) as rational."""
    if x>=Q(c,S):return Q(S)**1000
    u=1000*x
    assert u.denominator==1
    u=int(u)
    return (Q(c)/x)**u*(Q(S-c)/(1-x))**(1000-u)
def g(S,c,x):
    x=float(x)
    if x>=c/S:return log(S)
    return x*log(c/x)+(1-x)*log((S-c)/(1-x))

# Exact geometric/H and height comparison.
assert Q(q*n**6)**1000 > Q(R)**1000*(Q(1)/a)**6 * (Q(n-1)/(1-a))**(6*999)
assert prod(ps)**125>n*q*37**1000
print("PASS exact full-flat geometry and simultaneous height inequalities")
cuts=0
for k in range(2,n+1,2):
    for crossing in [False,True]:
        if not crossing and k==n: continue
        u=q*k+n-k;v=R*k+n-k
        c0=q if crossing else 1;c1=R if crossing else 1
        assert powrate(v,c1,a)>powrate(u,c0,b)
        print(k,crossing,round(g(v,c1,a)-g(u,c0,b),9))
        cuts+=1
# Every actual nontrivial cut of the cycle belongs to checked parameter cases.
cut_masks=0
for mask in range(1,(1<<n)-1):
    bits=[bool(mask&(1<<i)) for i in range(n)]
    cross=[bits[i]!=bits[(i+1)%n] for i in range(n)]
    k=sum(cross)
    assert k in range(2,n+1,2)
    assert (k<n or all(cross))
    cut_masks+=1

# Exact scalar coordinates of genuine path weights with small analogues and
# all possible own matching subsets (one scalar projection at a time).
path_controls=0
for colors in (2,4,6):
    D=2;edges=colors*D**2
    for c in range(colors):
        for unit in range(D**2):
            p=ps[c]
            base=[0]
            expected=[]
            for i in range(edges):
                edge=p**3 if i%colors==c and i//colors==unit else 0
                expected.append(edge)
                base.append(edge-base[-1])
            desired=p*(unit%2)
            adjust=desired-sum(base)
            vec=[x+((-1)**i)*adjust for i,x in enumerate(base)]
            assert sum(vec)==desired
            assert all(vec[i]+vec[i+1]==expected[i] for i in range(edges))
            for d in range(colors):
                own=[i for i in range(edges) if i%colors==d]
                for mask in range(1<<len(own)):
                    idx=[i for j,i in enumerate(own) if (mask>>j)&1]
                    selected=[v for i in idx for v in [i,i+1]]
                    assert len(selected)==len(set(selected))
                    assert sum(vec[v] for v in selected)==sum(expected[i] for i in idx)
                    path_controls+=1

# Small exact type-multiplicity check vs explicit tensor word enumeration
# of a diagonal presentation, with crossing/noncrossing wire ranks.
type_controls=0
for k in [2,4]:
    ranks=[3 if i<k else 1 for i in range(4)]
    for c in range(4):
        for N in range(1,6):
            for threshold in range(1,N+2):
                actual=sum(prod(ranks[i] for i in word) for word in product(range(4),repeat=N) if word.count(c)<threshold)
                bound=sum(comb(N,j)*ranks[c]**j*(sum(ranks)-ranks[c])**(N-j) for j in range(min(threshold,N+1)))
                assert actual==bound
                type_controls+=1
print(f"PASS {cuts} exact rate comparisons; {cut_masks} cycle cuts; {path_controls} path matching controls; {type_controls} diagonal type controls")
