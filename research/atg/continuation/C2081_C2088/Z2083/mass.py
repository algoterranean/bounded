from itertools import combinations
from random import Random

def count(n, equations):
    """# GF(2) solutions, integer exact, no enumeration."""
    b={}
    for x,y in equations:
        assert 0<=x<1<<n and y in (0,1)
        while x:
            k=x.bit_length()-1
            if k not in b: b[k]=(x,y); break
            z,t=b[k];x^=z;y^=t
        else:
            if y:return 0
    return 1<<(n-len(b))

def eqs(clause, chart):
    """chart[j]=(linear mask, const); integer literals ±(j+1)."""
    return [(chart[abs(i)-1][0], chart[abs(i)-1][1]^(i<0)) for i in clause]

def forest(n,q,prefix=()):
    # Maximum-weight spanning forest (positive intersection edges only).
    edges=sorted(((count(n,(*prefix,*q[i],*q[j])),i,j) for i,j in combinations(range(len(q)),2)), reverse=True)
    p=list(range(len(q)));ret=[]
    def find(i):
        while p[i]!=i:i=p[i]
        return i
    for w,i,j in edges:
        a,b=find(i),find(j)
        if w and a!=b:p[a]=b;ret.append((i,j))
    return ret

def mass(n,q,edges,prefix=()):
    return sum(count(n,(*prefix,*a)) for a in q) - sum(count(n,(*prefix,*q[i],*q[j])) for i,j in edges)

def output(chart,u):
    return tuple(((m&u).bit_count()&1)^b for m,b in chart)
def val(cs,w):
    return all(any(w[abs(i)-1]==int(i>0) for i in c) for c in cs)

def solve(n,cs,chart,edges=None):
    q=[eqs(c,chart) for c in cs]
    if edges is None:edges=forest(n,q)
    old=mass(n,q,edges)
    if old>=1<<n:return None,old,edges
    u=0; prefix=[]
    for i in range(n):
        m0=mass(n,q,edges,(*prefix,(1<<i,0)))
        m1=mass(n,q,edges,(*prefix,(1<<i,1)))
        assert m0+m1==old
        b=int(m1<m0)
        old=min(m0,m1)
        assert 0<=old<1<<(n-i-1)
        prefix.append((1<<i,b));u|=b<<i
    w=output(chart,u)
    assert old==0 and val(cs,w)
    return w,mass(n,q,edges),edges

def check():
    r=Random(2083);cases=100
    for _ in range(cases):
        n=r.randrange(0,7);k=r.randrange(1,9)
        chart=[(r.randrange(1<<n),r.randrange(2)) for j in range(k)]
        cs=[[r.choice((-1,1))*r.randrange(1,k+1) for j in range(r.randrange(1,5))] for i in range(r.randrange(1,9))]
        q=[eqs(c,chart) for c in cs];edges=forest(n,q)
        brute=0
        for u in range(1<<n):
            w=output(chart,u);v=[not val([c],w) for c in cs]
            cost=sum(v)-sum(v[i] and v[j] for i,j in edges)
            assert cost>=int(not val(cs,w))
            brute+=cost
        assert mass(n,q,edges)==brute
        w,m,e=solve(n,cs,chart,edges)
        assert (w is not None)==(m<1<<n)
    print('random exact affine forest mass and checked completions:',cases)
    # 3 groups of 8 distinct width-four clauses; each shares 3 core literals with local group.
    # 33 independent coordinates, 24 clauses; unequal pair overlaps, no duplicates.
    n=33; chart=[(1<<j,0) for j in range(n)]
    cs=[[3*g+1,3*g+2,3*g+3,9+8*g+j+1] for g in range(3) for j in range(8)]
    q=[eqs(c,chart) for c in cs]
    # Fix forest to within groups; four-literal events overlap in a fifth variable.
    edges=[(8*g+j,8*g+j+1) for g in range(3) for j in range(7)]
    w,m,e=solve(n,cs,chart,edges)
    assert w and mass(n,q,[])==3*(1<<32) and m==27*(1<<28)
    print('large affine output rank',n,'ordinary union mass',mass(n,q,[]),'forest mass',m,'capacity',1<<n,'checked witness',w)
if __name__=='__main__':check()
