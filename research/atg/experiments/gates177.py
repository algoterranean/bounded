"""Finite controls for edition 26. Run with python3 -B experiments/gates177.py."""
from itertools import product


def exhaustive():
    # Truth table bits index assignments. One clause kills exactly one subcube.
    n = 4
    v = 1 << n
    universe = (1 << v) - 1
    cubes = {sum(1 << x for x in range(v) if (x & mask) == value)
             for mask in range(v) for value in range(v) if value & ~mask == 0}
    # Saturate with every translate by a direction, giving all affine spaces.
    flats = {1 << x for x in range(v)}
    for direction in range(1, v):
        flats |= {s | sum(1 << (x ^ direction) for x in range(v) if s >> x & 1)
                  for s in flats}
    assert len(cubes) == 81 and len(flats) == 307
    def codim(s):
        return n - (s.bit_count().bit_length() - 1)
    def minimum(sets):
        f = [n + 1] * (universe + 1)
        for z in sets:
            f[z] = codim(z)
        for i in range(v):
            bit = 1 << i
            for z in range(universe + 1):
                if z & bit:
                    f[z] = min(f[z], f[z ^ bit])
        return f
    tau, rank = minimum(cubes), minimum(flats)
    cost = [0] * (universe + 1)
    for z in range(1, universe + 1):
        low = z & -z
        cost[z] = 1 + min(cost[z ^ c] for c in cubes if c & low and c & z == c)
    tight = 0
    for y in range(1, universe + 1):
        s, t = cost[universe ^ y], rank[y]
        bound = min(t * h + (s >> h) for h in range(v + 1))
        assert t <= tau[y] <= bound
        tight += (tau[y] == bound)
    print('PI159-truth-tables', universe, tight)


def quotient():
    # Compare direct projection, codimension and independent periodic hit rate.
    count = 0
    for columns in product(range(4), repeat=4):
        def syndrome(x):
            z = 0
            for j, c in enumerate(columns):
                if x >> j & 1:
                    z ^= c
            return z
        def rank(mask):
            return len({syndrome(x & mask) for x in range(16)}).bit_length()-1
        for used in range(16):
            subset = {x & used for x in range(16) if syndrome(x) == 0}
            assert len(subset) << (rank(15)-rank(15 ^ used)) == 1 << used.bit_count()
            for cut in range(16):
                kept = used & ~cut
                restricted = {x & kept for x in subset}
                fibers = [sum(1 for x in subset if x & kept == y) for y in restricted]
                assert min(fibers) == max(fibers)
                count += 1
    print('PI160-projection', count)


def branch_cost():
    # Every active option either preserves an old success, or exceeds its slack.
    count = 0
    for r,k,j in product(range(1,9), repeat=3):
        delta = 6*(r+2)
        D = 45+9*(k-1).bit_length()+delta
        C = (k-1)*((j-1)**2+1)
        for n in range(4*D+2*D*(C+1)+1, 4*D+2*D*(C+1)+201):
            latest = (n-3-delta+2)**2-1 + D+2*D*C
            assert latest+2*r*(n+1)+n+2 <= (n+2)**2
            count += 1
    print('PI162-reserve', count)


exhaustive()
quotient()
branch_cost()


# results/E/cycle177.md
def check_E177():
    from functools import lru_cache
    def longest(n):
        @lru_cache(None)
        def run(seen,x):
            return 1+max((run(seen|(1<<y),y) for y in range(n)
                          if y>x or not (seen>>y)&1),default=0)
        return max(run(1<<x,x) for x in range(n))
    vals=[longest(n) for n in range(1,6)]
    assert vals==[1,3,6,10,15]
    print("E177",vals)


check_E177()


# results/R/cycle178.md
def check_R178():
    from itertools import product
    checks=0
    for h in (1,2,3):
        for n in range(h,6):
            for bits in map(''.join,product('01',repeat=n)):
                for key in map(''.join,product('01',repeat=h)):
                    trie={key[:j] for j in range(h+1)}
                    states={(0,'')}
                    for _ in range(10):
                        nxt=set()
                        for p,z in states:
                            assert bits[:p].endswith(z)
                            if p==n:
                                assert (z==key)==bits.endswith(key)
                                checks+=1
                                continue
                            if p:
                                nxt.add((p-1,z[:-1]))
                            w=z+bits[p]
                            nxt.add((p+1,max((x for x in trie if w.endswith(x)),key=len)))
                        states=nxt
    print('R178',checks)


check_R178()


# results/G/cycle179.md
def check_G179():
    from itertools import product
    count=0
    for n in range(1,5):
        for cols in product(range(8),repeat=n):
            union=0
            picked=[]
            for x in cols:
                new=x&~union
                if new:
                    bit=new&-new
                    assert all(not (old&bit) for old in picked)
                    picked.append(x)
                union|=x
            assert len(picked)<=3
            count+=1
    for j in range(6):
        F=21 & ~(1<<j)
        G=F | (1<<j)
        assert [((G>>i)&1)-((F>>i)&1) for i in range(j+1)]==[0]*j+[1]
    print("G179",count)


check_G179()


# results/D/cycle180.md
def check_D180():
    from itertools import product
    clauses=[x for x in product((-1,0,1),repeat=3)
             if any(x) and not (x[1]==x[2]==1)]
    def sat(c,a):
        return any(z and (z==1)==bool(b) for z,b in zip(c,a))
    count=0
    for cs in product(clauses,repeat=3):
        for x in (0,1):
            a=[x,0,0]
            for _ in range(2):
                for c in cs:
                    if not sat(c,a):
                        for i in (1,2):
                            if c[i]==1: a[i]=1
            assert all(sat(c,a) for c in cs)==any(
                all(sat(c,(x,)+v) for c in cs) for v in product((0,1),repeat=2))
            count+=1
    print('D180',count)


check_D180()


# results/A/cycle181.md
def check_A181():
    from itertools import product
    total=0
    for W in range(1,5):
        for steps in product((-1,0,1),repeat=8):
            x=z=peak=0
            walk=[0]
            launches=[]
            for t,d in enumerate(steps,1):
                y=max(0,x+d)
                alarm=(y>x and z==0)
                z=min(W,max(0,z+x-y))
                walk.append(y)
                if y>peak:
                    assert alarm
                    peak=y
                if alarm:
                    for i,p in launches:
                        if p>=y: assert min(walk[i:t+1])<=y-W-1
                        if (p-y)%(W+1)==0: assert t-i>=W+1
                    launches.append((t,y))
                x=y
            total+=1
    print('A181',total)


check_A181()


# results/X/cycle182.md
def check_X182():
    from itertools import product
    from math import comb
    checks=0
    for w in range(1,5):
     for d in (1,2,3):
      for seq in product(range(1<<w),repeat=3):
       sums=[{0}]+[set() for _ in range(d)]
       for x in seq:
        if any(x in level for level in sums):break
        for j in range(d,0,-1):
         sums[j].update(x^y for y in sums[j-1])
       else:
        t=(d+1)//2
        assert len(set.union(*sums[:t+1]))==sum(comb(3,i) for i in range(t+1))
        checks+=1
    print("X182",checks)


check_X182()


# results/L/cycle183.md
def check_L183():
    from itertools import combinations, product
    def mul(x,y):
        z=0
        while y:
            if y&1: z^=x
            y>>=1
            x<<=1
            if x&16: x^=19
        return z
    rows=set()
    for x in range(16):
        v=[1]
        for _ in range(5): v.append(mul(x,v[-1]))
        for y in range(16):
            rows.add(sum(((z&y).bit_count()%2)<<i for i,z in enumerate(v)))
    count=0
    for a,b in combinations(range(1,64),2):
        sig={((a&r).bit_count()%2,(b&r).bit_count()%2) for r in rows}
        assert sig==set(product(range(2),repeat=2))
        count+=1
    print('L183',count,len(rows))


check_L183()


# results/Z/cycle184.md
def check_Z184():
    from itertools import combinations
    count=0
    for a in range(16):
     for b in range(16):
      clauses=[{i for i in range(4) if m>>i&1} for m in (a,b)]
      edges={e for c in clauses for e in combinations(sorted(c),2)}
      for x in range(16):
       X={i for i in range(4) if x>>i&1}
       assert all(len(c-X)<=1 for c in clauses)==all(set(e)&X for e in edges)
       count+=1
    print("Z184",count)


check_Z184()


# results/R/cycle185.md
def check_R185():
    from itertools import product
    names=(1,2,3,4)
    rules=[(h,tuple(x for x in names if mask>>(x-1)&1))
           for h in names for mask in range(16)]
    def level(x): return x.bit_length()-1
    count=0
    for rows in product(rules,repeat=3):
        f=set()
        for _ in names:
            f.update(h for h,b in rows if set(b)<=f)
        model=set()
        visits=[0]*3
        i=2
        while i>=0:
            visits[i]+=1
            heads={h for h,b in rows if level(h)==i and set(b)<=model}
            if heads-model:
                model|=heads
                i=2
            else:
                i-=1
        assert model==f
        assert all(t<=2**(j+1) for j,t in enumerate(visits))
        count+=1
    print("R185",count)


check_R185()


# results/X/cycle186.md
def check_X186():
    from math import prod
    checks=0
    for t in range(1,7):
     p=(2,3,5,7,11,13)[:t]
     m=prod(p)
     a=[m//q for q in p]
     for i in range((m+3)//4):
      c=[i*pow(v,-1,q)%q for q,v in zip(p,a)]
      r=(sum(8*t*k//q for k,q in zip(c,p))+4*t)//(8*t)
      assert sum(k*v for k,v in zip(c,a))==i+r*m
      carry=0
      for j in range(m.bit_length()):
       u=carry+sum((k*v>>j)&1 for k,v in zip(c,a))-((r*m>>j)&1)
       assert u%2==(i>>j)&1
       carry=u//2
       assert -1<=carry<=t
       checks+=1
    print("X186",checks)


check_X186()


# results/G/cycle187.md
def check_G187():
    from itertools import product
    def basis(H,I):
        vals={0}
        J=set()
        for i in sorted(I):
            if H[i] not in vals:
                J.add(i)
                vals |= {a^H[i] for a in vals}
        return J
    checks=0
    for H in product(range(8),repeat=4):
        I=set(range(4))
        A=set()
        t=len(basis(H,I))
        for h in range(1,5):
            A |= basis(H,I-A)
            for lam in range(1,8):
                T={i for i in I if bin(H[i]&lam).count("1")%2}
                if T-A:
                    D=T&A
                    assert len(D)-t+len(basis(H,I-D))>=h
                    checks+=1
    for s in range(1,101):
        for t in range(1,s+1):
            h=(s//t).bit_length()-1
            j=(s>>h)-t
            assert 0<=j<t and (t+j)*2**h<=s
            assert t*(h+1)+j==min(t*r+(s>>r) for r in range(10))
            checks+=1
    print('G187',checks)


check_G187()


# results/E/cycle188.md
def check_E188():
    from itertools import product
    P=4
    checks=0
    for data in product(range(1,4),repeat=6):
        rows=list(zip(data[::2],data[1::2]))
        pref=[(1,1)]
        for row in rows:
            pref.append(tuple(a*b for a,b in zip(pref[-1],row)))
        todo=[(0,0,(1,1))]
        seen=set()
        while todo:
            i,j,v=todo.pop()
            if (i,j,v) in seen: continue
            seen.add((i,j,v))
            assert v==tuple(a if b<=P else 0 for a,b in zip(pref[i],pref[j]))
            if i>0:
                assert all(a%b==0 for a,b in zip(v,rows[i-1]))
                todo.append((i-1,j,tuple(a//b for a,b in zip(v,rows[i-1]))))
            if i<3:
                z=tuple(a*b if a*b<=P else 0 for a,b in zip(v,rows[i]))
                todo.append((i+1,max(i+1,j),z))
            checks+=1
    assert checks==7290
    print("E188",checks)


check_E188()


# results/D/cycle189.md
def check_D189():
    from itertools import product
    from fractions import Fraction as Q
    count=0
    for d in range(1,4):
        N=2**d
        images=[]
        for z in product(range(4),repeat=d+1):
            ys={z[0]}
            for v in z[1:]:
                ys|={x^v for x in ys}
            images.append(sum(1<<i for i in ys))
        for A in range(1,16):
            p=Q(bin(A).count('1'),4)
            miss=Q(sum(not (Y&A) for Y in images),len(images))
            assert miss <= (1-p)/(1+(N-1)*p)
            count+=1
    print("D189",count)


check_D189()


# results/A/cycle190.md
def check_A190():
    from itertools import product
    cases=0
    for n in range(1,6):
        for a in product(range(3),repeat=n):
            pref=[0]
            for i,x in enumerate(a): pref.append(pref[-1]+int(i==0 or x!=a[i-1]))
            # path of visits to the positive occurrences after deleting other events
            for moves in product((-1,0,1),repeat=5):
                i=0; count=1
                for step in moves:
                    j=min(n-1,max(0,i+step))
                    count+=step*int(a[i]!=a[j])
                    i=j
                    assert count==pref[i+1]
                cases+=1
    print('A190',cases)


check_A190()


# results/L/cycle191.md
def check_L191():
    from itertools import product
    checks=0
    for N in range(1,4):
        v=N+1
        n=3*N*(2+2*v+v*(v+1)//2)
        t=n+1+N*v+n*(n+1)+v+2
        assert 0<=(n+2)**2-t<2*(n+1)
        for rows in product(range(1<<v),repeat=N):
            bad={r&-r for r in rows}
            assert any(1<<i not in bad for i in range(v))
            assert any(len({(r&mask).bit_count()%2 for r in rows})==1 for mask in range(1<<v) if mask.bit_count()>=2)
            checks+=1
    print('L191',checks)


check_L191()
