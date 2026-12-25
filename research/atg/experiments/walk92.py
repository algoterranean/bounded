"""Edition 18 finite controls. Run python3 -B experiments/walk92.py."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod
from collections import Counter

def sign(u,x):
    return (-1)**((u & x).bit_count())

def walk_test():
    # Distinct fresh inner slots and nested bit projections, all 3-bit shifts.
    def visit(a,y,inc,mask=7):
        bits=[]
        for j,z in enumerate(inc):
            v=(y>>j)&1
            bits.append((a & mask,v))
            a^=(3,6)[v]&mask
            y^=z
        return tuple(bits)
    count=0
    for shift in product(range(8),repeat=3):
        assert Counter(visit(0,y,shift) for y in range(8)) == Counter(
            visit(0,y,(0,0,0)) for y in range(8))
        for a,y in product(range(8),repeat=2):
            partial=visit(a&4,y,shift,4)
            assert partial==tuple((x&4,v) for x,v in visit(a,y,shift))
            count+=1
    for a in range(8):
        for u in range(1,8):
            assert sum(sign(u,z)*prod(sign(5,x) for x,_ in visit(a,y,(z,0,0)))
                       for y,z in product(range(8),repeat=2))==0
    print('PI116',count)

def tensor_test():
    # Dual certificate on the nonzero three-bit vectors, then the square.
    h = [-3]+[1]*7
    def g(x):
        return 1 if x==0 else Q(-1,7)
    C = B = 0
    for u,v in product(range(8), repeat=2):
        G = H = 0
        for x,y in product(range(8), repeat=2):
            c = sign(u,x)*sign(v,y)
            test = 1-Q(7,6)*(g(x)+g(y))
            if not (x and y):
                assert test <= 0
            else:
                assert h[x]*h[y] == 1
            G += test*c
            H += h[x]*h[y]*c
        if not (u or v):
            assert G == 64
        C += abs(G)/Q(64)
        B = max(B,abs(H)/Q(64))
    assert C == Q(10,3) < 1/B == 4
    print('PI117', C, B)

def packed():
    # Abstract stopping states, including adversarial false negatives.
    runs=0
    for bits in range(32):
        actual={i for i in range(5) if bits>>i&1}
        for keep in range(32):
            stored={i for i in actual if keep>>i&1}
            for k in range(1,7):
                if len(stored)>=k:
                    continue
                for reply in (actual-stored)|{5}:
                    if reply<5:
                        # Short reply encodes a solution on every failed variant.
                        assert reply in actual and reply not in stored
                        assert len({format(j,'0%db'%max(1,(k-1).bit_length()))
                                    for j in range(k)})==k
                    else:
                        assert reply==5
                    runs+=1
    print('PI118',runs)

def horizons():
    count=0
    for r in range(2,6):
        for t in range(r):
            for occupied in combinations(range(r*r),t):
                assert len({i//r for i in occupied})<r
                count+=1
    assert 513**2 < 8*182**2
    print('PI119',count)

if __name__ == '__main__':
    walk_test()
    tensor_test()
    packed()
    horizons()

# results/G/cycle92.md
def test_G92():
    from itertools import product

    for k in range(1, 5):
        n = 1 << k
        vals = [int(z == x & y) for x,y,z in product(range(n), repeat=3)]
        for j in range(3*k):
            t = 1 << j
            for i in range(len(vals)):
                if not (i & t):
                    a,b = vals[i],vals[i+t]
                    vals[i],vals[i+t] = a+b,a-b
        assert sum(map(abs, vals)) == 3**k*n*n

    for r in range(1, 7):
        for B in range(2*r+1):
            deficit = min(max(0, r-B+v+w, r-y-v, y-w)
                          for y in range(r+1) for v in range(B+1)
                          for w in range(B-v+1))
            assert deficit == max(0,r-B,(2*r-B+2)//3)
    print("G92", 3**4, sum(2*r+1 for r in range(1,7)))

if __name__ == "__main__":
    test_G92()

# results/A/cycle92.md
def test_A92():
    from itertools import permutations, product
    count = 0
    for order in permutations(range(4)):
        earlier = lambda x, y: order.index(x) < order.index(y)
        def rhs(i, vals, bits):
            a,b,c = bits
            return (a ^ i%2) ^ (b & vals.get(i-1,0)) ^ (c & vals.get(i+1,0))
        for mask in range(16):
            kept = {i for i in order if mask>>i & 1}
            for bits in product(range(2),repeat=3):
                full = {}
                for i in order:
                    full[i] = rhs(i,full,bits)
                def solve(nodes, known):
                    if not nodes:
                        return {}
                    t = len(nodes)//2
                    v = nodes[t]
                    def trial(bit):
                        d = dict(known)
                        d[v] = bit
                        return {**solve(nodes[:t],d),**solve(nodes[t+1:],d)}
                    zero,one = trial(0),trial(1)
                    a = rhs(v,{i:b for i,b in {**known,**zero}.items()
                               if earlier(i,v)},bits)
                    out = {v:a}
                    for i in zero:
                        assert earlier(v,i) or zero[i] == one[i]
                        out[i] = one[i] if a else zero[i]
                    return out
                k = {i:full[i] for i in kept}
                assert {**k,**solve(sorted(set(order)-kept),k)} == full
                count += 1
    print('A92',count)

if __name__ == "__main__":
    test_A92()

# results/L/cycle92.md
def test_L92():
    checks = 0
    for b in range(2,130):
        for d in range(1,17):
            assert (2+b+b**d)**2 <= b**(2*d+4)
            checks += 1
    print('L92', checks)

if __name__ == "__main__":
    test_L92()

# results/E/cycle93.md
def test_E93():
    from itertools import permutations, product
    from fractions import Fraction
    def trial(family):
        masks=(1,2,4)+family
        weights=(1,1,1,1,2,3)
        edges=[(i,j+3) for j,M in enumerate(masks) for i in range(3) if M>>i&1]
        order=[]
        for p in range(4,-6,-1):
            v=Fraction(2)**p
            caps=[v]*3+list(weights)
            load=[min(caps)/(2*len(edges))]*len(edges)
            while True:
                used=[sum(a for e,a in zip(edges,load) if j in e) for j in range(9)]
                assert all(x<=y for x,y in zip(used,caps))
                cover={j for j in range(9) if 2*used[j]>=caps[j]}
                if all(cover.intersection(e) for e in edges):
                    break
                load=[a if cover.intersection(e) else 2*a for e,a in zip(edges,load)]
            assert sum(caps[j] for j in cover)<=4*sum(load)
            order.extend(i for i in range(3) if i in cover and i not in order)
        def work(o):
            return sum(w*max(j+1 for j,i in enumerate(o) if M>>i&1)
                       for M,w in zip(masks,weights))
        assert len(order)==3 and work(order)<=2560*min(map(work,permutations(range(3))))
    for family in product(range(1,8),repeat=3):
        trial(family)
    print("E93",343)

if __name__ == "__main__":
    test_E93()

# results/R/cycle93.md
def test_R93():
    from itertools import product

    def models(B):
        for s in product((-1, 1), repeat=3):
            A = {i*x for i, x in enumerate(s, 1)}
            if all(A.intersection(c) for c in B):
                yield A

    Y = {-1,1,-2,2,-3,3}
    U = Y | {4,5}
    edges = [(1,2),(-2,3),(-3,-1),(2,3)]
    tails = [(1,-2),(-1,-3)]
    count = 0
    for i in range(16):
        base = list(models([e for j,e in enumerate(edges) if i>>j&1]))
        assert base
        def legal(A):
            return any(A <= v for v in base)
        def prune(rows):
            masks = {}
            for X,skip in rows:
                if legal(X):
                    P = frozenset(U - skip - {y for y in Y if not legal(X | {y})})
                    masks[P] = (X,skip)
            return [(P,masks[P]) for P in masks if not any(P<Q for Q in masks)]
        rows = prune([({x},set()) for x in (1,2,-3)])
        for j,t in enumerate(tails,4):
            leaf = prune([({x},set()) for x in t]+[(set(),{j})])
            rows = prune([(X|Z,S|T) for P,(X,S) in rows for Q,(Z,T) in leaf if Z <= P])
        for a in range(256):
            D = {x for j,x in enumerate(sorted(U)) if a>>j&1}
            should = any(D&Y<=v and v&{1,2,-3} and all(j not in D or v.intersection(t)
                           for j,t in enumerate(tails,4)) for v in base)
            assert should == (legal(D&Y) and any(D<=P for P,row in rows))
            count += 1
    print("R93",count)

if __name__ == "__main__":
    test_R93()

# results/X/cycle93.md
def test_X93():
    from itertools import combinations
    def check(m):
        n = 1 << m
        pairs = list(combinations(range(m),2))
        best = 0
        for c in range(1<<len(pairs)):
            arr = [(-1)**(sum((x>>i & 1)*(x>>j & 1)*(c>>k & 1)
                               for k,(i,j) in enumerate(pairs)) % 2) for x in range(n)]
            for j in range(m):
                b = 1 << j
                for i in range(n):
                    if not i & b:
                        a,t = arr[i],arr[i+b]
                        arr[i],arr[i+b] = a+t,a-t
            vals = {abs(v) for v in arr if v}
            assert len(vals)==1
            best = max(best, sum(map(abs,arr))//n)
        assert best == 1 << (m//2)
        return best
    for m in range(1,6):
        ans = check(m)
    for i in range(32):
        s,a,l = 5+i,9+i,100+10*i
        p = (s-2)*a-2*s
        t = (l+2+p-1)//p
        assert (t-1)*p < l+2 <= t*p
    print("X93",ans,i+1)

if __name__ == "__main__":
    test_X93()

# results/D/cycle94.md
def test_D94():
    from itertools import product
    checks = 0
    for moves in product((-1,0,1),repeat=8):
        for D in range(1,9):
            actual = virtual = physical = 0
            joined = False
            for t,move in enumerate(moves,1):
                if physical == D and virtual == D:
                    joined = True
                actual=max(0,actual+move)
                virtual=max(0,virtual+move)
                if joined:
                    physical=max(0,physical+move)
                else:
                    physical=min(D,physical+1)
                assert actual==virtual
                assert (actual==physical if joined else actual<=physical)
            checks+=1
    for j in range(1,9):
        for L in range(10):
            assert (L+1)*(3*j+12)>L
    print("D94",checks)

if __name__ == "__main__":
    test_D94()

# results/Z/cycle94.md
def test_Z94():
    checks = 0
    for m in range(1, 10):
        h = 2*m + 1
        for q in range(h+2,h+17):
            for u in range(h+2,q+1):
                assert 2**(q-u+1) * 2 <= 2**(q-h)
                checks += 1
            for u in range(1,h+1):
                assert q-u >= q-h
            for d in range(1,8):
                assert (q+2+q**d)**2 <= q**(2*d+4)
    print('Z94', checks)

if __name__ == "__main__":
    test_Z94()

# results/E/cycle95.md
def test_E95():
    from itertools import product
    def closure(X,E):
        Y=set(X)
        while True:
            Z=Y|{v for u,v in E if u in Y}
            if Y==Z:
                return Y
            Y=Z
    def bad(A):
        return any(-x in A for x in A)
    arcs=[(1,2),(-2,3),(-3,-1),(2,3)]
    signs=(-3,-2,-1,1,2,3)
    hits=0
    for i in range(16):
        E={(a,b) for j,e in enumerate(arcs) if i>>j&1
           for a,b in [(-e[0],e[1]),(-e[1],e[0])]}
        for a in range(4):
            low={x for x in signs if abs(x)<=a}
            high={(u,v) for u,v in E if u not in low and v not in low}
            for m in range(64):
                A={x for i,x in enumerate(signs) if m>>i&1}
                R=closure(A-low,high)
                C=(A&low)|{v for u,v in E if u in R and v in low}
                assert bad(closure(A,E))==(bad(R) or bad(closure(C,E)))
                hits+=1
    for m in range(256):
        rows=sorted([x for x in range(8) if m>>x&1]*2,
                    key=lambda x:-bin(x).count("1"))
        prev=[]
        for i in range(0,len(rows),3):
            B=rows[i:i+3]
            prev+=[x for j,x in enumerate(B) if all(x&~y for y in prev+B[:j])]
        assert len(prev)==len(set(prev))
        assert set(prev)=={x for x in rows if all(x==y or x&~y for y in rows)}
    print("E95",hits,256)

if __name__ == "__main__":
    test_E95()

# results/X/cycle96.md
def test_X96():
    from fractions import Fraction
    from itertools import combinations_with_replacement, combinations
    from math import prod

    tested = 0
    for t in range(1,8):
        for ns in combinations_with_replacement((2,4,8,16,32),t):
            p = sum(Fraction(1,n) for n in ns)
            if p >= 1:
                continue
            delta = (1-p)/(t-p)
            a = tuple(n-1 for n in ns)
            if any(delta*(u*v-u-v)<1 for u,v in combinations(a,2)):
                continue
            assert sum((1+delta*u)/(1+u) for u in a) == 1
            for size in range(1,t+1):
                for w in combinations(a,size):
                    assert (size-1+delta*sum(w))/prod(w) <= delta
            tested += 1
    print("X96", tested)

if __name__ == "__main__":
    test_X96()

# results/L/cycle96.md
def test_L96():
    checks=0
    for r in range(1,4):
        full=(1<<r)-1
        for p in range(1<<full):
            def eval_poly(t):
                return sum((m&t)==m for m in range(full+1) if (m==full or p>>m&1))%2
            assert sum(eval_poly(t) for t in range(full+1))%2==1
            for t in range(full+1):
                word='000010100101011100101'+''.join(('011' if t>>i&1 else '010')+'100101' for i in reversed(range(r)))+'001'
                assert all(int(word[-1-9*(i+1)])==(t>>i&1) for i in range(r))
                checks+=1
    print('L96',checks)

if __name__ == "__main__":
    test_L96()

# results/D/cycle97.md
def test_D97():
    count=0
    for m in range(3,35):
        for b in range(256):
            a=m
            while a<=b:
                a*=a
            assert b<a<=(m+b+2)**2
            count+=1
        for C in range(1,13):
            a,j=m,0
            while a<=(2*m+2)**C:
                j+=1
                a*=a
            assert j<=(2*C).bit_length()
    for h in range(1,65):
        labels={tuple((i>>j)&1 for j in range((h-1).bit_length())) for i in range(h)}
        assert len(labels)==h
    print("D97",count)

if __name__ == "__main__":
    test_D97()

# results/G/cycle97.md
def test_G97():
    count=0
    for m in range(512):
        rows=[m>>(3*i)&7 for i in range(3)]
        P=[]
        for x in range(8):
            p=7
            for i,r in enumerate(rows):
                if x>>i&1:
                    p &= ~r
            P.append(p)
        def sig(p):
            return sum(1<<i for i,r in enumerate(rows) if p&r)
        for p in P:
            for q in P:
                assert (p&~q==0)==(sig(p)&~sig(q)==0)
                count+=1
    print("G97",count)

if __name__ == "__main__":
    test_G97()
