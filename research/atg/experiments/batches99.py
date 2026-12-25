"""Finite controls for edition 19. Run with Python 3, assertions enabled."""
from itertools import product


def literal(i, value=1):
    return [3-value]+[4]*i+[5]


def clause(terms):
    return [0]+sum((literal(i,b) for i,b in terms),[])+[1]


def parse(word):
    state, cuts, clauses = 0, [0], []
    for tok in word:
        if state == 0:
            assert tok == 0
            clauses.append([])
            state = 1
        elif state == 1:
            if tok == 1:
                state = 0
            else:
                assert tok in (2,3)
                val, count, state = 3-tok, 0, 2
        elif tok == 4:
            count, state = count+1, 3
        else:
            assert state == 3 and tok == 5
            clauses[-1].append((count,val))
            state = 1
        cuts.append(state)
    assert state == 0
    return cuts, clauses


def splice():
    checked, pairs = 0, set()
    for d,shift in product(range(1,11),range(14)):
        j = d+1
        old = clause([(1,1)]*(shift+1))+sum((clause([(1+i%d,1)]* (1+i%4)) for i in range(10)),[])
        cuts, _ = parse(old)
        w = j+40
        r = len(old)//w
        for bit in (0,1):
            words = set()
            for mask in range(1<<r):
                out = old[:]
                for h in range(r):
                    if not (mask>>h)&1:
                        continue
                    t = w*h
                    x,y = cuts[t], cuts[t+w]
                    pairs.add((x,y))
                    both = literal(1)+literal(1,0)
                    left = [[],[],[4,5],[5]][x] + (both+[1] if x else [])
                    right = ([0]+both if y else []) + [[],[],[2],[2,4]][y]
                    pin = clause([(j,bit)])
                    fill = w-len(pin+left+right)
                    assert fill >= 18
                    block = left+pin+clause([(1,0),(1,1),(fill-10,1)])+right
                    assert len(block)==w
                    out[t:t+w] = block
                words.add(tuple(out))
                _, cnf = parse(out)
                assert all(any(b == (bit if i==j else 1) for i,b in c) for c in cnf)
                assert ([(j,bit)] in cnf) == bool(mask)
                checked += 1
            assert len(words)==1<<r
    assert len(pairs)==16
    print("PI120",checked,len(pairs))


def sweep():
    # Simultaneous and repeated events including cancellations.
    def changes(s):
        return [j for j,y in enumerate(s) if not j or y!=s[j-1]]
    cases = 0
    for x,y,z in product(product([0,1],repeat=4),repeat=3):
        columns = list(zip(x,y,z))
        ranks = sorted(set(changes(x)+changes(y)+changes(z)))
        for gate in (lambda a,b,c:(a^b)&(b^c),lambda a,b,c:(not a or b) and (c or a)):
            seq = [gate(*v) for v in columns]
            short = [seq[j] for j in ranks]
            assert any(seq)==any(short)
            assert changes(seq)==[ranks[j] for j in changes(short)]
            cases += 1
    print("PI121-122",cases)


def intervals():
    count = 0
    for i,c,t in product(range(2,13),range(1,6),range(1,8)):
        a = i*(c+2)
        for _ in range(t):
            assert a>=i*c
            end=i*a
            a=(2*i+6)*end
            assert a>=2*(i*end+2)
            count+=1
    print("PI123",count)


if __name__ == "__main__":
    splice()
    sweep()
    intervals()

# results/G/cycle99.md
def test_G99():
    from itertools import product
    from math import comb
    from fractions import Fraction
    vals = 0
    for t in range(1,7):
        for k in range(1,t+1):
            coeff = [(-1)**(j-k)*comb(j-1,k-1) if j>=k else 0 for j in range(t+1)]
            eps = Fraction(1,8)
            assert max(abs(c)*eps**j for j,c in enumerate(coeff)) == eps**k
            for z in product((-3,0,1),repeat=t):
                poly = [1]
                for x in z:
                    poly = [a+x*b for a,b in zip(poly+[0],[0]+poly)]
                v = sum(a*b for a,b in zip(poly,coeff))
                if z.count(1)>=k:
                    assert v==1
                elif -3 not in z:
                    assert v==0
                vals += 1
    print("G99",vals)

if __name__ == "__main__":
    test_G99()

# results/A/cycle99.md
def test_A99():
    from itertools import product
    count = 0
    for n in range(1, 6):
        for h in (24, 33, 42):
            for physical in range(n+2):
                for offset in range(1 if physical<=n else h+1):
                    for step in (-1,0,1):
                        p, o = physical, offset
                        if p==n+1 and (o or step>=0):
                            o=min(h,o+step)
                        else:
                            p=max(0,p+step)
                        assert 0<=p<=n+1 and 0<=o<=h and (not o or p==n+1)
                        assert p+o==max(0,min(n+1+h,physical+offset+step))
                        assert (n+h+2)**2-(n+2)**2==2*h*(n+h+2)-h*h
                        count+=1
    print("A99",count)

if __name__ == "__main__":
    test_A99()

# results/E/cycle100.md
def test_E100():
    from itertools import product
    count=0
    for r in range(2,6):
        for mask in product((0,1),repeat=9):
            for lengths in product(range(2,r+1),repeat=3):
                i=b=0
                while i<len(mask):
                    if mask[i]:
                        b+=1
                        i+=min(lengths[(b-1)%3],len(mask)-i)
                    else:
                        i+=1
                assert sum(mask)<=r*b
                count+=1
    t=41**2
    m=t+2+36*t*((t+1).bit_length()+12)
    assert (m+3).bit_length()==21 and 85<17**2<t-21
    print("E100",count)

if __name__ == "__main__":
    test_E100()

# results/X/cycle100.md
def test_X100():
    checks = 0
    for K in range(1,18):
        d = (K-1).bit_length()
        for D in range(48,96,3):
            i, = [i for i in range(3) if (D-24*i)%9==0]
            t = (D-24*i)//9
            assert t>=0 and 24+9*(d+t)+24*i == 24+9*d+D
            checks += 1
    print("X100", checks)

if __name__ == "__main__":
    test_X100()

# results/D/cycle101.md
def test_D101():
    for m in range(1,10):
        for k in range(1,129):
            h=24+9*(2*k-1).bit_length()
            for p,q in ((1,7),(1,1),(9,2),(101,1)):
                C=max(1,(60*q+p-1)//p)
                b=(m+k+2)**C
                assert p*((b+3).bit_length()-1)//q>=h
    for b in range(12):
        for n in range(12):
            pos=0
            for x in range(n+1):
                for move in (1,-1,1):
                    pos=min(b+2,pos+move) if pos<b+2 else pos
            assert (pos==b+2)==(n>b)
    print("D101",9*128*4,12*12)

if __name__ == "__main__":
    test_D101()

# results/G/cycle102.md
def test_G102():
    from itertools import product
    for i in range(12):
        for j in range(i+1,min(i+4,13)):
            for x in range(i,j):
                for y in range(max(0,i-1),j+1):
                    assert x-i + j-1-i + max(1,abs(j-1-y))<=7
    assert 40-3>4*7
    for h in range(24,512):
        n=1000*h
        assert 3*(n+2)**2 - 200*(n+2) >= 800*h*(n+2)
    print("G102 OK")

if __name__ == "__main__":
    test_G102()

# results/X/cycle102.md
def test_X102():
    from itertools import combinations
    checks = 0
    for a,b in ((0,0),(0,1),(1,1),(1,2)):
        K = a+b+1
        tags = set(range(2*K))
        for A in combinations(tags,a):
            for B in combinations(tags,b):
                assert len(tags-set(A)-set(B)) >= K+1
                checks += 1
    print("X102",checks)

if __name__ == "__main__":
    test_X102()

# results/R/cycle103.md
def test_R103():
    for rem in range(91,110):
        assert any(11*j<=rem and (rem-11*j)%8==0 for j in range(8))
    count=0
    for m in range(1900,10000):
        assert 4*m//5>3*m/4 and 3*m//5+3<3*m/4
        assert 9*m//10-(4*m+4)//5>=120
        count+=1
    print("R103",count)

if __name__ == "__main__":
    test_R103()

# results/E/cycle104.md
def test_E104():
    rules=[(p,y) for p in range(4) for y in (0,1,2) if not p&y]
    for enabled in range(1<<len(rules)):
        active=[r for i,r in enumerate(rules) if enabled>>i&1]
        def ok(x):
            return all(x&p!=p or x&y for p,y in active)
        x=0
        for _ in range(2):
            t=x
            for p,y in active:
                if x&p==p:
                    t|=y
            x=t
        assert ok(x)==any(ok(z) for z in range(4))
    for h in range(24,512):
        n=1000*h
        assert 33*(n+2)**2 >= 4000*(5*n+10+2*h*(n+2))
    print("E104",1<<len(rules))

if __name__ == "__main__":
    test_E104()

# results/A/cycle105.md
def test_A105():
    from itertools import product
    def test(m,z,last):
        value = last
        i = 0
        while i<len(z):
            if z[i]==']':
                if not value or z[i:i+2]!='][':
                    return False
                i += 2
                value = False
                continue
            if z[i] not in '+-':
                return False
            j = i+1
            while j<len(z) and z[j]=='s':
                j += 1
            if j==i+1 or z[j:j+1]!='.':
                return False
            value |= ((j-i-1<m)==(z[i]=='+'))
            i = j+1
        return value
    count = 0
    for m in range(2,7):
        for w in product('[]+-s.',repeat=m):
            z = '+'+''.join(w)+'.'
            if w!=('s',)*m and test(m,z,True):
                assert test(m,z,False)
                count += 1
    print('A105',count)

if __name__ == "__main__":
    test_A105()

# results/G/cycle106.md
def test_G106():
    from itertools import product
    tests=0
    for m in range(4,20):
        u=m*(m+1)//2+4*m+m+5
        for T in range(m**3,(m+1)**3):
            p,R=divmod(T-u-10,m+2)
            i=min(m,R+1)
            j=R+2-i
            assert p>=1 and 1<=i<=m and 1<=j<=m
            assert u+i+j+8+p*(m+2)==T
        d=(m-1)//3
        words=set()
        for z in product((0,1),repeat=d):
            w=['s']*m
            for a,on in enumerate(z):
                if on:
                    w[3*a+1:3*a+3]=['.','-']
            s=('-' if any(z) else '+')+''.join(w)+'.'
            words.add(s)
            for lit in s[:-1].split('.'):
                assert lit[1:] and set(lit[1:])=={'s'}
                assert (lit[0]=='+') == (len(lit)-1==m)
            tests+=1
        assert len(words)==2**d
    print("G106",tests)

if __name__ == "__main__":
    test_G106()

# results/D/cycle107.md
def test_D107():
    from math import isqrt
    for T in range(200,5051):
        for l in {1,T//100}:
            m=isqrt(T//l)
            p,R=divmod(T-m*(m+1)//2-4*m-10,m+4)
            i=min(m,R+1)
            j=R+2-i
            assert p>=0 and 1<=i<=m and 1<=j<=m
            assert T==m*(m+1)//2+4*m+p*(m+4)+i+j+8
    print("D107",5051-200)

if __name__ == "__main__":
    test_D107()

# results/A/cycle107.md
def test_A107():
    from itertools import product
    def good(rows,d):
        if not rows:
            return False
        if not d:
            return True
        left,right = [[r[1:] for r in rows if r[0]==b] for b in (0,1)]
        return good(right,d[1:]) or (not d[0] and good(left,d[1:]))
    masks=list(product((0,1),repeat=3))
    checks=0
    for i in range(256):
        rows=[r for j,r in enumerate(masks) if i>>j&1]
        for d in masks:
            assert good(rows,d)==any(all(x<=y for x,y in zip(d,r)) for r in rows)
            for c in range(8):
                edges=[(0,1),(2,0),(1,2)]
                a=any(d[x] and d[y] for b,(x,y) in enumerate(edges) if c>>b&1)
                z=any(d[y] and any(d[x] for b,(x,j) in enumerate(edges)
                                    if c>>b&1 and j==y) for y in range(3))
                assert a==z
                checks+=1
    print("A107",checks)

if __name__ == "__main__":
    test_A107()
