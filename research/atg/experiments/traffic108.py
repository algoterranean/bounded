"""Finite checks for Cycles 108–115. Assertions required. Only local invariants."""
from itertools import product


def transport():
    # Compare representation against an array of distinct logical cell labels.
    count = 0
    for x, side, dx in product(range(9), range(2), range(-3, 4)):
        end = x + dx
        if end < 0:
            continue
        a = x + side
        target = end + (dx < 0) if dx else a
        radius = 11
        def labels(i, cut):
            return i - radius if i < cut else i + radius + 1
        tape = [labels(i, a) for i in range(20)]
        cache = set(range(a-radius, a+radius+1))
        step = 1 if dx >= 0 else -1
        for i in range(x, end, step):
            if (i < a) != (i < target):
                old, new = tape[i], labels(i, target)
                assert old not in cache and new in cache
                cache.remove(new)
                cache.add(old)
                tape[i] = new
        assert cache == set(range(target-radius, target+radius+1))
        assert tape == [labels(i, target) for i in range(20)]
        count += 1
    probes = 0
    for x, word in product(range(4), product(range(3), repeat=5)):
        tape = list(word)
        s = tape[x]
        pos = x+1
        t = tape[pos]
        pos -= 1
        tape[pos] = mark = (t+1) % 3
        pos = max(0, pos-1)
        pos += 1
        wall = tape[pos] != mark
        assert wall == (x == 0)
        pos -= int(wall)
        tape[pos] = s
        assert pos == x and tuple(tape) == word
        probes += 1
    print("PI125", count, probes)


def paths():
    # All four-step two-head walks and every input motion mask.
    count = 0
    for seq in product(list(product((-1, 0, 1), repeat=2)), repeat=4):
        p = [(0, 0)]
        for row in seq:
            p.append(tuple(max(0, a+b) for a, b in zip(p[-1], row)))
        dist = [[max(abs(t-u) for t, u in zip(p[i], p[j]))
                 for i in range(j)] for j in range(5)]
        for B, mask in product((2, 3), product((0, 1), repeat=4)):
            dp, x, cost = [0], [0, 0], 0
            for i in range(1, 5):
                dp.append(max([dp[-1]+mask[i-1]] +
                              [dp[j]+v-B+1 for j, v in enumerate(dist[i])]))
                if i == 4 or mask[i-1] or any(abs(v-u) == B for v, u in zip(p[i], x)):
                    cost += 1
                    for j in range(2):
                        x[j] += (p[i][j] > x[j]) - (p[i][j] < x[j])
                assert all(abs(v-u) < B for v, u in zip(p[i], x))
            assert cost <= dp[-1]+1 and dp[-1] <= 4
            count += 1
    print("PI126", count)


def prices():
    count = 0
    for k in range(2, 24):
        for j, r in product(range(1, k), range(1, 6)):
            assert (100*k+1)*(j-1)**r < 100*k*j**r
            for f in range(1, 20):
                d = next(i for i in range(1, j+1) if f*i**r >= j**r)
                assert f*(d-1)**r < j**r <= f*d**r
                count += 1
    print("PI128", count)


def histogram():
    # All pairs of different nonzero differences up to a fixed magnitude.
    rows = [v for v in product(range(-2, 3), repeat=3) if any(v)]
    count = 0
    for diffs in product(rows, repeat=2):
        p = 3
        w = []
        for i in range(3):
            choices = [a for a in range(p)
                       if all(sum(z*y for z, y in zip(v, w+[a])) % p
                              for v in diffs if v[i] and not any(v[i+1:]))]
            w.append(choices[0])
        assert all(sum(z*y for z, y in zip(v, w)) % p for v in diffs)
        count += 1
    for r in range(1, 1000):
        n = 16*(r+2)**2
        assert n-n.bit_length() > r*n.bit_length()
    print("PI130", count, 999)


if __name__ == "__main__":
    transport()
    paths()
    prices()
    histogram()

# results/G/cycle108.md
def test_G108():
    from itertools import product
    count=0
    for v0 in range(4):
        for moves in product((-1,0,1),repeat=8):
            p,v=0,v0
            for i,a in enumerate(moves,1):
                u=max(0,v+a)
                q=min(u,p+1)
                assert abs(q-p)<=1 and q==min(i,u)
                p,v=q,u
                if v==5:
                    assert p==5 or i<5
                    break
            count+=1
    print("G108",count)

if __name__ == "__main__":
    test_G108()

# results/A/cycle108.md
def test_A108():
    from itertools import product
    B=2
    count=0
    for moves in product((-1,0,1),repeat=7):
        x=p=a=0
        tape=[0]*20
        ram=[0]*24
        cache=[[0,0,1],[0,0,0]]
        for t,d in enumerate(moves):
            v=1+t%2
            tape[x]=v
            cache[x//B-a][x%B]=v
            x=max(0,x+d)
            if x//B>a+1:
                out=cache.pop(0)
                inc=[]
                for y in out:
                    inc.append(ram[p])
                    ram[p]=y
                    p+=1
                cache.append(inc)
                a+=1
            if x//B<a:
                out=cache.pop()
                inc=[]
                for y in out[::-1]:
                    p-=1
                    inc.append(ram[p])
                    ram[p]=y
                cache.insert(0,inc[::-1])
                a-=1
            assert p==a*(B+1)
            flat=ram[:p]+cache[0]+cache[1]+ram[p:]
            for j in range(10):
                assert flat[3*j:3*j+3]==tape[2*j:2*j+2]+[int(j==0)]
            count+=1
    print("A108",count)

if __name__ == "__main__":
    test_A108()

# results/E/cycle109.md
def test_E109():
    g=3000
    p=49*g//50
    assert 2**(g+1)*100*(g+1)**2*3**(g//3+1)<3**(p-1)
    checks=0
    for w in range(1,128):
        assert 100*(p*w+3)<=99*g*w
        for center in range(-w,w+1):
            for anchor in (-w,w):
                for skew in (-w,w):
                    assert abs(center+anchor+skew)<=3*w
                    checks+=1
    for h in range(24,128):
        n=1000*h
        assert 100*(12*(n+2)+n+2)+99*(n+2)**2 <= 100*(n-h+2)**2
        checks+=1
    print("E109",checks)

if __name__ == "__main__":
    test_E109()

# results/X/cycle109.md
def test_X109():
    for j in range(64,288):
        n=6*j+18
        t=(n+2)**2
        assert j*(1<<(j//4+1))*(t+1)<1<<(j-1)
        assert (n+3)**2-(n+1)+1>t
        assert t+j<=(n+3)**2
    print("X109",288-64)

if __name__ == "__main__":
    test_X109()

# results/R/cycle109.md
def test_R109():
    from itertools import product
    cases=0
    for h in range(1,9):
        for sizes in product(range(1,6),repeat=4):
            x,r=1,h
            for s in sizes:
                z=x+3*r
                if s<=r:
                    assert x+3*s-1<z
                    x,r=x+3*s,r-s
                    assert x+3*r==z
                else:
                    assert x<=z
                    x+=3
            cases+=1
    print("R109",cases)

if __name__ == "__main__":
    test_R109()

# results/D/cycle110.md
def test_D110():
    from itertools import product
    cases=0
    for own in product(range(3),repeat=3):
        side=int(own.count(1)>own.count(0))
        for x,y in product(range(8),repeat=2):
            given,other=(x,y) if not side else (y,x)
            keep=sum(1<<j for j,v in enumerate(own) if v==1-side)
            assert keep.bit_count()<=1
            explicit=other&keep
            obtained=(x^y)&~keep
            assert explicit|((given^obtained)&~keep)==other
            cases+=1
    print("D110",cases)

if __name__ == "__main__":
    test_D110()

# results/A/cycle110.md
def test_A110():
    from itertools import product
    checks=0
    for B in range(1,5):
        m=2*B+1
        for a in range(-B,B+1):
            for b in range(-4*B,4*B+1):
                for i,j,h in product((-1,0,1),repeat=3):
                    p,q=a+i-h,b+j-h
                    if min(abs(p),abs(q))>B:
                        continue
                    chosen=p if abs(p)<=B else (q+B)%m-B
                    assert chosen==(p if abs(p)<=B else q)
                    checks+=1
        for z in range(10*B):
            x=max(0,z-2*B)
            for change in range(-min(z,B),B+1):
                y=max(0,z+change-2*B)
                assert y-x==max(-x,z-x+change-2*B)
                assert abs(y-x)<=abs(change)
                for a in (x,x+1):
                    route=range(x,y,1 if x<=y else -1)
                    swaps={j for j in route if (j>=a if x<y else j<a)}
                    end=y if x<y else y+1 if x>y else a
                    assert swaps==set(range(min(a,end),max(a,end)))
                    checks+=1
    print("A110",checks)

if __name__ == "__main__":
    test_A110()

# results/G/cycle111.md
def test_G111():
    count=0
    for H in range(3,30):
        for p in (0,1,H,H+1):
            for v in (0,H+1,2*H+2):
                assert max(0,p-H-1)==0 and p<4*H and v<4*H
                count+=1
    print("G111",count)

if __name__ == "__main__":
    test_G111()

# results/X/cycle111.md
def test_X111():
    from itertools import product
    checks=0
    for left,right in product(product(range(2),repeat=2), repeat=2):
        # Entries have state and side. Each visit toggles the side.
        graph={(side,q):((1-side,rows[q]),q+side) for side,rows in enumerate((left,right)) for q in range(2)}
        for a,b in product(range(9),repeat=2):
            log=[]
            dictionary={}
            proof=[]
            for side,length in enumerate((a,b)):
                node=(side,1)
                visits=[]
                for i in range(length):
                    dest,c=graph[node]
                    if i==length-1:
                        c//=2
                    if 0<i<length-1:
                        assert dictionary.setdefault(node,(dest,c))==(dest,c)
                    visits.append((node,dest,c))
                    node=dest
                proof.append((length,visits[:1],visits[-1:]))
                log.extend(visits)
            replay=[]
            for length,first,last in proof:
                replay.extend(first)
                for i in range(1,length-1):
                    node=replay[-1][1]
                    replay.append((node,*dictionary[node]))
                if length>=2:
                    replay.extend(last)
            assert replay==log
            checks+=1
    print("X111",checks)

if __name__ == "__main__":
    test_X111()

# results/D/cycle111.md
def test_D111():
    cases = 0
    for l in range(1,8):
        P = 1<<l
        def rotate(a,j):
            return ((a<<j)|(a>>(l-j)))&(P-1)
        bad = set()
        for a in range(P):
            for u in (a, (3*a+1)%P):
                for j in range(l):
                    b = a^rotate(u, (l-j)%l)
                    assert rotate(a^b,j)==u
                    bad.add((a,b))
                    cases+=1
        assert len(bad)<=2*P*l
        for a in range(P):
            for b in range(P):
                assert ((a,b) in bad)==any(rotate(a^b,j) in (a,(3*a+1)%P) for j in range(l))
    print("D111",cases)

if __name__ == "__main__":
    test_D111()

# results/E/cycle112.md
def test_E112():
    count=0
    for n in range(3,160):
        pos=n+1
        moves=n+1
        while True:
            last=pos==0
            if not last:
                pos-=1
            moves+=n+1
            if last:
                break
        assert moves+1==(n+2)**2
        count+=1
    print("E112",count)

if __name__ == "__main__":
    test_E112()

# results/L/cycle112.md
def test_L112():
    count=0
    for n in range(256):
        W=1<<n.bit_length()
        for t in range(1,n+2):
            s=u=t
            h=1
            while h<W:
                h*=2
                a=1+(t-1)//h*h
                if s==a:
                    u+=h
                else:
                    assert s==a+h//2
                    s-=h//2
                    u+=h//2
                assert (u,s)==(a+2*h-2,a)
            assert s==1 and u==2*W-1
            count+=1
    print("L112",count)

if __name__ == "__main__":
    test_L112()

# results/R/cycle112.md
def test_R112():
    count=0
    for a in range(10):
        M=1<<a
        for d in range(M):
            p=t=d+1
            w=1
            while w<M:
                b=d//w*w
                assert p==b+1 and t==b+2*w-1
                if b//w%2:
                    p-=w
                    t+=w
                else:
                    t+=2*w
                w*=2
            assert (p,t)==(1,2*M-1)
            count+=1
    for p in range(1,33):
        for v in range(p):
            for move in (-1,0,1):
                for step in (-1,0):
                    u=max(0,v+move)
                    q=max(u,p+step)
                    assert p-1<=q<=p and u<=q
                    assert q==u or q==p+step
                    count+=1
    print("R112",count)

if __name__ == "__main__":
    test_R112()

# results/X/cycle113.md
def test_X113():
    for m in range(256,384):
        n=3*m+12
        for t in range(3*((2*n+8)//9),3*n//4+1,3):
            h,last=3,t+1
            while 2*h<=n//8:
                d=t-h
                assert d<last and 2*d-t>n//2 and 2*d-4*n//5>n//4
                assert d==3*((d-9)//3)+9
                h,last=3*h,2*d-t
    print("X113",128)

if __name__ == "__main__":
    test_X113()

# results/X/cycle114.md
def test_X114():
    from itertools import product
    tests = 0
    for n in range(9):
        W = 1 << n.bit_length()
        for d in range(1,n+2):
            for run in product((-1,0,1), repeat=7):
                v = 0
                for t in range(d):
                    v = max(0,v+run[t%7])
                if v==d:
                    continue
                p,u = d,d
                for h in [0]+[1<<b for b in range(1,W.bit_length())]:
                    a = 0 if not h else (d-1)//h*h
                    end = d+1 if not h else a+2*h
                    while u<end and v<p:
                        if u>d:
                            assert p<d
                        target = p-1 if not h or p>a else p
                        v = max(0,v+run[u%7])
                        p = max(v,target)
                        u += 1
                    if p==v:
                        break
                    assert p==(a if h else d-1)
                assert p==v
                tests += 1
    print("X114",tests)

if __name__ == "__main__":
    test_X114()

# results/X/cycle115.md
def test_X115():
    from itertools import product
    checks = 0
    for P in (8,16,32,64):
        primes = [p for p in range(2,P+1)
                  if p*p>=P and all(p%i for i in range(2,p))]
        for x,y,z in product(range(8),repeat=3):
            Z = x+P*y+P*P*z
            assert Z<P**3
            collisions = 0
            for p in primes:
                r = 0
                for a,b in zip((1,P,P*P),(x,y,z)):
                    for _ in range(b):
                        r = (r+a)%p
                assert r==Z%p
                collisions += r==0
            assert Z==0 or collisions<6
            checks += 1
    print("X115",checks)

if __name__ == "__main__":
    test_X115()

# results/X/cycle116.md
def test_X116():
    from collections import Counter
    F = "000" + "010" + "100" + "101" + "001"
    checks = 0
    for p in range(2,513):
        if any(p%i==0 for i in range(2,p)):
            continue
        G = F*(p+1)
        delta = Counter(G)-Counter(F)
        assert delta and all(v%p==0 for v in delta.values())
        N = len(G)+42
        remaining = N+1
        moves = N+1
        while True:
            last = remaining==0
            if not last:
                remaining-=1
            moves+=N+1
            if last:
                break
        assert N>57 and moves+1==(N+2)**2>(len(G)+2)**2
        assert 2*(len(F)+43)+1<=(len(F)+2)**2
        checks+=1
    print("X116",checks)

if __name__ == "__main__":
    test_X116()

# results/L/cycle117.md
def test_L117():
    from itertools import product, combinations
    def vec(s):
        return [sum(''.join(s[j] for j in u)==''.join(v) for u in combinations(range(len(s)),n))%7 for n in (1,2) for v in product('01',repeat=n)]
    checks=0
    for word in map(''.join,product('01',repeat=3)):
        for moves in product((-1,0,1),repeat=7):
            i=0
            pending=False
            a=[0]*6
            for m in moves:
                def update(sign):
                    j=int(word[i-1])
                    if sign<0:a[j]=(a[j]-1)%7
                    for h in range(2):a[2+2*h+j]=(a[2+2*h+j]+sign*a[h])%7
                    if sign>0:a[j]=(a[j]+1)%7
                if pending and i: update(-1)
                assert a==vec(word[:max(i-1,0)])
                checks+=1
                if i==4:break
                if m==1 and i:update(1)
                pending=m<0
                i=max(0,i+m)
    print('L117',checks)

if __name__ == "__main__":
    test_L117()

# results/Z/cycle117.md
def test_Z117():
    total=0
    for M in range(2,13):
        for r in range(1,M):
            for n in range(1,31):
                if (n+1)%M==r:
                    continue
                start=n-(n-r)%M if n>=r else 1
                todo=[(0,0,())]
                seen=set()
                while todo:
                    i,mode,block=todo.pop()
                    if (i,mode,block) in seen:
                        continue
                    seen.add((i,mode,block))
                    if i==n+1:
                        assert block==tuple(range(start,n+1))
                        total+=1
                        continue
                    if i and mode!=2:
                        t=i if mode==0 else (i-r)%M+1
                        if t==len(block)+1:
                            block+=i,
                    for step in (-1,0,1):
                        j=max(0,i+step)
                        if step==1 and j%M==r:
                            todo.append((j,1,()))
                        elif step==-1 and i%M==r:
                            todo.append((j,2,()))
                        else:
                            todo.append((j,mode,block))
    print("Z117",total)

if __name__ == "__main__":
    test_Z117()


def edges():
    from collections import deque
    count = 0
    for n in range(1, 8):
        for data in product((0, 1), repeat=n):
            a = (0,)+data
            for p in (2, 3, 5):
                def edge_value(t):
                    return (t*t+1)*(a[t]^a[t-1])
                vals = [sum(edge_value(t) for t in range(1, i+1)) % p for i in range(n+1)]
                queue = deque([(0, 0, 0, 0)])
                seen = set()
                while queue:
                    i, last, direction, v = queue.popleft()
                    if (i,last,direction,v) in seen:
                        continue
                    seen.add((i,last,direction,v))
                    if i == n+1:
                        assert v == vals[n]
                        continue
                    t = (i + (direction < 0)) % p
                    v = (v + direction*(t*t+1)*(last ^ a[i])) % p
                    assert v == vals[i]
                    count += 1
                    for step in (-1,0,1):
                        j = max(0, i+step)
                        queue.append((j,a[i],j-i,v))
    print("PI133", count)


if __name__ == "__main__":
    edges()
