"""Edition 15 finite controls. Each group is from the indicated agent report."""


# L72
from itertools import product
n=0
for table in product(range(2),repeat=8):
    for e in range(2):
        tape=table[2*e:2*e+2]
        hit=table[4+2*e:6+2*e]
        assert all(any(u[i]!=tape[i] or hit[i] for i in range(2))
                   for u in product(range(2),repeat=2)) == any(hit)
        n+=1
print("prefix",n)


# Z72
from itertools import product
count=0
for a in product(range(3),repeat=7):
    b=[x==1 for x in a]
    for f in product(range(2),repeat=4):
        v=[any(f),any(f[:2]),any(f[2:]),*f]
        local=[x==2 or (b[i]!=(b[2*i+1] or b[2*i+2] if i<3 else v[i])) for i,x in enumerate(a)]
        err=[x==2 or b[i]!=v[i] for i,x in enumerate(a)]
        for i in range(7):
            assert not local[i] or any(err[j] for j in (i,2*i+1,2*i+2) if j<7)
        assert any(local)==any(err)
        count+=1
print('decision',count)


# X72
from itertools import product
checked=0
for bits in product((0,1),repeat=7):
    leaves=bits[3:]
    truth=[0]*3 + list(leaves)
    for i in (2,1,0):
        truth[i]=truth[2*i+1] or truth[2*i+2]
    local=all(bits[i]==(bits[2*i+1] or bits[2*i+2]) for i in range(3))
    assert local==(list(bits)==truth)
    checked+=1
for p in range(3):
    b=[0,0,0]
    b[p]=1
    b[0]=b[1] or b[2]
    assert [i for i in range(3) if b[i]!=[1,0,0][i]]==[p]
print("X72",checked,3)


# D73
from itertools import product, combinations
def hit(c, a):
    return any(a[abs(i)] == (i > 0) for i in c)
def sat(f, a):
    return all(hit(c, a) for c in f)
def simplify(f):
    stack = []
    for _ in range(3):
        found = False
        for x in range(1, 4):
            p = [c-{x} for c in f if x in c]
            m = [c-{-x} for c in f if -x in c]
            if not p and not m: continue
            if p and m and len(p)+len(m)>2: continue
            stack.append((x, p, m))
            f = [c for c in f if x not in c and -x not in c]
            if p and m:
                c = p[0] | m[0]
                if not any(-i in c for i in c): f.append(c)
            found = True
            break
        if not found: break
    return f, stack
clauses = [frozenset((i+1)*a for i,a in enumerate(w) if a)
           for w in product((-1,0,1), repeat=3)]
answers = [(0,)+a for a in product((0,1),repeat=3)]
count = lifts = 0
for j in range(4):
    for f in combinations(clauses,j):
        g, stack = simplify(list(f))
        d = len({abs(i) for c in g for i in c})
        assert 6*sum(abs(i) for c in f for i in c) >= 9*d*(d+1)
        assert any(sat(f,a) for a in answers)==any(sat(g,a) for a in answers)
        for a in answers:
            if not sat(g,a): continue
            b = list(a)
            for x,p,m in reversed(stack):
                b[x] = int(any(not hit(c,b) for c in p))
                assert all(hit(c,b) for c in m) or b[x]==0
            assert sat(f,b)
            lifts += 1
        count += 1
for j in range(12,65):
    k = 2**j
    assert (k-32)*(2*j+1) >= 2*k*j
print("D73",count,lifts)


# A73
from itertools import product
checks=0
for M in range(3,10):
    for k in range(1,6):
        for r in range(1,5):
            N=M
            for j in range(r-1):
                N+=(N+2)**k
                assert N>=M**(k**(j+1))
            assert N**3>=M**(3*k**(r-1))
            checks+=1
for truth in product((0,1),repeat=3):
    for good in product((0,1),repeat=2):
        for tape in product((0,1),repeat=3):
            Q=all(a==b and b for a,b in zip(tape,truth))
            for i,j in product(range(3),repeat=2):
                bad=not truth[i] or not truth[j]
                if bad or any(good):
                    assert not Q or any(good)
                checks+=1
print("A73",checks)


# R73
from itertools import product, permutations
paths=0
for widths in product((1,2,3),repeat=4):
    radices=[(1<<b)-1 for b in widths]
    grid=1<<((15*sum(widths)+15)//16)
    for digits in product(*(range(r) for r in radices)):
        p,q=0,1
        for r,a in zip(radices,digits):
            p,q=r*p+a,r*q
        x=(grid*p+q-1)//q
        assert 0<=x<grid and p*grid<=q*x<(p+1)*grid
        for r,a in zip(radices,digits):
            y,x=divmod(r*x,grid)
            assert y==a
        paths+=1
graphs=0
for rows in product([v for v in range(32) if v.bit_count()>=4],repeat=3):
    assert any(all(r>>i&1 for r,i in zip(rows,col)) for col in permutations(range(5),3))
    graphs+=1
for d in range(200):
    for h in range(d+1):
        assert 96*(15*d+h)**2<=19*256*(9*d*d+3*h*h)//2
print("R73",paths,graphs)


# G74
from itertools import product
def gap(v):
    return max(v.count(j) for j in range(3))-v.count(0)
def rotate(v):
    d=max(range(3),key=v.count)
    return tuple((a-d)%3 for a in v),d
def dot(v,x):
    return sum(a*b for a,b in zip(v,x))
count=0
for n in range(1,6):
    for v in product(range(3),repeat=n):
        assert not gap(rotate(v)[0])
        for j,a in product(range(n),range(3)):
            assert abs(gap(v)-gap(v[:j]+(a,)+v[j+1:]))<=2
            count+=1
blocks=list(product(range(3),repeat=2))
cnt=0
for v,w,x,y in product(blocks,repeat=4):
    u,d=rotate(v)
    z,e=rotate(w)
    assert (dot(v,x)+dot(w,y)-dot(u,x)-dot(z,y)-d*sum(x)-e*sum(y))%3==0
    cnt+=1
print("G74",count,cnt)


# E74
from itertools import product
tests=0
for ops in product((-1,1),repeat=12):
    b=[2]*6
    hits=[0]*6
    for j,d in enumerate(ops,1):
        old=sum(x<<i for i,x in enumerate(b))
        for i in range(len(b)):
            hits[i]+=1
            assert hits[i] <= j//(1<<i)
            b[i]+=d
            if b[i] in (-1,5):
                b[i]-=2*d
            else:
                break
        assert old+d==sum(x<<i for i,x in enumerate(b))
        tests+=1
paths=0
for bits in product((0,1),repeat=8):
    marks=[0]*8+list(bits)
    for i in range(7,0,-1):
        marks[i]=marks[2*i]+marks[2*i+1]
    retained=sum(bool(marks[2*i] and marks[2*i+1]) for i in range(1,8))+sum(bits)
    assert retained==max(0,2*sum(bits)-1)
    for i in range(1,16):
        j=i
        enter=0
        while j>1:
            if marks[j//2] and not marks[j]: enter+=1
            j//=2
        assert enter==int(bool(sum(bits)) and not marks[i])
        paths+=1
print('E74',tests,paths)


# X74
from itertools import product
def cap(b,k,B):
    p=1
    for d in bin(k)[2:]:
        p=min(B+1,p*p)
        if d=='1': p=min(B+1,p*b)
    return p
checks=0
for b,r,s,B in product(range(2,12),range(1,10),range(1,10),range(40)):
    assert cap(b,r*s,B)==cap(cap(b,r,B),s,B)==min(B+1,b**(r*s))
    checks+=1
print('X74',checks)


# L75
from itertools import product
n=0
for c,a,b,d in product(range(8),repeat=4):
    residual=7^c
    for y in (a,b,d):
        via_free=all((c>>i)&1 or z!=i%2 or (y>>i)&1
                     for i in range(3) for z in (0,1))
        assert via_free == (residual & ~y == 0)
        n+=1
print("shared pair",n)


# X75
from itertools import product
from fractions import Fraction as Q
done=0
for G in range(12,26):
    for u in range(4,11):
        for t in range(0,u+1):
            # powers in tenths, require A polynomial and t sqrt(n) <= u
            a=G+2*u-30-3*t
            if a<=0 or t+5>u:continue
            k=Q(10+G+t,2)-u
            assert 10+t+k==G-Q(a,2)
            assert 10+t-k/2==u-Q(a,4)
            assert k>=Q(G-10,2)
            done+=1
count=0
for ops in product((-1,1),repeat=10):
    stack=[0]*200
    levels=[[0]*(2<<i) for i in range(6)]
    for j,d in enumerate(ops,1):
        b=tuple(len(s)>>i for i,s in enumerate(levels))
        bs=list(b)
        for h in range(6):
            bs[h]+=d
            if 0<=bs[h]<=4:break
            bs[h]-=2*d
        old=sum(levels[:h+1],[])
        if d==1:
            old.insert(0,j)
            stack.insert(0,j)
        else:
            assert old.pop(0)==stack.pop(0)
        for i in range(h+1):
            cut=bs[i]<<i
            levels[i]=old[:cut]
            old=old[cut:]
        assert not old
        data=sum(levels,[])
        assert stack[:len(data)]==data
        count+=1
print("X75",done,count)


# Z75
from itertools import product
def clip(b,k,cap):
    p=1
    for a in bin(k)[2:]:
        p=min(cap+1,p*p*(b if a=="1" else 1))
    return p
count=0
for b,r,d,cap in product(range(2,9),range(2,7),range(1,4),range(100)):
    p=min(cap+1,b)
    for i in range(2*d):
        p=clip(p,r,cap)
    k=(r+1)**d
    assert p==min(cap+1,b**(r**(2*d)))
    assert clip(b,k,cap)<=p
    count+=1
print('Z75 clocks', count)


# A76
from itertools import product
checks=0
for r,D,C in product(range(1,24),range(1,6),range(1,33)):
    delta=1+(C-1).bit_length()
    assert (r+1)**(D+delta) >= (r+1)**D*C*(r+1)
    assert (r+1)**(D+2) >= (r+2)*(r+1)**D
    if r>=2:
        assert r**(2*D)>=(r+1)**D
    checks+=1
print("floor",checks)


# G76
from itertools import product
count=0
for n in range(1,6):
    for base in range(1<<n):
        for edits in product(range(-1,n), repeat=3):
            result=base
            for pos in edits:
                if pos>=0:
                    result ^= 1<<pos
            assert result==sum((((base>>j)&1)^(edits.count(j)&1))<<j
                               for j in range(n))
            count+=1
print("G76",count)


# Z77
for t in range(77,85):
    assert any((t-11*i)%8==0 for i in range(t//11+1))
for b in range(1,10001):
    d=(b-1).bit_length()
    assert b<=1<<d<2*b
print("Z77",8,10000)

# PI-102. Discover an unknown runtime using a bounded timeout query.
from itertools import product
cases = 0
for times in product(range(1, 7), repeat=4):
    t = 1
    while any(v > t for v in times):
        t *= 2
    assert max(times) <= t < 2 * max(times)
    lo, hi = 0, t
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if any(v > mid for v in times):
            lo = mid
        else:
            hi = mid
    assert hi == max(times)
    cases += 1
print("timeout", cases)
