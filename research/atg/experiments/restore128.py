"""Reproducible finite checks for Cycles 128–137. These are not machine simulations."""
from itertools import combinations, product

def local_checks():
    # PI-141 variable part of the two rewind bounds, excluding additive rounding.
    count = 0
    for L in (100000,101000,500000,1000000):
        w = 7*(L//100)+20
        assert (w+2)*10000 <= 88*8*L
        assert (w+2)*1006*1000 <= 8*9000*L
        for a,r in product(range(50),repeat=2):
            assert 2*min(a,r)<=a+r
            count+=1
    # PI-143 serialize halves then stage second halves before first halves.
    checks = 0
    for blocks in range(5,14):
        for L in (10,20,40):
            d=9*L//10
            half=L//2
            R=blocks*L
            old=[(i*i+2*i+1)%3 for i in range(R)]
            first=[old[i:i+half] for i in range(0,R,L)]
            second=[old[i+half:i+L] for i in range(0,R,L)]
            tmp=sum((row+[2]*(d-half) for row in second[4:]),[])
            a=tmp+old[len(tmp):]
            saved=[a[i:i+half] for i in range(0,len(tmp),d)]
            for j,row in enumerate(second[:4]+saved):
                a[j*L+half:(j+1)*L]=row
            for j in reversed(range(blocks)):
                a[j*L:j*L+half]=first[j]
            assert a==old
            for x in range(R):
                assert sum(1 for i in range(R,0,-1) if i<=x)==x
                checks+=1
    print('PI141-143',count,checks)

    # PI-144 test old versions with a changing exception list.
    fam=list(combinations(range(7),3))
    def frequent(ex):
        alive=[s for s in fam if all(x in s for x in ex)]
        assert alive
        return [x for x in range(7) if 2*sum(x in s for s in alive)>=len(alive)]
    n=0
    for row in fam:
        for stream in product(row,repeat=4):
            log=[]
            labels=[]
            for x in stream:
                if x not in frequent(log):
                    log.append(x)
                labels.append((len(log),frequent(log).index(x)))
            assert tuple(frequent(log[:v])[i] for v,i in labels)==stream
            n+=1
    tests=0
    for v in range(12):
        for p in range(v+1):
            for h in range(16):
                for q in range(p,min(v,p+h)+1):
                    assert max(1,v-p)<=h+max(1,v-q)
                    tests+=1
    print('PI144-145',n,tests)

if __name__ == "__main__":
    local_checks()

# results/G/cycle128.md
def test_G128():
    from itertools import product
    n=0
    for s in (40,80,400,800):
        for q in (1,37,s**8):
            assert 3*q*(5*s//4)*s*s + 3*s*s + 1 < (q+1)*(s+2)**8
        w=s.bit_length()-1
        assert 4**w <= s*s
        for j in range(1,s+1,w):
            t=min(s,j+w-1)
            assert (2*t-1)*24+6 > t
    for moves in product((-1,0,1),repeat=9):
        pos=[0]
        for a in moves:
            pos.append(max(0,pos[-1]+a))
        lo,hi=min(pos[7:]),max(pos[7:])
        sets=[]
        for j in range(1,4):
            inside=[lo-j<=x<=hi+j for x in pos]
            sets.append({i for i in range(1,len(pos)) if inside[i] and not inside[i-1]})
        assert sum(map(len,sets))==len(set.union(*sets))
        assert all(i<7 for i in set.union(*sets))
        n+=1
    print("G128",n)

if __name__ == "__main__":
    test_G128()

# results/E/cycle128.md
def test_E128():
    from itertools import product
    count = 0
    for n in range(1,7):
        for rest in product((0,1),repeat=n-1):
            labels=(1,)+rest
            for steps in product((-1,1),repeat=9):
                pos=depth=0
                for step in steps:
                    new=max(0,min(n,pos+step))
                    if new>pos:
                        depth+=labels[pos]
                    if new<pos:
                        depth-=labels[new]
                        if labels[new] and depth==0:
                            assert new==0
                    assert depth==sum(labels[:new])
                    pos=new
                count+=1
    for h in range(24,200):
        B=10*h
        for N in (20*B,20*B+1,40*B):
            assert ((N-4)//2)*(2*B-1)>2*h*(N+2)-h*h
    print("E128",count)

if __name__ == "__main__":
    test_E128()

# results/X/cycle128.md
def test_X128():
    assert 2**400*200**6*101**600 < 3**297*100**600
    trips=0
    for n in range(15,121):
        x,y,t,d=n+1,n,n+1,-1
        while True:
            if x in (0,n+1):
                if y==0:
                    break
                y-=1
                d=1 if x==0 else -1
                trips+=1
            x+=d
            t+=1
        assert t==(n+1)**2
        assert t+4*(n//3)+2<=(n+2)**2
    print("X128",trips)

if __name__ == "__main__":
    test_X128()

# results/D/cycle129.md
def test_D129():
    from itertools import product
    n=0
    lit=["010100101","011100101","010100100101"]
    for w in product(lit,repeat=6):
        for start in range(7):
            for tag in range(4):
                data=list(w)
                i=0
                for a in range(0,6,2):
                    if a>=start and w[a]!=w[a+1] and i<2:
                        data[a:a+2]=sorted(w[a:a+2],reverse=bool(tag>>i&1))
                        i+=1
                assert len("".join(data))==len("".join(w))
                ids=[a for a in range(0,6,2) if a>=start and data[a]!=data[a+1]][:2]
                assert sum((data[a]>data[a+1])<<j for j,a in enumerate(ids))==tag%(1<<i)
                n+=1
    print("D129",n)

if __name__ == "__main__":
    test_D129()

# results/A/cycle129.md
def test_A129():
    count=0
    for A in range(60):
        for R in range(60):
            for D in range(min(A,R)+1):
                assert 99*A+79*R-161*D >= 8*(A+R)
                count+=1
            for D in range(R+1):
                if 3*D<=R+3 or 300*D<=106*R:
                    assert 99*A+79*R-181*D+181 >= 5*(A+R)
                    count+=1
    print("A129",count)

if __name__ == "__main__":
    test_A129()

# results/R/cycle129.md
def test_R129():
    from itertools import product
    count=0
    for n,r,g in product(range(1,15),range(1,9),range(1,5)):
        D=2*((r+g-1)//g)*(n+1)
        assert D==sum(2*(n+1) for _ in range(0,r,g))
        Q=(n+2)**2
        for t in range(1,Q+1):
            for cost in range(0,D+1,2*(n+1)):
                if t+cost>Q:
                    assert t>Q-D
                count+=1
    for masks in product(range(1,16),repeat=3):
        used=1
        rows=[]
        for mask in masks:
            if mask & used:
                continue
            bit=mask & -mask
            assert all(not mask & prev for prev in rows)
            rows.append(bit)
            used |= bit
    print("R129",count)

if __name__ == "__main__":
    test_R129()

# results/L/cycle130.md
def test_L130():
    from itertools import combinations
    checks=0
    for s in range(3,38):
        u=3*2**s
        j=(u+2)**2
        n=15+6*j+3*j*(j+1)//2
        assert (u+1)**2+2*(u//3)<j<(u+4)**2
        assert n+2<=2*j*j
        assert (n+2)**2<(n+2)**2+n+2<(n+3)**2
        assert 10*(j+1)**4 < 11*j**4
        checks+=1
    for j in range(1,11):
        costs=[15+6*j+3*sum(S) for S in combinations(range(1,15),j)]
        assert min(costs)==15+6*j+3*j*(j+1)//2
        assert costs.count(min(costs))==1
        checks+=1
    print("L130",checks)

if __name__ == "__main__":
    test_L130()

# results/Z/cycle130.md
def test_Z130():
    checks=0
    for j in range(2,10):
        for w in range(1,9):
            a=[(w+i)%5 for i in range(j)]
            t=2*j*(sum(a)+4)
            for step in range(1,8):
                counts=[0]*j
                for p in range(t):
                    i=(p*step+w)%j
                    counts[i]+=1
                    c=(i+1+p%(j-1))%j
                    rank=i-(i>c)
                    assert rank+(rank>=c)==i
                used=sum(v*((n+2*j*(v+1)-1)//(2*j*(v+1))) for v,n in zip(a,counts))
                assert 16*(2**used)*(j-1)**t <= j**t
                checks+=1
    print("Z130",checks)

if __name__ == "__main__":
    test_Z130()

# results/X/cycle131.md
def test_X131():
    assert 7022*10000 < 88*8*100000
    assert 7022*1006*1000 < 8*9*1000*100000
    assert 99003+880 < 99990
    checks=0
    for L in range(1,17):
        for x in range(1,2*L+2):
            for off in range(-1,3*L+1):
                z=x+off
                left=set(range(max(0,x-L-1),x))
                right=set(range(x,z+L+1))
                assert set(range(max(0,z-L),z+L+1)) <= left|right
                checks+=1
    print("X131",checks)

if __name__ == "__main__":
    test_X131()

# results/G/cycle132.md
def test_G132():
    from itertools import product
    n=0
    for dim in (2,3):
        vec=list(product(range(3),repeat=dim))
        for x,y in product(vec,repeat=2):
            def lin(a,b):
                return tuple((a*u+b*v)%3 for u,v in zip(x,y))
            if len({lin(a,b) for a in range(3) for b in range(3)})!=9:
                continue
            for a in range(3):
                assert lin(a,0)==tuple(a*u%3 for u in x)
                n+=1
    assert 2**(1000+375+188+75) < 3**1140
    assert 2**1000 < 3**660
    assert 2**25 < 3**30
    print("G132",n)

if __name__ == "__main__":
    test_G132()

# results/E/cycle132.md
def test_E132():
    tests=0
    for R in range(1,300):
        for U in range(R+1):
            d=(1002*R+2000*U+2000)//3000
            for L in (100000, 234500):
                w=7*(L//100)+20
                assert (w+2)*(d+6*L)*1000 <= 3*L*(8*R+16*U+5000*L)
                tests+=1
    for N in range(15,15000,15):
        assert 1+(N*N+N+2)+1+3*N==(N+2)**2
    print("E132",tests)

if __name__ == "__main__":
    test_E132()

# results/X/cycle133.md
def test_X133():
    checks=0
    for r in range(1,60):
        for h in range(24,240,9):
            n=33*r+24+h
            p=n-h-18
            assert 3+sum(2*i+3 for i in range(1,n+1))==(n+2)**2-1
            s=(n+2)**2-(p+1)**2+1
            assert 9*s<200*h*(n+2)
            checks+=1
    print("X133",checks)

if __name__ == "__main__":
    test_X133()

# results/D/cycle133.md
def test_D133():
    n=0
    for r in range(1,8):
        size=1<<(r+1)
        for mask in range(1<<r):
            for x in range(size):
                y=x^mask
                assert y^mask==x and ((y^x)>>r)==0
                n+=1
    print("D133",n)

if __name__ == "__main__":
    test_D133()

# results/A/cycle134.md
def test_A134():
    from itertools import product
    tests=0
    for p,u in product(range(1,31),range(1,17)):
        for start in range(p):
            end=start+u*p-1
            assert end//p+1<=u+1
            tests+=1
    for w in (1,2,4,8):
        assert 3**(1000*w-w)+3**(380*w)<3**(1000*w)
        tests+=1
    assert 2**1000<3**633
    assert 750+211<970
    assert 750*1000+970*100000<980*100000
    assert 7*1211+3*380<10*980
    assert 1001*98<1000*99
    for L in (100000,200000,1000000):
        assert 10000*(7*L//100+22)<=88*8*L
        assert 10000*1006*(7*L//100+22)<80*1000*9*L
        tests+=1
    print("A134",tests)

if __name__ == "__main__":
    test_A134()

# results/R/cycle134.md
def test_R134():
    from itertools import product
    def literal(j,neg):
        return ('011' if neg else '010')+'100'*j+'101'
    count=0
    for i,j,a,b in product(range(1,8),range(1,8),range(2),range(2)):
        w='000'+literal(i,a)+literal(j,b)+'001'
        hits=[int(t%3==2 and w[t-2:t+1]=='011') for t in range(len(w))]
        for t in range(2,len(w),3):
            assert hits[t]==int(w[t]=='1' and w[t+1:t+4]=='100')
        x=0
        r=0
        for y in list(range(len(w)))+list(reversed(range(len(w))))+list(range(len(w))):
            if y>x: r+=hits[x]
            if y<x: r-=hits[y]
            x=y
            assert r==sum(hits[:x])
            count+=1
    for J in range(2,31):
        words=['000'+literal(J+1-j,0)+literal(j,0)+'001' for j in range(1,J+1)]
        for j in range(1,J):
            z=6+3*j+1
            for h in range(j,J):
                assert words[j-1][-z:]==words[h][-z:]
                assert words[j-1][-z-2:-z]!=words[h][-z-2:-z]
    print("R134",count)

if __name__ == "__main__":
    test_R134()

# results/X/cycle135.md
def test_X135():
    assert 2**20 < 3**15
    count=0
    for L in (20,60,100):
        d=9*L//10
        for n in range(230):
            r=(n+2+L-1)//L+6
            p=(r-4)*d
            for i in range(n+2):
                u=(i+n+2+L-1)//L+6
                assert u>=r and 2*p>n+1
                assert (u-4)*d+p<=10*(n+1)+40*L
                count+=1
    print("X135",count)

if __name__ == "__main__":
    test_X135()

# results/G/cycle136.md
def test_G136():
    from fractions import Fraction as F
    x=F(5,9)
    assert x*x*(1/(1-2*x**3/(1-x))-1/(1-x**3))==F(21875,22348)
    assert 9**1000 < 5**1000 * 3**537
    x=F(29,50)
    p=x**3*(1-x**6)/(1-x)
    assert x*x*sum((2*p)**i-p**i for i in range(1,41))>1
    assert 50**1000 > 29**1000 * 3**480
    assert 40*37*2*144 + 1000 < 10**6
    print("G136",17*48,18*47)

if __name__ == "__main__":
    test_G136()

# results/R/cycle137.md
def test_R137():
    from itertools import product
    checks=0
    for n in range(1,7):
        for bits in product((0,1),repeat=n):
            labels=(0,)+bits
            pairs=[i for i in range(n) if labels[i:i+2]==(0,1)]
            for moves in product((-1,1),repeat=7):
                pos=cnt=0
                prev=None
                reached=False
                for d in (1,)*(n+1)+moves:
                    nxt=pos+d
                    if not 0<=nxt<=n+1: continue
                    row=(d,labels[min(pos,nxt)])
                    if (prev,row)==((1,0),(1,1)): cnt+=1
                    if (prev,row)==((-1,1),(-1,0)): cnt-=1
                    pos,prev=nxt,row
                    assert 0<=cnt<=len(pairs)
                    if pos==n+1:
                        reached=True
                        assert cnt==len(pairs)
                    if reached and cnt==0 and pairs:
                        assert pos<=pairs[0]+1
                        break
                    checks+=1
    print("R137",checks)

if __name__ == "__main__":
    test_R137()
