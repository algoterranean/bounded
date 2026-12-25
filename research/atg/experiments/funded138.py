"""Local regression checks for cycles 138 through 148. Not a full machine trace proof."""
from itertools import product
def pi_checks():
    n=0
    for B in range(2,12):
        R=2*B
        for l in range(R):
            for s in range(1,R+4):
                for p in range(max(-1,l-s),min(R,l+s)+1):
                    x1=(p>0)-(p<0)
                    assert 0<=p-x1<=min(R-1,l+s-1)
                    x2=(p>B)-(p<B)
                    assert 0<=p-x2<R
                    n+=1
    # Test both orientations of the local right and left cache exchanges.
    cases=0
    for R in (2,3,4):
        for dat in product(range(3),repeat=R+1):
            for old,new in product((0,1),repeat=2):
                slot=dat[0] if old else dat[-1]
                held=dat[1:] if old else dat[:-1]
                reconstructed=(slot,)+held if old else held+(slot,)
                assert reconstructed==dat
                shifted=tuple((x+i)%3 for i,x in enumerate(reconstructed))
                dst=shifted[0] if new else shifted[-1]
                buf=shifted[1:] if new else shifted[:-1]
                assert ((dst,)+buf if new else buf+(dst,))==shifted
                cases+=1
    # Crossings measured separately on both sides, growing on completed returns.
    walks=0
    for steps in product((-1,0,1),repeat=9):
        x=0
        l,u=-2,2
        count=fees=0
        for v in steps:
            y=x+v
            if min(x,y)<l<=max(x,y) or min(x,y)<u<=max(x,y):
                fees+=1
                if x<l<=y:
                    count+=1
                    l-=2
                if y<u<=x:
                    count+=1
                    u+=2
            x=y
            assert fees==2*count+int(x<l or x>=u)
        walks+=1
    print('PI146-148',n,cases,walks)
    # PI149 compare graph test with all possible simple product-graph witnesses.
    checks=0
    for trans in product(range(2), repeat=4):
        for col in range(2):
            reach={(0,False)}
            for _ in range(4):
                reach|={(trans[2*q+i],seen or i==col) for q,seen in reach for i in range(2)}
            loop=all(trans[2*q+col]==q for q,seen in reach if seen)
            ok=True
            for path in product(range(2),repeat=4):
                seen=False
                q=0
                for i in path:
                    if i==col and seen and trans[2*q+i]!=q: ok=False
                    seen|=i==col
                    q=trans[2*q+i]
            assert loop==ok
            checks+=1
    print("PI149",checks)

if __name__ == '__main__':
    pi_checks()

# results/E/cycle138.md
def test_E138():
    count=0
    for n in range(80):
        u=n+1
        for L in (20,100):
            T=12*u+40*L
            fmax=1+(n+2)**2//T
            assert fmax<=u
            for f in range(fmax+1):
                assert f+1<=2*u
                for x in range(u+1):
                    A=2*u*f
                    Z=f*T+x
                    back=0
                    while A>=2*u:
                        A-=2*u
                        back+=T
                        Z-=T
                    assert A==0 and Z==x<=u and back==f*T
                    count+=1
    print("E138",count)

if __name__ == "__main__":
    test_E138()

# results/G/cycle138.md
def test_G138():
    from itertools import product
    n=0
    for types in product((0,1),repeat=5):
        for moves in product((-1,1),repeat=9):
            x=5
            b=c=s=0
            for dr in moves:
                y=max(0,x+dr)
                j=min(x,y)
                if x!=y and j<5 and types[j]:
                    b-=dr
                    c=max(c,b)
                    s+=1
                x=y
                assert b==sum(types[x:]) and 2*c-b<=s
                n+=1
    assert 6**10 < 3**17
    assert 40*37*2*144+1000 < 700000
    print("G138",n)

if __name__ == "__main__":
    test_G138()

# results/X/cycle138.md
def test_X138():
    from itertools import product
    count=0
    for P in (1,2,3):
        todo={(0,0,0,(0,)*7)}
        for t in range(6):
            nxt=set()
            for x,a,c,w in todo:
                assert (x==0)==(c==0)
                for v,d in product(range(3),(-1,0,1)):
                    u=w[:x]+(v,)+w[x+1:]
                    y=max(0,x+d)
                    b=v if x==0 and d>0 else a
                    z=c+(d==1 and x%P==0 and v==b)-(y<x and y%P==0 and u[y]==b)
                    assert z==sum(u[i]==b for i in range(0,y,P))
                    assert (z==0)==(y==0)
                    nxt.add((y,b,z,u))
                    count+=1
            todo=nxt
    print('X138',count)

if __name__ == "__main__":
    test_X138()

# results/A/cycle139.md
def test_A139():
    from itertools import product
    walks=slides=0
    for p in product((-1,0,1),repeat=8):
        x=[0]
        for i in p:
            x.append(x[-1]+i)
        assert 2*(max(x)-min(x))<=8+abs(x[-1])
        walks+=1
    for n in range(1,16):
        for delta in range(1,20):
            for pivot in range(n):
                a=[(i,i==pivot,i==n-1) for i in range(n)]
                old=a[:]
                a.extend([1]*delta)
                buf=[0]*delta
                for i in range(n):
                    buf.append(a[i])
                    a[i]=buf.pop(0)
                a[n:]=buf
                assert a==[0]*delta+old
                slides+=1
    assert 2**344<3**220
    print("A139",walks,slides)

if __name__ == "__main__":
    test_A139()

# results/R/cycle139.md
def test_R139():
    from itertools import product
    def desc(cl):
        return tuple(dict.fromkeys(cl))
    def check(row,cl):
        return any((row>>(lit//2)&1)==lit%2 for lit in cl)
    clauses=list(product(range(4),repeat=3))
    tests=0
    for cl in clauses:
        for row in range(4):
            assert check(row,cl)==check(row,desc(cl))
        for moves in product((-1,1),repeat=6):
            x=0
            out=[]
            for d in moves+(1,1,1):
                if d>0 and x<3:
                    out.append(cl[x])
                x=max(0,min(3,x+d))
            assert desc(out)==desc(cl)
            tests+=1
    print("R139",tests)

if __name__ == "__main__":
    test_R139()

# results/D/cycle140.md
def test_D140():
    from itertools import combinations, product
    checks=0
    for n in range(1,10):
        for raw in product(range(2),repeat=n):
            positions=[i for i,v in enumerate(raw) if v]
            for sep in range(1,5):
                greedy=[]
                for s in positions:
                    if not greedy or s-greedy[-1]>=sep:
                        greedy.append(s)
                best=max(r for r in range(len(positions)+1)
                         for q in combinations(positions,r)
                         if all(b-a>=sep for a,b in zip(q,q[1:])))
                assert len(greedy)==best
                checks+=1
    for B in range(1,25):
        for L in range(1,B+1):
            for i in range(L):
                assert i+(L-1)+(L-1-i)+1<=2*B
                checks+=1
    print("D140",checks)

if __name__ == "__main__":
    test_D140()

# results/L/cycle141.md
def test_L141():
    from itertools import product
    def best(S,fail):
        if not S or fail[0]: return None,[tuple(S)]
        x=max(S)
        missed=[]
        for i in range(3,0,-1):
            if x>>(i-1)&1:
                L=[u for u in S if u>>i==x>>i and (u>>(i-1)&1)==0]
                if L and not fail[i]: x=max(L)
                else: missed.append(tuple(L))
        return x,missed
    n=0
    for mask in range(256):
        S=[x for x in range(8) if (mask>>x)&1]
        for fail in product((0,1),repeat=4):
            x,C=best(S,fail)
            if x!=None: assert x in S
            for y in S:
                if x==None or x>y: assert any(y in U for U in C)
                n+=1
    print("L141",n)

if __name__ == "__main__":
    test_L141()

# results/Z/cycle141.md
def test_Z141():
    from itertools import product
    cnt=0
    for abc in product(range(3),repeat=6):
        occ={i for i,a in enumerate(abc) if a}
        clause={i for i,a in enumerate(abc) if a==2}
        if not clause: continue
        for w in range(8):
            bad={i for i in occ if (w>>(i//2)&1)!=i%2}
            assert (clause<=bad)==(not any((w>>(i//2)&1)==i%2 for i in clause))
            cnt+=1
    k=10
    assert len({sum(1<<i for i in range(k) if u>>i&1) for u in range(1<<k)})==1<<k
    print("Z141",cnt,1<<k)

if __name__ == "__main__":
    test_Z141()

# results/X/cycle142.md
def test_X142():
    from itertools import product
    checks=0
    for n in range(1,5):
        for raw in product(range(3),repeat=n+3):
            for P,J in ((1,1),(2,2),(3,1)):
                def W(i):
                    return raw[i] if i<len(raw) else 0
                def match(i):
                    return i%P==0 and W(i)==raw[0]
                if sum(map(match,range(n)))>J: continue
                for x in range(n+1):
                    r=len(raw)+x
                    c=sum(map(match,range(r)))%(J+1)
                    for _ in range(len(raw)):
                        r-=1
                        c=(c-match(r))%(J+1)
                    assert r==x
                    while c:
                        r-=1
                        c-=match(r)
                    assert r==0
                    checks+=1
    print('X142',checks)

if __name__ == "__main__":
    test_X142()

# results/E/cycle143.md
def test_E143():
    from itertools import product
    count=0
    for seq in product((-1,1),repeat=8):
        z=0
        a={}
        for t,s in enumerate(seq):
            nxt=z+s
            raw=min(z,nxt)
            key=(max(abs(z),abs(nxt))-1,raw<0)
            assert key==(raw if raw>=0 else -raw-1,raw<0)
            a[raw]=key
            assert len(set(a.values()))==len(a)
            z=nxt
            count+=1
    for B in (10000,20000):
        for d in (7*B//10,19*B//20):
            assert 2*(B-d)+8<d
    assert 2**344<3**220
    print("E143",count)

if __name__ == "__main__":
    test_E143()

# results/D/cycle143.md
def test_D143():
    from itertools import product
    checks=0
    for sets in product(range(8),repeat=3):
        for S in range(8):
            mask=set(range(3))
            for j in range(3):
                if S>>j&1:
                    mask &= {i for i in range(3) if sets[i]>>j&1}
            assert mask=={i for i in range(3) if S&sets[i]==S}
            checks+=1
    for m in range(1,10):
        for k in range(1,m+1):
            for a in range(1<<m):
                if a.bit_count()<k:
                    assert m-a.bit_count()>=m-k+1
                    checks+=1
    for s in range(2,25):
        for d in range(2,5):
            def bucket(m):
                a=1
                while a<m.bit_length():
                    a*=d
                return a
            assert len({bucket(m) for m in range(s,s**d+1)})<=2
            checks+=1
    print('D143',checks)

if __name__ == "__main__":
    test_D143()

# results/X/cycle145.md
def test_X145():
    def run():
        from itertools import product
        tests=0
        for R in (2,3):
            for origin in range(-4,1):
                for path in product((-1,0,1), repeat=7):
                    p=x=lo=hi=a=0
                    W={i:(i*i+origin+i)%3 for i in range(origin,20)}
                    V=W.copy()
                    C={i:W.get(i,0) for i in range(-R,R)}
                    def move(d,edit=None):
                        nonlocal x,a,C
                        b=C.copy()
                        b[x-R if a==x+1 else x+R]=V[x]
                        if edit is not None: b[p]=edit
                        a=x+int(d>0)
                        V[x]=b[x-R if d>0 else x+R]
                        C={i:b[i] for i in range(a-R,a+R)}
                        x+=d
                    for t,d in enumerate(path):
                        if x>=hi:
                            for i in range(x,x+R): V[i]=V[i+R]
                            hi+=R
                        if x<lo:
                            for i in range(x,max(x-R,origin-1),-1): V[i]=V.get(i-R,0)
                            lo-=R
                        val=(W[p]+t+1)%3
                        assert C.get(p,V[x])==W[p]
                        W[p]=val
                        y=max(origin,p+d)
                        move((y>x)-(y<x) if t%3==2 or abs(y-x)==R else 0,val)
                        p=y
                    while x!=0:
                        d=(x<0)-(x>0)
                        if lo<=x<hi: move(d)
                        else: x+=d
                    if a!=0: move(0)
                    for i in reversed(range(hi)): V[i+R]=V[i]
                    for i in range(max(lo,origin),0):
                        if i-R>=origin: V[i-R]=V[i]
                    V.update({i:v for i,v in C.items() if i>=origin})
                    assert V==W
                    tests+=1
        print("X145",tests)
    run()

if __name__ == "__main__":
    test_X145()

# results/R/cycle145.md
def test_R145():
    from itertools import combinations,product
    words=list(product(range(2),repeat=2))
    checks=0
    for k in range(1,5):
        for B in combinations(words,k-1):
            pref=()
            for i in range(2):
                pref=min((pref+(a,) for a in (0,1)),
                         key=lambda u:sum(w[:len(u)]==u for w in B))
            assert pref not in B
            checks+=1
    print("R145",checks)

if __name__ == "__main__":
    test_R145()

# results/G/cycle146.md
def test_G146():
    from itertools import permutations,product
    n=0
    for r in (1,2,3,4):
        for districts in product(range(1,1<<r),repeat=r):
            U=set(range(r))
            while U:
                i=next((i for i in U if all((districts[j]>>i)&1 for j in U)),None)
                if i is None: break
                U.remove(i)
            direct=any(all(all(districts[j]>>i&1 for j in perm[:p+1]) for p,i in enumerate(perm)) for perm in permutations(range(r)))
            assert direct==(not U)
            n+=1
    print("G146",n)

if __name__ == "__main__":
    test_G146()

# results/A/cycle147.md
def test_A147():
    from itertools import product
    n=0
    R=2
    for wall in (-7,-3,-1,0):
        for path in product((-1,0,1), repeat=8):
            p=x=a=total=0
            lo,hi=-R,R
            W={i:(i*i+i+1)%3 for i in range(wall,20)}
            C={i:W.get(i,0) for i in range(-R,R)}
            T=W.copy()
            for i in range(max(wall,lo),hi):
                T[i]=W.get(i-R if i<0 else i+R,0)
            for t,d in enumerate(path):
                addr=x-R if x<lo else x+R if x>=hi else x
                C[x+R if a==x else x-R]=T.get(addr,0)
                assert all(C[i]==W.get(i,0) for i in range(x-R,x+R+1))
                C[x]=W[x]=(t+W[x]+1)%3
                y=max(wall,x+d)
                a=x+int(y>x)
                T[addr]=C[x-R if y>x else x+R]
                C={i:C[i] for i in range(a-R,a+R)}
                if (x,y)==(hi,hi-1):
                    for i in range(hi,hi+R): T[i]=T[i+R]
                    hi+=R
                if (x,y)==(lo-1,lo):
                    for i in range(lo-1,max(lo-R,wall)-1,-1): T[i]=T.get(i-R,0)
                    lo-=R
                total+=sum({x,y} in ({j*R-1,j*R},{-j*R-1,-j*R}) for j in range(1,6))
                x=y
            assert total<=len(path)
            n+=1
    print("A147",n)

if __name__ == "__main__":
    test_A147()

# results/X/cycle147.md
def test_X147():
    def run():
        from itertools import product
        tests=clips=returns=0
        for R in (2,3):
            for w in range(-8,1):
                cases=list(product((-1,0,1),repeat=6))
                for direction in (-1,1):
                    cases.append(tuple([direction]*9+[-direction]*18+[direction]*9)*4)
                for path in cases:
                    W={i:(i*i+w+2*i)%3 for i in range(w,55)}
                    V=W.copy()
                    l,u=-R,R
                    p=x=a=0
                    C={i:W.get(i,0) for i in range(-R,R)}
                    D={}
                    for i in range(max(l,w),u):
                        V[i]=W.get(i-R if i<0 else i+R,0)
                    def addr(i):
                        return i-R if i<l else i+R if i>=u else i
                    def read(i):
                        return D.get(i,0) if addr(i)<w else V[addr(i)]
                    def shift(d,val=None,grow=True):
                        nonlocal x,a,C,l,u,returns,clips
                        old=x
                        h=addr(x)
                        b=C.copy()
                        b[x-R if a==x+1 else x+R]=read(x)
                        if val is not None: b[p]=val
                        a=x+int(d>0)
                        data=b[x-R if d>0 else x+R]
                        if h<w:
                            D[x]=data
                            clips+=1
                        else:
                            V[h]=data
                        C={i:b[i] for i in range(a-R,a+R)}
                        x+=d
                        assert abs(max(w,addr(x))-max(w,h))<=R+1
                        if grow and old==u and x==u-1:
                            assert a==u
                            for i in range(u,u+R): V[i]=V[i+R]
                            u+=R
                            returns+=1
                        if grow and old==l-1 and x==l:
                            assert a==l
                            for i in range(max(l-R,w),l): V[i]=V.get(i-R,0)
                            l-=R
                            returns+=1
                    for t,d in enumerate(path):
                        val=(W[p]+t+1)%3
                        assert C.get(p,read(x))==W[p]
                        W[p]=val
                        y=max(w,p+d)
                        shift((y>x)-(y<x) if t%3==2 or abs(y-x)==R else 0,val)
                        p=y
                        assert abs(p-x)<R
                    while x!=0: shift((x<0)-(x>0),grow=False)
                    if a!=0: shift(0,grow=False)
                    for i in reversed(range(u)): V[i+R]=V[i]
                    for i in range(max(l,w),0):
                        if i-R>=w: V[i-R]=V[i]
                    V.update({i:v for i,v in C.items() if i>=w})
                    assert V==W
                    tests+=1
        print("X147",tests,clips,returns)
    run()

if __name__ == "__main__":
    test_X147()

# results/Z/cycle148.md
def test_Z148():
    n=0
    for r in range(2,7):
        for s in range(1<<r):
            after={0}
            for i in range(r):
                after={j+(j==i) for j in after}
                after={v for j in after for v in range(j,r+1)}
            assert after=={r}
            for t in range(1<<r):
                if t&~s:
                    i=((t&~s)&-(t&~s)).bit_length()-1
                    assert (s>>i)&1==0 and (t>>i)&1==1
                    n+=1
    print("Z148",n)

if __name__ == "__main__":
    test_Z148()
