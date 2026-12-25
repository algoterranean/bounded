"""Edition 25 deterministic finite controls. Run python3 -B experiments/frontier163.py.
Models of component invariants, not an exhaustive native compiler or proof of PB.
"""
from itertools import product, combinations


def meter(indices, U, l):
    # PI-154. A new tip is written on arrival before another quotient step.
    tape = ['b'] + ['?'] * (sum(indices) + 2)
    x = ret = r = total = 0
    top0 = True
    out = []
    for i in reversed(indices):
        for j in range(i):
            equal = tape[x] == 'e' or (top0 and tape[x] == 'b')
            inc = equal and j % U == r
            assert inc == (j == total)
            if inc:
                total += 1
                r = (r + 1) % U
                if total > l:
                    out.append(total)
            if (j + 1) % U == 0:
                if inc and x:
                    tape[x] = 'i'
                x += 1
                if inc:
                    top0 = False
                    tape[x] = 'e'
        while tape[x] != 'b':
            x -= 1
            ret += 1
    assert ret == sum(i // U for i in indices)
    assert out == list(range(l + 1, max(indices, default=0) + 1))


cnt = 0
for length in range(5):
    for v in product(range(1, 8), repeat=length):
        for U in range(1, 6):
            for l in range(max(v, default=0) + 1):
                meter(v, U, l)
                cnt += 1
print('PI154', cnt)


def delayed(w, m, r, z, y, reset):
    # R171b. Explicit low-first carry and simultaneous difference.
    add, other, borrow, low = z, y if reset else w, 0, 0
    for i in range(w):
        add, a = divmod(add + (m >> i & 1), 2)
        other, b = divmod(other + (0 if reset else (r >> i & 1)), 2)
        borrow, digit = divmod(a - b + borrow, 2)
        low = min(2*w, low + (digit << i))
    assert add == other == borrow == 0
    assert low == min(2*w, m+z-(y if reset else r+w))


cnt = 0
for w in range(1, 6):
    for m in range(1 << w):
        for r in range(m+1):
            for z in range(min(w+1, (1 << w)-m)):
                if r+w <= m+z:
                    delayed(w, m, r, z, 0, False)
                    cnt += 1
                for y in range(min(w-1, m+z)+1):
                    delayed(w, m, r, z, y, True)
                    cnt += 1
print('R171-digits', cnt)


cnt = 0
for n in range(1, 5):
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    for mask in range(1 << len(pairs)):
        arcs = {p for j, p in enumerate(pairs) if mask >> j & 1}
        R = max(sum(a == x for a, b in arcs) for x in range(n))
        live = set(range(n))
        selected = set()
        while live:
            def adj(x):
                return {y for y in live if (x, y) in arcs or (y, x) in arcs}
            x = min(sorted(live), key=lambda x: len(adj(x)))
            assert len(adj(x)) <= 2 * R
            selected.add(x)
            live -= adj(x) | {x}
        assert len(selected) * (2*R+1) >= n
        assert not any(i in selected and j in selected for i, j in arcs)
        cnt += 1
print('PI155-private', cnt)

cnt = 0
for dim in range(1, 5):
    flat = {frozenset(range(1 << dim))}
    for form in range(1, 1 << dim):
        for b in (0, 1):
            flat |= {frozenset(x for x in row if (x & form).bit_count() % 2 == b)
                     for row in flat}
    assert len(flat) <= 1+4*(dim+1)*2**((dim+1)**2//4)
    cnt += len(flat)
print('PI156-flats', cnt)

cnt = 0
for size in range(1, 5):
    for histories in product(list(product(range(size), repeat=3)), repeat=2):
        known = {0}
        for h in histories:
            s = 0
            for key in h:
                s |= 1 << key
                known.add(s)
        assert len(known) <= 1 + len(histories)*size
        for h in histories:
            s = 0
            for key in h:
                s |= 1 << key
                assert s in known
            assert s.bit_count() <= size
        cnt += 1
print('PI157-masks', cnt)

cnt = 0
for k, j in product(range(1, 17), repeat=2):
    r = k+j
    delta = 6*(r+2)
    d = 45 + 9*(k-1).bit_length()+delta
    for n in range(2*d*k+6*d, 2*d*k+6*d+64):
        T = (n-1-delta)**2-1+d+2*d*(k-1)
        assert T+2*r*(n+1)+n+2 <= (n+2)**2
        cnt += 1
print('PI158', cnt)


def test_R163():
    from itertools import product
    checks=0
    for D in (1,2):
        H=4*D
        for steps in product((-1,0,1), repeat=H):
            if sum(steps)<2*D-H: continue
            for lead in range(D):
                x,p=lead,0
                for t,step in enumerate(steps):
                    p+=step
                    if t<D-lead:
                        x+=1
                        assert x>=p
                        continue
                    if x<=p+1: break
                    x-=1
                    assert 0<x-p<=2*D
                else: assert False
                checks+=1
    print("R163",checks)


test_R163()


def test_D164():
    from itertools import combinations
    count = 0
    for r in range(1,9):
        for a,b in combinations(range(1,2**r),2):
            if bin(a).count('1') != bin(b).count('1'): continue
            assert a & ~b and b & ~a
            count += 1
    print('D164',count)


test_D164()


def test_G165():
    from itertools import product
    t=2
    s=2*t
    keys=list(product(range(2**(s+1)),repeat=t))
    X=[0]+[1<<j for j in range(s)]
    def ev(a,x):
        return tuple((p&(x+(1<<s))).bit_count()&1 for p in a)
    vals=[[ev(a,x) for x in X] for a in keys]
    count=0
    for i,A in enumerate(vals):
        for B in vals[i+1:]:
            j=next(j for j in range(len(X)) if A[j]!=B[j])
            z,w=A[j],B[j]
            assert z!=w and z==A[j] and w==B[j]
            count+=1
    print(len(keys),count)


test_G165()


def test_E166():
    from itertools import product
    checks=0
    for D in (1,2):
     H=4*D
     for steps in product((-1,0,1),repeat=H):
      for lead in range(D):
       for wall in range(lead+1,D+1):
        x,p=lead,0
        for i,d in enumerate(steps):
         if i<wall-lead: x+=1
         elif x<=p+1 and d==1: break
         else: x-=1
         p+=d
         assert 0<=x-p<=2*D
         if i+1>=wall-lead and p==x: break
        else:
         assert p<2*D-H and x-p<=2*D-H-p
        checks+=1
    print("E166",checks)


test_E166()


def test_A167():
    checks=0
    for b in range(1,200):
        w=(b+2).bit_length()
        for delta in range(b+1):
            a,c=divmod(delta,2*w)
            x=t=0
            if a:
                tape=[None]*w
                for j in range(w):
                    tape[x]=((a-1)>>j)&1
                    x+=1
                x-=w
                t+=2*w
                while any(tape):
                    borrow=1
                    for j in range(w):
                        r=tape[x]-borrow
                        tape[x]=r%2
                        borrow=int(r<0)
                        x+=1
                    x-=w
                    t+=2*w
                    assert borrow==0 and t<=delta
            assert x==0 and t+c==delta
            checks+=1
    print("A167",checks)


test_A167()


def test_X168():
    N=16
    a=[1]+[0]*N
    def clauses(r,yes):
        if yes: yield r
        for t in range(3,r+1):
            yield from clauses(r-t,yes)
            yield from clauses(r-t,True)
    def count(n):
        if n==0:return 1
        return sum(count(k) for k in clauses(n-2,False))
    lits=[[1]+[0]*N for _ in range(2)]
    for n in range(1,N+1):
        for s,u in enumerate(lits,1):
            u[n]=s*sum(u[:max(0,n-2)])
        a[n]=sum((lits[1][m-2]-lits[0][m-2])*a[n-m] for m in range(5,n+1))
        assert count(n)==a[n]
    print('X168',a[N],sum(a))


test_X168()


def test_L169():
    from itertools import product
    count=0
    for r in range(1,4):
     for n in range(1,5):
      for masks in product(range(1,1<<r),repeat=n):
       for i in range(r):
        hit=[j for j,m in enumerate(masks) if (m>>i)&1]
        if len(hit)>2:break
       else:
        adj=[{j for j in range(n) if i!=j and masks[i]&masks[j]} for i in range(n)]
        alive=set(range(n)); out=[]
        while alive:
         v=min(alive,key=lambda i:len(alive&adj[i]))
         out.append(v); alive-=adj[v]|{v}
        assert len(out)*(r+1)>=n
        assert all(not (adj[v]&set(out)) for v in out)
        count+=1
    print('L169',count)


test_L169()


def test_Z170():
    from itertools import product, combinations
    count=0
    for h in range(1,4):
      words=[''.join(t) for t in product('01',repeat=h)]
      for keys in combinations(words,2):
        trie={s[:i] for s in keys for i in range(h+1)}
        for bits in product('01',repeat=5):
          data=''.join(bits)
          records={(0,0,'')}
          for _ in range(12):
            nxt=set()
            for p,b,z in records:
              assert data[:p].endswith(z)
              if p==b and p>=h and data[p-h:p] in keys:
                assert z==data[p-h:p]
              if p>0: nxt.add((p-1,b,z[:-1]))
              if p<5:
                u=max((a for a in trie if (z+data[p]).endswith(a)),key=len)
                nxt.add((p+1,max(b,p+1),u))
              count+=1
            records=nxt
    print('Z170',count)


test_Z170()


def test_R171():
    from itertools import product
    checks=0
    for w in range(1,7):
     for m in range(2**w):
      for r in range(m+1):
       for bits in product(range(2),repeat=w):
        a,b=m,r
        h,g=min(2*w,m),min(w,m-r)
        z=y=0
        reset=False
        for i,x in enumerate(bits,1):
         b=b+1 if x else 0
         y=y+1 if x else 0
         if not reset and x:
          inc=g==0
          g=max(0,g-1)
         else:
          reset=True
          inc=y>h
         assert inc==(b>a)
         z+=inc
         h=min(2*w,h+inc)
         a=max(a,b)
        d=min(2*w,m-r)
        ng=min(w,h-y) if reset else max(0,d-w)
        assert ng==min(w,a-b) and m+z==a
        assert b==(y if reset else r+w)
        checks+=1
    print("R171",checks)


test_R171()


def test_X172():
    from itertools import product
    checks=0
    for length in range(1,6):
     for b in product((0,1),repeat=length):
      a=(0,)+b
      want=[sum(a[j-1]<a[j] for j in range(1,i+1)) for i in range(length+1)]
      def go(x,last,h,t):
       nonlocal checks
       assert h==want[last]
       checks+=1
       if t==0:return
       for y in (x-1,x+1):
        if 0<=y<=length:
         j=max(x,y)
         delta=(j>last and a[last]<a[j])-(j<last and a[j]<a[last])
         go(y,j,h+delta,t-1)
      go(0,0,0,8)
    print('X172',checks)


test_X172()


def test_G173():
    V=10000
    for y in [3*V,7000,7200,7450]:
        L=3*(y+3)
        n=L+3*(V+3)
        T=1+sum(2*i+(1 if i<=L else 3) for i in range(1,n+1))
        r=(n+2)**2-T
        assert r==2*L+3 and r>=3*V+10
        assert (r>=n+2+n//3)==(y>V)
        assert (r<n-2)==(y<V)
    print("G173",4)


test_G173()


def test_E174():
    from itertools import product
    checks=0
    for n in range(1,6):
     for R in product(range(4),repeat=n):
      for steps in product((-1,1), repeat=7):
       z=best=0
       seen=set()
       for d in steps:
        if R[z]>best:
         assert z not in seen
         best=R[z]
        seen.add(z)
        z=max(0,min(n-1,z+d))
       checks+=1
    print("E174",checks)


test_E174()


def test_X175():
    from itertools import product
    count=0
    for D in (1,2):
     H=4*D
     for moves in product((-1,0,1),repeat=H):
      for a in range(D):
       for d in range(a+1,D+1):
        x,p=a,0
        for i,v in enumerate(moves):
         if i<d-a:x+=1
         elif x<=p+1 and v==1:break
         else:x-=1
         p+=v
         if i+1>=d-a and x==p:break
        else:
         delta=x-p
         assert delta>0 and H+p+delta+a==2*d
         assert moves.count(-1)>=H-2*D+1
         count+=1
    print('X175',count)


test_X175()


def test_X176():
    checks=0
    for k in range(1,13):
     for j in range(1,13):
      r=k+j
      delta=3*((4*(r+2)+2)//3)
      d=45+9*(k-1).bit_length()+delta
      for n in range(d,d+100):
       assert (n-1-delta)**2+n+(2*r+1)*(n+2)<(n+2)**2
       checks+=1
    print("X176",checks)


test_X176()
