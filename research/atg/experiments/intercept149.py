"""Edition 24. Finite tests of local lemmas, no search over all programs."""
from itertools import combinations, product


def policies():
    # Every cover of a four-policy universe. Check private-index extraction.
    n = 0
    for present in range(1 << 15):
        sets = [x+1 for x in range(15) if present >> x & 1]
        def union(skip):
            u = 0
            for s in sets:
                if s != skip:
                    u |= s
            return u
        if union(0) != 15:
            continue
        for s in sets.copy():
            if union(s) == 15:
                sets.remove(s)
        for s in sets:
            private = s & ~union(s)
            assert private and all(not (private & t) for t in sets if t != s)
        for j in range(1, 6):
            assert max(s.bit_count() for s in sets)*j >= 4 or len(sets) > j
        n += 1
    print('PI150', n)


def escrow():
    # Reachable summaries for arbitrary admitted block lengths and movements.
    n = reaches = 0
    for B in (2,3,4):
        M = 3
        N = 2*B+2
        # p, x, true gain, printed debt, validation
        layer = {(0,0,0,0,False)}
        for _ in range(10):
            new = set()
            for p,x,g,l,active in layer:
                assert max(l, x+p if active else abs(p-x)) <= g
                if x == N+1:
                    assert active
                    reaches += 1
                    continue
                for s in range(1,B+1):
                    credit = g+s-1
                    for y in range(max(0,p-s),min(B,p+s)+1):
                        h = x + (int(s>=2) if active else int(y>x)-int(y<x))
                        for d in range(l, min(M,l+s)+1):
                            if min(max(M,2*B),credit)<d:
                                continue
                            new.add((y,h,credit,d,active or credit>=2*B))
                            n += 1
            layer = new
    assert reaches
    print('PI151',n,reaches)


def descriptors():
    # Every incompatible target gives a separating descriptor.
    clauses = [a for a in range(1,16) if a&3!=3 and a&12!=12]
    def val(a,c):
        return bool(c & ((1<<(a&1)) | (1<<(2+(a>>1)))))
    count = 0
    for r in (1,2,3):
        words = list(combinations(clauses,r))
        for f,t,a in product(words,words,range(4)):
            if not all(val(a,c) for c in f):
                continue
            bad = next((c for c in t if not val(a,c)),None)
            if bad is not None:
                assert (bad in t) != (bad in f)
            count+=1
    print('PI152',count)


def intercept():
    n = 0
    for v,l,g,j in product(range(10), repeat=4):
        if l>g: continue
        for w in range(v+1):
            for a in range(j+1):
                assert max(1,v-w) <= g+j+max(1,v-w-l-a)
                n+=1
    print('PI153', n)


policies()
escrow()
descriptors()
intercept()


# results/E/cycle149.md
def test_E149():
    n=0
    for k in range(1,129):
        h=24+9*(2*k-1).bit_length()
        for r in range(h,2*h):
            d=h*r+1
            assert d*(d+2-2*(h-1))>(d+1-h)**2
            assert (d+2)*d+1==(d+1)**2
            n+=1
    print(n)


test_E149()


# results/X/cycle149.md
def test_X149():
    def ticks(s):
        a = []
        t = 3
        while True:
            j = 0
            while j < len(a) and a[j] == 1:
                a[j] = 0
                j += 1
            if j == len(a):
                a.append(1)
            else:
                a[j] = 1
            t += 22+2*j
            if j == s:
                return t

    for s in range(14):
        assert ticks(s) == 1 + (24<<s)
    cases = 0
    for n in range(15,130):
        for h in [0,33,42,51,60]:
            N = n+h
            d = N+1
            a = (d+1)//2
            dec = ([1] if d%2 else []) + [2]*(d//2)
            assert sum(dec) == d and len(dec) == a
            assert 1+2*a+(d%2 == 0) == d+2
            tape = []
            def coord(t):
                return min(t%(2*d),2*d-t%(2*d))
            for j in range(a*d):
                tape.append(coord(d+j))
            for j in range(1,a*d+1):
                assert tape[-j] == coord(d+a*d+j)
            assert (d+2)*(n+1) == (n+2)**2 + h*(n+1)-1
            assert 2*a*d >= (N+2)**2-2*d-1
            cases += 1
    print("X149", cases)


test_X149()


# results/R/cycle150.md
def test_R150():
    checks=0
    for r in range(1,8):
     for i in range(2**r):
      for j in range(2**r):
       w=0,j
       C=lambda i,w:w[0] or i!=w[1]
       D=lambda i,w:(not w[0]) or (i&w[1])
       assert C(i,w)==(i!=j)
       assert not D(i,(1,0)) and D(i,w)
       checks+=1
    print("R150",checks)


test_R150()


# results/G/cycle151.md
def test_G151():
    count=0
    for f in range(40):
        for a in range(f+1):
            old=[i-3 if i<a else i+4 for i in range(f+9)]
            for j in range(f+5):
                v=old[j+3] if j<a-3 else old[j-4] if j>a+3 else j
                assert v==j
                count+=1
    assert 2**1000 < 3**975
    print("G151",count)


test_G151()


# results/A/cycle152.md
def test_A152():
    L=240
    print(4*(L+1)**5*2**L<3**200)
    c=0
    for d in range(16,1500):
     for h in [33,42,51,60,69]:
      for a in range((h+1)//2):
       if d>h+1:
        assert (d-h)*(d+2-2*a)>(d-h+1)**2
        c+=1
     for x in range(35):
      for y in range(-24,25):
       assert abs((5*x)//6-5*max(0,x+y)//6)<=20
    print(c)


test_A152()


# results/D/cycle153.md
def test_D153():
    count=0
    for z in range(4,128):
        for C in range(1,11):
            r=C+1
            assert z*z*z**(4*(r-1))+z**C*z**r<z**(4*r)
            count+=1
    print("D153",count)


test_D153()


# results/L/cycle154.md
def test_L154():
    from itertools import product
    checks=0
    for V in product(range(4), repeat=2):
        for D in product(*(range(4) for _ in V)):
            if any(d & ~v for d,v in zip(D,V)): continue
            for choice in [-1,0,1]:
                if choice>=0 and D[choice]: continue
                if choice>=0:
                    if V[choice]: assert V[choice] and not D[choice]
                else:
                    for j in range(2):
                        assert D[j] or any(not v for v in D)
            checks+=1
    print("L154",checks)


test_L154()


# results/X/cycle154.md
def test_X154():
    n=0
    for d in range(3,501,2):
     x=d
     for i in range(d+1):
        left=i<d
        for j in range(d):
            x+=(-1 if j%2==0 else 1) if left else (1 if j%2==0 else -1)
            assert 0<=x<=d
        assert x==(d-i-1 if left else 1)
        n+=1
     assert (d+2)*d+1==(d+1)**2
    print("X154",n)


test_X154()


# results/Z/cycle155.md
def test_Z155():
    n=0
    for z in range(4,17):
     for w in range(z**4, z**4*5, z**4):
      y=(z**4-1)*w//z**4
      assert 2*y**(z**4)<=w**(z**4)
      assert (z**3+1)**(z*z)<2*(z**3)**(z*z)
      n+=1
    print("Z155",n)


test_Z155()


# results/L/cycle157.md
def test_L157():
    from itertools import combinations
    count=0
    for d in range(1,7):
     for p in range(1<<d):
      for r in range(d+1):
       corrections={p^sum(1<<j for j in I) for t in range(r+1) for I in combinations(range(d),t)}
       assert corrections=={x for x in range(1<<d) if bin(x^p).count('1')<=r}
       count+=1
    print('L157', count)


test_L157()


# results/E/cycle158.md
def test_E158():
    from itertools import product
    from math import comb
    assert 2*241**2*2**240*sum(comb(240,j)*3**j for j in range(11)) < 3**210
    n=0
    for ds in product((-1,1),repeat=10):
     R=6
     p=0
     C={i:0 for i in range(-R,R)}
     T={}
     W={}
     for d in ds:
        i=p+2*d
        if i>=0:
            C[i]=W[i]=(W.get(i,0)+1)%3
        if d==1:
            T[p],C[p+R]=C.pop(p-R),T.get(p,0)
            p+=1
        elif p:
            p-=1
            T[p],C[p-R]=C.pop(p+R),T[p]
        assert all(C[i]==W.get(i,0) for i in range(p-R,p+R))
        assert all(T[j]==W.get(j-R if j<p else j+R,0) for j in T)
        n+=1
    print('E158',n)


test_E158()


# results/R/cycle158.md
def test_R158():
    from itertools import product
    count=0
    for q in range(4):
     for queue in product('01',repeat=q):
      for n in range(1,7):
       for events in product('-01',repeat=n):
        pending=''.join(queue)
        physical=''
        for c in events:
         if c!='-':pending+=c
         physical+=pending[:1]
         pending=pending[1:]
        assert len(pending)==max(0,q-events.count('-'))
        assert physical+pending==''.join(queue)+''.join(events).replace('-','')
        count+=1
    print("R158",count)


test_R158()


# results/X/cycle159.md
def test_X159():
    from itertools import combinations
    count=0
    for s in range(1,4):
     n=1<<s
     for t in range(1,n):
      for B in combinations(range(n),t):
       i=next(v for v in range(n) if v not in B)
       D=[max([u for u in B if u<=v],default=B[0]) for v in range(n)]
       assert tuple(dict.fromkeys(D))==B and i not in D
       target=9+3*sum(6+3*(j+2) for j in range(s))
       width=9+3*sum(6+3*(j+2) for j in range(s) if (i>>j)&1)
       assert target%9==0 and (target-width)%9==0 and width<=target
       count+=1
    print('X159',count)


test_X159()


# results/A/cycle159.md
def test_A159():
    from math import comb
    assert 2*241**2*2**240*sum(comb(240,j)*3**j for j in range(11)) < 3**210
    n=0
    for w in range(6000):
     for j in range(-50,51):
      if w+j>=0:
       x=49*w//50
       y=49*(w+j)//50
       assert abs(x-y)<=49
       for u in range(max(0,w//6000-2),w//6000+3):
        assert max(abs(5880*u-x),abs(5880*u+5879-x))+49<24000
       n+=1
    print("A159",n)


test_A159()


# results/X/cycle160.md
def test_X160():
    count=0
    for r in range(1,9):
        sets=sorted(range(2**r),key=int.bit_count)
        for j,t in enumerate(sets):
            for s in sets[:j]:
                i=(t&~s)&-(t&~s)
                assert i and not (i&(s|~t))
                count+=1
    print("X160",count)


test_X160()


# results/G/cycle160.md
def test_G160():
    assert 6*2**40*3**300 < 3**327
    assert 2**1000 < 3**631
    assert 30000 < 3**10
    n=0
    for B in range(1,17):
     R=2*B+2
     for q in range(201):
      for t in range(B+1):
       for s in (-1,1):
        idx=q-t+s*R
        assert -(3*B+2)<=idx<=200+3*B+2
        n+=1
    print('G160',n)


test_G160()


# results/D/cycle161.md
def test_D161():
    from itertools import product
    n=0
    for k in range(1,5):
     for masks in product(range(1,2**k),repeat=k):
      t=set(range(k))
      if any(not any(b>>i&1 for b in masks) for i in t): continue
      for i in tuple(t):
       if all(any(b>>j&1 for j in t-{i}) for b in masks): t.remove(i)
      assert all(any((b>>i&1) and not any(b>>j&1 for j in t-{i}) for b in masks) for i in t)
      n+=1
    print("D161",n)


test_D161()


# results/E/cycle162.md
def test_E162():
    for r in range(26):
        a=b=1
        for j in range(r):
            a*=(3**25-3**j)*(3**40-3**j)
            b*=3**r-3**j
        assert a%b==0 and a//b < 2*3**(r*(65-r))
        assert r*(65-r) <= 30+54*r
    n=0
    for a in range(26):
     for b in range(26):
        for c in range(26):
            for d in range(26):
                if 10*(a+b+c+d)<=4*57:
                    assert sum(r*(65-r) for r in (a,b,c,d))<=4*338
                    n+=1
    print("E162",n)


test_E162()


# results/X/cycle162.md
def test_X162():
    checks=0
    for v in range(9):
     for w in range(v+1):
      for g in range(10):
       for d in range(g+1):
        for j in range(7):
         for h in range(j+1):
          assert max(1,v-w)<=g+j+max(1,v-w-d-h)
          checks+=1
    print("X162",checks)


test_X162()
