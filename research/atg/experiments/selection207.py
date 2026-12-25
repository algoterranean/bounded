"""Edition 28 combinatorial controls. Does not simulate the full compiler."""
from itertools import product

def coverage():
    counts=[0,0,0]
    for n in range(1,5):
        for rows in product(range(1<<n), repeat=n):
            rem=(1<<n)-1
            chosen=[]
            while rem:
                a=max(rows,key=lambda x:(x&rem).bit_count())
                if 2*(a&rem).bit_count()<rem.bit_count(): break
                chosen.append(a)
                rem &= ~a
            if rem==0:
                assert len(chosen)<=n.bit_length()
                counts[0]+=1
                continue
            cols=[c for c in range(n) if rem>>c&1]
            if any(not any(x>>c&1 for x in rows) for c in cols):
                counts[1]+=1
            else:
                assert any(all(any(not(x>>c&1) for c in sample) for x in rows)
                           for sample in product(cols,repeat=n.bit_length()))
                counts[2]+=1
    assert sum(counts)==66066
    print('Coverage',*counts)

def skipped():
    flags=0
    for m in range(1,1<<8):
        for first in range(8):
            if not m>>first&1: continue
            for responses in range(8):
                cur=first
                retained=set()
                for i in (2,1,0):
                    if cur>>i&1:
                        cell={a for a in range(8) if m>>a&1 and
                              a>>(i+1)==cur>>(i+1) and not (a>>i&1)}
                        if cell and responses>>i&1:
                            cur=max(cell)
                        else:
                            retained.update(cell)
                assert all(a in retained for a in range(cur) if m>>a&1)
                flags+=1
    print('Descent',flags)

def moments():
    from math import comb
    from fractions import Fraction
    checks=0
    for n in range(1,11):
        for width in range(1,n.bit_length()):
            p=Fraction(1,1<<width)
            for r in (2,4,6):
                mu=n*p
                cm=sum(comb(n,j)*p**j*(1-p)**(n-j)*(j-mu)**r for j in range(n+1))
                assert (1-p)**n <= cm/mu**r <= r**r/mu**(r//2)
                checks+=1
    print('Moments',checks)

coverage()
skipped()
moments()

# results/D/cycle207.md
def check_D207():
    from itertools import combinations
    tests=0
    for free in combinations(range(16),9):
     for b in [0,1]:
      for d in range(4):
       s=3-d
       nodes=[v for v in range(1<<d) if {i>>s for i in free if i>>(s+1)==v}=={2*v,2*v+1}]
       if len(nodes)>=2: break
      assert len(nodes)>=2
      ones={next(i for i in free if i>>s==2*v+j) for v,c in zip(nodes,[1,b]) for j in range(1+c)}
      shift=min(t for t in range(5) if len({i>>t for i in ones})==2)
      assert shift==s+1
      assert [int(2*v+1 in {i>>s for i in ones}) for v in sorted({i>>shift for i in ones})]==[1,b]
      tests+=1
    print('D207',tests)


check_D207()

# results/X/cycle209.md
def check_X209():
    for K in range(1,13):
        for mask in range(1 << (K-1)):
            j = mask.bit_length()
            assert j < K and not (mask >> j & 1)
            assert not j or mask >> (j-1) & 1
    print("4095 level patterns")


check_X209()

# results/G/cycle212.md
def check_G212():
    nchecks=0
    for L in range(1,7):
     for t in range(L):
      for y in range(1<<L):
       def a(U):return sum(1 for V in range(1<<L) if U&~V==0 and V&~y==0 and V.bit_count()<=t)&1
       for S in range(1<<L):
        if S.bit_count()>t:continue
        assert sum(a(U) for U in range(1<<L) if U.bit_count()<=t and (y^U)&S==S)%2==(S==0)
        nchecks+=1
    print(nchecks)


check_G212()

# results/E/cycle213.md
def check_E213():
    c=0
    for n in range(1,12):
     for h in range(1,n+1):
      for v in range(1,n+1):
       for vp in range(1,min(h,v)+1):
        for b in range(vp+1):
         for d in range(v-b+1):
          for dp in range(min(d,vp-b)+1):
           skip=d-dp
           assert b+d+max(0,vp-b-dp-skip)+max(0,v-max(vp,b+d))==v
           c+=1
    assert c==98241
    print('E213',c)


check_E213()

# results/R/cycle214.md
def check_R214():
    from itertools import product
    def ok(c,a):
     return any(abs(x)<=len(a) and a[abs(x)-1]==int(x>0) for x in c)
    tests=0
    for r in range(4):
     for p in product((0,1),repeat=r):
      for c in product((1,-1,2,-2,3,-3),repeat=3):
       kept=tuple(x for x in c if abs(x)>r)
       for tail in product((0,1),repeat=3-r):
        assert ok(c,p+tail)==(ok(c,p) or ok(kept,p+tail))
        tests+=1
    print('R214',tests)
    assert tests==6912


check_R214()

# results/X/cycle216.md
def check_X216():
    marker="000"+"010100101"*4+"001"
    for i in (1,2):print(i, ['010100101010100101'[i+j:i+j+3] for j in range(0,9,3)])
    def lit(i,a):return ('010' if a else '011')+'100'*i+'101'
    def clause(*xs):return '000'+''.join(xs)+'001'
    for l in range(10,81):
     p=clause(lit(1,1))
     for i in range(1,l):
      for a in (0,1):p+=clause(lit(i,a),lit(i+1,(1-a) if i<l-1 else a))
     p+=marker
     assert p.index(marker)==len(p)-len(marker)
     s=clause(lit(8,1))
     z=clause(lit(1,1),lit(1,0),lit(1,1))
     assert len(s)==36 and len(z)==33 and not s.endswith(z)
    print('X216',len(marker),71)


check_X216()

# results/L/cycle217.md
def check_L217():
    checks = 0
    for L in range(1,65):
        for a in range(L+1):
            for b in range(L+1-a):
                assert 2*(b if 2*a>L else a) <= L
                checks += 1
    print("L217",checks)


check_L217()

# results/G/cycle218.md
def check_G218():
    from itertools import combinations,product
    Q=7
    L=6
    P=[(x,x*x%Q,x*x*x%Q) for x in range(L)]
    def h(i,a):
        c,b,d=P[i]
        return (c+b*a+d*a*a)%Q
    def msg(v):
        z=list(v)+[0]*(Q*Q)
        for a in range(Q):
            for i in range(L): z[L+Q*a+h(i,a)]^=v[i]
        return z
    count=0
    for v in product(range(2),repeat=L):
        for E in [()]+list(combinations(range(L+Q*Q),1)):
            z=msg(v)
            for j in E: z[j]^=1
            for i in range(L):
                p=[(z[L+Q*a+h(i,a)]+sum(z[j] for j in range(L) if j!=i and h(j,a)==h(i,a)))%2 for a in range(Q)]
                assert sum(b!=v[i] for b in p)<=2*len(E)
                count+=1
    print(count)


check_G218()

# results/X/cycle222.md
def check_X222():
    from itertools import product
    for p in range(2,7):
     for B in range(2,p+1,2):
      def s(a,h):
       i=next((i for i,x in enumerate(a) if x<=p-B),None)
       return sum(2*max(x-p+B,0)-B*(x>p-B) for x in a)+ (B//2)*int(i is not None and h[i])
      for a in product(range(p+1),repeat=3):
       for h in product(range(2),repeat=3):
        for j in range(3):
         if a[j]==p:
          for r,w in product(range(p+1),range(2)):
           assert s(a[:j]+(r,)+a[j+1:],h[:j]+(w,)+h[j+1:])<=s(a,h)+2
         else:
          assert s(a[:j]+(a[j]+1,)+a[j+1:],h)<=s(a,h)+2
    print('scores pass')


check_X222()

# results/A/cycle224.md
def check_A224():
    for k in range(1,15):
        for r in range(1,15):
            for d in range(1,17):
                for t in range(k,k+20):
                    assert t+(k+r)*d-(t-1)-(k-1) >= r
    print("62720 checks")


check_A224()

# results/X/cycle225.md
def check_X225():
    for q in range(1,101):
        assert 36*(q-1)**2+36*(q-1)<36*q*q
    print('100 boundaries')


check_X225()
