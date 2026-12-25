"""Edition 17 finite controls. Run python3 -B experiments/geometry85.py.
The final functions reproduce the independent controls in the role reports.
The role checks exercise examples, not the unbounded conclusions.
"""
from itertools import product
from pathlib import Path


def ten_cells():
    # For each partition of z enumerate every feasible list-size profile.
    best = 0
    for cls in product(range(4), repeat=4):
        for k in product(range(5), repeat=4):
            if sum(k) <= 8:
                best = max(best, sum(min(4, k[i] * cls.count(i)) for i in range(4)))
    assert best == 10
    table = [[0,1],[0,2],[1,2],[1,2]]
    guess = [0,0,1,2]
    target = {}
    remaining = list(product(range(4),repeat=2))
    for y,z in product(range(4), repeat=2):
        c = guess[z]
        if c in table[y]:
            pair = next(p for p in remaining if p[1]==c)
            target[y,z]=pair
            remaining.remove(pair)
    for y,z in product(range(4), repeat=2):
        if (y,z) not in target:
            target[y,z]=remaining.pop()
    assert len(set(target.values()))==16
    wins=0
    for x,y,z in product(range(4),repeat=3):
        b,c=target[y,z]
        msg=int(table[y][1]==guess[z])
        wins+=table[y][msg]==c==guess[z]
    assert wins==40
    print('PI111',best,wins)


def probes():
    # Test row dimension over F2, on arbitrary families of allowed sets.
    for family in range(256):
        basis={}
        for p in range(8):
            if family>>p&1:
                row = sum(1<<i for i in range(8) if i&p==i)
                while row and row.bit_length() in basis:
                    row ^= basis[row.bit_length()]
                assert row
                basis[row.bit_length()]=row
        assert len(basis)==family.bit_count()
    print('PI112',256)


def graph():
    for k,poly,a in [(1,3,1),(2,7,2),(3,11,1),(4,19,8)]:
        s=1<<k
        def mul(x,y):
            r=0
            while y:
                if y&1: r^=x
                x<<=1
                if x>=s: x^=poly
                y>>=1
            return r
        bad=[x | y<<k | mul(x,y)<<(2*k) for x,y in product(range(s),repeat=2)]
        assert max(abs(sum((-1)**((v&u).bit_count()) for v in bad))
                   for u in range(1,s**3))==s
        for x,y in product(range(s),repeat=2):
            assert (mul(x,x)^mul(a,mul(y,y))==mul(x,y)) == (x==y==0)
        assert s**3*(s+1)==s*s*(s*s+s)
    print('PI113',2,4,8,16)


def local():
    # PI-115. All characters of the curved failed set have the asserted bias.
    for k in (1,2,3):
        s=1<<k
        fail=[x|(y<<k)|(z<<(2*k)) for x,y,z in product(range(s),repeat=3)
              if ((z.bit_count()+(x&y).bit_count())%2)==0]
        assert max(abs(sum((-1)**((u&v).bit_count()) for v in fail))
                   for u in range(1,s**3))*s==len(fail)
    print("PI115",3)


def inner():
    local()
    # Small greedy sign tests with the same potential update, shortened runs.
    for ell in (1,2,3):
        for H in (1,2):
            items=[(a,s) for a in range(1,1<<ell) for s in (-1,1)]
            w=[1]*len(items)
            for _ in range(96):
                def updated(c):
                    return [b*(16*H+s*(-1)**((c&a).bit_count()))
                            for b,(a,s) in zip(w,items)]
                best=min(map(updated,range(1<<ell)),key=sum)
                assert sum(best)<=16*H*sum(w)
                w=best
    print('PI114',576)


def test_G85():
    from itertools import product

    # single-coordinate blocks (one coordinate each) and two-coordinate middle block
    def block(k, d):
        rows = {}
        for x, y, z in product(range(1 << k), repeat=3):
            if k == 1:
                a, b, c = y, z, x
                obs = ((y,z),(x,y),(x,z),(y,z))
                msg = ((),(),() if d else (y,),() if d else (x,))
                out = ((y,z),(y,x),(x^z if d else y,x),(z,y^z if d else x))
            else:
                X,Y,Z = x>>1,y>>1,z>>1
                a, b, c = x, 2*(y&1)+(z&1), 2*Y+(X^Y^Z)
                obs = ((y,z),(x,y),(x,z),(y,z))
                msg = ((x&1,),(),(),())
                out = ((2*(Y^Z)+(x&1),b),(x,2*Y),(x,2*(X^Z)),(b,2*Y))
            rows[x,y,z] = ((a,b,c), obs, msg, out)
        assert len(set(v[0] for v in rows.values())) == len(rows)
        hits = 0
        decode = {}
        for (a,b,c), obs, msg, out in rows.values():
            for i in range(4):
                key = (i, obs[i], msg[i])
                assert decode.setdefault(key,out[i]) == out[i]
            hits += out == ((a,b),(a,c),(a,c),(b,c))
        assert hits == 2**(3*k-d)
        return hits

    print("G85",block(1,0),block(1,1),block(2,1))
    for r in range(1,101):
        for C in range(2*r+1):
            d = max(0,r-C,(2*r-C+2)//3)
            u,v,w = max(r-2*d,0),min(d,r-d),max(2*d-r,0)
            assert u+2*v+w == r and v+w == d and 2*u+v <= C


def test_A85():
    from itertools import product
    for a,b in product((False,True),repeat=2):
        for g,t in product((False,True),repeat=2):
            common=(not g) or t
            rule_checks=[
                (a,b,a and b),
                (not a,not b,not (a or b)),
                (a,not a,False)]
            for u,v,w in rule_checks:
                if (common or u) and (common or v):
                    assert common or w
    def peak(events):
        live=high=0
        for arity in events:
            assert live>=arity
            live+=1-arity
            high=max(high,live)
        assert live==1
        return high
    def local(k):
        return [0,0,2]+[0,1,2]*k
    checks=0
    for x,y,d in product(range(9),range(9),range(1,5)):
        assert peak(local(x)+(local(y)+[1,2])*d)==3
        nodes=1
        for _ in range(d):
            nodes=2*nodes+3
        assert nodes==4*2**d-3
        checks+=1
    print("A85",checks)


def test_X86():
    from functools import lru_cache
    from itertools import product
    from fractions import Fraction

    def L(x):
        return ('|', x, ('!', x))
    U, V = ('&', L('a'), L('b')), ('&', L('c'), L('d'))
    H = ('&', U, V)

    @lru_cache(None)
    def expand(s, a):
        out = {(s, a)}
        if type(a) is tuple:
            if a[0] == '!':
                out |= expand(-s, a[1])
            elif a[0] == ('&' if s == 1 else '|'):
                out |= expand(s, a[1]) | expand(s, a[2])
        return out

    @lru_cache(None)
    def marked(s, a):
        if (s, a) in {(1, '1'), (-1, '0'), (-1, H)}:
            return True
        if type(a) is str:
            return False
        if a[0] == '!':
            return marked(-s, a[1])
        op, x, y = a
        if s == 1 and op == '&':
            return x == y and type(x) is tuple and x[0] == '|' and x[1] == ('!', x[2])
        if s == -1 and op == '|':
            return False
        E = expand(-s, a)
        return any((-t, b) in E or marked(-t, b) for t, b in E if b != a)

    base = ['0', '1', 'a', 'b', U, V, H, L('a'), ('!', H)]
    base += [('|', ('!', x), x) for x in base]
    for op, x, y in product('&|', base, base):
        a = (op, x, y)
        for s in (1, -1):
            E = expand(s, a)
            bad = any((-t, b) in E or marked(-t, b) for t, b in E)
            assert not bad or marked(-s, a)
            if marked(s, a):
                assert not bad and all(marked(t, b) for t, b in E)
                if len(E) == 1:
                    assert not marked(-s, x) or marked(s, y)
    assert marked(-1, ('&', 'a', H)) and not marked(1, U)

    def beta(mask):
        fail = [d for d in range(4) if mask >> d & 1]
        k = max(abs(sum((-1)**((d & r).bit_count()) for d in fail))
                for r in range(1, 4))
        return Fraction(4*((mask & 1)+k), len(fail)+k)

    def clique(adj, available):
        if not available:
            return 0
        v = min(available)
        rest = available - {v}
        return max(clique(adj, rest), 1+clique(adj, rest & adj[v]))

    words = set(product(range(4), repeat=2))
    checks = 0
    for i,j in product(range(1,16), repeat=2):
        adj = {x: {y for y in words if any(u != v and not (m >> (u^v) & 1)
                    for u,v,m in zip(x,y,(i,j)))} for x in words}
        assert clique(adj, words) <= beta(i)*beta(j)
        checks += 1
    print('X86', checks)


def test_E86():
    from itertools import product
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
    import checks as v

    # q and all rows depend only on the transducer, never on r.
    states = [("", 0, "")]
    def transition(j, i, a, b):
        t,k,w = states[j]
        emit = 0
        if i == 3:
            return len(states),0,0,1,1,1,0
        if i:
            if k == 3 and w:
                emit,w = 1+int(w[0]),w[1:]
            t += str(i-1)
            if len(t) == 3:
                if t[:2] == "01":
                    if k < 3:
                        w += str(1-int(t[2]))
                    if k == 2:
                        y,z,x = w
                        w = y+x+y+z+y+z+x+z
                    if k == 3:
                        w = ""
                    k = (k+1)%8
                t = ""
        key = t,k,w
        if key not in states:
            states.append(key)
        return states.index(key),0,0,2,1,1,emit

    # On malformed input, the fourth sign may occur before the queue drains.
    # Drop any residual bits on that sign.
    for j,_ in enumerate(states):
        for i in (1,2):
            transition(j,i,0,0)
    q = len(states)
    e = v.table(q,transition)
    assert len(states)==q
    for r in (1,2):
        for data in product((0,1),repeat=3*r):
            clauses,out = [],""
            for j in range(r):
                x,y,z = data[3*j:3*j+3]
                for i,b in zip((1,4,2,3,7,6,5,8),(y,z,x,y,x,z,y,z)):
                    clauses.append([(8*j+i)*(2*b-1)])
                out += "".join(map(str,(y,x,y,z,y,z,x,z)))
            F = v.cnf(clauses)
            assert len(F)==96*r*r+108*r and v.V(F,out)
            assert v.run(e,F)==(True,out,len(F)+2)
    for s in range(65):
        for B in range(2*s+1):
            a = max(0,s-B)
            u = min(max(B-s,0),s//2)
            b = s-a-2*u
            extra = int(3*u+b<B and b>0)
            assert a+b+2*u == s and 3*u+b+extra<=B
            assert 4*a+b-extra == max(0,4*s-3*B,3*s-2*B)
    print("E86",q,len(e),72)


def test_R86():
    from itertools import product
    from collections import Counter

    def closure(F,d):
        V=[i for i in range(-d,d+1) if i]
        R={(i,i) for i in V}
        for u,v in F:
            R.update(((-u,v),(-v,u)))
        for t in V:
            R |= {(i,j) for i in V for j in V if (i,t) in R and (t,j) in R}
        return R

    def sat(F,b):
        return all(any(b[abs(i)-1]==(i>0) for i in c) for c in F)

    V=(-2,-1,1,2)
    B=[(i,i) for i in V]+list(product((-1,1),(-2,2)))
    for t in range(256):
        F=[c for j,c in enumerate(B) if t>>j&1]
        R=closure(F,2)
        key={i:(sum((j,i) in R for j in V),min(j for j in V if (i,j) in R and (j,i) in R)) for i in V}
        b=[key[i]>key[-i] for i in (1,2)]
        okay=all(key[i]!=key[-i] for i in (1,2))
        assert okay==any(sat(F,w) for w in product((0,1),repeat=2))
        assert not okay or sat(F,b)

    def check(labels):
        group=''.join(x*3 for x in labels)
        mask=[i%2 for i in range(24)]
        L=[-i if mask[i-1] else i for i in range(1,25)]
        F=[]
        for i,g in enumerate(group):
            C=[j for j,h in enumerate(group) if h==g]
            for k in range(1,6):
                F.append((-L[i],L[C[(C.index(i)+k)%len(C)]]))
        assert len(set(F))==120 and all(v==10 for v in Counter(abs(i) for c in F for i in c).values())
        assert 3*sum(6+abs(i)+abs(j) for i,j in F)==15*24*31
        assert [u>0 for u,v in F[::5]]==mask and sat(F,mask)
        R=closure(F,24)
        for i,j in product(range(24),repeat=2):
            assert ((L[i],L[j]) in R)==(group[i]==group[j])
        for bits in product((0,1),repeat=3):
            assert sat(F,[mask[i]^bits[int(g)] for i,g in enumerate(group)])
        S=[{j for j,p in enumerate(labels) if str(i) in p} for i in range(3)]
        return [sum(bool(s & U and s-U) for s in S) for U in [{j for j in range(4) if m>>j&1} for m in range(1,8)]]
    a=check(('12','01','02','12'))
    assert a==check(('01','02','02','12'))
    print("R86",256,15*24*31,a)


def test_D87():
    from itertools import product
    count = 0
    for s in range(1,4):
        bits = list(product((0,1), repeat=s))
        extra = 2
        for mask in range(1 << len(bits)):
            good = set(a for i,a in enumerate(bits) if (mask>>i)&1)
            default = (1,) + (0,)*(s+extra)
            sols = {(d,)+v for d in (0,1)
                    for v in product((0,1), repeat=s+extra)
                    if (d or v[:s] in good) and (not d or not any(v))}
            outputs = {h if h in sols else default
                       for h in product((0,1), repeat=1+s+extra)}
            assert outputs == sols
            assert sum(a < default for a in sols) == len(good)*(1<<extra)
            assert (min(sols) < default) == bool(good)
            count += 1
    print("D87", count)


def test_Z87():
    tests=0
    for q in range(1,10):
        w=(q+1).bit_length()
        for x in range(1<<q):
            s='1'*q+'0'+''.join((format(q+((x>>j)&1),f'0{w}b')+'000001010100')*36 for j in range(q))
            assert len(s)+1==q+2+36*q*(w+12)
            z=0
            for j in range(q):
                pos=q+1+36*j*(w+12)
                z+=(int(s[pos:pos+w],2)-q)<<j
            assert z==x
            tests+=1
    print('Z87',tests)


def test_G88():
    from math import isqrt
    for r in range(1,33):
        n=1<<r
        for h in range((r-1)//2+1):
            V=r-2*h-1
            v,w=V//2,(V+1)//2
            b=1<<(w-v)
            L=isqrt(n//b)
            assert (1<<(h+v))<=L and b*L*L<=n and L<<w<=n
            if r<=8:
                edges=set()
                for g in range(1<<h):
                    rows=[0]*L
                    cols=[0]*(b*L)
                    for i in range(L):
                        for d in range(g<<v,(g+1)<<v):
                            for t in range(b):
                                j=b*((i+d)%L)+t
                                assert (i,j) not in edges
                                edges.add((i,j))
                                rows[i]+=1
                                cols[j]+=1
                    assert set(rows)=={1<<w} and set(cols)=={1<<v}
    for n in (2,8,32,128):
        m=isqrt(4*n)+1
        f=lambda i:min(n,i*i//4)
        a=[0]
        for t in range(1,2*n+1):
            a.append(max(f(i)+a[t-i] for i in range(1,t+1)))
        def value(k):
            u,v=divmod(2*n-k*m,m-1)
            return k*n+u*f(m-1)+f(v)
        assert a[-1]==max(value(k) for k in range(2*n//m+1))
        print(n,a[-1])


def test_E88():
    from itertools import product

    total = 0
    for cells in product((0,1),repeat=12):
        N = [cells[4*i:4*i+4] for i in range(3)]
        seen = {}
        for S in product((0,1),repeat=3):
            A = [all(not S[i] or not N[i][u] for i in (0,1)) for u in range(4)]
            B = [not S[2] or not N[2][u] for u in range(4)]
            P = tuple(u for u in range(4) if A[u] and B[u])
            sig = tuple(sum(A[u]*row[u]*B[u] for u in range(4)) for row in N)
            assert seen.setdefault(sig,P) == P
            total += 1
    print("E88",total)


def test_X89():
    from itertools import product
    from functools import lru_cache

    def mul(a,b):
        x = (a if b&1 else 0) ^ (a<<1 if b&2 else 0)
        return x^7 if x&4 else x

    def chi(a):
        return 1-2*(a&1)

    for a,b,c in product(range(4), repeat=3):
        val = sum(chi(mul(a,x)^mul(b,y)^mul(c,mul(x,y)))
                  for x,y in product(range(4), repeat=2))
        assert abs(val) == (4 if c else 16 if a==b==0 else 0)
    for x,y in product(range(4), repeat=2):
        assert (mul(x,x)^mul(2,mul(y,y)) == mul(x,y)) == (x==y==0)

    @lru_cache(None)
    def E(s,A):
        out = {(s,A)}
        if type(A) is tuple:
            if A[0] == '!':
                out |= E(-s,A[1])
            elif A[0] == ('&' if s>0 else '|'):
                out |= E(s,A[1]) | E(s,A[2])
        return out

    def clash(D):
        return any((-s,a) in D for s,a in D)

    def succeeds(F, ext=None):
        D = E(-1,F) | {(1,'1'),(-1,'0')}
        if ext is not None:
            D |= E(1,('&',('|',('!','p'),ext),('|',('!',ext),'p')))
        while not clash(D):
            old = D.copy()
            for s,A in old:
                if type(A) is tuple and A[0] == ('|' if s>0 else '&'):
                    for i in (1,2):
                        if clash(D|E(s,A[i])):
                            D |= E(s,A[3-i])
            if D == old:
                return False
        return True

    R = ('&','1','1')
    H = ('&',R,R)
    L = ('|','a',('!','a'))
    assert succeeds(L) and succeeds(R) and not succeeds(H)
    assert succeeds(('&',L,R)) and not succeeds(('&',R,('&',L,L)))
    base = ('0','1','a','b',R,H,L,('!','a'))
    checks = 0
    for op,x,y,b in product('&|',base,base,base):
        F = (op,x,y)
        assert succeeds(F) == succeeds(F,b)
        checks += 1
    print('X89',checks)


def test_L89():
    tests=0
    for x in range(4096):
        Q=max(2,x.bit_length())
        q=1<<(Q-1).bit_length()
        assert Q<=q<2*Q and q&(q-1)==0
        w=(q+1).bit_length()
        rows=''.join((format(q+((x>>j)&1),f'0{w}b')+'000001010100')*36 for j in range(q))
        r=36*(w+12)
        assert len(rows)==q*r
        assert sum((int(rows[j*r:j*r+w],2)==q+1)<<j for j in range(q))==x
        tests+=1
    for Q in range(1,4097):
        q=Q+int(Q>=2 and (Q&(Q-1))==0)
        assert Q<=q<=Q+1 and (q==1 or q&(q-1))
        tests+=1
    print('L89',tests)


def test_A90():
    from itertools import product
    from functools import lru_cache

    @lru_cache(None)
    def E(s,A):
        out = {(s,A)}
        if type(A) is tuple:
            if A[0] == '!':
                out |= E(-s,A[1])
            elif A[0] == ('&' if s>0 else '|'):
                out |= E(s,A[1]) | E(s,A[2])
        return out

    def clash(D):
        return any((-s,a) in D for s,a in D)

    def succeeds(F):
        D = E(-1,F) | {(1,'1'),(-1,'0')}
        while not clash(D):
            old = D.copy()
            for s,A in old:
                if type(A) is tuple and A[0] == ('|' if s>0 else '&'):
                    for i in (1,2):
                        if clash(D|E(s,A[i])):
                            D |= E(s,A[3-i])
            if D == old:
                return False
        return True

    def unary(x):
        return clash(E(-1,x)|{(1,'1'),(-1,'0')})
    atoms=['a','b','0','1']
    pool=atoms+[('!',x) for x in atoms]
    pool += [(o,x,y) for o,x,y in product('&|',pool,pool)]
    pool += [('&',('&','1','1'),('&','1','1'))]
    n=0
    for x,y in product(set(pool),repeat=2):
        ok=(unary(x) and succeeds(y)) or (unary(y) and succeeds(x))
        assert succeeds(('&',x,y))==ok
        n+=1
    print('A90',n)


def test_D90():
    from itertools import product
    from math import isqrt
    count = 0
    for mask in range(1<<12):
        rows = [(mask>>(4*i))&15 for i in range(3)]
        for j in range(4):
            # j is a candidate private opposite probe for row 0.
            if not (rows[0]>>j)&1: continue
            if any((v>>j)&1 and (rows[0]&~v) for v in rows): continue
            seen = {}
            for X in range(8):
                P = 15
                for i,R in enumerate(rows):
                    if X>>i&1: P &= ~R
                sig = (P>>j&1, *( (P&r).bit_count() for r in rows[1:]))
                assert seen.setdefault(sig,P) == P
                count += 1
    for n in (2,8,32):
        table = [[0]*(n+1) for _ in range(n+1)]
        for a,b in product(range(1,n+1), repeat=2):
            table[a][b] = max(min(n,i*j)+table[a-i][b-j]
                              for i in range(1,a+1) for j in range(1,b+1))
        print(n,table[n][n])
    print("D90",count)


def test_R90():
    # GF(16), d=8. Check all outer characters and nested prefix reuse.
    def mul(x,y):
        z=0
        for _ in range(4):
            if y&1:z^=x
            y>>=1
            x=(x<<1)^(19 if x&8 else 0)
        return z
    def val(a,j):
        if not j:return 1
        x=a
        for b in range(3-j):
            y=1<<b
            for h in range(b):
                y=mul(y,y^s[h])
            x=mul(x,x^y)
        return x
    s=[]
    for b in range(3):
        t=1<<b
        for z in s:t=mul(t,t^z)
        s.append(t)
    def row(a):
        v=[1]
        for j in (1,2,3):
            u=val(a,j)
            z=u
            for _ in range(1<<(j-1)):
                v.append(z)
                z=mul(z,mul(u,u))
        return v
    for a in range(16):
        for j in range(4):
            b=(a>>(3-j))<<(3-j)
            assert row(a)[:1<<j]==row(b)[:1<<j]
    def zero(a,m):
        r=0
        for j,z in enumerate(row(a)):
            if m>>j&1:r^=z
        return r==0
    roots=max(sum(zero(a,m) for a in range(16)) for m in range(1,256))
    assert roots<=7
    print("R90",roots,255)


def test_E91():
    from itertools import product
    R,L = 64,4096
    def mul(a,b):
        v = 0
        while b:
            if b & 1:
                v ^= a
            b >>= 1
            a = (a << 1) ^ (67 if a & 32 else 0)
        return v

    assert all(any(mul(a,b)==1 for b in range(1,R)) for a in range(1,R))
    def row(x):
        p = mul(x,x^1)
        q = mul(p,p^6)
        return (1,q,p,mul(mul(p,p),p),x)
    def dot(a,b):
        return (a&b).bit_count()%2
    def chi(a,b):
        return 1-2*dot(a,b)
    for j in range(4):
        for a in range(R):
            assert row(a)[:1<<j] == row((a>>(3-j))<<(3-j))[:1<<j]
    W = [[0,0]]+[[L,L] for _ in range(1,R)]
    seq = []
    for t in range(L):
        A = [p-m for p,m in W]
        for b in (1,2,4,8,16,32):
            for i in range(R):
                if not i&b:
                    A[i],A[i+b] = A[i]+A[i+b],A[i]-A[i+b]
        c = A.index(min(A))
        if t in (0,1,7,L-1):
            assert A == [sum((p-m)*chi(i,z) for i,(p,m) in enumerate(W)) for z in range(R)]
        seq.append(c)
        for i,(p,m) in enumerate(W):
            sign = chi(i,c)
            W[i] = [(p*(16+sign)+15)//16,(m*(16-sign)+15)//16]
        assert sum(map(sum,W))<=4*R*L
    bias = max(abs(sum(chi(i,c) for c in seq)) for i in range(1,R))
    assert 8*bias<=L
    F = ((1,-5,1),(2,4),(-3,3),(-2,),(5,-1))
    def sat(c,z):
        return all(any(dot(c,row(z)[abs(i)-1])==(i>0) for i in C) for C in F)
    for c in set(seq):
        last = []
        for C in F:
            v = {0:False}
            h = 0
            for j in range(4):
                part = [i for i in C if (abs(i)-1).bit_length()==j]
                if part:
                    v = {k:v[k>>(3+j-h)] or any(
                        dot(c,row(k<<(3-j))[abs(i)-1])==(i>0) for i in part)
                         for k in range(8<<j)}
                    h = 3+j
            last.append((6-h,v))
        assert all(sat(c,z)==all(v[z>>s] for s,v in last) for z in range(R))
    print("E91",len(set(seq)),bias)


def test_R91():
    def dot(x,y):
        return (x&y).bit_count()%2
    for k in range(1,33):
        vectors=[(1<<i,(1<<(i+j))-1) for i in range(k) for j in (0,1)]
        vectors.append((0,(1<<k)-1))
        code=[(0,0,0)]+[(x,y,1^dot(x,y)) for x,y in vectors]
        assert len(code)==2*k+2
        for i,(x,y,z) in enumerate(code):
            for a,b,c in code[:i]:
                assert (z^c^dot(x^a,y^b))==1
    print("R91",32,len(code))


if __name__ == "__main__":
    ten_cells()
    probes()
    graph()
    inner()
    test_G85()
    test_A85()
    test_X86()
    test_E86()
    test_R86()
    test_D87()
    test_Z87()
    test_G88()
    test_E88()
    test_X89()
    test_L89()
    test_A90()
    test_D90()
    test_R90()
    test_E91()
    test_R91()
