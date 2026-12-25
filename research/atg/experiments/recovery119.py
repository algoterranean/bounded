"""Edition 21. Finite local checks. No claim of full native simulation."""
from itertools import product
from random import Random


def shifted():
    rng = Random(119)
    checked = hits = disabled = 0
    for b in range(1, 8):
        r, period = 2*b, 2*b+1
        for case in range(30):
            mark = [1] + [rng.randrange(3) for _ in range(b-1)]
            dummy = [0]*b + mark
            mem, phys = [0]*300, [0]*300
            x, buf = 0, dummy[:]
            pending, first, enabled = False, True, True
            start = None
            label_ok = False
            # Exercise turns, stalls, false signatures and fresh trials.
            for t in range(360):
                if pending:
                    current, buf = buf[-1], [phys[x]]+buf[:-1]
                else:
                    current = phys[x]
                assert current == mem[x]
                assert buf == (dummy + mem)[x:x+r]
                assert phys[:x] == (dummy + mem)[:x]
                if x == 0:
                    enabled = first = True
                if x % period in (b, r):
                    if start is not None and abs(start-x) == b and enabled:
                        if x > start:
                            if first:
                                assert start == b and label_ok
                                first = False
                            elif label_ok:
                                enabled = False
                                disabled += 1
                        elif label_ok:
                            assert x == b
                            hits += 1
                            first = True
                    start = x
                    label_ok = True
                step = rng.choice((-1, 0, 1)) if t % 80 >= 48 else (1 if t%80 < 24 else -1)
                step = max(-x, step)
                value = rng.randrange(3)
                mem[x] = value
                pending = step < 0
                if step == 1:
                    phys[x] = buf[0]
                    buf = buf[1:]+[value]
                else:
                    phys[x] = value
                if step:
                    i = min(x, x+step)
                    if b <= i % period < r:
                        label_ok &= phys[i] == mark[i % period-b]
                x += step
                checked += 1
    assert hits and disabled
    print("PI135", checked, hits, disabled)


def packing():
    tests = 0
    for width, d in [(12,10), (100,99), (8,7)]:
        for b in range(1,50):
            for v in range(width):
                assert ((v+2*b)*d//width-v*d//width
                        <= (2*b*d+width-1)//width <= 2*b)
                tests += 1
    # Exact block margin after clearing fractional exponents.
    assert 2**300 * 3**100 < 3**297
    checked = 0
    for w in range(1,6):
        for h in range(1,5):
            for lens in product(range(1,w+1),repeat=h):
                for r in range(w):
                    pos = sum(lens[:-1])+min(r,lens[-1])
                    if h > 1:
                        pos -= min(r,lens[-1])+1
                        for j in reversed(range(h-1)):
                            assert pos == sum(lens[:j+1])-1
                            pos = max(0,pos-lens[j])
                        assert pos == 0
                    checked += 1
    print("PI136-140",tests,checked)


if __name__ == "__main__":
    shifted()
    packing()

# results/G/cycle119.md
def test_G119():
    count=0
    assert 54*3**14 < 4**14
    for j in range(1,129):
        d=(9*j+9)//10
        for dirty in range(j+1):
            clean=2*d-dirty
            assert 5*clean>=4*j
            assert 5*((clean+1)//2)>=2*j
            count+=1
    print("G119",count)

if __name__ == "__main__":
    test_G119()

# results/E/cycle119.md
def test_E119():
    from itertools import product
    from collections import deque
    count=0
    for path in product((-1,0,1),repeat=6):
        x=[0]
        for step in path:
            x.append(max(-2,min(2,x[-1]+step)))
        for mask in range(32):
            dirty={i for i in x[:-1] if mask>>(i+2)&1}
            lo,hi=min({0,x[-1]}|dirty),max({0,x[-1]}|dirty)
            todo=deque([(0,frozenset(dirty),0)])
            seen=set()
            while todo:
                p,left,r=todo.popleft()
                if p==x[-1] and not left:
                    break
                if (p,left) in seen:
                    continue
                seen.add((p,left))
                for j in range(max(lo,p-1),min(hi,p+1)+1):
                    todo.append((j,left-{p},r+1))
            assert not left and p==x[-1] and r<=6
            count+=1
    print("E119",count)

if __name__ == "__main__":
    test_E119()

# results/X/cycle119.md
def test_X119():
    cases=0
    for s in range(7):
        n=24<<s
        a=[]
        t=3
        debt=False
        done=False
        for i in range(1,n+100):
            hit=False
            if not done:
                assert 2*(len(a)+1)<=2*i
                carry=1
                for j,v in enumerate(a):
                    a[j]=(v+carry)%2
                    carry=(v+carry)//2
                if carry: a.append(1)
                value=sum(bit<<j for j,bit in enumerate(a))
                assert value==i
                hit=done=(value==n)
            r=1+int(hit)-int(debt)
            assert 0<=r<=2
            debt=hit
            t+=2*i+2*r+1
            assert t+1==(i+2)**2+2*(i==n)
            cases+=1
    print("X119",cases)

if __name__ == "__main__":
    test_X119()

# results/A/cycle120.md
def test_A120():
    from itertools import product
    count = 0
    for D in range(1,5):
        for path in product(tuple(product((-1,0,1),(0,1,2))), repeat=4):
            x=front=off=0
            tape=[0]*6
            tail=[0]
            atzero=virgin=True
            for step,trit in path:
                if tail:
                    assert tail[-1-off]==tape[x]
                    assert off==front-x
                if virgin:
                    assert tape[x]==0
                virgin &= trit==0
                if tail:
                    tail[-1-off]=trit
                    if step==1 and off==0:
                        tail.append(0)
                        if len(tail)>D:
                            tail.pop(0)
                            atzero=False
                    elif step==-1 and off==len(tail)-1:
                        if not atzero:
                            tail=[]
                    else:
                        off-=step
                tape[x]=trit
                x=max(0,x+step)
                front=max(front,x)
            count+=1
    print("A120",count)

if __name__ == "__main__":
    test_A120()

# results/D/cycle120.md
def test_D120():
    checks=0
    for i in range(24,4096):
        assert 4*((i-1).bit_length()+1)<=i
        checks+=1
    for z in range(4,512):
        B=100*z.bit_length()
        h=24+9*(2*z-1).bit_length()
        N=10*B+100
        assert (2*B-1)*(N-2*B-23)>2*h*(N+2)+2
        checks+=1
    print("D120",checks)

if __name__ == "__main__":
    test_D120()

# results/R/cycle120.md
def test_R120():
    from itertools import product
    count=0
    rows=15
    for steps in product(range(1,16),repeat=4):
        p=rows
        history=[p]
        W={0}
        for a,b in (steps[:2],steps[2:]):
            W.update((p&a,p&(a|b)))
            p&=a|b
            history.append(p)
        for j,q in enumerate(history):
            for i in range(min(j+1,2)):
                a,b=steps[2*i:2*i+2]
                assert q&history[i]==q
                for u in (0,a,a|b):
                    assert q&u in {q&w for w in W}
                if j>i:
                    assert q&(a|b)==q
                count+=1
    print("R120",count)

if __name__ == "__main__":
    test_R120()

# results/X/cycle121.md
def test_X121():
    tests=0
    for s in range(6):
        N=24<<s
        bits=[]
        debt=0
        t=3
        target=[int(c) for c in reversed(bin(N)[2:])]
        for i in range(1,N+110):
            carry=1
            for j,x in enumerate(bits):
                bits[j]=(x+carry)%2
                carry=(x+carry)//2
            bits.append(carry)
            hit=int(bits==target+[0]*(i-len(target)))
            assert hit==(i==N)
            t+=2*i+2*(1+hit-debt)+1
            debt=hit
            assert t+1==(i+2)**2+2*hit
            m=i+18
            assert 2*(m+2)**2+2<=(2*m+2)**2
            tests+=1
    print("X121",tests)

if __name__ == "__main__":
    test_X121()

# results/G/cycle122.md
def test_G122():
    total=0
    for k in range(1,8):
        full=(1<<k)-1
        seq=sorted(range(full+1),key=int.bit_count)
        for p,S in enumerate(seq):
            for q in range(p+1,len(seq)):
                T=seq[q]
                assert T not in seq[:p+1]+seq[q+1:]
                i=(T&~S)&-(T&~S)
                assert i and not (i&(S|(full^T)))
                total+=1
    print("G122",total)

if __name__ == "__main__":
    test_G122()

# results/D/cycle122.md
def test_D122():
    from itertools import product
    ops=((1,0,2,3),(0,2,1,3),(3,1,2,3))
    checks=0
    for n in range(7):
        for word in product(range(3),repeat=n):
            H=tuple(range(4))
            for z in word:
                H=tuple(H[v] for v in ops[z])
            for state in range(4):
                v=state
                for z in reversed(word):
                    v=ops[z][v]
                assert v==H[state]
                checks+=1
    for z in range(4,512):
        B=100*z.bit_length()
        h=24+9*(2*z-1).bit_length()
        N=10*B+100
        assert (2*B-1)*(N-2*B+1)>2*h*(N+2)+2
        checks+=1
    print("D122",checks)

if __name__ == "__main__":
    test_D122()

# results/E/cycle122.md
def test_E122():
    from itertools import product
    total=0
    for a,b in product(product(range(2),repeat=2),repeat=2):
        f=[a,b]
        for r in range(8):
            for bits in product(range(2),repeat=r):
                S=(0,1)
                for c in bits:
                    S=tuple(S[j] for j in f[c])
                for v in (0,1):
                    u=b[v]
                    for c in reversed(bits):
                        u=f[c][u]
                    assert S[b[v]]==u
                total+=1
    print("E122",total)

if __name__ == "__main__":
    test_E122()

# results/R/cycle123.md
def test_R123():
    checks=0
    for k in range(2,9):
        seq=sorted(range(1<<k),key=int.bit_count)
        for cap in range(1,len(seq)):
            keys=set()
            for j,S in enumerate(seq):
                h=j+((len(seq)-1-j)//cap)*cap
                if h==j:
                    continue
                T=seq[h]
                assert T & ~S
                keys.add(tuple(seq[:j+1]+seq[h+1:]))
            assert len(keys)==len(seq)-cap
            checks+=1
    print("R123",checks)

if __name__ == "__main__":
    test_R123()

# results/X/cycle123.md
def test_X123():
    from itertools import product
    tests=0
    for s in range(1,9):
        effects=set()
        for bits in product((0,1),repeat=s):
            def clause(v):
                return "00001"+str(v)+"10010101"+str(1-v)+"100101001"
            raw="".join(clause(v) for v in reversed(bits))+"000010100100101001"
            assert len(raw)==24*s+18
            history=raw[:-1]+raw[-3:-1]+raw[-1]
            rev="0"+history[::-1]
            found=tuple(int(rev[39+24*j]) for j in range(s))
            assert found==bits
            effects.add(found)
            tests+=1
        assert len(effects)==2**s
    print("X123",tests)

if __name__ == "__main__":
    test_X123()

# results/A/cycle124.md
def test_A124():
    from itertools import product
    counts=[]
    for b in range(1,5):
        words=list(product(range(3),repeat=b))
        def run(word,origin,edge,d):
            a=list(word)
            i=edge
            seen=set()
            out=[]
            while (tuple(a),i,d) not in seen:
                seen.add((tuple(a),i,d))
                out.append(int(a[i]!=0))
                if a[i]:
                    a[i]=3-a[i]
                    d=-d
                i+=d
                if i<0 and origin:
                    i=0
                if i<0 or i>=b:
                    return (d,tuple(out),tuple(int(v!=0) for v in a))
            return None
        cases={}
        for word,origin in product(words,(0,1)):
            key=(origin,tuple(int(v!=0) for v in word))
            rows=tuple(run(word,origin,i,d)
                       for i,d in product((0,b-1),(-1,1)))
            assert cases.setdefault(key,rows)==rows
        counts.append(len(cases))
    assert counts==[4,8,16,32]
    print("A124",*counts)

if __name__ == "__main__":
    test_A124()

# results/G/cycle124.md
def test_G124():
    checks=0
    for s in range(2,10):
        seq=sorted(range(1<<s),key=int.bit_count)
        for m in range(1,26):
            for h in range(1,s+1):
                old=[(1<<s)-1]*m
                bad=[0]*m
                for t in seq:
                    g=t%m
                    bad[g]+=old[g].bit_count()>=h
                    old[g]&=t
                assert max(bad)<=1+(1<<(s-h))
                checks+=1
    print("G124",checks)

if __name__ == "__main__":
    test_G124()

# results/X/cycle124.md
def test_X124():
    from itertools import product
    paths=0
    for L in range(2,17):
        for d in range(1,L):
            for h in range(2,7):
                for r in range(L):
                    pos=(h-1)*d+min(r,d)
                    for t in range(1+r):
                        if t<=min(r,d):
                            pos-=1
                    for j in range(h-1,0,-1):
                        assert pos==j*d-1
                        pos=max(0,pos-d)
                    assert pos==0
                    paths+=1
    effects=0
    for r in range(1,8):
        seen=set()
        for word in product(range(3),repeat=r):
            seen.add(tuple(int(v==a) for v in reversed(word) for a in range(3)))
        assert len(seen)==3**r
        effects+=len(seen)
    for s in range(3,10000):
        w=0
        while 3**(w+1)<=s: w+=1
        H=24*(4*w+s)
        T=(H+3)**2
        assert T-2*w>(H+1)**2-1
        for r in range(1,w+1):
            start=T-2*w
            aligned=start+((1-start)%r)
            assert aligned+r<=T
    print("X124",paths,effects)

if __name__ == "__main__":
    test_X124()

# results/G/cycle125.md
def test_G125():
    n=0
    for t in range(1,4):
        M=1<<t
        groups=[[x for x in range(M) if i>>x&1] for i in range(1,1<<M)]
        for A in groups:
            for B in groups:
                a=len(A)*len(B)
                ones=sum((x&y).bit_count()&1 for x in A for y in B)
                assert a<=M+4*min(ones,a-ones)
                n+=1
    print("G125",n)

if __name__ == "__main__":
    test_G125()

# results/X/cycle125.md
def test_X125():
    from itertools import product
    def run(block,state,i):
        a=list(block)
        while 0<=i<len(a):
            x=a[i]
            if state=="D":
                state="A"
                i-=1
            elif state=="B":
                state="C"
                i-=1
            elif state=="A" and x!=1:
                a[i]=int(x==2)
                i+=1
                state="B"
            else:
                return ("halt",int(x==1)),tuple(a)
        return (state,i),tuple(a)
    pair=[(1,)*9+(j,) for j in (2,0)]
    for s,i in product("DABC",(0,9)):
        assert run(pair[0],s,i)[0]==run(pair[1],s,i)[0]
    out=[]
    for word in pair:
        adj=(2,)*10
        a,adj=run(adj,"D",0)
        assert a==("A",-1)
        b,word=run(word,"A",9)
        assert b==("B",10)
        c,adj=run(adj,"B",0)
        assert c==("C",-1)
        out.append(run(word,"C",9)[0])
    assert out==[("halt",1),("halt",0)]
    checks=0
    for b in range(2,48):
        for r in range(1,b):
            for i in range(b):
                assert r-r*i//b<=b-i
                assert 1+r*i//b<=i+1
                checks+=1
    print("X125",8,len(out),checks)

if __name__ == "__main__":
    test_X125()

# results/X/cycle126.md
def test_X126():
    from itertools import product
    count=0
    for h in range(2,8):
        for ds in product(range(1,5), repeat=h):
            for r in range(4):
                x=sum(ds[:-1])+min(r,ds[-1])
                x-=min(r,ds[-1])+1
                for i in range(h-2,-1,-1):
                    assert x==sum(ds[:i+1])-1
                    x=max(0,x-ds[i])
                assert x==0
                count+=1
    def clause(signs):
        return "000"+"".join("01"+v+"100101" for v in signs)+"001"
    for t in range(1,128):
        pair=[clause("01")*t+clause(s)+clause("01") for s in "01"]
        diff=[i for i,(u,v) in enumerate(zip(*pair),1) if u!=v]
        a=24*t+24
        assert diff==[a+1-19] and a%8==0
        assert a+21<(len(pair[0])+2)**2
    print("X126",count,127)

if __name__ == "__main__":
    test_X126()

# results/A/cycle127.md
def test_A127():
    count=0
    for b in range(8,26):
        for r in range(1,b):
            s=2*(b-r)+6
            if s>b:
                continue
            for h in range(5):
                def coords(v):
                    q,j=divmod(v,b)
                    if q<h:
                        j=b-1-j
                    y=0 if q==h else 1+s*(abs(q-h)-1)+s*j//b
                    return (r*v//b,y)
                for v in range(10*b):
                    for step in (-1,0,1):
                        assert all(abs(i-j)<=1 for i,j in zip(coords(v),coords(max(v+step,0))))
                        count+=1
    print("A127",count)

if __name__ == "__main__":
    test_A127()

# results/X/cycle127.md
def test_X127():
    from itertools import product
    arcs=((1,2,3),(0,),(4,),(4,),(4,5),(1,2,3))
    v=[1]*6
    for _ in range(3):
        v=[sum(v[j] for j in row) for row in arcs]
    assert v==[7,3,5,5,8,7]
    assert 2**400*200**6*101**600 < 3**297*100**600
    cnt=0
    for n in range(1,7):
        for w in product(range(3),repeat=n):
            for o,i,d in product((0,1),(0,n-1),(-1,1)):
                a=list(w)
                seen=set()
                while (tuple(a),i,d) not in seen:
                    seen.add((tuple(a),i,d))
                    if a[i]==0:
                        d=-d
                    else:
                        a[i]=3-a[i]
                    i+=d
                    if o: i=max(i,0)
                    if not 0<=i<n:
                        diff={j for j in range(n) if a[j]!=w[j]}
                        assert diff in (set(),{0},{n-1},{j for j in range(n) if w[j]})
                        break
                cnt+=1
    print("X127",cnt)

if __name__ == "__main__":
    test_X127()

# results/G/cycle127.md
def test_G127():
    for B in (1000,1001,2000,7001):
        L,d=4*B,(7*B+1)//2
        assert 8*2**(B//1000)*(2*B+1)**2*6**(2*B+1)<=3**d
        assert sum(i%L>=d for i in range(3*B-1,5*B-1))>=B//2
    print("G127 checks passed")

if __name__ == "__main__":
    test_G127()
