"""Finite controls for cycles 192–206. None is a full simulation theorem."""
from itertools import product

def rewind_trials():
    # Exhaust every three-action work trace over two active cells and fresh blanks.
    # Include hidden left clipping and repeated edits. Use one work tape here,
    # because restoration on the two tapes is a parallel product.
    count = 0
    for old in product(range(3),repeat=2):
        for start in range(4):
            for actions in product(product((-1,0,1),range(3)),repeat=3):
                a=list(old)+[0]*6
                orig=a.copy()
                x=start
                records=[]
                for move,y in actions:
                    z=max(0,x+move)
                    records.append((a[x],z-x))
                    a[x]=y
                    x=z
                for value,delta in reversed(records):
                    x-=delta
                    a[x]=value
                assert a==orig and x==start
                count+=1
    print("Restored traces",count)

def corrections():
    # Exhaust one arbitrary prefix clause and tail clause on three variables.
    c=0
    rows=list(product((-1,0,1), repeat=3))
    def hit(row,cl):
        return any(x==y and x for x,y in zip(row,cl))
    def touch(row,cl):
        return any(x and y for x,y in zip(row,cl))
    def maximum(cl):
        return max(i+1 for i,x in enumerate(cl) if x)
    for p,s in product(rows,repeat=2):
        if not any(p) or not any(s): continue
        v0=maximum(p)
        v=max(v0,maximum(s))
        for row in rows:
            if not hit(row,s) or (touch(row,p) and not hit(row,p)): continue
            for a in product((-1,1),repeat=v0):
                if not hit(a,p): continue
                y=tuple(row[i] or (a[i] if i<v0 else -1) for i in range(v))
                assert hit(y,p) and hit(y,s)
                for base in range(v0+1):
                    for already in range(base,v+1):
                        # Model the forced-prefix guard, including overshoot of v0.
                        for earlier in range(base,min(already,v0)+1):
                            emitted=y[:already]+y[max(already,earlier):v0]+y[max(already,v0):]
                            assert y==emitted
                            c+=1
    print("Overrides and suppression",c)
rewind_trials()
corrections()


# results/E/cycle192.md
def check_E192():
    U='000010100101001'
    M='000010100101011100101001'
    assert M not in U*3
    checks=0
    for D in range(69,301,3):
        t=(D-24)//3
        z=15+(t-15)%5
        assert z in (5+5+5,8+8,17,5+5+8,5+14) and t>=z
        for L0 in (100,200,300):
            L=L0+(L0+D)%2
            p=len(U)*L+len(M)+1
            n=p+D-1
            for H in (4*D,4*D+1):
                assert n%2==0 and p>H+1
                a=2*p+n+2*(n-p)+n*n+n+4
                assert a==(n+2)**2 and a+15+30*n+270==(n+17)**2
                assert p+D-(H-D)-(p-H)==2*D
                checks+=1
    print('E192',checks)


check_E192()


# results/R/cycle193.md
def check_R193():
    from itertools import product
    for t in range(1,7):
        for steps in product((-1,0,1),repeat=t-1):
            x=peak=0
            for move in steps:
                x=max(0,x+move)
                peak=max(peak,x)
            if x==0 or x!=peak: continue
            n=x
            for bits in product((0,1),repeat=t):
                x=z=late=0
                for move,bit in zip(steps+(1,),bits):
                    y=max(0,x+move)
                    if z<=1: z=max(0,z+1-(y-x))
                    if z>1: late+=bit
                    x=y
                a=sum(bits[:2*(n+1)])
                d=sum(bits)-a
                assert d<=late
                if late<=2: assert (sum(bits)%3-a%3)%3==d
    print("R193 OK")


check_R193()


# results/G/cycle194.md
def check_G194():
    from itertools import product
    spaces = [{0, v} for v in range(1, 5)] + [{0, 1, 2, 3}, {0, 1, 4, 5}, set(range(8))]
    def dot(w, x):
        return (w & x).bit_count() % 2
    tests = 0
    for triple in product(spaces, repeat=3):
        for v in range(8):
            prior, offsets = {0}, set(range(8))
            for rhs, W in enumerate(triple, 1):
                if all(dot(w, v) for w in (W & prior) - {0}):
                    for x in (0, v):
                        feasible = {z for z in offsets if all(dot(w, z ^ x ^ rhs) == 0 for w in W)}
                        if feasible:
                            offsets = feasible
                            break
                    else:
                        raise AssertionError((triple, v))
                prior = {a ^ b for a in prior for b in W}
            tests += 1
    assert tests == 2744


check_G194()


# results/D/cycle195.md
def check_D195():
    from itertools import product
    a=[1,0,0]
    for t in range(3,81):
        a.append(2*sum(a[:t-2]))
        if t>=4: assert a[t]==a[t-1]+2*a[t-3]
        assert (16*a[t])**4>=2**(3*t)
    count=0
    for w in product('01',repeat=5):
        for steps in product((-1,1),repeat=8):
            for d in (1,2,3):
                x=seen=0
                s=''
                for step in steps+(1,)*5:
                    if x==5: break
                    if step>0:
                        s=(s+w[x])[-d:]
                        x+=1
                        seen=max(seen,len(s)-len(s.rstrip('1')))
                    elif x:
                        s=s[:-1]
                        x-=1
                assert seen==min(d,max(map(len,''.join(w).split('0'))))
                count+=1
    print('D195',count)


check_D195()


# results/X/cycle196.md
def check_X196():
    from itertools import product
    count=0
    for nxt in [(1,2,3,4,5,0),(2,3,4,5,0,1)]:
        for signs in product((0,1),repeat=6):
            for truth in product((0,1),repeat=6):
                f=[1-a for a in truth]
                links=all(not (truth[t] and f[nxt[t]]) for t in range(6))
                bad=[f[t] if signs[t] else truth[t] for t in range(6)]
                ok=links and not any(all(bad[i:i+3]) for i in (0,3))
                equal=all(truth[t]==truth[nxt[t]] for t in range(6))
                assert ok==(equal and all(any(truth[t]==signs[t] for t in range(i,i+3)) for i in (0,3)))
                count+=1
    assert count==8192
    print("X196",count)


check_X196()


# results/L/cycle197.md
def check_L197():
    from itertools import permutations
    from math import factorial
    total = 0
    for q in range(1,8):
        D = 729*(q+2)
        for r in range(1,q+1):
            C = factorial(q-1)//factorial(q-r)
            U = D**(36*(q-r))
            assert C*U >= factorial(q-1)
            for a, seq in enumerate(permutations(range(1,q),r-1)):
                free = list(range(1,q))
                b = 0
                for x in seq:
                    b = len(free)*b+free.index(x)
                    free.remove(x)
                assert b == a
                for d in (0,U//3,U-1):
                    code = a*U+d
                    rem = []
                    for _ in range(36*(q-r)):
                        code,x = divmod(code,D)
                        rem.append(x)
                    for x in reversed(rem):
                        code = code*D+x
                    assert code == a*U+d
                    total += 1
    print("L197",total)


check_L197()


# results/A/cycle198.md
def check_A198():
    from itertools import product
    for D in (3,4,5):
        for C in range(1,6):
            n=4*D+2*D*(C+1)+1
            assert (n+2)**2-(n-1)**2 >= 2*D*(C+1)
        for a in product((-1,0,1), repeat=D):
            for off in range(D):
                p=3*D
                path=list(range(p-off,p))
                x=p
                for move in a:
                    path.append(x)
                    x+=move
                start=max(0,(len(path)//D-1)*D)
                assert max(path[start:])==max(path)
    print("A198 OK")


check_A198()


# results/Z/cycle199.md
def check_Z199():
    from itertools import product
    tests=0
    for mask in range(1,256):
        keys=[format(i,'04b') for i in range(8) if mask>>i & 1]
        for start, skip in product(keys,range(16)):
            v=start
            lost=[]
            for j in range(4):
                if v[j]=='0': continue
                p=v[:j]+'0'
                options=[x for x in keys if x.startswith(p)]
                if options and not (skip>>j & 1): v=options[-1]
                else: lost.append(p)
            assert v in keys and all(any(x.startswith(p) for p in lost) for x in keys if x<v)
            tests+=1
    assert tests==16384
    print('Z199',tests)


check_Z199()


# results/X/cycle200.md
def check_X200():
    from fractions import Fraction as Rat
    def tag_bounds(z):
        m=10
        full=1/(1-2*z**3/(1-z))
        tail=2*z**(m+3)/(1-z)
        total=0
        for mask in range(1<<m):
            v=tail
            c=1
            for j in range(m):
                if mask & (1<<j):
                    v+=z**(3+j)
                    c*=2
                else:
                    c=-c
            total+=c/(1-v)
        lower=z*z*(full-total)
        return lower,lower+2*z**(2*m+8)*full**3/(1-z*z)
    z0,z1=Rat(56755,100000),Rat(56760,100000)
    assert tag_bounds(z0)[1]<1<tag_bounds(z1)[0]
    assert z0**3671*2**3000>1>z1**3672*2**3000
    print("X200",2048)


check_X200()


# results/X/cycle201.md
def check_X201():
    from itertools import product
    tests=0
    for word in ('001000001','000001001'):
        for turns in product((-1,0,1),repeat=7):
            pos=entered=count=frontier=peak=0
            for move in turns+(1,)*9:
                if pos==9: break
                dest=max(0,pos+move)
                token=pos//3
                if pos//3!=dest//3:
                    right=dest>pos
                    if right!=entered:
                        count+=(1 if right else -1)*(word[3*token:3*token+3]=='001')
                    entered=int(not right)
                    if right:
                        assert count==sum(word[i:i+3]=='001' for i in range(0,dest,3))
                        if count>peak:
                            assert dest>frontier
                            peak=count
                pos=dest
                frontier=max(pos,frontier)
            assert peak==2
            tests+=1
    assert tests==4374
    print('X201',tests)


check_X201()


# results/A/cycle202.md
def check_A202():
    def clause(*ls):
        return '000'+''.join(('010' if i>0 else '011')+'100'*abs(i)+'101' for i in ls)+'001'
    U,A,B,M=clause(1),clause(1,-1),clause(1,1,-1),clause(-1,1)
    P=U*10+A+U*20+B+U*30+M
    assert P.index(M)==len(P)-len(M)
    checks=0
    for p in range(1,33):
        for h in range(1,33):
            a=80
            b=40+p*h
            c=a+p*h-1
            pair=[(a,b),(a+p*h,b-p*h)]
            assert len({(x+y,x%p,y%h) for x,y in pair})==1
            depths=[max(0,x-c) for x,y in pair]
            assert depths==[0,1]
            assert [max(0,x-1) for x in depths]==[0,0]
            checks+=1
    print("A202",checks)


check_A202()


# results/G/cycle203.md
def check_G203():
    for m in range(1, 33):
        masks = {frozenset(range(1, m+1))}
        for j in range(1, m+1):
            masks |= {frozenset(i for i in S if (j <= i) == bit)
                      for S in masks for bit in (0, 1)}
        assert len(masks) == 1 + m*(m+1)//2


check_G203()


# results/X/cycle204.md
def check_X204():
    from itertools import product
    checked=0
    for mask in range(1<<7):
        normals={i for i in range(1,8) if mask & (1<<(i-1))}
        def survivors(S,d):
            return {x for x in S if not ((x&d).bit_count()%2)}
        d=(len(normals)+1).bit_length()-1
        S=normals
        for _ in range(d):
            S=min((survivors(S,j) for j in range(1,8)),key=len)
        assert not S
        for j in (1,2):
            least=min(sum(all((x&v).bit_count()%2==0 for v in ds) for x in normals)
                      for ds in product(range(8),repeat=j))
            assert least<2 or len(normals)>=2*(2**(j+1)-1)
            checked+=1
    print('X204',checked)


check_X204()


# results/R/cycle205.md
def check_R205():
    for v in range(1,18):
        for vp in range(1,v+1):
            for cut in range(vp+1):
                for d in range(v-cut+1):
                    shown=list(range(1,cut+d+1))
                    shown+=list(range(cut+1,vp+1))[d:]
                    shown+=list(range(max(cut+d,vp)+1,v+1))
                    assert shown==list(range(1,v+1))
    print("R205 OK")


check_R205()


# results/X/cycle206.md
def check_X206():
    total=0
    for v in range(1,12):
        for vp in range(1,v+1):
            for b in range(vp+1):
                for d in range(v-b+1):
                    for dp in range(min(d,vp-b)+1):
                        pre=b+d
                        seq=list(range(1,pre+1))
                        seq+=list(range(b+dp+1,vp+1))[d-dp:]
                        seq+=list(range(max(pre,vp)+1,v+1))
                        assert seq==list(range(1,v+1))
                        pad=max(0,v-max(pre,vp))
                        assert (pad==0)==(v==vp or pre==v)
                        total+=1
    print("X206",total)


check_X206()
