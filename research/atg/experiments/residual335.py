"""Finite checks for residual335: component invariants, not native/EF proof."""
import random,itertools
r=random.Random(335)
def sat(cs,x):
    return all(any(x[i]==b for i,b in c) for c in cs)
def stream(cs,M,d,chart):
    # T is a deterministic parity/small syndrome trellis, by exact prefix reachability.
    # Actual layered assignment automata need only state transitions and coaccessibility.
    layers=[set() for _ in range(M+1)]
    for x in chart:
        mask=0
        layers[0].add(0)
        for j,b in enumerate(x,1):
            mask=(mask<<1)|b
            layers[j].add(mask)
    # Prefix trie stores full prefix here only for test; state bound in theorem uses supplied T.
    states={(0,())}; b=0;j0=0
    for c in cs:
        j=c[0][0]; nb=min(M,j+d+1)
        ns=set()
        for pref,old in states:
            for z in itertools.product((0,1),repeat=nb-b):
                pc=pref
                for bit in z:pc=(pc<<1)|bit
                if pc not in layers[nb]:continue
                vals=old+z
                # old has coordinates j0..b-1, z is new b..nb-1
                win=vals[j-j0:]
                if any(win[i-j]==bit for i,bit in c):
                    ns.add((pc,win))
        states=ns;b=nb;j0=j
    return bool(states) and (bool(chart) or bool(cs))

def signature(c,d):
    j=c[0][0];p=m=0
    for i,b in c:
        if b:p |= 1<<(i-j)
        else:m |= 1<<(i-j)
    return j,p,m
def signature_fail(cs,x,d):
    actual={signature(c,d) for c in cs}
    for j,p,m in actual:
        if p&m:continue
        saw=False
        for i,b in enumerate(x):
            if i<j or i>j+d:continue
            if (b and (p>>(i-j)&1)) or ((not b) and (m>>(i-j)&1)):saw=True
        if not saw:return True
    return False
def wall_literal(rows,state,n,M,pre):
    rem=(n+2)**2-(n+1)
    out=pre[:]
    for _ in range(rem):
        s,emit,halt=rows[state]
        if emit>=0:out.append(emit)
        if halt:return halt,tuple(out[:M+1])
        state=s
    return 0,tuple(out[:M+1])
def wall_saturated(rows,state,n,M,pre):
    q=len(rows);ns=min(n,q+1)
    rem=q if ns==q+1 else min(q,(ns+2)**2-(ns+1))
    out=pre[:M+1]
    for _ in range(rem):
        s,emit,halt=rows[state]
        if emit>=0 and len(out)<M+1:out.append(emit)
        if halt:return halt,tuple(out)
        state=s
    return 0,tuple(out)
counts=[0,0,0]
for _ in range(600):
    M=r.randrange(1,8);d=r.randrange(M)
    universe=list(itertools.product((0,1),repeat=M))
    chart=[x for x in universe if sum(x)%2==r.randrange(2)]
    cs=[]
    for j in sorted(r.randrange(M) for _ in range(r.randrange(1,12))):
        c=[(j,r.randrange(2))]
        c += [(r.randrange(j,min(M,j+d+1)),r.randrange(2)) for _ in range(r.randrange(4))]
        cs.append(c)
    assert stream(cs,M,d,chart)==any(sat(cs,x) for x in chart)
    assert stream(cs,M,d,universe)==any(sat(cs,x) for x in universe)
    counts[0]+=2
    for x in universe:
        assert signature_fail(cs,x,d)==(not sat(cs,x))
        counts[1]+=1
for _ in range(3000):
    q=r.randrange(1,21);M=r.randrange(1,30);n=r.randrange(150)
    rows=[(r.randrange(q),r.randrange(-1,2),r.choices([0,1,2],[8,1,1])[0]) for _ in range(q)]
    pre=[r.randrange(2) for _ in range(r.randrange(M+3))]
    s=r.randrange(q)
    a=wall_literal(rows,s,n,M,pre);b=wall_saturated(rows,s,n,M,pre)
    assert a[0]==b[0]
    if a[0]:assert a[1]==b[1]
    counts[2]+=1
print("G335",*counts)
