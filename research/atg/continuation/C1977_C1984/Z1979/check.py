"""Actual circuit affine-coset charting, projection root search and raw Val lifts."""
from pathlib import Path
import random,itertools
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1953_C1960/Z1955/check.py'
ns={'__file__':str(p),'__name__':'z1955_support'}
exec(p.read_text().split('for _ in range(70):')[0],ns)
a=ns['a'];basis=ns['basis'];repr_in=ns['repr_in'];dot=ns['dot'];affine=ns['affine']
rng=random.Random(1979)
S=dict(circuits=0,chart_checks=0,root_fibers=0,raw_sat_checks=0,raw_lifts=0,
       avoids=0,cap_abort=0,period_cancel=0,large_root_search=0,large_raw_lift=0)
def solve(rows,rhs,n):
    z=affine([[(x>>i)&1 for i in range(n)] for x in rows],rhs,n,2)
    if z is None:return None
    x,K=z
    return sum(v<<i for i,v in enumerate(x)),tuple(sum(v<<i for i,v in enumerate(u)) for u in K)
def ev(f,x,n):return dot(f&((1<<n)-1),x)^((f>>n)&1)
def raw_eval(n,gates,outs,x):
    w=[(x>>i)&1 for i in range(n)]
    for op,i,j in gates:
        w.append((w[i]^w[j]) if op=='xor' else (w[i]&w[j]) if op=='and' else (w[i]^1))
    return tuple(w[i] for i in outs)
def project(y,P):return tuple(dot(sum(v<<i for i,v in enumerate(y)),p) for p in P)
def chart(n,gates,outs,P,cap):
    # affine expressions in root bits, constant bit n, and AND-innovation bits.
    E=[1<<i for i in range(n)];A={}
    for op,i,j in gates:
        if op=='xor':E.append(E[i]^E[j])
        elif op=='not':E.append(E[i]^(1<<n))
        else:
            bit=n+1+len(A);A[bit]=(E[i],E[j]);E.append(1<<bit)
    obj=[]
    for mask in P:
        f=0
        for j,v in enumerate(outs):
            if mask>>j&1:f^=E[v]
        obj.append(f)
    live=set()
    def visit(f):
        for bit in A:
            if f>>bit&1 and bit not in live:
                live.add(bit)
                for u in A[bit]:visit(u)
    for f in obj:visit(f)
    # Affine cell origin/basis in actual root space; assigned innovation affine forms.
    cells=[(0,tuple(1<<i for i in range(n)),{})]
    def substitute(f,vals):
        out=f&((1<<(n+1))-1)
        for bit,z in vals.items():
            if f>>bit&1:out^=z
        assert not (f & sum(1<<b for b in live if b not in vals))
        return out
    def norm(f,o,B):
        return sum(dot(f,u)<<i for i,u in enumerate(B)),ev(f,o,n)
    for bit in sorted(live):
        nxt=[]
        for o,B,vals in cells:
            x,y=(substitute(f,vals) for f in A[bit]);r,s=norm(x,o,B);t,u=norm(y,o,B)
            if not r:
                z=y if s else 0;nxt.append((o,B,dict(vals,**{})|{bit:z}))
            elif not t:
                z=x if u else 0;nxt.append((o,B,vals|{bit:z}))
            elif r==t:
                z=x if s==u else 0;nxt.append((o,B,vals|{bit:z}))
            else:
                j=(r&-r).bit_length()-1;p=B[j]
                B0=tuple(v^(p if r>>i&1 else 0) for i,v in enumerate(B) if i!=j)
                for b in (0,1):
                    o0=o^(p if b!=s else 0)
                    nxt.append((o0,B0,vals|{bit:y if b else 0}))
            if len(nxt)>cap:S['cap_abort']+=1;return None
        cells=nxt
    return [(o,B,tuple(substitute(f,vals) for f in obj)) for o,B,vals in cells],len(live)
def restrict_cell(cell,word,n):
    o,B,F=cell
    rows=[sum(dot(f,u)<<i for i,u in enumerate(B)) for f in F[:len(word)]]
    rhs=[b^ev(f,o,n) for f,b in zip(F,word)]
    z=solve(rows,rhs,len(B))
    if z is None:return 0,None
    y,K=z;x=o
    for i,u in enumerate(B):
        if y>>i&1:x^=u
    return 1<<len(K),x
def count(cells,word,n):
    return sum(restrict_cell(c,word,n)[0] for c in cells)
def avoid(cells,n,t):
    assert t>n
    p=()
    for i in range(t):
        p=min((p+(0,),p+(1,)),key=lambda z:count(cells,z,n))
    assert count(cells,p,n)==0;return p
def search_raw(cells,F,n,cap):
    C=a.parse(F);assert C is not None
    # chart outputs are actual demanded prefix bits of the old raw witness.
    # Enumerate independent profile dimensions only, if paid, then solve root.
    for o,B,Z in cells:
        forms=tuple(sum(dot(f,u)<<i for i,u in enumerate(B)) for f in Z)
        V=basis(forms)
        if (1<<len(V))>cap:return None,None
        for al in range(1<<len(V)):
            word=tuple(ev(f,o,n)^dot(al,repr_in(V,r)) for f,r in zip(Z,forms))
            W=a.mark(word)
            if a.verify(F,W):
                c,x=restrict_cell((o,B,Z),word,n);assert c and x is not None
                return True,(x,W)
    return False,None
for _ in range(100):
    n=rng.randrange(2,7);g=[];m=n
    for j in range(rng.randrange(1,13)):
        g.append((rng.choice(('xor','and','not')),rng.randrange(m),rng.randrange(m)));m+=1
    outs=tuple(rng.randrange(m) for j in range(2*n))
    P=tuple(1<<j for j in range(2*n));result=chart(n,g,outs,P,1<<n)
    assert result is not None;cells,l=result
    images=[raw_eval(n,g,outs,x) for x in range(1<<n)]
    for x,y in enumerate(images):
        seen=0
        for o,B,F in cells:
            z=solve([sum((u>>j&1)<<i for i,u in enumerate(B)) for j in range(n)],
                    [(x^o)>>j&1 for j in range(n)],len(B))
            if z is not None:
                assert tuple(ev(f,x,n) for f in F)==y;seen+=1
        assert seen==1;S['chart_checks']+=1
    for y in set(images):
        assert count(cells,y,n)==images.count(y)
        for c in cells:
            cnt,x=restrict_cell(c,y,n)
            if cnt:assert raw_eval(n,g,outs,x)==y;S['root_fibers']+=1
    yy=avoid(cells,n,2*n);assert yy not in images;S['avoids']+=1
    # Actual raw formula over decoded output bits, with canonical explicit marked width.
    C=[]
    for j in range(rng.randrange(1,7)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(2*n),rng.randrange(1,min(2*n,3)+1))))
    C.append(((2*n-1,0),(2*n-1,1)));F=a.encode(tuple(C))
    ok,z=search_raw(cells,F,n,1<<n);assert ok==any(a.verify(F,a.mark(y)) for y in images)
    if ok:
        x,W=z;assert W==a.mark(raw_eval(n,g,outs,x)) and a.verify(F,W);S['raw_lifts']+=1
    S['raw_sat_checks']+=1;S['circuits']+=1
# Large real circuit: many AND innovations cancel on the requested linear
# observations although full output projection needs branching.
n=40;g=[]
for i in range(0,n,2):
    g.append(('and',i,i+1))
outs=tuple(range(n))+tuple(range(n,n+20))+tuple(range(n,n+20))
P=(1<<0 | 1<<40 | 1<<60,1<<1 | 1<<41 | 1<<61)
cells,l=chart(n,g,outs,P,1);assert l==0 and len(cells)==1
for y in itertools.product((0,1),repeat=2):
    cnt,x=restrict_cell(cells[0],y,n);assert cnt==1<<(n-2)
    assert project(raw_eval(n,g,outs,x),P)==y;S['large_root_search']+=1
S['period_cancel']+=1
assert chart(n,g,outs,tuple(1<<i for i in range(len(outs))),1) is None
# Non-exhaustive raw root search: selected actual original output bits.
P=(1,2);cells,l=chart(n,g,outs,P,1);F=a.encode((((0,1),(1,0)),((1,1),)))
ok,z=search_raw(cells,F,n,4);assert ok
x,W=z;assert a.verify(F,W) and W==a.mark(raw_eval(n,g,outs,x)[:2]);S['large_raw_lift']+=1
print(S)
