"""k=2 literal mixed BTS restriction/gauge and actual checked PC branch certificates."""
from pathlib import Path
import itertools,random
P=Path(__file__).resolve().parents[2]/'C2817_C2824/G2820/controls.py'
ns={'__file__':str(P)}
s=P.read_text()
exec(s.split('G2=graph2(3,2)')[0],ns)
exec(s[s.index('# Exact PC certificate'):s.index('# Branch s=0')],ns)
raw,norm,restrict,sat,V,PC=(ns[x] for x in ('raw','norm','restrict','sat','V','PC'))
canon=ns['canon']
k=2;n=7
S=list(range(1,k+1))
edges=[(i,(i+1)%n) for i in range(n)]
ids2={e:k+1+i for i,e in enumerate(edges)}
arcs=[e for a,b in edges for e in ((a,b),(b,a))]
ids3={(e,r):k+1+len(edges)+3*i+r for i,e in enumerate(arcs) for r in range(3)}
def parity(bits):return sum(bits)%2
def make2(E,charges=None):
    rows=[];blocks=[]
    for v in range(n):
        scope=[ids2[e] for e in E if v in e]
        loc=scope+(S if charges is None and v==0 else [])
        clauses=[]
        for a in itertools.product((0,1),repeat=len(loc)):
            target=(1-parity(a[len(scope):]) if v==0 else 1) if charges is None else charges[v]
            if sum(a[:len(scope)])%2!=target:clauses.append(canon(-q if b else q for q,b in zip(loc,a)))
        rows+=clauses;blocks.append((scope,clauses))
    return norm(rows),blocks
def make3(E,charges=None):
    arcs=[e for a,b in E for e in ((a,b),(b,a))]
    ds={};rows=[];verts=[];pairs=[]
    for e in arcs:
        vv=[ids3[e,r] for r in range(3)]
        ds[e]=[tuple(vv)]+[(-a,-b) for a,b in itertools.combinations(vv,2)];rows+=ds[e]
    for e in E:
        rev=e[::-1];C=[(-ids3[e,i],-ids3[rev,j]) for i in range(3) for j in range(3) if (i+j)%3];rows+=C;pairs.append((e,C+ds[e]+ds[rev]))
    for v in range(n):
        out=[e for e in arcs if e[0]==v];C=[]
        for rr in itertools.product(range(3),repeat=len(out)):
            if charges is None and v==0:
                for ss in itertools.product((0,1),repeat=k):
                    if sum(rr)%3!=parity(ss):C.append(tuple([-i if b else i for i,b in zip(S,ss)]+[-ids3[e,r] for e,r in zip(out,rr)]))
            elif sum(rr)%3!=(1 if charges is None else charges[v]):
                C.append(tuple(-ids3[e,r] for e,r in zip(out,rr)))
        rows+=C;verts.append((out,C+[c for e in out for c in ds[e]]))
    return norm(rows),verts,pairs
F2,_=make2(edges);F3,_,_=make3(edges);F=norm(F2+F3)
def charge(p,ss):
    return [1-parity(ss) if p==2 else parity(ss)]+[1]*(n-1)
def subtract_fixed(c,p,fixed):
    c=list(c)
    for (a,b),v in fixed.items():c[a]=(c[a]-v)%p;c[b]=(c[b]+v)%p
    return c
def flow(E,p,c):
    assert sum(c)%p==0
    parent={0:None};order=[0]
    for v in order:
        for e in E:
            if v not in e:continue
            w=e[1] if e[0]==v else e[0]
            if w not in parent:parent[w]=(v,e);order.append(w)
    assert len(order)==len(c)
    sums=list(c);f={e:0 for e in E}
    for v in reversed(order[1:]):
        u,e=parent[v];f[e]=(sums[v] if e[0]==v else -sums[v])%p
        sums[u]=(sums[u]+sums[v])%p
    assert sums[0]%p==0
    check=[0]*len(c)
    for (a,b),r in f.items():check[a]=(check[a]+r)%p;check[b]=(check[b]-r)%p
    assert [a%p for a in c]==check
    return f
def bits(p,ff):
    ans={}
    for e,r in ff.items():
        if p==2:ans[ids2[e]]=r
        else:
            for z in range(3):ans[ids3[e,z]]=int(z==r);ans[ids3[e[::-1],z]]=int(z==(-r)%3)
    return ans
def compat(p,c,fixed):
    return bits(p,{**fixed,**flow([e for e in edges if e not in fixed],p,subtract_fixed(c,p,fixed))})
def rawsat(cs,a):
    w=max(abs(l) for c in cs for l in c)
    return V.val(raw(cs),V.mark(tuple(a.get(i,0) for i in range(1,w+1))))
def renamed(cs,p,eta):
    tr={}
    for e,h in eta.items():
        if p==2:tr[ids2[e]]=(-ids2[e] if h else ids2[e])
        else:
            for z in range(3):
                tr[ids3[e,z]]=ids3[e,(z-h)%3]
                tr[ids3[e[::-1],z]]=ids3[e[::-1],(z+h)%3]
    return norm(tuple(tr[abs(l)] if l>0 else -tr[abs(l)] for l in c) for c in cs)
# Every original queried variable, both answers when consistent, both leaf primes.
tests=0;gauges=0
for var in range(1,max([*ids2.values(),*ids3.values()])+1):
    for bit in (0,1):
        for q in (2,3):
            active=3 if q==2 else 2;inactive=5-active
            ss=next(z for z in itertools.product((0,1),repeat=k) if parity(z)==int(active==3) and (var>k or z[var-1]==bit))
            fx={2:{},3:{}}
            if var>k:
                found=False
                for p in (2,3):
                    for e in edges:
                        opts=[r for r in range(p) if bits(p,{e:r}).get(var)==bit]
                        if opts:fx[p][e]=opts[-1];found=True;break
                    if found:break
                assert found
            a=dict(zip(S,ss));a.update(compat(inactive,charge(inactive,ss),fx[inactive]))
            assert rawsat(F2 if inactive==2 else F3,a)
            a.update(bits(active,fx[active]))
            assert a[var]==bit
            E=[e for e in edges if e not in fx[active]]
            ch=subtract_fixed(charge(active,ss),active,fx[active])
            assert sum(ch)%active==1
            C=restrict(F,a)
            expect=(make2(E,ch)[0] if active==2 else make3(E,ch)[0]);assert raw(C)==raw(expect)
            eta=flow(E,active,[(t-1)%active for t in ch])
            to=renamed(C,active,eta)
            hard=make2(E,[1]*n)[0] if active==2 else make3(E,[1]*n)[0]
            assert raw(to)==raw(hard)
            tests+=1;gauges+=int(any(eta.values()))
print(f'k2: {tests} actual raw restrictions incl every original queried bit/value and both leaf primes, {gauges} nonzero gauge flow transformations; exact canonical residual bytes.')
# Actual four mixed PC branch certificates. Verify coefficient lines using old
# PC checker; each certificate sees literal restricted combined input.
for ss in itertools.product((0,1),repeat=k):
    p=3 if parity(ss) else 2
    H=restrict(F,dict(zip(S,ss)));pc=PC(H,p);prev=None
    if p==2:
        _,blocks=make2(edges,[1]*n)
        for scope,cs in blocks:
            t=pc.derive(scope,{i:1 for i in scope},1,cs);prev=t if prev is None else pc.lin(prev,t)
    else:
        _,verts,pairs=make3(edges,[1]*n)
        for out,cs in verts:
            scope=[ids3[e,r] for e in out for r in range(3)];coef={ids3[e,r]:r for e in out for r in range(3)}
            t=pc.derive(scope,coef,1,cs);prev=t if prev is None else pc.lin(prev,t)
        for e,cs in pairs:
            scope=[ids3[a,r] for a in (e,e[::-1]) for r in range(3)];coef={ids3[a,r]:r for a in (e,e[::-1]) for r in range(3)}
            t=pc.derive(scope,coef,0,cs);prev=pc.lin(prev,t,1,-1)
        prev=pc.lin(prev,prev,2,0)
    print('actual M2 leaf',ss,p,pc.verify())
# Separate actual clique blowup: n=7 cycle, L=7, regular degree8. Check deletion
# of every individual edge and sampled cut inequality; not asymptotic expander proof.
L=7;N=n*L
B=[(i*L+a,i*L+b) for i in range(n) for a,b in itertools.combinations(range(L),2)]
B += [(u*L+a,v*L+a) for u,v in edges for a in range(L)]
def connected(E):
    adj=[[] for _ in range(N)]
    for u,v in E:adj[u].append(v);adj[v].append(u)
    seen={0};todo=[0]
    for a in todo:
        for b in adj[a]:
            if b not in seen:seen.add(b);todo.append(b)
    return len(seen)==N
assert all(connected(B[:i]+B[i+1:]) for i in range(len(B)))
rng=random.Random(2828);cuts=0
for _ in range(1000):
    A=set(rng.sample(range(N),rng.randrange(1,N//2+1)))
    b=sum((u in A)!=(v in A) for u,v in B)
    assert len(A)<=L*3*(b-1)*2
    cuts+=1
print(f'robust clique blowup N={N}, {len(B)} single-edge deletion connectivity checks, {cuts} sampled robust cut bounds.')
