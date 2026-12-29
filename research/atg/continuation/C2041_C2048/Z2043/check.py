"""Actual joint guarded orbit quotient with coherent phase/observation constraints."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2033_C2040/Z2035/check.py'
ns={'__file__':str(p),'__name__':'z2035_support'}
exec(p.read_text().rsplit('for _ in range(75):',1)[0],ns)
a=ns['a'];symmetry=ns['symmetry'];canonical=ns['canonical'];lin=ns['lin'];dot=ns['dot']
basis=ns['basis'];null=ns['null'];solve=ns['solve'];wt=ns['wt'];idx=ns['idx'];gatecl=ns['gatecl']
count_words=ns['count_words'];leaf_target=ns['leaf_target'];shell=ns['shell'];section=ns['section']
project=ns['project'];tidy=ns['tidy'];recover=ns['recover'];rng=random.Random(2043)
S=dict(fixtures=0,compatible=0,quotient_exhaust=0,joint_lifts=0,forward=0,
       monotone=0,strict=0,independent_fail=0,repeat_conflict=0,cross_conflict=0,
       actual_shells=0,actual_observation=0,prime_joint=0,hard_image=0,
       hard_image_rank=0,phase_only=0,affine_label_checks=0,long_label_rank=0)
def compact(c,B):return sum(dot(c,u)<<j for j,u in enumerate(B)) # B coordinate units
def block_system(H,B,classes,rows):
    # classes map occurrences to shared actual full-pair phase names.
    names=list(dict.fromkeys(classes));h=len(H);k=len(B);N=[];M=[];bs=[]
    for terms,b in rows:
        nr=0;mr=0
        for j,r in terms:
            nr^=sum(dot(r,u)<<i for i,u in enumerate(B))
            off=names.index(classes[j])*h
            mr^=sum(dot(r,u)<<(off+i) for i,u in enumerate(H))
        N.append(nr);M.append(mr);bs.append(b)
    dim=len(names)*h
    cols=[sum((r>>j&1)<<i for i,r in enumerate(M)) for j in range(dim)]
    L=null(cols,len(rows))
    C=[lin(N,ell) for ell in L]
    d=[dot(ell,sum(b<<i for i,b in enumerate(bs))) for ell in L]
    return N,M,bs,C,d,names,dim
def row_ok(xs,rows):
    return all((sum(dot(r,xs[j]) for j,r in terms)&1)==b for terms,b in rows)
def make_joint(G,H,B,classes,rows):
    m=a.width(a.parse(G));k=len(B);N,M,bs,C,d,names,dim=block_system(H,B,classes,rows)
    mp={u.bit_length()-1:i for i,u in enumerate(B)};clauses=[];n=k;gates=[]
    for cl in a.parse(G):
        if any(v not in mp and b==0 for v,b in cl):continue
        clauses.append(tuple((mp[v],b) for v,b in cl if v in mp))
    for row,b in zip(C,d):
        js=[j for j in range(k) if row>>j&1]
        if not js:
            if b:clauses.append(())
            continue
        v=js[0]
        for j in js[1:]:
            z=n;n+=1;clauses.extend(gatecl((v,j,z),lambda x:x[2]==x[0]^x[1]))
            gates.append((z,v,j));v=z
        clauses.append(((v,b),))
    clauses.extend(((j,0),(j,1)) for j in range(k))
    Q=a.encode(tuple(clauses));assert a.width(a.parse(Q))==n
    def encode(c):
        w=[(c>>j)&1 for j in range(k)]+[0]*(n-k)
        for z,x,y in gates:w[z]=w[x]^w[y]
        return a.mark(w)
    def lift(w):
        assert a.verify(Q,w);c=idx(w,k);rep=lin(B,c)
        z=solve(M,[b^dot(r,c) for r,b in zip(N,bs)],dim);assert z is not None
        t=z[0];xs=[]
        for x in classes:
            off=names.index(x)*len(H)
            xs.append(rep^lin(H,(t>>off)&((1<<len(H))-1)))
        assert all(a.verify(G,wt(x,m)) and canonical(x,H)==rep for x in xs)
        assert row_ok(xs,rows)
        assert all(xs[i]==xs[j] for i in range(len(xs)) for j in range(len(xs)) if classes[i]==classes[j])
        S['joint_lifts']+=1;return xs
    def forward(xs):
        assert len(xs)==len(classes) and all(a.verify(G,wt(x,m)) for x in xs)
        rep=canonical(xs[0],H);assert all(canonical(x,H)==rep for x in xs)
        assert row_ok(xs,rows)
        assert all(xs[i]==xs[j] for i in range(len(xs)) for j in range(len(xs)) if classes[i]==classes[j])
        w=encode(compact(rep,B));assert a.verify(Q,w);S['forward']+=1;return w
    return Q,encode,lift,forward,C,d
def affine_set(C,d,k):return {c for c in range(1<<k) if all(dot(r,c)==v for r,v in zip(C,d))}
def label_image(H,B,classes,old,new):
    k=len(B)
    N,M,b,_,_,_,dim=block_system(H,B,classes,old)
    X=[r|(t<<k) for r,t in zip(N,M)]
    z=solve(X,b,k+dim)
    if z is None:return None
    o,V=z
    N1,M1,_,_,_,_,_=block_system(H,B,classes,new)
    Y=[r|(t<<k) for r,t in zip(N1,M1)]
    def pr(x):return sum(dot(r,x)<<i for i,r in enumerate(Y))
    return pr(o),basis(pr(v) for v in V),X,b,Y,k+dim
for _ in range(80):
    m=rng.randrange(1,5);C=[]
    for j in range(rng.randrange(1,6)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(m),rng.randrange(1,min(m,3)+1))))
    C.extend(((j,0),(j,1)) for j in range(m));G=a.encode(tuple(C));W=count_words(G)
    H,B=symmetry(G);k=len(B);classes=(0,0,1) if rng.randrange(2) else (0,1,2)
    rows=[]
    for j in range(rng.randrange(1,6)):
        terms=tuple((i,rng.randrange(1<<m)) for i in range(3) if rng.randrange(2))
        rows.append((terms,rng.randrange(2)))
    want={}
    for xs in itertools.product(W,repeat=3):
        if any(xs[i]!=xs[j] for i in range(3) for j in range(3) if classes[i]==classes[j]):continue
        rep=canonical(xs[0],H)
        if all(canonical(x,H)==rep for x in xs) and row_ok(xs,rows):want.setdefault(compact(rep,B),xs)
    Q,enc,lift,fw,C0,d=make_joint(G,H,B,classes,rows);got=set()
    for c in range(1<<k):
        w=enc(c)
        if a.verify(Q,w):
            got.add(c);xs=lift(w);assert c in want;fw(xs);S['compatible']+=1
    assert got==set(want)
    if a.width(a.parse(Q))<=10:assert len(count_words(Q))==len(want);S['quotient_exhaust']+=1
    # Prefix constraints form nested quotient envelopes, even when
    # a new occurrence/private phase is added at each prefix.
    prev=set(range(1<<k));strict=0
    for j in range(len(rows)+1):
        # add all phases from start here; later dedicated control adds occurrences
        _,_,_,C1,d1,_,_=block_system(H,B,classes,rows[:j])
        cur=affine_set(C1,d1,k);assert cur<=prev
        if cur<prev:strict+=1;S['strict']+=1
        prev=cur;S['monotone']+=1
    assert strict<=k+1;S['fixtures']+=1
    # Exact affine-observation labels: independent brute envelope, not
    # assumed all labels contain a real nonlinear satisfying root.
    if S['fixtures']<=20 and len(rows)>=2:
        p=label_image(H,B,classes,rows[:1],rows[1:])
        if p is not None:
            o,V,X,d,Y,dim=p
            expected={sum(dot(r,x)<<i for i,r in enumerate(Y)) for x in range(1<<dim)
                      if all(dot(r,x)==b for r,b in zip(X,d))}
            assert expected=={o^lin(V,z) for z in range(1<<len(V))}
            S['affine_label_checks']+=1
# Same genuine leaf orbit, independent full pairs feasible, repeated actual
# pair with incompatible observations impossible.
G=a.encode((((0,0),(0,1)),));H,B=symmetry(G);assert len(H)==1 and not B
rows=[(((0,1),),0),(((1,1),),1)]
Q,enc,lift,fw,_,_=make_joint(G,H,B,(0,1),rows);assert a.verify(Q,enc(0)) and lift(enc(0))==[0,1]
Q,enc,lift,fw,_,_=make_joint(G,H,B,(0,0),rows);assert not a.verify(Q,enc(0));S['repeat_conflict']+=1
# Cross-query observations cannot be solved independently: each unary
# guard can pass yet xor observation contradicts both together.
rows2=rows+[(((0,1),(1,1)),0)]
Q,enc,_,_,_,_=make_joint(G,H,B,(0,1),rows2);assert not a.verify(Q,enc(0));S['cross_conflict']+=1
# Different compatible individual orbits do not imply one shared orbit.
G=a.encode((((0,1),(1,1)),));H,B=symmetry(G);assert not H
r0=[(((0,1),),0)];r1=[(((1,1),),1)]
Q,e,_,_,_,_=make_joint(G,H,B,(0,1),r0);assert any(a.verify(Q,e(i)) for i in range(4))
Q,e,_,_,_,_=make_joint(G,H,B,(0,1),r1);assert any(a.verify(Q,e(i)) for i in range(4))
Q,e,_,_,_,_=make_joint(G,H,B,(0,1),r0+r1);assert not any(a.verify(Q,e(i)) for i in range(4));S['independent_fail']+=1
# Actual proof-derived guarded source shells with one shared unique leaf
# root and separate 12 slack phases. Observations are actual source
# witness payload positions (sections preserve them).
core=leaf_target(5);cm=a.width(a.parse(core));cw=count_words(core)[0]
k=12;C=list(a.parse(core))
for j in range(k):
    x=cm+2*j;y=x+1;C.extend((((x,0),(y,1)),((x,1),(y,0))))
G=a.encode(tuple(C));m=a.width(a.parse(G));H,B=symmetry(G);assert len(H)==k
guards=[[(cm,0),(cm+2,1)],[(cm,1),(cm+2,0)],[(cm,0),(cm+2,1)]]
classes=(0,1,0);rows=[]
for i,g in enumerate(guards):
    for v,b in g:rows.append((((i,1<<v),),b))
# Actual cross-record affine observation and shared-pair equality.
rows.extend([(((0,1<<cm),(1,1<<cm)),1),(((0,1<<(cm+2)),(2,1<<(cm+2))),0)])
Q,enc,lift,fw,C0,d=make_joint(G,H,B,classes,rows)
w=recover(Q,1);assert w is not None
xs=lift(w);assert xs[0]==xs[2];S['prime_joint']+=1
parents=[];ws=[]
for i,g in enumerate(guards):
    base=a.encode(tidy(list(a.parse(G))+[((v,b),) for v,b in g]))
    # Same full pair 0/2: exact same shell and canonical section choices.
    d0=shell(base,classes[i]&1,1);parents.append(d0)
    z=section(d0,wt(xs[i],m));assert a.verify(d0[0],z) and project(d0,z)==wt(xs[i],m)
    ws.append(z);S['actual_shells']+=1
assert parents[0][0]==parents[2][0] and ws[0]==ws[2]
for terms,b in rows:
    assert (sum(dot(r,idx(ws[j],m)) for j,r in terms)&1)==b;S['actual_observation']+=1
# Append phase variables with only slack observations; quotient envelope
# does not shrink despite many new observation equations.
prev=None
for i in range(1,4):
    sub=[(terms,b) for terms,b in rows if all(j<i for j,r in terms)]
    _,_,_,R,t,_,_=block_system(H,B,classes[:i],sub)
    assert solve(R,t,len(B)) is not None
    rank=len(basis(R))
    if prev is not None:assert rank==prev
    prev=rank;S['phase_only']+=1
# Actual long observation word on prior source witness fields: repeat
# two affine correlations across 64 positions, only rank two fresh bits.
new=[(((0,1<<(cm+4)),),0) if j%2==0 else (((1,1<<(cm+6)),),0) for j in range(64)]
o,V,*_=label_image(H,B,classes,rows,new)
assert len(V)==2
S['long_label_rank']+=len(V)
# Hard-projection image enumeration: actual quotient envelope plus observed
# core slots (all but one). Unknown nonlinear Q need not be solved to recover
# true protected core by checking its genuine raw Val on image candidates.
rowsH=rows+[(((0,1<<j),),(cw>>j)&1) for j in range(cm-1)]
_,_,_,R,t,_,_=block_system(H,B,classes,rowsH)
z=solve(R,t,len(B));assert z is not None;o,V=z
M=[sum(dot(1<<i,u)<<j for j,u in enumerate(B)) for i in range(cm)]
def pr(c):return sum(dot(r,c)<<i for i,r in enumerate(M))
org=pr(o);U=basis(pr(v) for v in V);assert len(U)==1
hits=[org^lin(U,i) for i in range(1<<len(U)) if a.verify(core,wt(org^lin(U,i),cm))]
assert hits==[cw];S['hard_image']+=1;S['hard_image_rank']+=len(U)
print(S)
