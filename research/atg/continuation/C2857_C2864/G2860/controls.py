"""Order-independent first SC coefficient #SAT reduction on actual prism Tseitin CNF."""
from pathlib import Path
import sys,itertools,collections
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def canon(c):return tuple(sorted(set(c)))
def taut(c):return any(-x in c for x in c)
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def sat(rows,a):return all(any(bool(a[abs(l)])==(l>0) for l in c) for c in rows)
def arith(rows,a,q):
    p=1
    for c in rows:
        b=1
        for l in c:b=b*((1-a[l]) if l>0 else a[-l])%q
        p=p*(1-b)%q
        if p==0:break
    return p
def prism(m):
    # 0..m-1 top, m..2m-1 bottom; each row edge i -> i+1 mod m,
    # rung i. IDs 3i+1 (top), +2 bottom, +3 rung.
    ed={}
    for i in range(m):
        ed[3*i+1]=(i,(i+1)%m);ed[3*i+2]=(m+i,m+(i+1)%m);ed[3*i+3]=(i,m+i)
    adj={v:[] for v in range(2*m)}
    for e,(a,b) in ed.items():adj[a].append(e);adj[b].append(e)
    assert all(len(a)==3 for a in adj.values())
    # tree top path plus all rungs. chord variables are bottom cycle + top wrap.
    T={3*i+1 for i in range(m-1)}|{3*i+3 for i in range(m)}
    D=sorted(set(ed)-T)
    assert len(D)==m+1
    U=[];blocks={}
    for v,scope in adj.items():
        c=[]
        for bits in itertools.product((0,1),repeat=3):
            if sum(bits)%2!=int(v==0):c.append(canon(l if not b else -l for l,b in zip(scope,bits)))
        U+=c;blocks[v]=c
    # eliminate column rungs, then outgoing row edges (except wrap reserved).
    order=[]
    for i in range(m):
        order.append(3*i+3)
        if i!=m-1:order.extend((3*i+1,3*i+2))
    order.extend((3*(m-1)+1,3*(m-1)+2))
    return ed,adj,T,D,U,blocks,order
def proof(U,F,order):
    orig=sorted(set(U+F));er=R.ER(orig,len(order));active=set(U);width=steps=0
    for i in order:
        P=[c for c in sorted(active) if i in c];N=[c for c in sorted(active) if -i in c]
        width=max(width,len({abs(l) for c in P+N for l in c if abs(l)!=i}))
        new={canon([l for l in p if l!=i]+[l for l in n if l!=-i]) for p in P for n in N}
        new={c for c in new if not taut(c)}
        for c in sorted(new):
            if c not in er.idx:er.rup(c);steps+=1
        active=(active-set(P)-set(N))|new
        if () in active:break
    assert () in er.idx
    rec,end=R.expand(er,er.idx[()]);pr=R.encode_proof(rec,end);fw=raw(orig)
    assert R.check_er_native(fw,pr)
    ef=E.convert(fw,pr);assert E.check_ef(fw,ef);assert not E.check_ef(fw,ef[:-1])
    print('native prism proof',len(order),'width',width,'additions',steps,'records',len(rec),'raw/ER/EF',len(fw),len(pr),len(ef))
    return fw
def test(m,chosen):
    ed,adj,T,D,U,blocks,order=prism(m);n=len(D);N=len(ed)
    F=[canon((D[abs(l)-1] if l>0 else -D[abs(l)-1]) for l in c) for c in chosen]
    G=U+F;fw=proof(U,F,order)
    count=sum(sat(F,dict(zip(D,b))) for b in itertools.product((0,1),repeat=n))
    vals=completions=polychecks=0
    for e in ed:
        A,B=ed[e];R0=sorted(set(ed)-{e});D0=[d for d in D if d!=e]
        ctr=collections.Counter();proper=[];q=17
        # Actual full Boolean Val checks only once per formula.
        for b in itertools.product((0,1),repeat=N-1):
            a=dict(zip(R0,b));a[e]=0
            if e==1 and m<=4:
                for bit in (0,1):
                    a[e]=bit
                    assert not V.val(fw,V.mark(tuple(a[i] for i in range(1,N+1))))
                    vals+=1
            ok=all(sum(a[i] for i in scope)%2==int(v==0) for v,scope in adj.items() if v not in (A,B))
            # Test actual local clause-product partial specialization at two
            # nonboolean challenges for every suffix, plus Boolean endpoints.
            for z in (0,1,2,5):
                a[e]=z
                assert arith(U,a,q)==(z*(1-z)%q if ok else 0)
                polychecks+=1
            if ok:
                ctr[tuple(a[d] for d in D0)]+=1;proper.append(a.copy())
            completions+=1
        k=1 if e in T else 2
        assert len(ctr)==2**len(D0) and set(ctr.values())=={k}
        # Direct actual G contraction equals exact counting polynomial for
        # every field challenge, over all viable nonendpoint rows. All other
        # suffixes have U=0 as established by local-product identity.
        for z in range(q):
            out=sum(arith(G,{**a,e:z},q) for a in proper)%q
            expected=k*z*(1-z)*sum(arith(F,{**dict(zip(D0,b)),e:z},q) for b in itertools.product((0,1),repeat=len(D0)))%q
            assert out==expected
            if e in T:assert expected==count*z*(1-z)%q
            polychecks+=1
        # Recover literal count from actual first-round challenge values,
        # not a separately enumerated count. Evaluate direct combined clause
        # product at enough nonzero/nonone challenges; divide by z(1-z)
        # and interpolate quotient at endpoints over a large-enough fixture
        # field, chosen >2^n. True protocol sends coefficients directly.
        q2=67
        d=sum(any(abs(l)==e for l in c) for c in F)
        points=list(range(2,d+3))
        samples={z:sum(arith(G,{**a,e:z},q2) for a in proper)*pow(z*(1-z),-1,q2)%q2 for z in points}
        def lerp(x):
            v=0
            for a,ya in samples.items():
                L=1
                for b in samples:
                    if b!=a:L=L*(x-b)*pow(a-b,-1,q2)%q2
                v=(v+ya*L)%q2
            return v
        got=lerp(0) if e in T else (lerp(0)+lerp(1))*pow(2,-1,q2)%q2
        assert got==count
    print('every first edge',N,'chords',n,'count',count,'Boolean Val',vals,'completion checks',completions,'poly checks',polychecks)
test(3,[(1,2,3),(-1,2,4)])
test(3,[(1,2,3),(-1,-2,-3),(2,3,4)])
test(4,[(1,2,3),(-1,4,5),(2,-4,5)])
