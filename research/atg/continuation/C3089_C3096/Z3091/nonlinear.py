"""Actual nonlinear selector query leaf P/Q certificates, exact finite
affine cell refinement controls. Uses audited native checker Z3067."""
from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3065_C3072/Z3067')]
import roabp as A
F=[frozenset([1]),frozenset([-1])]
G,gcoef=A.tseitin([(0,1),(1,2),(2,0)],[1,0,0])
def q(a):r=len(a)//2;return sum(a[i]*a[i+r] for i in range(r))%2
def make(r,b):
    s=2*r;C=[];maps={};refs={};off=s
    for a in product([0,1],repeat=s):
        B=G if q(a) else F
        n=max(abs(l) for c in B for l in c)
        shift={j:off+j for j in range(1,n+1)};off+=n
        guard=frozenset(-i if v else i for i,v in enumerate(a,1))
        inds=[]
        for c in B:
            inds.append(len(C));C.append(guard|frozenset(shift[abs(l)]*(1 if l>0 else -1) for l in c))
        maps[a]=shift;refs[a]=inds
    AND=[];XOR=[]
    def gate(i,j,op):
        nonlocal off
        v=off+1;off+=1;bad=[]
        for x,y,z in product([0,1],repeat=3):
            if z==op(x,y):continue
            k=len(C);C.append(frozenset([-i if x else i,-j if y else j,-v if z else v]))
            bad.append((x,y,z,k))
        return v,bad
    for i in range(1,r+1):
        z,bad=gate(i,i+r,lambda x,y:x&y)
        AND.append((i,i+r,z,bad))
    z0=off+1;off+=1;unit0=len(C);C.append(frozenset([-z0]));prev=z0
    for i,j,u,ab in AND:
        z,bad=gate(prev,u,lambda x,y:x^y)
        XOR.append((prev,u,z,bad));prev=z
    unit1=len(C);C.append(frozenset([prev if b else -prev]))
    return C,maps,refs,(AND,XOR,z0,prev,unit0,unit1),off
def expected(a,AND):
    return [a[i-1]&a[j-1] for i,j,u,bad in AND]
def resproof(H,maps,refs,meta,r,b):
    AND,XOR,z0,z,unit0,unit1=meta;s=2*r;db=H.copy();rec=[];guards={}
    def add(c,R):
        c=frozenset(c);db.append(c);rec.append(R);return len(db)-1
    def weak(i,c):
        c=frozenset(c);assert db[i]<=c
        return i if c==db[i] else add(c,['w',i,sorted(c)])
    def res(i,j,p):
        assert p in db[i] and -p in db[j],(p,db[i],db[j])
        c=(db[i]-{p})|(db[j]-{-p})
        return add(c,['s',i,j,p,sorted(c)])
    for a in maps:
        B=frozenset(-i if v else i for i,v in enumerate(a,1))
        if q(a)==b:
            assert b==0
            u,v=refs[a];j=res(u,v,maps[a][1])
        else:
            E=expected(a,AND);units=[]
            for (i,k,u,bad),e in zip(AND,E):
                zrow=next(z for x,y,w,z in bad if (x,y,w)==(a[i-1],a[k-1],1-e))
                units.append(weak(zrow,B|{u if e else -u}))
            prev=0;j=weak(unit0,B|{-z0})
            for (u,v,w,bad),e,k in zip(XOR,E,units):
                nxt=prev^e
                l=next(l for x,y,z,l in bad if (x,y,z)==(prev,e,1-nxt))
                l=weak(l,B|{-u if prev else u,-v if e else v,w if nxt else -w})
                j=res(j,l,u if prev else -u)
                j=res(k,j,v if e else -v);prev=nxt
            l=weak(unit1,B|{z if b else -z})
            j=res(j,l,z if prev else -z)
        assert db[j]==B;guards[a]=j
    for v in range(s,0,-1):
        guards={a:res(guards[a+(0,)],guards[a+(1,)],v) for a in product([0,1],repeat=v-1)}
    j=guards[()];assert not db[j]
    w=A.P.encode_proof(rec,j)
    return w,len(rec)
def ind(b):return [0,1] if b else [1,2]
def iassign(a,omit=()):return {i:ind(b) for i,b in enumerate(a,1) if i not in omit}
def qproof(H,maps,refs,meta,n,r,b):
    AND,XOR,z0,z,unit0,unit1=meta
    terms=[[] for _ in range(len(H)+n)]
    def add(j,p,scalar=1):
        if scalar%3==0:return
        p=dict(p);p[1]=A.pscale(scalar,p.get(1,[1]));terms[j].append(p)
    for a in maps:
        if q(a)==b:
            assert b==1
            shift=maps[a];m=len(G)
            for j,p in zip(refs[a],gcoef[:m]):add(j,{shift[k]:z for k,z in p.items()})
            for k,p in enumerate(gcoef[m:],1):add(len(H)+shift[k]-1,iassign(a)|{shift[v]:z for v,z in p.items()})
        else:
            E=expected(a,AND);sg=1 if b else -1
            add(unit1,iassign(a));add(unit0,iassign(a),sg*pow(2,sum(E),3)%3)
            for j,((u,v,w,bad),(si,sj,v2,abad),e) in enumerate(zip(XOR,AND,E)):
                assert v==v2
                suffix=pow(2,sum(E[j+1:]),3)
                def rel(t,o):return o-t if e==0 else o+t-1
                # When expected AND output, use full XOR bad-row clauses.
                for t,e2,o,k in bad:
                    if e2==e:add(k,iassign(a),sg*suffix*rel(t,o))
                # Wrong AND output: express the remaining relation using
                # its unique original bad-row clause and 2 local indicators.
                k=next(k for x,y,o,k in abad if (x,y,o)==(a[si-1],a[sj-1],1-e))
                for t,o in product([0,1],repeat=2):
                    add(k,iassign(a,omit=(si,sj))|{u:ind(t),w:ind(o)},sg*suffix*rel(t,o))
    order=list(range(1,n+1));Q=[]
    for ts in terms:
        ts=ts or [{1:[0]}];p=[[d.get(v,[1]) for v in order] for d in ts];w=len(ts)
        Q.append([[[z[0] for z in p]]]+[[[p[i][j] if i==k else [0] for k in range(w)] for i in range(w)] for j in range(1,n-1)]+[[[z[-1]] for z in p]])
    return A.packet(order,Q),max(map(len,terms))
wires=[];controls=0
for r,b in [(1,0),(1,1),(2,0),(2,1)]:
    H,maps,refs,meta,n=make(r,b);raw=A.raw(H);assert A.P.parse_raw(raw)==H
    if b:
        w,metric=qproof(H,maps,refs,meta,n,r,b);assert A.check(raw,w)
        assert not A.check(raw,w[:-1])
    else:
        w,metric=resproof(H,maps,refs,meta,r,b);assert A.pure_resolution(raw,w)
        assert not A.pure_resolution(raw,w[:-1])
    controls+=2;wires.append((r,b,len(raw),len(w),metric))
    print('actual q circuit leaf',wires[-1],flush=True)
# Literal finite affine refinement of random topological gate lists.
rng=random.Random(3091)
cellschecked=partitions=0
for r in range(1,5):
    m=2*r;U=set(range(1<<m))
    def affine_on(S,values):
        b=min(S);span={0:0}
        for x in S:
            v=x^b
            if v in span:continue
            c=values[x]^values[b]
            span.update({u^v:d^c for u,d in list(span.items())})
        return set(span)=={x^b for x in S} and all(values[x]==(values[b]^span[x^b]) for x in S)
    for _ in range(45):
        vals=[[x>>j&1 for x in U] for j in range(m)]
        # deterministic ordering U is not assumed; build by dense range.
        vals=[[x>>j&1 for x in range(1<<m)] for j in range(m)]
        cells=[U];cost=0
        for j in range(8):
            i,k=rng.randrange(len(vals)),rng.randrange(len(vals));op=rng.randrange(2)
            if op:
                cost+=1
                cells=[T for S in cells for b in (0,1) if (T:={x for x in S if vals[i][x]==b})]
                vals.append([x&y for x,y in zip(vals[i],vals[k])])
            else:vals.append([x^y for x,y in zip(vals[i],vals[k])])
            for S in cells:
                assert len(S).bit_count()==1 and len(S)>=2**max(0,m-cost)
                assert all(affine_on(S,v) for v in vals);cellschecked+=1
        out=vals[-1];cells=[T for S in cells for b in (0,1) if (T:={x for x in S if out[x]==b})]
        assert set.union(*cells)==U and sum(map(len,cells))==len(U)
        assert all(len(S)>=2**max(0,m-cost-1) for S in cells)
        partitions+=1
print('native circuit leaf accepts and tamper rejects',controls,'wire cases',wires,
      'random literal XOR-AND output partitions',partitions,'affine cells/wire controls',cellschecked)
