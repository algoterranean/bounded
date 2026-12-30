"""Actual selector-only affine query leaf proofs, pure native P/Q.
Finite r=1 upper and exhaustive affine-flat color controls through r=3."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3065_C3072/Z3067')]
import roabp as A
F=[frozenset([1]),frozenset([-1])]
G,gcoef=A.tseitin([(0,1),(1,2),(2,0)],[1,0,0])
def q(a):r=len(a)//2;return sum(a[i]*a[i+r] for i in range(r))%2
def par(a,mask):return sum(a[j-1] for j in mask)%2
def make(r,queries):
    s=2*r;C=[];maps={};refs={};off=s
    for a in product([0,1],repeat=s):
        B=G if q(a) else F
        n=max(abs(l) for c in B for l in c)
        shift={j:off+j for j in range(1,n+1)};off+=n
        guard=frozenset(-i if b else i for i,b in enumerate(a,1))
        inds=[]
        for c in B:
            inds.append(len(C));C.append(guard|frozenset(shift[abs(l)]*(1 if l>0 else -1) for l in c))
        maps[a]=shift;refs[a]=inds
    chains=[]
    for mask,b in queries:
        z0=off+1;off+=1;unit0=len(C);C.append(frozenset([-z0]));prev=z0;st=[]
        for i in mask:
            v=off+1;off+=1;g=[]
            for u,t,w in product([0,1],repeat=3):
                if w==(u^t):continue
                k=len(C);C.append(frozenset([-prev if u else prev,-i if t else i,-v if w else v]))
                g.append((u,t,w,k))
            st.append((i,prev,v,g));prev=v
        unit1=len(C);C.append(frozenset([prev if b else -prev]))
        chains.append((mask,b,z0,prev,unit0,unit1,st))
    return C,maps,refs,chains,off
def mismatch(a,chains):return next((ch for ch in chains if par(a,ch[0])!=ch[1]),None)
def resproof(H,maps,refs,chains,r):
    s=2*r;db=H.copy();rec=[];guards={}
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
        B=frozenset(-i if b else i for i,b in enumerate(a,1))
        ch=mismatch(a,chains)
        if ch is None:
            assert q(a)==0
            u,v=refs[a];j=res(u,v,maps[a][1])
        else:
            mask,b,z0,z,unit0,unit1,steps=ch
            prev=0;j=weak(unit0,B|{-z0})
            for i,u,v,gs in steps:
                t=a[i-1];nxt=prev^t
                k=next(k for uu,tt,ww,k in gs if (uu,tt,ww)==(prev,t,1-nxt))
                l=weak(k,B|{(-u if prev else u),(v if nxt else -v)})
                j=res(j,l,u if prev else -u);prev=nxt
            l=weak(unit1,B|{z if b else -z})
            j=res(j,l,z if prev else -z)
        assert db[j]==B;guards[a]=j
    for v in range(s,0,-1):
        guards={a:res(guards[a+(0,)],guards[a+(1,)],v) for a in product([0,1],repeat=v-1)}
    j=guards[()];assert not db[j]
    w=A.P.encode_proof(rec,j)
    return w,len(rec)
def iassign(a,omit=None):return {i:[0,1] if b else [1,2] for i,b in enumerate(a,1) if i!=omit}
def qproof(H,maps,refs,chains,n,r):
    s=2*r;terms=[[] for _ in range(len(H)+n)]
    def add(j,p,scalar=1):
        p=dict(p);p[1]=A.pscale(scalar,p.get(1,[1]));terms[j].append(p)
    for a in maps:
        ch=mismatch(a,chains)
        if ch is None:
            assert q(a)==1
            shift=maps[a];m=len(G)
            for j,p in zip(refs[a],gcoef[:m]):add(j,{shift[k]:z for k,z in p.items()})
            for k,p in enumerate(gcoef[m:],1):add(len(H)+shift[k]-1,iassign(a)|{shift[v]:z for v,z in p.items()})
        else:
            mask,b,z0,z,unit0,unit1,steps=ch;sg=1 if b else -1
            add(unit1,iassign(a));add(unit0,iassign(a),sg*pow(2,sum(a[i-1] for i in mask),3)%3)
            for j,(i,u,v,gs) in enumerate(steps):
                t=a[i-1];suffix=pow(2,sum(a[ii-1] for ii in mask[j+1:]),3)
                for uu,tt,ww,k in gs:
                    if tt!=t:continue
                    rel=(ww-uu) if t==0 else (ww+uu-1)
                    add(k,iassign(a,omit=i),sg*suffix*rel%3)
    order=list(range(1,n+1));Q=[]
    for ts in terms:
        ts=ts or [{1:[0]}];p=[[d.get(v,[1]) for v in order] for d in ts];w=len(ts)
        Q.append([[[z[0] for z in p]]]+[[[p[i][j] if i==k else [0] for k in range(w)] for i in range(w)] for j in range(1,n-1)]+[[[z[-1]] for z in p]])
    return A.packet(order,Q),max(map(len,terms))
controls=0;wires=[]
for x,b in product([0,1],repeat=2):
    # r=1: first query x, second adaptive parity on y if x=1.
    H,maps,refs,chains,n=make(1,[([1],x),([2] if x else [],b)])
    raw=A.raw(H);assert A.P.parse_raw(raw)==H
    if b:
        w,maxw=qproof(H,maps,refs,chains,n,1);assert A.check(raw,w)
        assert not A.check(raw,w[:-1]);wires.append(('Q',len(raw),len(w),maxw))
    else:
        w,lines=resproof(H,maps,refs,chains,1);assert A.pure_resolution(raw,w)
        assert not A.pure_resolution(raw,w[:-1]);wires.append(('P',len(raw),len(w),lines))
    controls+=2
# Exhaustive affine subspaces generated by subspace-extension through r=3.
flat=mono=0
for r in range(1,4):
    m=2*r;points=set(range(1<<m));sub={frozenset({0})}
    def color(x):return sum(((x>>i)&1)*((x>>(r+i))&1) for i in range(r))%2
    assert sum(color(x)==0 for x in points)==2**(2*r-1)+2**(r-1)
    maximum=0
    for d in range(1,m+1):
        sub={U|frozenset(x^v for x in U) for U in sub for v in points-U}
        for U in sub:
            if d<r:continue
            unused=set(points)
            while unused:
                b=next(iter(unused));C={b^v for v in U};unused-=C;flat+=1
                if len(set(map(color,C)))==1:
                    assert d<=r;mono+=1;maximum=max(maximum,d)
    assert maximum==r
print('native affine-leaf acceptance/reject controls',controls,'wire sizes',wires,
      'affine flats d>=r checked',flat,'monochromatic',mono,'exact max dimensions 1,2,3')
