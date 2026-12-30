"""Historical raw selector embedding, actual marked R2537 proof transport."""
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2537_C2544/R2537'))
from native_prefix import Decode,parse_raw,encode_proof,check_er_native
def raw(F):
    out=bytearray()
    for c in F:
        out.extend((0,0,0))
        for l in sorted(c):
            out.extend((0,1,0) if l>0 else (0,1,1))
            out.extend(bytes((1,0,0))*abs(l));out.extend((1,0,1))
        out.extend((0,0,1))
    out.append(1)
    return bytes(out)
def encshift(l):return l+1 if l>0 else l-1
def width(F):return max((abs(l) for c in F for l in c),default=0)
def lift(F,W):
    assert W>=max(2,width(F)+1)
    # single tautological final slot forces the actual dense raw width W
    H=[frozenset([1]+[encshift(l) for l in c]) for c in F]+[frozenset([W,-W])]
    return H,H+[frozenset([-1])]
def decode(word):
    d=Decode(word);n=d.nat();rr=[]
    for _ in range(n):
        t=d.nat()
        if t==0:rr.append(['e',d.nat(),d.lit(),d.lit()])
        elif t==1:rr.append(['t',d.clause()])
        elif t==2:rr.append(['s',d.nat(),d.nat(),d.lit(),d.clause()])
        elif t==3:rr.append(['w',d.nat(),d.clause()])
        else:raise ValueError(t)
    z=d.nat();assert d.done()
    return rr,z
class Build:
    def __init__(self,F):self.db=list(map(frozenset,F));self.rec=[]
    def push(self,r,C):
        self.rec.append(r);self.db.append(frozenset(C));return len(self.db)-1
    def ext(self,z,a,b):
        self.rec.append(['e',z,a,b]);i=len(self.db)
        self.db.extend(map(frozenset,[[-z,a],[-z,b],[z,-a,-b]]));return [i,i+1,i+2]
    def res(self,i,j,p):
        assert p in self.db[i] and -p in self.db[j]
        c=(self.db[i]-{p})|(self.db[j]-{-p})
        return self.push(['s',i,j,p,c],c)
    def weak(self,i,c):
        assert self.db[i]<=frozenset(c)
        return self.push(['w',i,c],c)
    def taut(self,c):
        assert any(-l in c for l in c);return self.push(['t',c],c)
def transplant(F,W,proof):
    H,R=lift(F,W);rr,terminal=decode(proof)
    assert check_er_native(raw(R),proof)
    # Empty original clause is a complete receipt, also handles width 0.
    if frozenset() in F:return encode_proof([],F.index(frozenset()))
    v=width(F);assert v>0 # otherwise no sound accepted proof possible
    # selector 1->v+1; shifted original variables i+1->i; pad names unchanged
    def rename(l):
        u=abs(l);x=v+1 if u==1 else (u-1 if u<=v+1 else u)
        return x if l>0 else -x
    def rm(c):return frozenset(map(rename,c))
    B=Build(F)
    neg=None
    for z in range(v+1,W+1):
        i,j,k=B.ext(z,1,-1)
        r=B.res(i,j,1)
        if z==v+1:neg=r
    mp=[B.weak(i,rm(c)) for i,c in enumerate(H[:-1])]
    mp += [B.taut(rm(H[-1])),neg]
    for r in rr:
        if r[0]=='e':mp.extend(B.ext(rename(r[1]),rename(r[2]),rename(r[3])))
        elif r[0]=='t':mp.append(B.taut(rm(r[1])))
        elif r[0]=='s':
            _,i,j,p,c=r;z=B.res(mp[i],mp[j],rename(p));assert B.db[z]==rm(c);mp.append(z)
        else:mp.append(B.weak(mp[r[1]],rm(r[2])))
    result=encode_proof(B.rec,mp[terminal]);assert check_er_native(raw(F),result)
    return result
def brute_resolve(B,ids):
    # Davis-Putnam elimination on explicit finite tiny control only.
    cur={B.db[i]:i for i in ids}
    if frozenset() in cur:return cur[frozenset()]
    for p in sorted({abs(l) for c in cur for l in c}):
        plus=[i for c,i in cur.items() if p in c]
        minus=[i for c,i in cur.items() if -p in c]
        nxt={c:i for c,i in cur.items() if p not in c and -p not in c}
        for i in plus:
            for j in minus:
                c=(B.db[i]-{p})|(B.db[j]-{-p})
                if any(-l in c for l in c):continue
                if c not in nxt:nxt[c]=B.res(i,j,p)
                if not c:return nxt[c]
        cur=nxt
    raise ValueError('not unsat')
def fixture(F,W,add_extensions=True):
    H,R=lift(F,W);B=Build(R)
    # Explicit actual receipt, includes native extension, tautology and weakening records
    if add_extensions:
        a,b,c=B.ext(W+1,W,-W);z=B.res(a,b,W)
        q=B.taut([1,-1]);B.weak(q,[1,-1,W]);assert B.db[z]==frozenset([-W-1])
    ids=[B.res(i,len(R)-1,1) for i in range(len(F))]
    z=brute_resolve(B,ids)
    p=encode_proof(B.rec,z);assert check_er_native(raw(R),p)
    return p
