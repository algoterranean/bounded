"""Actual native ER proof restriction under a satisfying disjoint anchor assignment.
No tautology oracle. Collapses extension gates and renumbers fresh variables."""
from pathlib import Path
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
import native_prefix as N
def raw(F):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,int(x>0)) for x in cl] for cl in F])))
def width(F):return max((abs(x) for c in F for x in c),default=0)
def shift(F,k):return [[(abs(x)+k)*(1 if x>0 else -1) for x in c] for c in F]
def sat(F,w):return Q.val(raw(F),Q.mark(w))
def decode_proof(p):
    D=N.Decode(p);records=[]
    for _ in range(D.nat()):
        t=D.nat()
        if t==0:records.append(('e',D.nat(),D.lit(),D.lit()))
        elif t==1:records.append(('t',D.clause()))
        elif t==2:records.append(('s',D.nat(),D.nat(),D.lit(),D.clause()))
        elif t==3:records.append(('w',D.nat(),D.clause()))
        else:raise ValueError(t)
    k=D.nat();assert D.done()
    return records,k
def neg(x):return not x if type(x) is bool else -x
def restrict_proof(U,A,a,p):
    """U,A are actual CNF clauses; F uses U then shifted A in literal order.
    p is a valid ER refutation of F; a actual A witness. Return proof of U."""
    n,w=width(U),width(A);assert len(a)==w and sat(A,a)
    F=[frozenset(c) for c in U+shift(A,n)]
    assert N.check_er_native(raw(F),p)
    records,terminal=decode_proof(p)
    mp={i:i for i in range(1,n+1)}
    mp.update({n+i+1:bool(x) for i,x in enumerate(a)})
    def lit(x):return mp[abs(x)] if x>0 else neg(mp[abs(x)])
    def red(C):
        acc=set()
        for z in C:
            t=lit(z)
            if type(t) is bool:
                if t:return None
            else:acc.add(t)
        return frozenset(acc)
    db=[frozenset(c) for c in U];out=[];idx=list(range(len(U)))+[None]*len(A)
    assert all(red(c) is None for c in F[len(U):])
    nextvar=n;collapse=[0,0,0,0,0,0];weaks=0
    def add(C,r):
        k=len(db);db.append(C);out.append(r);return k
    def taut(C):
        assert any(-x in C for x in C)
        return add(C,('t',sorted(C)))
    def weaken(k,C):
        nonlocal weaks
        assert k is not None and db[k]<=C
        if db[k]==C:return k
        weaks+=1;return add(C,('w',k,sorted(C)))
    for rec in records:
        kind=rec[0]
        if kind=='e':
            _,z,x,y=rec;u,v=lit(x),lit(y)
            original=[frozenset((-z,x)),frozenset((-z,y)),frozenset((z,-x,-y))]
            if u is False or v is False:mp[z]=False;collapse[0]+=1
            elif u is True and v is True:mp[z]=True;collapse[1]+=1
            elif u is True:mp[z]=v;collapse[2]+=1
            elif v is True:mp[z]=u;collapse[2]+=1
            elif u==v:mp[z]=u;collapse[3]+=1
            elif u==-v:mp[z]=False;collapse[4]+=1
            else:
                nextvar+=1;mp[z]=nextvar;collapse[5]+=1
                out.append(('e',nextvar,u,v))
                for c in original:
                    D=red(c);assert D is not None
                    idx.append(len(db));db.append(D)
                F+=original;continue
            for c in original:
                D=red(c);idx.append(None if D is None else taut(D))
            F+=original;continue
        if kind=='t':
            C=rec[1];D=red(C);i=None if D is None else taut(D)
        elif kind=='w':
            _,j,C=rec;D=red(C);i=None if D is None else weaken(idx[j],D)
        else:
            _,j,k,x,C=rec;D=red(C)
            if D is None:i=None
            else:
                pvt=lit(x)
                if type(pvt) is bool:
                    i=weaken(idx[k if pvt else j],D)
                else:
                    a0,b0=idx[j],idx[k];assert a0 is not None and b0 is not None
                    AA,BB=db[a0],db[b0];assert pvt in AA and -pvt in BB
                    RR=(AA-{pvt})|(BB-{-pvt});assert RR<=D
                    i=weaken(add(RR,('s',a0,b0,pvt,sorted(RR))),D)
        F.append(C);idx.append(i)
    assert red(F[terminal])==frozenset() and db[idx[terminal]]==frozenset()
    result=N.encode_proof(out,idx[terminal]);assert N.check_er_native(raw(U),result)
    return result,collapse,weaks

# Control builder uses exact native clauses, full extension and resolution.
class Builder:
    def __init__(self,F):
        self.db=[frozenset(c) for c in F];self.n=width(F);self.records=[]
    def ext(self,x,y):
        self.n+=1;z=self.n;self.records.append(('e',z,x,y));k=len(self.db)
        self.db.extend([frozenset((-z,x)),frozenset((-z,y)),frozenset((z,-x,-y))]);return z,k
    def res(self,a,b,x):
        A,B=self.db[a],self.db[b];assert x in A and -x in B
        C=(A-{x})|(B-{-x});k=len(self.db);self.records.append(('s',a,b,x,sorted(C)));self.db.append(C);return k
    def weak(self,j,C):
        C=frozenset(C);assert self.db[j]<=C;k=len(self.db);self.records.append(('w',j,sorted(C)));self.db.append(C);return k
    def taut(self,x):
        C=frozenset((x,-x));k=len(self.db);self.records.append(('t',sorted(C)));self.db.append(C);return k
    def finish(self,k):assert not self.db[k];return N.encode_proof(self.records,k)

# Explicit actual transport proof uses only the anchor's clauses and its
# designated window indicator clauses, not U's inconsistency.
P=C/'C2665_C2672/ROOT2671/controls.py'
ctx={"__file__":str(P)}
s=P.read_text();exec(s[:s.index('rng=random.Random')],ctx)
bad=ctx['bad'];cert_verify=ctx['cert_verify']
def transport_receipt(F,H,offset):
    G,V=bad(raw(F),raw(H));B=Builder([list(c) for c in N.parse_raw(G)])
    units=[]
    for source_c,v in zip(H,V[offset]):
        C=frozenset(shift([source_c],offset)[0])
        ptr=B.db.index(C)
        for l in sorted(C):
            imp=B.db.index(frozenset((-l,v)))
            ptr=B.res(ptr,imp,l)
        assert B.db[ptr]==frozenset((v,));units.append(ptr)
    j=B.db.index(frozenset(-v for v in V[offset]))
    for v,u in zip(V[offset],units):j=B.res(j,u,-v)
    p=B.finish(j);assert cert_verify(raw(F),raw(H),p)
    return p,len(G),len(B.records)

# A proof genuinely using extension alias under restriction, plus all collapse cases.
U=[[1],[-1],[2,-2]];A=[[1],[-2]];a=[1,0];F=U+shift(A,width(U))
B=Builder(F)
z,k=B.ext(3,1)
B.ext(3,-4);B.ext(3,4);B.ext(1,1);B.ext(1,-1);B.ext(1,2);B.ext(2,3);B.ext(4,2)
# Actual inference through selected alias z rather than U's direct unit contradiction.
left=B.res(k+2,3,-3)
left=B.res(left,0,-1);assert B.db[left]=={z}
right=B.res(k+1,1,1);assert B.db[right]=={-z}
# Add a weakened row retaining a literal that aliases the resolved pivot.
wl=B.weak(left,{z,1})
extra=B.res(wl,right,z);assert B.db[extra]=={1}
# Constant pivot resolution: one parent disappears, one is retained.
wconst=B.weak(extra,{1,-3});cr=B.res(wconst,3,-3);assert B.db[cr]=={1}
term=B.res(cr,1,1)
p=B.finish(term);r,k,weaks=restrict_proof(U,A,a,p)
assert k[0] and k[1] and k[2] and k[3] and k[4] and k[5]
rel,gb,nrec=transport_receipt(F,A,width(U))
print("alias/constant actual proof",len(p),"restricted",len(r),"all extension cases",k,"weakens",weaks,
      "relative proof",len(rel),"bad raw bits",gb,"relative records",nrec)
# Systematic ordinary hard-shaped blocking formulas (small only, no hardness claim).
import random
rng=random.Random(2687)
count=inbits=outbits=relbits=badbits=native=0;cases=[0]*6;weakcounts=0
for k0 in range(1,5):
    for trial in range(12):
        U=[[(j+1)*(1 if not (x>>j&1) else -1) for j in range(k0)] for x in range(2**k0)]
        a=[rng.randrange(2) for _ in range(3)]
        A=[[(j+1)*(1 if x else -1)] for j,x in enumerate(a)]
        F=U+shift(A,width(U));B=Builder(F)
        for _ in range(18):
            x=rng.randrange(1,B.n+1)*rng.choice((-1,1));y=rng.randrange(1,B.n+1)*rng.choice((-1,1))
            B.ext(x,y)
        # A few actual tautology and weakened rows containing original/extension literals.
        for _ in range(6):
            x=rng.randrange(1,B.n+1)*rng.choice((-1,1));j=B.taut(x)
            B.weak(j,B.db[j]|{rng.randrange(1,B.n+1)})
        idx={frozenset(c):j for j,c in enumerate(U)}
        for t in range(k0,0,-1):
            for x in range(2**(t-1)):
                C=frozenset((j+1)*(1 if not(x>>j&1) else -1) for j in range(t-1))
                idx[C]=B.res(idx[C|{t}],idx[C|{-t}],t)
        p=B.finish(idx[frozenset()]);r,cs,ws=restrict_proof(U,A,a,p)
        rel,gb,nr=transport_receipt(F,A,width(U))
        assert N.check_er_native(raw(U),r) and not N.check_er_native(raw(U),r[:-1])
        assert cert_verify(raw(F),raw(A),rel) and not cert_verify(raw(F),raw(A),rel[:-1])
        count+=1;inbits+=len(p);outbits+=len(r);relbits+=len(rel);badbits+=gb;native+=nr;weakcounts+=ws
        for i,t in enumerate(cs):cases[i]+=t
# Relative receipts work even for positive U; ordinary unsat proof cannot exist.
U=[[1,2],[-1,2]];A=[[1],[-2]];F=U+shift(A,width(U))
assert sat(F,[0,1,1,0])
rel,gb,nr=transport_receipt(F,A,width(U));assert cert_verify(raw(F),raw(A),rel)
print("actual refutations",count,"input bits",inbits,"restricted bits",outbits,
       "extension case counts",cases,"weakening",weakcounts)
print("relative transport proof bits",relbits,"actual bad raw bits",badbits,"relative resolution records",native)
print("ambient-positive anchored row proof",len(rel),"bad raw bits",gb,"records",nr)
