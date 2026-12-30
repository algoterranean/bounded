"""Canonical proof-carrying arbitrary raw SAT cores; actual pinned verifier.
Negative transport verified by explicit extended-resolution checker.
No SAT oracle in decoder or solver; small resolution proof search for tests only."""
from pathlib import Path
import importlib.util,sys,json
from itertools import product
HERE=Path(__file__).resolve().parent
p=HERE.parents[1]/"C1505_C1512"/"A1510"/"closure2sat.py"
sp=importlib.util.spec_from_file_location("closure2sat",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
N=A.N;mark=A.mark;unmark=A.unmark;encode=A.encode;parse=A.parse;verify=A.verify;width=A.width
TAG0=A.TAG0;TAG1=A.TAG1;DELIM=A.DELIM
MAGIC=b"PK1518:"
def serial(o):return json.dumps(o,sort_keys=True,separators=(",",":"),ensure_ascii=True).encode("ascii")
def metadata(o):
    data=MAGIC+serial(o);bits=tuple((b>>i)&1 for b in data for i in reversed(range(8)))
    return tuple(TAG1 if b else TAG0 for b in bits)+(DELIM,)
def tagged(core,o):
    C=parse(core)
    if C is None:raise ValueError("bad core")
    return encode(metadata(o)+tuple(tuple((i+1,b) for i,b in c) for c in C))
def decoded(F):
    cs=parse(F)
    if cs is None:return None
    b=[];i=0
    while i<len(cs) and cs[i]!=DELIM:
        if cs[i]==TAG0:b.append(0)
        elif cs[i]==TAG1:b.append(1)
        else:return None
        i+=1
    if i==len(cs) or len(b)%8:return None
    data=bytes(sum(b[j+k]<<(7-k) for k in range(8)) for j in range(0,len(b),8))
    if not data.startswith(MAGIC):return None
    try:
        o=json.loads(data[len(MAGIC):]);C=cs[i+1:]
        if any(v==0 for c in C for v,_ in c):return None
        core=encode(tuple(tuple((v-1,s) for v,s in c) for c in C))
        return (core,o) if tagged(core,o)==tuple(F) else None
    except (ValueError,TypeError,UnicodeError,RecursionError):return None

def intlit(x,n):return type(x) is int and 1<=abs(x)<=n
def circuit_ok(c,n,out):
    if type(c) is not dict or set(c)!=set(("g","o")) or type(c["g"]) is not list or type(c["o"]) is not list:return False
    for g in c["g"]:
        if type(g) is not list:return False
        if g in (["0"],["1"]):pass
        elif len(g)==3 and g[0]=="a" and intlit(g[1],n) and intlit(g[2],n):pass
        else:return False
        n+=1
    return len(c["o"])==out and all(intlit(x,n) for x in c["o"])
def lv(l,vals):return vals[abs(l)-1]^(l<0)
def evalc(c,a):
    vals=list(a)
    for g in c["g"]:
        vals.append(int(g[0]) if g[0] in ("0","1") else lv(g[1],vals)&lv(g[2],vals))
    return tuple(lv(l,vals) for l in c["o"])
def clauses_int(C):return [frozenset(i+1 if b else -i-1 for i,b in c) for c in C]
class Builder:
    def __init__(self,n,C=()):self.n=n;self.C=list(clauses_int(C))
    def const(self,b):
        self.n+=1;self.C.append(frozenset((self.n if b else -self.n,)));return self.n
    def land(self,a,b):
        assert intlit(a,self.n) and intlit(b,self.n)
        self.n+=1;z=self.n
        self.C.extend((frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))))
        return z
    def landall(self,L):
        r=self.const(1)
        for a in L:r=self.land(r,a)
        return r
    def lorall(self,L):return -self.landall([-a for a in L])
    def load(self,c):
        for g in c["g"]:
            self.const(int(g[0])) if g[0] in ("0","1") else self.land(g[1],g[2])
        return c["o"][:]
def counterexample(core,X,B,c):
    C=parse(core);n=width(C);sx=[parse(f) for f in X];lens=[width(f) for f in sx]
    if not circuit_ok(c,n,len(X)+sum(lens)):raise ValueError("bad circuit")
    G=Builder(n,C);out=G.load(c);sel=out[:len(X)];off=len(X);good=[]
    for j,Fj in enumerate(sx):
        v=out[off:off+lens[j]];off+=lens[j]
        if B[j]:continue
        tests=[G.lorall([v[i] if b else -v[i] for i,b in cl]) for cl in Fj]
        good.append(G.land(sel[j],G.landall(tests)))
    G.C.append(frozenset((-G.lorall(good),)))
    return G.n,G.C
def check_er(n,C,p):
    if type(p) is not list:return False
    rows=list(C)
    for s in p:
        if type(s) is not list or not s:return False
        if s[0]=="e" and len(s)==3 and intlit(s[1],n) and intlit(s[2],n):
            a,b=s[1:];n+=1;z=n;rows.extend((frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))))
        elif s[0]=="r" and len(s)==4:
            i,j,l=s[1:]
            if type(i) is not int or type(j) is not int or not(0<=i<len(rows) and 0<=j<len(rows)) or not intlit(l,n):return False
            a,b=rows[i],rows[j]
            if l not in a or -l not in b:return False
            rows.append((a-{l})|(b-{-l}))
        else:return False
    return bool(rows) and frozenset() in rows
def resprove(n,C):
    """Tiny DPLL resolution proof search, never used by verifier."""
    rows=list(C);p=[]
    def add(i,j,l):
        c=(rows[i]-{l})|(rows[j]-{-l})
        rows.append(c);p.append(["r",i,j,l]);return len(rows)-1
    def rec(a):
        undec=[]
        for i,c in enumerate(C):
            if any(a.get(abs(l))==(l>0) for l in c):continue
            u=[l for l in c if abs(l) not in a]
            if not u:return i
            undec.append(u)
        if not undec:raise ValueError("satisfiable")
        l=min(undec,key=len)[0];z=abs(l)
        i=rec(dict(a)|{z:False})
        if z not in rows[i]:return i
        j=rec(dict(a)|{z:True})
        if -z not in rows[j]:return j
        return add(i,j,z)
    try:i=rec({})
    except ValueError:return None
    assert not rows[i];return p
def classify(X,bank,F):
    d=decoded(F)
    if d is None:return None
    core,o=d;B=tuple(j in bank for j in range(len(X)))
    if type(o) is not dict or "mode" not in o or "c" not in o:return None
    if o["mode"]=="p" and set(o)=={"mode","c"}:
        a=[]
        for j in sorted(bank):
            if not verify(X[j],bank[j]):return None
            a.extend(unmark(bank[j]))
        if not circuit_ok(o["c"],len(a),width(parse(core))):return None
        w=mark(evalc(o["c"],a))
        lift=mark((0,)+unmark(w))
        return ("YES",lift) if verify(core,w) and verify(F,lift) else None
    if o["mode"]=="n" and set(o)=={"mode","c","p"}:
        try:n,C=counterexample(core,X,B,o["c"])
        except ValueError:return None
        return ("NO",None) if check_er(n,C,o["p"]) else None
    return None
def transport(X,bank,F,w):
    if classify(X,bank,F)!=("NO",None) or not verify(F,w):return None
    core,o=decoded(F);a=unmark(w)[1:];assert verify(core,mark(a))
    out=evalc(o["c"],a);off=len(X)
    for j in range(len(X)):
        n=width(parse(X[j]));v=mark(out[off:off+n]);off+=n
        if j not in bank and out[j] and verify(X[j],v):return j,v
    raise AssertionError("ER soundness failure")

def main():
    X=(encode((((0,1),),)),encode((((0,0),),)))
    bank={1:mark((0,))}
    trials=0;projections=0
    # Nonlinear XOR core: proof-bearing circuit computes omitted base witness.
    core=encode((((0,1),(1,1)),((0,0),(1,0))))
    # gate3 = a AND !b; gate4 = !a AND b; gate5 = !3 AND !4; gate6=true; gate7=false.
    c={"g":[["a",1,-2],["a",-1,2],["a",-3,-4],["1"],["0"]],"o":[6,7,-5,7]}
    n,C=counterexample(core,X,(0,1),c);p=resprove(n,C);assert p is not None and check_er(n,C,p)
    F=tagged(core,{"mode":"n","c":c,"p":p});assert classify(X,bank,F)==("NO",None);trials+=1
    for a in product((0,1),repeat=2):
        w=mark((0,)+a)
        if verify(F,w):assert transport(X,bank,F,w)==(0,mark((1,)));projections+=1
    bad=tagged(core,{"mode":"n","c":c,"p":[]});assert classify(X,bank,bad) is None;trials+=1
    badc={"g":c["g"],"o":[6,7,7,7]}
    bad=tagged(core,{"mode":"n","c":badc,"p":p});assert classify(X,bank,bad) is None;trials+=1
    # Positive arbitrary core direct evaluation from selected witness.
    Cpos=encode((((0,0),),((1,1),)))
    Pc={"g":[["1"]],"o":[1,2]}
    P=tagged(Cpos,{"mode":"p","c":Pc})
    ans,w=classify(X,bank,P);assert ans=="YES" and verify(P,w);trials+=1
    # Genuine negative contradiction proof, no base witness transport needed.
    U=encode((((0,1),),((0,0),)))
    cc={"g":[["0"]],"o":[2,2,2,2]};n,D=counterexample(U,X,(0,1),cc);pp=resprove(n,D)
    UF=tagged(U,{"mode":"n","c":cc,"p":pp});assert classify(X,bank,UF)==("NO",None);trials+=1
    # Corrupt metadata/core mismatch: add unshifted reserved literal.
    assert decoded(encode(parse(F)+(((0,1),),))) is None;trials+=1
    # Extension-rule sound checker fixture; fresh AND definition and resolution.
    assert check_er(1,[frozenset((1,)),frozenset((-1,))],[["e",1,1],["r",0,1,1]])
    assert not check_er(1,[frozenset((1,))],[["e",2,1]])
    trials+=2
    print(trials,"proof-carrying raw checks;",projections,"actual omitted-base projections;",len(p),"resolution steps in nonlinear transport")
if __name__=="__main__":main()
