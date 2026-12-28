"""Exact finite cross-interface compiler and source-derived refined atom table."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1521_C1528"/"D1524"/"sandwich.py"
# reuse original raw code indirectly without executing D1524 fixture.
path=P.parents[2]/"C1201"/"native_wrapper1130.py"
s=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(s);sys.modules[s.name]=N;s.loader.exec_module(N)
src=P.read_text()
exec(src[src.index("def mark("):src.index("TAG0=")])
def shift(c,o):return tuple((j+o,s) for j,s in c)
def allw(F):return [mark(a) for a in product((0,1),repeat=width(parse(F))) if verify(F,mark(a))]
# A layout is static proof-source data: old raw words and local exposed positions.
class Cut:
    def __init__(self,B,I):
        assert B and len(B)==len(I)
        self.B=B;self.I=I;self.ns=tuple(width(parse(b)) for b in B)
        assert all(tuple(sorted(set(i)))==i and all(0<=j<n for j in i) for i,n in zip(I,self.ns))
        self.os=[];n=0
        for m in self.ns:self.os.append(n);n+=m
        self.n=n
        self.prefix=tuple(shift(c,o) for b,o in zip(B,self.os) for c in parse(b))
        self.pos=tuple(o+j for o,i in zip(self.os,I) for j in i)
        self.sig=tuple(product((0,1),repeat=len(self.pos)))
        self.atoms={(i,s):enc(parse(b)+tuple(((j,v),) for j,v in zip(I[i],s)))
                    for i,b in enumerate(B) for s in product((0,1),repeat=len(I[i]))}
    def split(self,t):
        out=[];p=0
        for i in self.I:out.append(t[p:p+len(i)]);p+=len(i)
        return tuple(out)
    def build(self,T):
        # T is dynamically generated raw clause body over exposed wire ordinals.
        assert all(0<=j<len(self.pos) for c in T for j,_ in c)
        tail=tuple(tuple((self.pos[j],v) for j,v in c) for c in T)
        return enc(self.prefix+tail)
    def decode(self,F):
        c=parse(F)
        if c is None or c[:len(self.prefix)]!=self.prefix:return None
        tail=c[len(self.prefix):]
        if any(j not in self.pos for r in tail for j,_ in r):return None
        T=tuple(tuple((self.pos.index(j),v) for j,v in r) for r in tail)
        return T if self.build(T)==F else None
    def menu(self,F):
        T=self.decode(F)
        assert T is not None
        return tuple(t for t in self.sig if all(any(t[j]==v for j,v in c) for c in T))
    def solve(self,F,mask):
        return next((t for t in self.menu(F) if all(mask[i,s] for i,s in enumerate(self.split(t)))),None)
    def section(self,F,t,w):
        assert t in self.menu(F)
        assert all(verify(self.atoms[i,s],a) for i,(s,a) in enumerate(zip(self.split(t),w)))
        out=mark(tuple(v for a in w for v in unmark(a)))
        assert verify(F,out)
        return out
    def project(self,F,w):
        assert verify(F,w)
        a=unmark(w);t=tuple(a[j] for j in self.pos)
        assert t in self.menu(F)
        ws=tuple(mark(a[o:o+n]) for o,n in zip(self.os,self.ns))
        assert all(verify(self.atoms[i,s],z) for i,(s,z) in enumerate(zip(self.split(t),ws)))
        return t,ws

if __name__=="__main__":
    # Genuine old formulas: one unrestricted, one parity-like two-wire constraint,
    # one fixed bit, one impossible block. Width 2 guaranteed by tautological clauses.
    f0=enc((((0,0),(0,1)),((1,0),(1,1))))
    f1=enc((((0,1),(1,1)),((0,0),(1,0))))
    f2=enc((((0,1),),((1,0),(1,1))))
    f3=enc(((),((1,0),(1,1))))
    formulas=0;proj=section=0;none=yes=0;rejected=0
    for a,b in product((f0,f1,f2,f3),repeat=2):
        cut=Cut((a,b),((0,),(1,)))
        bank={x:allw(key) for x,key in cut.atoms.items()}
        mask={x:bool(w) for x,w in bank.items()}
        # all 16 truth tables of two exposed bits, encoded as clauses
        for table in product((0,1),repeat=4):
            T=tuple(tuple((j,1-bit) for j,bit in enumerate(t)) for t,ok in zip(cut.sig,table) if not ok)
            F=cut.build(T);assert cut.decode(F)==T
            ws=allw(F);t=cut.solve(F,mask);assert (t is not None)==bool(ws)
            formulas+=1;none+=t is None;yes+=t is not None
            if t is not None:
                w=tuple(bank[i,s][0] for i,s in enumerate(cut.split(t)))
                cut.section(F,t,w);section+=1
            for w in ws:cut.project(F,w);proj+=1
        bad=enc(cut.prefix+(((cut.os[0]+1,1),),))
        assert cut.decode(bad) is None;rejected+=1
    print(dict(formulas=formulas,positive=yes,negative=none,sections=section,projections=proj,noninterface_rejected=rejected))
