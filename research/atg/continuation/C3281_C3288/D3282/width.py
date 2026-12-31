"""Actual digit-layer GF2 operations and checked source-gate frontier compiler."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3265_C3272/D3266'))
from canon import Plan,V,C0,C1,N

def step(v,rows):
    out=0
    for i,r in enumerate(rows):
        if v>>i&1:out^=r
    return out
def kb(v,w,b):
    out=0
    while v:
        t=v&-v;v^=t;out|=w<<((t.bit_length()-1)*b)
    return out
@dataclass
class Train:
    alphabet:tuple
    widths:tuple
    initial:int
    layers:tuple
    final:int
    def check(self):
        A=set(self.alphabet)
        assert len(A)==len(self.alphabet)>0 and len(self.widths)==len(self.layers)+1 and min(self.widths)>=1
        assert 0<=self.initial and self.initial.bit_length()<=self.widths[0] and 0<=self.final and self.final.bit_length()<=self.widths[-1]
        for i,L in enumerate(self.layers):
            assert set(L)==A
            assert all(len(row)==self.widths[i] and all(0<=x and x.bit_length()<=self.widths[i+1]for x in row)for row in L.values())
        return self
    def eval(self,word):
        assert len(word)==len(self.layers)
        v=self.initial
        for i,a in enumerate(word):v=step(v,self.layers[i][a])
        return (v&self.final).bit_count()%2
def scalar(A,maps):
    return Train(tuple(A),(1,)*(len(maps)+1),1,tuple({a:(int(f(a)),)for a in A}for f in maps),1).check()
def xor(A,B):
    assert A.alphabet==B.alphabet and len(A.layers)==len(B.layers)
    widths=tuple(a+b for a,b in zip(A.widths,B.widths))
    ls=tuple({a:A.layers[i][a]+tuple(v<<A.widths[i+1]for v in B.layers[i][a])for a in A.alphabet}for i in range(len(A.layers)))
    return Train(A.alphabet,widths,A.initial|(B.initial<<A.widths[0]),ls,A.final|(B.final<<A.widths[-1])).check()
def had(A,B):
    assert A.alphabet==B.alphabet and len(A.layers)==len(B.layers)
    widths=tuple(a*b for a,b in zip(A.widths,B.widths))
    ls=tuple({a:tuple(kb(x,y,B.widths[i+1])for x in A.layers[i][a]for y in B.layers[i][a])for a in A.alphabet}for i in range(len(A.layers)))
    return Train(A.alphabet,widths,kb(A.initial,B.initial,B.widths[0]),ls,kb(A.final,B.final,B.widths[-1])).check()
def neg(A):return xor(A,scalar(A.alphabet,[lambda _:1]*len(A.layers)))
def substitute(T,alphabet,maps):
    assert len(maps)==len(T.layers)
    return Train(tuple(alphabet),T.widths,T.initial,tuple({a:L[f(a)]for a in alphabet}for L,f in zip(T.layers,maps)),T.final).check()
def marginal(T,alphabet,groups):
    """Explicit independent choice sets per layer and remaining letter."""
    assert len(groups)==len(T.layers)
    out=[]
    for i,(layer,g) in enumerate(zip(T.layers,groups)):
        L={}
        for a in alphabet:
            vals=list(g[a]);assert len(vals)==len(set(vals)) and all(x in layer for x in vals)
            rows=[0]*T.widths[i]
            for x in vals:
                for k,v in enumerate(layer[x]):rows[k]^=v
            L[a]=tuple(rows)
        out.append(L)
    return Train(tuple(alphabet),T.widths,T.initial,tuple(out),T.final).check()

class Code:
    """Physically explicit Boolean SSA code, with each actual letter read
    assigned a layer. All earlier needed values kept across cuts."""
    def __init__(self,j,alphabet):
        self.j=j;self.A=tuple(alphabet);self.g=[]
    def add(self,r,op,*args):
        assert 0<=r<self.j and (not self.g or self.g[-1][0]<=r)
        i=len(self.g)
        if op in ('and','xor','not'):assert all(type(a)is int and 0<=a<i for a in args)
        if op=='letter':assert set(args[0])==set(self.A) and all(x in (0,1)for x in args[0].values())
        self.g.append((r,op,args));return i
    @staticmethod
    def operands(op,args):return args if op in ('and','xor','not')else ()
    @staticmethod
    def val(op,args,env,a):
        if op=='const':return args[0]
        if op=='letter':return args[0][a]
        if op=='not':return 1^env[args[0]]
        if op=='and':return env[args[0]]&env[args[1]]
        if op=='xor':return env[args[0]]^env[args[1]]
        raise ValueError
    def eval(self,word,out):
        env={}
        for i,(r,op,args) in enumerate(self.g):env[i]=self.val(op,args,env,word[r])
        return env[out]
    def compile(self,out,maxfrontier=None):
        assert 0<=out<len(self.g)
        # Actual transitive output cone, no irrelevant gates assumed live.
        cone={out}
        for i in reversed(range(len(self.g))):
            if i in cone:cone.update(self.operands(self.g[i][1],self.g[i][2]))
        last={i:self.g[i][0] for i in cone}
        for i in cone:
            r,op,args=self.g[i]
            for a in self.operands(op,args):last[a]=max(last[a],r)
        last[out]=self.j
        live=[tuple(i for i in sorted(cone)if self.g[i][0]<cut<=last[i])for cut in range(self.j+1)]
        w=max(map(len,live))
        if maxfrontier is not None and w>maxfrontier:raise ValueError('frontier certificate exceeds cap')
        widths=tuple(1<<len(v)for v in live);layers=[]
        for r in range(self.j):
            ids=[i for i in sorted(cone)if self.g[i][0]==r];L={}
            for a in self.A:
                rows=[]
                for x in range(widths[r]):
                    env={i:(x>>k)&1 for k,i in enumerate(live[r])}
                    for i in ids:
                        _,op,args=self.g[i]
                        assert all(v in env for v in self.operands(op,args))
                        env[i]=self.val(op,args,env,a)
                    y=sum(env[i]<<k for k,i in enumerate(live[r+1]))
                    rows.append(1<<y)
                L[a]=tuple(rows)
            layers.append(L)
        fin=sum(1<<x for x in range(widths[-1])if x>>live[-1].index(out)&1)
        return Train(self.A,widths,1,tuple(layers),fin).check(),live

def canonical_base_bit(p,sigma,letter):
    l,x=letter;t,v=p.base_label(l,0,x)
    return v if t=='const' else sigma[v]
def canonical_probe(p,sigma,axis,maps,alphabet):
    def digit_bit(f,a):
        t,x=f(a);kind,v=p.base_label(t,axis,x)
        return v if kind=='const' else sigma[v]
    return scalar(alphabet,[lambda a,f=f:digit_bit(f,a)for f in maps])
def probe_code(p,sigma,addresses,alphabet,final):
    """t actual canonical CP products with digit-local addresses.
    addresses[l][r] maps input letter to actual pair (term,coord).
    final is literal Boolean builder consuming actual product gate IDs."""
    c=Code(p.j,alphabet);v=[]
    for r in range(p.j):
        if r==0:v=[c.add(0,'const',1)for _ in addresses]
        for l,maps in enumerate(addresses):
            table={a:canonical_base_bit(p,sigma,maps[r](a))for a in alphabet}
            z=c.add(r,'letter',table);v[l]=c.add(r,'and',v[l],z)
    out=final(c,p.j-1,v)
    return c,out

def equality_code(p,sigma,A,one):
    # A complete canonical CP probe with all other addresses fixed to
    # the genuine canonical one letter equals the digit-local read.
    # Fold those fixed ones, then compare/store the separated inputs.
    j=p.j;assert j%2==0
    assert canonical_base_bit(p,sigma,one)==1
    C=Code(j,A);h=j//2;prefix=[]
    z=C.add(0,'const',1)
    table={a:canonical_base_bit(p,sigma,a)for a in A}
    for r in range(j):
        v=C.add(r,'letter',table)
        if r<h:prefix.append(v)
        else:
            eq=C.add(r,'not',C.add(r,'xor',prefix[r-h],v))
            z=C.add(r,'and',z,eq)
    return C,z

def rank(rows):
    piv={}
    for v in rows:
        while v:
            i=v.bit_length()-1
            if i in piv:v^=piv[i]
            else:piv[i]=v;break
    return len(piv)
