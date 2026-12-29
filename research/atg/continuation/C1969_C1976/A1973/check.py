from pathlib import Path
import importlib.util,sys,itertools,random
from functools import lru_cache
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1973);parse=lru_cache(None)(raw.parse)
def make(C):
    C=tuple(C);F=raw.encode(C);assert parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def val(F,w):return all(any(w[i]==b for i,b in c) for c in parse(F))
def cmask(c):return sum(1<<i for i in {2*j+(1 if b==1 else 0) for j,b in c})
def poly(c):return {cmask(c)}
def plus(a,b):return a^b
def times(a,m):
    out=set()
    for x in a:
        v=x|m
        if v in out:out.remove(v)
        else:out.add(v)
    return out
def complement(x):return {0,1<<(2*x),1<<(2*x+1)}
class PC:
    def __init__(self,F):self.F=F;self.C=[set(c) for c in parse(F)];self.lines=[]
    def add(self,op,args,p):
        self.lines.append((op,args,p));return len(self.lines)-1
    def ax(self,i):return self.add('ax',i,poly(self.C[i]))
    def comp(self,x):return self.add('comp',x,complement(x))
    def mul(self,a,m):return self.add('mul',(a,m),times(self.lines[a][2],m))
    def sum(self,a,b):return self.add('sum',(a,b),plus(self.lines[a][2],self.lines[b][2]))
    def verify(self):
        prev=[]
        for op,args,p in self.lines:
            if op=='ax':expect=poly(self.C[args])
            elif op=='comp':expect=complement(args)
            elif op=='mul':
                a,m=args
                if a>=len(prev):return False
                expect=times(prev[a],m)
            else:
                a,b=args
                if a>=len(prev) or b>=len(prev):return False
                expect=plus(prev[a],prev[b])
            if p!=expect:return False
            prev.append(p)
        return prev[-1]=={0}
class Compiler:
    def __init__(self,F):self.pc=PC(F);self.nodes=[]
    def add(self,c,i):
        c=set(c);assert self.pc.lines[i][2]==poly(c)
        self.nodes.append((c,i));return len(self.nodes)-1
    def ax(self,i):return self.add(self.pc.C[i],self.pc.ax(i))
    def resolve(self,i,j,x):
        C,a=self.nodes[i];D,b=self.nodes[j]
        if (x,1) not in C or (x,0) not in D:raise ValueError('pivot')
        c=C-{(x,1)};d=D-{(x,0)};R=c|d
        u=self.pc.mul(a,cmask(d));v=self.pc.mul(b,cmask(c))
        rel=self.pc.mul(self.pc.comp(x),cmask(R));out=self.pc.sum(self.pc.sum(u,v),rel)
        return self.add(R,out)
    def weak(self,i,D):
        C,a=self.nodes[i];D=set(D);assert C<=D
        return self.add(D,self.pc.mul(a,cmask(D-C)))
    def taut(self,C,x):
        assert {(x,0),(x,1)}<=set(C)
        a=self.pc.mul(self.pc.comp(x),1<<(2*x));b=self.pc.mul(a,cmask(C))
        return self.add(C,b)

long=lines=width=reject=templates=local=paths=0
for w in [1,2,3,8,16,32,64,96]:
    F=make((tuple((i,1) for i in range(w)),)+tuple(((i,0),) for i in range(w)))
    co=Compiler(F);cur=co.ax(0)
    # Include genuine derived tautology and weakening nodes, reuse other nodes.
    co.taut({(0,1),(0,0)},0);co.weak(cur,set(parse(F)[0])|{(0,0)})
    try:co.resolve(cur,co.ax(1),w+1)
    except ValueError:reject+=1
    else:raise AssertionError('wrong pivot')
    for x in range(w):cur=co.resolve(cur,co.ax(x+1),x)
    assert co.nodes[cur][0]==set() and co.pc.verify()
    assert max(len(p) for _,_,p in co.pc.lines)<=3
    lines+=len(co.pc.lines);long+=1;width=max(width,w)
    last=co.pc.lines[-1];co.pc.lines[-1]=(last[0],last[1],{1})
    assert not co.pc.verify();reject+=1
# Genuine ER example: z=x∧y is fresh deterministic extension.
F=make((((0,1),),((1,1),),((2,0),),((2,0),(0,1)),((2,0),(1,1)),((2,1),(0,0),(1,0))))
for x,y in A(2):
    z=x&y
    assert all(any((x,y,z)[i]==b for i,b in c) for c in parse(F)[3:])
co=Compiler(F)
# orient first premise positive, second negative
r=co.resolve(co.ax(0),co.ax(5),0);r=co.resolve(co.ax(1),r,1);r=co.resolve(r,co.ax(2),2)
assert co.pc.verify();templates+=1;lines+=len(co.pc.lines)
# Frege local modus ponens: asserted A and asserted implication W=(¬A∨B).
# With asserted ¬B, genuine gate clause (¬W∨¬A∨B) gives contradiction.
F=make((((0,1),),((2,1),),((1,0),),((2,0),(0,0),(1,1))))
co=Compiler(F);r=co.resolve(co.ax(0),co.ax(3),0);r=co.resolve(co.ax(1),r,2);r=co.resolve(r,co.ax(2),1)
assert co.pc.verify();templates+=1;lines+=len(co.pc.lines)
# Relative map DAG: same raw x0=1 lemma at many nodes, arbitrary toggles on
# private fields preserve target; avoidance refutation x0 and ¬x0 checked once
# per node; potential path maps distinct, actual projection follows one.
for k in range(1,8):
    root=make((((0,1),),)+tuple(((i,0),(i,1)) for i in range(1,k+1)))
    source=[make(parse(root)+(((0,0),(0,1)),)*j) for j in range(k+1)]
    paths_expected=set()
    for choices in A(k):
        y=(1,)+(0,)*k
        for j in range(k,0,-1):
            assert val(source[j],y)
            y=tuple(b^int(i==j and choices[j-1]) for i,b in enumerate(y))
            assert val(source[j-1],y)
        paths_expected.add(y)
    assert len(paths_expected)==2**k;paths+=len(paths_expected)
    for j in range(1,k+1):
        F=make(parse(source[j])+(((0,0),),))
        co=Compiler(F);r=co.resolve(co.ax(0),co.ax(len(parse(F))-1),0)
        assert co.pc.verify();local+=1;lines+=len(co.pc.lines)
    # earlier-node rank uses only one path for actual projector
    y=(1,)+(0,)*k
    for j in range(k,0,-1):assert val(source[j],y) and val(source[j-1],y)
print(f'{long} long ordinary resolution proofs, max width {width}, largest polynomial support 3; {templates} actual ER/Frege local templates; {reject} invalid pivots/proof lines rejected')
print(f'{local} checked local relative DAG proofs, {paths} distinct potential composed paths, {lines} total explicit sparse PC lines verified')
print('Actual pinned ordered raw parser and sparse identities; finite templates/controls only, not arbitrary PV translation or full native history.')
