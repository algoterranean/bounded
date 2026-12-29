"""Actual ordered raw circuit CNFs with affine quotient interfaces."""
from pathlib import Path
import importlib.util,sys,random,itertools
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1790)
def parity(x): return x.bit_count()&1
def mat(rows,x):return sum(parity(r&x)<<i for i,r in enumerate(rows))
def factor(rows):
    H=[];pivot={};R=[]
    for orig in rows:
        r=orig;c=0
        for pos,(v,i) in sorted(pivot.items(),reverse=True):
            if (r>>pos)&1:r^=v;c^=1<<i
        if r:
            i=len(H);H.append(r);pivot[r.bit_length()-1]=(r,i);c^=1<<i
        R.append(c)
    return H,R
def solve(H,y):
    # H in echelon basis, solve ascending pivots without changing prior lower pivots.
    x=0
    for i in sorted(range(len(H)),key=lambda i:H[i].bit_length()):
        p=H[i].bit_length()-1
        if parity(H[i]&x)!=((y>>i)&1): x^=1<<p
    assert mat(H,x)==y
    return x
class Raw:
    def __init__(self,n):self.n=n;self.C=[];self.g=[]
    def new(self):k=self.n;self.n+=1;return k
    def const(self,b):
        z=self.new();self.C.append(((z,b),));self.g.append((z,'c',b,0));return z
    def xor(self,x,y):
        z=self.new()
        for i,j in itertools.product((0,1),repeat=2):
            self.C.append(((x,1-i),(y,1-j),(z,i^j)))
        self.g.append((z,'x',x,y));return z
    def signal(self,ids,row):
        z=self.const(0)
        for i,x in enumerate(ids):
            if (row>>i)&1:z=self.xor(z,x)
        return z
    def formula(self):
        C=self.C+[ ((self.n-1,0),(self.n-1,1)) ]
        F=a.encode(tuple(C));assert a.parse(F)==tuple(C);return F
    def eval(self,seed):
        v=list(seed)+[0]*(self.n-len(seed))
        for z,m,x,y in self.g:v[z]=x if m=='c' else v[x]^v[y]
        return v
def clause_truth(cs,values):return all(any(values[x]==sgn for x,sgn in c) for c in cs)
def bits(x,n):return [(x>>i)&1 for i in range(n)]
def mk_local(k,cs,out):
    R=Raw(k+1)
    for j,b in enumerate(out): R.C.append(((j,b),))
    R.C.extend(cs)
    F=R.formula()
    for z in (0,1):
        v=list(out)+[z]
        if a.verify(F,a.mark(v)):return F,z
    return F,None
cases=pos=neg=rawbits=matchecks=0
for _ in range(400):
    w=rng.randrange(8,25)
    rank=rng.randrange(1,4)
    base=[1<<i for i in range(rank)]
    Hwant=[r|rng.randrange(1<<(w-rank))<<rank for r in base]
    local=[]
    for i in range(2):
        rows=[]
        for _j in range(rng.randrange(1,5)):
            row=0
            for v in Hwant:
                if rng.randrange(2):row^=v
            rows.append(row)
        k=len(rows);cs=[]
        for _j in range(rng.randrange(1,7)):
            cs.append(tuple((rng.randrange(k+1),rng.randrange(2)) for __ in range(rng.randrange(1,4))))
        local.append((rows,cs))
    H,R=factor(local[0][0]+local[1][0]);r=len(H)
    k0=len(local[0][0]);Rs=[R[:k0],R[k0:]]
    # raw global x bridge bits, two private z; all local parity gate outputs private
    raw=Raw(w+2)
    for i,(rows,cs) in enumerate(local):
        ids=[raw.signal(list(range(w)),row) for row in rows]+[w+i]
        raw.C.extend(tuple((ids[j],s) for j,s in c) for c in cs)
    F=raw.formula();rawbits+=len(F)
    good=[]
    for y in range(1<<r):
        x=solve(H,y);assert mat(H,x)==y
        outs=[]
        for i,(rows,cs) in enumerate(local):
            m=mat(Rs[i],y);assert mat(rows,x)==m;matchecks+=1
            G,z=mk_local(len(rows),cs,bits(m,len(rows)))
            outs.append(z)
        if all(z is not None for z in outs): good.append((x,outs))
    if good:
        x,zs=good[0];v=raw.eval(bits(x,w)+zs)
        assert a.verify(F,a.mark(v));pos+=1
    else:
        # test all quotient values and 4 private assignments on literal original raw
        for y in range(1<<r):
            x=solve(H,y)
            for z in itertools.product((0,1),repeat=2):
                assert not a.verify(F,a.mark(raw.eval(bits(x,w)+list(z))))
        neg+=1
    cases+=1
print(cases,'actual affine-interface raw CNFs;',pos,'glued SAT;',neg,'quotient UNSAT;',rawbits,'raw bits;',matchecks,'factorized local rows')
