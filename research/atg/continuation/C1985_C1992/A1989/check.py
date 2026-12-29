from pathlib import Path
import importlib.util,sys,itertools
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
def make(C):
    C=tuple(tuple(sorted(c)) for c in C);F=raw.encode(C);assert raw.parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def cv(c,row):return any(row[i]==b for i,b in c)
def val(F,w):return all(cv(c,w) for c in raw.parse(F))
def mask(c):return sum(1<<j for j in {2*i+(1 if b else 0) for i,b in c})
def mono(c):return {mask(c)}
def mul(a,m):
    o=set()
    for x in a:
        y=x|m
        if y in o:o.remove(y)
        else:o.add(y)
    return o
def comp(x):return {0,1<<(2*x),1<<(2*x+1)}
class Compiler:
    def __init__(self,F,gates):
        self.axioms=[set(c) for c in raw.parse(F)]+[set(c) for c in gates];self.pc=[];self.nodes=[]
    def addpc(self,op,args,p):
        self.pc.append((op,args,p));return len(self.pc)-1
    def node(self,c,p):
        c=set(c);assert self.pc[p][2]==mono(c);self.nodes.append((c,p));return len(self.nodes)-1
    def ax(self,i):return self.node(self.axioms[i],self.addpc('ax',i,mono(self.axioms[i])))
    def product(self,j,m):return self.addpc('mul',(j,m),mul(self.pc[j][2],m))
    def plus(self,a,b):return self.addpc('sum',(a,b),self.pc[a][2]^self.pc[b][2])
    def weak(self,i,C):
        old,p=self.nodes[i];assert old<=C;return self.node(C,self.product(p,mask(C-old)))
    def resolve(self,i,j,x):
        C,a=self.nodes[i];D,b=self.nodes[j]
        assert (x,1) in C and (x,0) in D
        c=C-{(x,1)};d=D-{(x,0)};R=c|d
        u=self.product(a,mask(d));v=self.product(b,mask(c))
        rel=self.product(self.addpc('comp',x,comp(x)),mask(R))
        return self.node(R,self.plus(self.plus(u,v),rel))
    def verify(self):
        prev=[]
        for op,a,p in self.pc:
            if op=='ax':q=mono(self.axioms[a])
            elif op=='comp':q=comp(a)
            elif op=='mul':q=mul(prev[a[0]],a[1])
            else:q=prev[a[0]]^prev[a[1]]
            if q!=p:return False
            prev.append(p)
        return True

def transfer(co,C,S,D,prior,gates):
    C=set(C);S=set(S);D=set(D)
    if {i for i,b in C}&S or not {i for i,b in D}<=S:raise ValueError('context overlap')
    loc=[]
    for ix in prior+gates:
        clause=co.nodes[ix][0];old={(i,b) for i,b in clause if i not in S}
        if not old<=C:raise ValueError('unjustified context')
        loc.append((ix,clause-old))
    vars=sorted(S);fixed={i:1-b for i,b in D};free=[i for i in vars if i not in fixed]
    table={}
    for values in A(len(free)):
        row=dict(fixed);row.update(zip(free,values))
        hit=next((ix for ix,c in loc if not cv(c,row)),None)
        if hit is None:raise ValueError('unsupported invariant')
        block=C|{(i,1-row[i]) for i in vars}
        table[values]=co.weak(hit,block)
    for x in free[::-1]:
        groups={}
        for key,node in table.items():
            groups.setdefault(key[:-1],{})[key[-1]]=node
        table={key:co.resolve(v[0],v[1],x) for key,v in groups.items()}
    out=table[()];assert co.nodes[out][0]==C|D;return out

def xor_gate(a,b,z):
    return [tuple((i,1-x) for i,x in zip((a,b,z),row)) for row in A(3) if row[2]!=(row[0]^row[1])]
fixtures=steps=lines=reject=projections=maxctx=0
for width in [1,4,12,32,80,128]:
 for T in [2,5,9]:
    C={(i,1) for i in range(width)};x0=width;aux=list(range(width+1,width+T+1))
    # Original raw F has wide context, x0 forced under context and each a=0 under context.
    clauses=[C|{(x0,1)}]+[C|{(a,0)} for a in aux]+[{(j,0)} for j in range(width)]
    F=make(clauses)
    gates=[];old=x0;new=[]
    for a in aux:
        v=width+T+1+len(new);new.append(v);gates+=xor_gate(old,a,v);old=v
    co=Compiler(F,gates);inv=co.ax(0);old=x0
    for j,(a,v) in enumerate(zip(aux,new)):
        p=co.ax(j+1)
        gs=[co.ax(len(clauses)+4*j+i) for i in range(4)]
        inv=transfer(co,C,{old,a,v},{(v,1)},[inv,p],gs);steps+=1
        try:transfer(co,C,{old,a,v},{(v,0)},[inv,p],gs)
        except ValueError:reject+=1
        else:raise AssertionError('false transfer')
        try:transfer(co,C,{old,a,v,0},{(v,1)},[inv,p],gs)
        except ValueError:reject+=1
        else:raise AssertionError('overlap accepted')
        old=v
    # discharge wide context using actual F negative units; final target is root bit 1
    for j in range(width):
        unit=co.ax(1+T+j);inv=co.resolve(inv,unit,j)
    assert co.nodes[inv][0]=={(old,1)}
    # actual original witness and deterministic extension project to target
    w=(0,)*width+(1,)+(0,)*T;assert val(F,w)
    full=w+(1,)*T
    assert all(cv(c,full) for c in gates)
    assert full[old]==1;projections+=1
    root=make((((0,1),),));assert val(root,(full[old],))
    assert co.verify() and max(len(p) for _,_,p in co.pc)<=3
    fixtures+=1;lines+=len(co.pc);maxctx=max(maxctx,width)
print(f'{fixtures} actual wide-context source fixtures, context width up to {maxctx}, {steps} local update transfers, {lines} exact sparse PC lines (max 3 terms)')
print(f'{projections} actual raw-to-sealed witness projections, {reject} invalid invariant/context rejects')
print('Actual pinned raw clauses and local proof generation; finite sealed-root controls, not cryptographic hardness or arbitrary PV translation.')
