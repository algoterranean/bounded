from pathlib import Path
import importlib.util,sys,itertools,random
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(1997)
def make(C):
    C=tuple(tuple(sorted(c)) for c in C);F=raw.encode(C);assert raw.parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def num(w):return int(''.join(map(str,w)),2)
def cv(c,w):return any(w[i]==b for i,b in c)
def val(F,w):return all(cv(c,w) for c in raw.parse(F))
def bcl(vs,row):return {(i,1-b) for i,b in zip(vs,row)}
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
class PC:
    def __init__(self,ax):self.ax=[set(c) for c in ax];self.p=[];self.nodes=[]
    def add(self,op,a,p):self.p.append((op,a,p));return len(self.p)-1
    def node(self,c,p):c=set(c);assert self.p[p][2]==mono(c);self.nodes.append((c,p));return len(self.nodes)-1
    def premise(self,i):return self.node(self.ax[i],self.add('ax',i,mono(self.ax[i])))
    def product(self,i,m):return self.add('mul',(i,m),mul(self.p[i][2],m))
    def plus(self,i,j):return self.add('sum',(i,j),self.p[i][2]^self.p[j][2])
    def weak(self,i,C):
        c,p=self.nodes[i];assert c<=C;return self.node(C,self.product(p,mask(C-c)))
    def resolve(self,i,j,x):
        C,a=self.nodes[i];D,b=self.nodes[j];assert (x,1) in C and (x,0) in D
        c=C-{(x,1)};d=D-{(x,0)};R=c|d
        u=self.product(a,mask(d));v=self.product(b,mask(c))
        rel=self.product(self.add('comp',x,comp(x)),mask(R))
        return self.node(R,self.plus(self.plus(u,v),rel))
    def verify(self):
        P=[]
        for op,a,p in self.p:
            if op=='ax':v=mono(self.ax[a])
            elif op=='comp':v=comp(a)
            elif op=='mul':v=mul(P[a[0]],a[1])
            else:v=P[a[0]]^P[a[1]]
            if v!=p:return False
            P.append(p)
        return True
def derive_from_rows(pc,free,D,hit):
    """For every full row falsifying D choose actual prior violated clause."""
    table={};fixed={i:1-b for i,b in D}
    for a in A(len(free)):
        row=fixed|dict(zip(free,a));n=hit(row)
        if n is None:raise ValueError('unexcluded row')
        table[a]=pc.weak(n,bcl(row.keys(),row.values()))
    for x in free[::-1]:
        g={}
        for row,n in table.items():g.setdefault(row[:-1],{})[row[-1]]=n
        table={a:pc.resolve(v[0],v[1],x) for a,v in g.items()}
    out=table[()];assert pc.nodes[out][0]==set(D);return out
def out_gate_clauses(old,inp,new,transition):
    vs=tuple(old)+(inp,);C=[]
    for row in A(len(vs)):
        result=transition(row[:-1],row[-1])
        for j,t in zip(new,result):C.append(bcl(vs,row)|{(j,t)})
    return C
def stepA(s,b):
    r=num(s);return bits((2*r+b)%3 if r<3 else 3,2)
def stepB(s,b):
    code=num(s);return bits(((2*((code-1)%3)+b)%3+1)%3 if code<3 else 3,2)
def decode(s):
    code=num(s);return bits((code-1)%3 if code<3 else 3,2)
def nextpair(s,b):return stepA(s[:2],b)+stepB(s[2:],b)

fixtures=layers=states=lines=maps=reject=deps=depReject=0
for l in [1,2,3,4,5]:
 for goal in range(3):
    inp=list(range(l));start=l
    aa=[(start+4*j,start+4*j+1) for j in range(l+1)]
    bb=[(start+4*j+2,start+4*j+3) for j in range(l+1)]
    rr=[a+b for a,b in zip(aa,bb)]
    dec=(start+4*(l+1),start+4*(l+1)+1)
    rawclauses=[{(i,b)} for i,b in zip(aa[0],bits(0,2))]
    Ag=[]
    for j in range(l):
        C=out_gate_clauses(aa[j],inp[j],aa[j+1],stepA)
        Ag.append(list(range(len(rawclauses),len(rawclauses)+len(C))));rawclauses+=C
    target=[bcl(range(2),z) for z in A(2) if z!=bits(goal,2)]
    targetA=[{(aa[-1][i],b) for i,b in c} for c in target]
    targetidx=list(range(len(rawclauses),len(rawclauses)+len(targetA)));rawclauses+=targetA
    F=make(rawclauses);orig=list(map(set,raw.parse(F)))
    # deterministic B/decoder extension definitions, not claimed raw F clauses
    extra=[{(i,b)} for i,b in zip(bb[0],bits(1,2))]
    Bg=[]
    for j in range(l):
        C=out_gate_clauses(bb[j],inp[j],bb[j+1],stepB)
        Bg.append(list(range(len(orig)+len(extra),len(orig)+len(extra)+len(C))));extra+=C
    dg=[]
    for row in A(2):
        for i,b in zip(dec,decode(row)):dg.append(bcl(bb[-1],row)|{(i,b)})
    didx=list(range(len(orig)+len(extra),len(orig)+len(extra)+len(dg)));extra+=dg
    pc=PC(orig+extra);prem=[pc.premise(i) for i in range(len(orig)+len(extra))]
    initial=bits(0,2)+bits(1,2);R={initial};blocked={}
    base=[prem[0],prem[1],prem[len(orig)],prem[len(orig)+1]]
    for v in A(4):
        if v not in R:
            w=dict(zip(rr[0],v));hit=next(i for i in base if not cv(pc.nodes[i][0],w))
            blocked[v]=pc.weak(hit,bcl(rr[0],v))
    for j in range(l):
        nextR={nextpair(s,b) for s in R for b in [0,1]};new={}
        gateNodes=[prem[x] for x in Ag[j]+Bg[j]]
        # actual projected dependencies only previous local pair + input.
        allowed=set(rr[j]+(inp[j],)+rr[j+1])
        assert all({i for i,b in pc.nodes[z][0]}<=allowed for z in gateNodes)
        deps+=len(gateNodes)
        fake=pc.nodes[gateNodes[0]][0]|{(dec[0],1)}
        assert not {i for i,b in fake}<=allowed;depReject+=1
        for v in A(4):
            if v in nextR:continue
            D=bcl(rr[j+1],v)
            def hit(row):
                old=tuple(row[i] for i in rr[j])
                if old in blocked:return blocked[old]
                return next((i for i in gateNodes if not cv(pc.nodes[i][0],row)),None)
            new[v]=derive_from_rows(pc,rr[j]+(inp[j],),D,hit)
        R=nextR;blocked=new;layers+=1;states+=len(R)
    assert all(s[:2]==decode(s[2:]) for s in R)
    finalPrem=list(blocked.values())+[prem[i] for i in targetidx+didx]
    for C in target:
        D={(dec[i],b) for i,b in C};free=[i for i in rr[-1]+dec if i not in {x for x,b in D}]
        def hit(row):return next((j for j in finalPrem if not cv(pc.nodes[j][0],row)),None)
        derive_from_rows(pc,free,D,hit)
        # false target invariant (decoded output may equal goal, so its opposite clause fails)
        bad={(dec[0],1-bits(goal,2)[0])}
    try:derive_from_rows(pc,[i for i in rr[-1]+dec if i!=dec[0]],bad,hit)
    except ValueError:reject+=1
    assert pc.verify();lines+=len(pc.p);fixtures+=1
    # actual original F witness evaluates A trace, deterministic B map to toy root.
    G=make(target)
    for stream in A(l):
        a=bits(0,2);b=bits(1,2);w=dict(zip(inp,stream));w.update(zip(aa[0],a));w.update(zip(bb[0],b))
        for j,t in enumerate(stream):
            a=stepA(a,t);b=stepB(b,t);w.update(zip(aa[j+1],a));w.update(zip(bb[j+1],b))
        # F refers to some B index gaps; supply unused values canonically as full assignment
        if val(F,w):assert val(G,decode(b));maps+=1
print(f'{fixtures} actual raw recursion/target fixtures, {layers} synthesized reachable layers, {states} reachable product states counted')
print(f'{lines} actual sparse PC lines verified, {deps} checked gate dependency clauses, {maps} genuine raw-to-root witness maps, {reject} false invariant rejections, {depReject} out-of-interface dependency rejects')
print('Toy encoded modular recursion; finite actual proof controls, not general PV induction translation or full native history.')
