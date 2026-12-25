"""G1025 finite controls for actual homogeneous F2 sparse PLS chart."""
from collections import defaultdict,deque,Counter
from itertools import product
import random

class C:
    def __init__(self,n):
        self.n=n;self.g=[('input',[],None) for _ in range(n)]
    def add(self,k,*args,value=None):v=len(self.g);self.g.append((k,list(args),value));return v
    def const(self,b):return self.add('const',value=bool(b))
    def xor(self,a,b):return self.add('xor',a,b)
    def and_(self,a,b):return self.add('and',a,b)
    def not_(self,a):return self.add('not',a)
    def or_(self,a,b):return self.xor(self.xor(a,b),self.and_(a,b))
    def mux(self,s,y,x):return self.xor(self.and_(s,y),self.and_(self.not_(s),x))
    def apply(self,other,args,out):
        conv=list(args)
        for k,as_,v in other.g[other.n:]:
            conv.append(self.add(k,*(conv[a] for a in as_),value=v))
        return [conv[j] for j in out]
    def compare(self,x,y):
        # x<y, unsigned LSB-first
        less=self.const(0);equal=self.const(1)
        for a,b in zip(x[::-1],y[::-1]):
            less=self.or_(less,self.and_(equal,self.and_(self.not_(a),b)))
            equal=self.and_(equal,self.not_(self.xor(a,b)))
        return less
    def ev(self,x):
        z=list(x)
        for k,a,v in self.g[self.n:]:
            if k=='const':r=v
            elif k=='copy':r=z[a[0]]
            elif k=='xor':r=z[a[0]]^z[a[1]]
            elif k=='and':r=z[a[0]]&z[a[1]]
            elif k=='not':r=not z[a[0]]
            else:raise ValueError(k)
            z.append(r)
        return z

def normal(N,no,Cst,co):
    h=C(N.n);x=list(range(N.n))
    y=h.apply(N,x,no);c=h.apply(Cst,x,co);cy=h.apply(Cst,y,co)
    s=h.compare(cy,c);out=[h.mux(s,a,b) for a,b in zip(y,x)]
    return h,out

def compile(h,out):
    nodes=[(k,list(a),v) for k,a,v in h.g]
    n=h.n
    for i,o in enumerate(out):nodes.append(('eq',[i,o],None))
    uses=defaultdict(list)
    for v,(k,a,_) in enumerate(nodes):
        for j,u in enumerate(a):uses[u].append((v,j))
    def fanout(u,ports):
        if len(ports)==1:
            v,j=ports[0];nodes[v][1][j]=u;return
        mid=len(ports)//2
        for part in (ports[:mid],ports[mid:]):
            z=len(nodes);nodes.append(('copy',[u],None));fanout(z,part)
    # Always provide distinct copy leaves for every repeated producer.
    for u,ports in uses.items():
        if len(ports)>1:fanout(u,ports)
    # Variable IDs for actual wires only; eq pseudo nodes have no free variable.
    vid={};cnt=0
    for i,(k,args,v) in enumerate(nodes):
        if k!='eq':vid[i]=cnt;cnt+=1
    root=cnt;cnt+=1
    ref={}
    rows=[]
    def sq(v):return (v,v)
    def anchor_tree(v,req):
        nonlocal cnt
        if len(req)==1:ref[req[0]]=v;return
        mid=len(req)//2
        for part in (req[:mid],req[mid:]):
            s=cnt;cnt+=1;rows.append([sq(s),sq(v)]);anchor_tree(s,part)
    refs=[i for i,(k,_,v) in enumerate(nodes) if k=='input' or k=='not' or (k=='const' and v)]
    anchor_tree(root,refs)
    for i,(k,a,v) in enumerate(nodes):
        A=[vid[j] for j in a]
        if k=='input': rows.append([sq(vid[i]),(vid[i],ref[i])])
        elif k=='const':rows.append([sq(vid[i]),sq(ref[i])] if v else [sq(vid[i])])
        elif k=='copy':rows.append([sq(vid[i]),sq(A[0])])
        elif k=='not':rows.append([sq(vid[i]),sq(A[0]),sq(ref[i])])
        elif k=='xor':rows.append([sq(vid[i]),sq(A[0]),sq(A[1])])
        elif k=='and':rows.append([sq(vid[i]),(A[0],A[1])])
        elif k=='eq':rows.append([sq(A[0]),sq(A[1])])
        else:raise ValueError(k)
    assert all(1<=len(row)<=3 and len(set(row))==len(row) for row in rows)
    occ=Counter(v for row in rows for v in {i for t in row for i in t})
    assert max(occ.values())<=3 and set(occ)==set(range(cnt))
    # Evaluate physical DAG actual rows, independent of appended ID order.
    ch=[[] for _ in nodes];ind=list(map(lambda x:len(x[1]),nodes))
    for i,(_,a,_) in enumerate(nodes):
        for u in a:ch[u].append(i)
    q=deque(i for i in range(len(nodes)) if ind[i]==0);order=[]
    while q:
        i=q.popleft();order.append(i)
        for j in ch[i]:
            ind[j]-=1
            if ind[j]==0:q.append(j)
    assert len(order)==len(nodes)
    def eval_point(bits,t):
        vals=[None]*len(nodes)
        for i in order:
            k,a,v=nodes[i]
            if k=='input':r=bits[i]
            elif k=='const':r=v*t
            elif k=='copy':r=vals[a[0]]
            elif k=='not':r=vals[a[0]]^t
            elif k=='xor':r=vals[a[0]]^vals[a[1]]
            elif k=='and':r=vals[a[0]]&vals[a[1]]
            elif k=='eq':r=0
            vals[i]=bool(r)
        z=[0]*cnt
        for i,v in vid.items():z[v]=int(vals[i])
        for i in range(root,cnt):z[i]=int(t)
        return z
    return rows,vid,root,eval_point,cnt

def good(rows,z):return any(z) and all(sum(z[a]*z[b] for a,b in row)%2==0 for row in rows)
def integer(a):return sum(int(x)<<i for i,x in enumerate(a))

rng=random.Random(1025); instances=0; points=0; boundary=0; exhaustive=0; tiny=0
def random_c(n,m):
    c=C(n)
    for _ in range(m):
        op=rng.choice(('xor','and','not','const'));a=rng.randrange(len(c.g));b=rng.randrange(len(c.g))
        if op=='const':c.const(rng.randrange(2))
        elif op=='not':c.not_(a)
        else:c.add(op,a,b)
    return c

for _ in range(80):
    n=rng.randrange(1,4);b=rng.randrange(1,4)
    nc=random_c(n,4);cc=random_c(n,5)
    no=[rng.randrange(len(nc.g)) for _ in range(n)];co=[rng.randrange(len(cc.g)) for _ in range(b)]
    h,out=normal(nc,no,cc,co)
    rows,vid,t,make,L=compile(h,out);sols=0
    for x in product((0,1),repeat=n):
        nx=[int(nc.ev(x)[v]) for v in no]; cx=integer([cc.ev(x)[v] for v in co]); cnx=integer([cc.ev(nx)[v] for v in co])
        expected=cnx>=cx;actual=make(x,1)
        assert good(rows,actual)==expected
        if expected:
            sols+=1
            # actual coordinate-only matrix reconstruction, real pivot t
            Wt=[actual[t]*v for v in actual]
            assert Wt==actual and Wt[t]==1
        zero_boundary=make(x,0)
        assert not good(rows,zero_boundary)
        points+=1;boundary+=1
    assert sols>=1
    instances+=1
# Small literal chart compilation tests exhaust *all* candidate bitvectors,
# not only gate-generated values. Direct H maps identity, negation and constant.
for op in ('identity','not','zero','one','and'):
    h=C(2 if op=='and' else 1)
    if op=='identity':out=[0]
    elif op=='not':out=[h.not_(0)]
    elif op=='zero':out=[h.const(0)]
    elif op=='one':out=[h.const(1)]
    else:out=[h.and_(0,1),1]
    rows,vid,t,make,L=compile(h,out)
    got=[]
    for z in product((0,1),repeat=L):
        exhaustive+=1
        if good(rows,z):
            assert z[t]==1
            x=[z[vid[i]] for i in range(h.n)]
            assert tuple(make(x,1))==z
            assert [int(h.ev(x)[i]) for i in out]==x
            got.append(z)
    assert set(got)=={tuple(make(x,1)) for x in product((0,1),repeat=h.n) if list(x)==[int(h.ev(x)[v]) for v in out]}
    tiny+=1
print(f'PASS {instances} normalized PLS circuits; {points} chart/LOC equivalences; {boundary} boundary checks; {tiny} tiny literal systems {exhaustive} exhaustive assignments')
