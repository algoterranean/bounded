from itertools import product,combinations
from random import Random
from pathlib import Path
import sys
BASE=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(BASE/'C2537_C2544/R2537'),str(BASE/'recovered/C1130_exact_decision_wrapper')]
import native_prefix as R
from native_wrapper1130 import raw_verify
D=8
def add(a,b,p):return tuple((x+y)%p for x,y in zip(a,b))
def neg(a,p):return tuple(-x%p for x in a)
def sub(a,b,p):return add(a,neg(b,p),p)
def const(a,p):return (a%p,)+(0,)*D
def mul(a,b,p):
    c=[0]*(2*D+1)
    for i,x in enumerate(a):
      for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
    assert not any(c[D+1:]), ('degree bound',a,b,c)
    return tuple(c[:D+1])
def evalp(a,t,p):
    s=0
    for x in a[::-1]:s=(s*t+x)%p
    return s
def build(edges,charges):
    vs=range(len(charges));inc=[[] for v in vs]
    for i,(u,v) in enumerate(edges):inc[u].append(i);inc[v].append(i)
    assert all(len(es)==3 for es in inc)
    rows=[]
    for v in vs:
      for b in product((0,1),repeat=3):
        if sum(b)%2!=charges[v]:rows.append(tuple((e+1 if x==0 else -(e+1)) for e,x in zip(inc[v],b)))
    return inc,rows
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])

def weight(incv,charge,assigned,b,p):
    known=[e for e in incv if e in assigned];out=const(1,p)
    for a in product((0,1),repeat=len(known)):
      if (sum(a)+b)%2==charge:continue
      falseprod=const(1,p)
      for e,x in zip(known,a):
        v=assigned[e]
        falseprod=mul(falseprod,v if x else sub(const(1,p),v,p),p)
      out=mul(out,sub(const(1,p),falseprod,p),p)
    return out

def partition(edges,inc,charges,assigned,p):
    V=len(inc);adj=[[] for _ in inc];remaining=[]
    for i,(u,v) in enumerate(edges):
      if i not in assigned:adj[u].append(v);adj[v].append(u);remaining.append(i)
    W=[(weight(es,b,assigned,0,p),weight(es,b,assigned,1,p)) for es,b in zip(inc,charges)]
    seen=set();components=[]
    for s in range(V):
      if s in seen:continue
      C=[];todo=[s];seen.add(s)
      while todo:
        u=todo.pop();C.append(u)
        for v in adj[u]:
          if v not in seen:seen.add(v);todo.append(v)
      components.append(C)
    ans=const(pow(2,len(remaining)-V+len(components),p),p)
    for C in components:
      S=U=const(1,p)
      for v in C:
        x,y=W[v];S=mul(S,add(x,y,p),p);U=mul(U,sub(x,y,p),p)
      ans=mul(ans,mul(add(S,U,p),const(pow(2,-1,p),p),p),p)
    return ans

def direct(rows,assignment,p):
    out=1
    for c in rows:
      f=1
      for l in c:
        a=assignment[abs(l)-1]
        f=f*((1-a) if l>0 else a)%p
      out=out*(1-f)%p
    return out
def brute(rows,E,known,p):
    rem=[e for e in range(E) if e not in known];total=0
    for a in product((0,1),repeat=len(rem)):
      full=dict(known)|dict(zip(rem,a))
      total=(total+direct(rows,full,p))%p
    return total
def fixture(name,edges,b,p,orders):
    inc,rows=build(edges,b);F=raw(rows);E=len(edges)
    assert list(map(frozenset,R.parse_raw(F)))==list(map(frozenset,rows))
    assert p>2**E
    rawcheck=coeffcheck=recurrence=0
    # full true parity vs actual marked raw semantics on every assignment
    for a in product((0,1),repeat=E):
      rhs=all(sum(a[i] for i in es)%2==q for es,q in zip(inc,b))
      assert raw_verify(F[:-1],a)==rhs and direct(rows,dict(enumerate(a)),p)==int(rhs)
      rawcheck+=1
    rng=Random(2890+E)
    for _ in range(orders):
      order=list(range(E));rng.shuffle(order);known={};actual=0
      assert partition(edges,inc,b,{},p)==const(0,p)
      for e in order:
        vec=partition(edges,inc,b,{i:const(v,p) for i,v in known.items()}|{e:(0,1)+(0,)*(D-1)},p)
        assert (evalp(vec,0,p)+evalp(vec,1,p))%p==actual
        for t in (0,1,p-1,rng.randrange(p)):
          expected=brute(rows,E,known|{e:t},p)
          assert evalp(vec,t,p)==expected==partition(edges,inc,b,{i:const(v,p) for i,v in (known|{e:t}).items()},p)[0]
          coeffcheck+=1
        r=rng.randrange(p);actual=evalp(vec,r,p);known[e]=r;recurrence+=1
      assert actual==direct(rows,known,p)
    print(f'{name} E={E} raw bits={len(F)} clauses={len(rows)} real Val checks={rawcheck} field coefficient eval checks={coeffcheck} recurrence={recurrence}')
# K4, triangular prism, K3,3
fixture('K4',list(combinations(range(4),2)),[1,0,0,0],101,12)
fixture('prism',[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],[1,0,0,0,0,0],1009,10)
fixture('K3,3',[(u,v) for u in range(3) for v in range(3,6)],[0,1,0,0,0,0],1009,8)
class DAG:
    def __init__(self,p):self.p=p;self.nodes=[];self.memo={}
    def emit(self,key):
        if key not in self.memo:self.memo[key]=len(self.nodes);self.nodes.append(key)
        return Expr(self,self.memo[key])
    def input(self,i):return self.emit(('in',i))
    def const(self,x):return self.emit(('c',x%self.p))
    def op(self,op,a,b=None):
        a=a if isinstance(a,Expr) else self.const(a)
        if op=='neg':
            x=self.nodes[a.i]
            return self.const(-x[1]) if x[0]=='c' else self.emit(('neg',a.i))
        b=b if isinstance(b,Expr) else self.const(b)
        x,y=self.nodes[a.i],self.nodes[b.i]
        if x[0]=='c' and y[0]=='c':return self.const(x[1]+y[1] if op=='+' else x[1]*y[1])
        if op=='+' and x==('c',0):return b
        if op=='+' and y==('c',0):return a
        if op=='*' and (x==('c',0) or y==('c',0)):return self.const(0)
        if op=='*' and x==('c',1):return b
        if op=='*' and y==('c',1):return a
        return self.emit((op,min(a.i,b.i),max(a.i,b.i)))
    def run(self,inp,outs):
        vs=[]
        for k in self.nodes:
            if k[0]=='c':v=k[1]
            elif k[0]=='in':v=inp[k[1]]
            elif k[0]=='neg':v=-vs[k[1]]
            elif k[0]=='+':v=vs[k[1]]+vs[k[2]]
            else:v=vs[k[1]]*vs[k[2]]
            vs.append(v%self.p)
        return tuple(vs[o.i] if isinstance(o,Expr) else o%self.p for o in outs)
class Expr:
    def __init__(self,d,i):self.d=d;self.i=i
    def __add__(self,x):return self.d.op('+',self,x)
    __radd__=__add__
    def __mul__(self,x):return self.d.op('*',self,x)
    __rmul__=__mul__
    def __neg__(self):return self.d.op('neg',self)
    def __mod__(self,p):assert p==self.d.p;return self
    def __bool__(self):return self.d.nodes[self.i]!=('c',0)

for name,edges,b,p in [('K4',list(combinations(range(4),2)),[1,0,0,0],101),
                       ('prism',[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)],[1,0,0,0,0,0],1009)]:
    inc,rows=build(edges,b);E=len(edges);d=DAG(p);inputs=[d.input(i) for i in range(E)]
    rounds=[]
    for i in range(E):
      known={j:(inputs[j],)+(0,)*D for j in range(i)}
      rounds.append(partition(edges,inc,b,known|{i:(0,1)+(0,)*(D-1)},p))
    assert len(d.nodes)<10000
    rng=Random(12)
    for _ in range(12):
      seed=[rng.randrange(p) for _ in range(E)];claim=0
      for i,outs in enumerate(rounds):
        Q=d.run(seed,outs);assert (evalp(Q,0,p)+evalp(Q,1,p))%p==claim
        claim=evalp(Q,seed[i],p)
      assert claim==direct(rows,dict(enumerate(seed)),p)
    print(f'{name} explicit arithmetic strategy DAG {len(d.nodes)} canonical gates, {len(rounds)*(D+1)} coefficient outputs, 12 full field-seed validations')
