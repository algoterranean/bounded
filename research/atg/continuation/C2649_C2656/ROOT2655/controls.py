"""Exact nonnegative tensor contraction support and mixed-fiber query controls."""
from pathlib import Path
from itertools import product,combinations
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/"C2641_C2648/ROOT2647"))
from controls import Q,source,holds,ext_bits,budgets,linear
class DAG:
    def __init__(self):self.rows=[]
    def row(self,op,*args):
        j=len(self.rows);self.rows.append((op,args));return j
    def sums(self,ls):
        assert ls
        a=ls[0]
        for b in ls[1:]:a=self.row("add",a,b)
        return a
    def evaluate(self,x):
        s=[];b=[]
        for op,a in self.rows:
            if op=="inp":v=x[a[0]];p=bool(v)
            elif op=="const":v=a[0];p=v!=0
            elif op=="add":v=s[a[0]]+s[a[1]];p=b[a[0]] or b[a[1]]
            else:v=s[a[0]]*s[a[1]];p=b[a[0]] and b[a[1]]
            s.append(v);b.append(p);assert p==(v!=0)
        return s[-1],b[-1],len(s)
def triangle_dag(n):
    d=DAG();edges=list(combinations(range(n),2))
    refs={e:d.row("inp",i) for i,e in enumerate(edges)}
    zero=d.row("const",0)
    A=[[zero if i==j else refs[tuple(sorted((i,j)))] for j in range(n)] for i in range(n)]
    B=[[d.sums([d.row("mul",A[i][h],A[h][j]) for h in range(n)]) for j in range(n)] for i in range(n)]
    terms=[d.row("mul",B[i][j],A[j][i]) for i in range(n) for j in range(n)]
    d.sums(terms)
    assert len(d.rows)==len(edges)+1+n*n*(2*n-1)+n*n+(n*n-1)
    return d,edges
def count_triangles(n,x,es):
    E=dict(zip(es,x))
    return sum(all(E[e] for e in combinations(a,2)) for a in combinations(range(n),3))
checks=graphs=slices=0
for n in (3,4,5):
    d,es=triangle_dag(n)
    for x in product((0,1),repeat=len(es)):
        v,p,m=d.evaluate(x);ex=count_triangles(n,x,es)
        assert v==6*ex and p==bool(ex)
        checks+=m;graphs+=1
        # Adaptive exceptional coordinate tree: second queried edge depends on first answer.
        accepted=False
        for a,b in product((0,1),repeat=2):
            mask={0:a,(1 if a==0 else 2):b}
            patch=tuple(mask.get(i,v) for i,v in enumerate(x))
            guard=all(x[i] for i,v in mask.items() if v)
            v2,p2,r=d.evaluate(patch);checks+=r;slices+=1
            accepted|=bool(guard and p2)
        assert accepted==p
print("exact tensor support DAG rows",checks,"graphs",graphs,"adaptive leaf slice checks",slices)
print("triangle integer count 6; mod2 cancellation demonstrates support rule cannot be used in F2")
# Actual positive mixed-place fiber with six hidden assignments and no labels.
E=[linear(2,[0,1]),linear(3,[2,3])]
c,F=source(E,0,2,2);k,j=budgets(E,0,2,2);assert (k,j)==(1,1)
W=[tuple(ext_bits(a+b,0,2)) for a in product((0,1),repeat=2) for b in product(range(3),repeat=2) if holds(E,a+b)]
assert len(set(W))==6
for w in W:assert Q.val(F,Q.mark(c.extend(w)))
def groups(queries):
    out={}
    for w in W:out.setdefault(tuple(w[i] for i in queries),[]).append(w)
    return out
# Fixed depth-2, one candidate per leaf can recover at most four distinct original witnesses.
g=groups((0,2));rec=sum(1 for vs in g.values() if vs)
assert rec==4 and 2*len(W)==3*rec
assert max(map(len,g.values()))==2  # depth2, cap2 covers all.
g3=groups((0,2,3));assert len(g3)==6 and all(len(v)==1 for v in g3.values())
# Finding any satisfying witness is different: one constant candidate always valid.
assert all(Q.val(F,Q.mark(c.extend(W[0]))) for _ in W)
print("actual 6-witness mixed fiber: depth2 cap1 exact recover",rec,"of",len(W),"; depth2 cap2 and depth3 cap1 cover all")
print("constant zero-query any-witness selector succeeds on same source, not an exact-witness decoder")
