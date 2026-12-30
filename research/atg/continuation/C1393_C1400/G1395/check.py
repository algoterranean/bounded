"""Abstract source product implication, actual raw product and monotone DAG controls.
No hypothetical winning W is actually constructed here.
"""
from itertools import product
from random import Random
R=Random(1395)

def encode(f):
    z=[]
    for c in f:
        z += [0,0,0]
        for j,p in c:z += [0,1,0 if p else 1]+[1,0,0]*(j+1)+[1,0,1]
        z += [0,0,1]
    return tuple(z+[1])

def parse(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f

def width(f):return max((j+1 for c in f for j,p in c),default=0)
def val(z,w):
    f=parse(z);return bool(w) and w[-1]==1 and len(w)==width(f)+1 and all(any(bool(w[j])==p for j,p in c) for c in f)
def join(fs):
    out=[];off=0
    for f in fs:
        out += [[(i+off,p) for i,p in c] for c in f];off+=width(f)
    return out

def sample():
    n=R.randrange(1,4)
    return [[(n-1,True),(n-1,False)]]+[[(R.randrange(n),bool(R.randrange(2))) for _ in range(R.randrange(4))] for i in range(R.randrange(4))]

# Product projection incl duplicate components: a satisfied list of distinct source formulas
# gives witnesses of any reordering/duplication of those blocks.
raw_checks=0
for _ in range(100):
    fs=[sample(),sample()];g=join(fs);z=encode(g);assert parse(z)==g
    l=width(fs[0]);n=width(g)
    for a in product((0,1),repeat=n):
        parts=[list(a[:l]),list(a[l:])]
        good=all(val(encode(f),w+[1]) for f,w in zip(fs,parts))
        assert val(z,list(a)+[1])==good
        jj=[1,0,0,1];dup=join([fs[j] for j in jj]);wd=[x for j in jj for x in parts[j]]+[1]
        assert val(encode(dup),wd)==good;raw_checks+=2

logic_checks=0
for p,y,v,s in product((False,True),repeat=4):
    implies=(not(p and y and v)) or s
    if implies and not s:assert not (p and y and v);logic_checks+=1

# Monotone verifier DAG upper-bound check, using all pairs of comparable assignments.
def dag_eval(dag,inputs):
    vals=list(inputs)
    for a,b,op in dag:vals.append((vals[a] and vals[b]) if op==0 else (vals[a] or vals[b]))
    return vals[-1]
dag_checks=0
for k in range(1,6):
    for _ in range(20):
        dag=[]
        for j in range(6):dag.append((R.randrange(k+j),R.randrange(k+j),R.randrange(2)))
        for pairs in product(((0,0),(0,1),(1,1)),repeat=k):
            a,b=zip(*pairs);assert not dag_eval(dag,a) or dag_eval(dag,b)
            if not dag_eval(dag,b):assert not dag_eval(dag,a)
            dag_checks+=1
print(f'original marked raw product and duplicate projection controls={raw_checks}; abstract source implication controls={logic_checks}; monotone DAG upper-bound controls={dag_checks}')
