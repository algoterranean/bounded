from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1642)
def W(n):return list(product((0,1),repeat=n))
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def mv(A,y):return tuple(dot(a,y) for a in A)
def gauss(A,b,n):
    R=[list(a)+[d] for a,d in zip(A,b)];r=0;pivot=[]
    for j in range(n):
        k=next((k for k in range(r,len(R)) if R[k][j]),None)
        if k is None:continue
        R[r],R[k]=R[k],R[r]
        for k in range(len(R)):
            if k!=r and R[k][j]:R[k]=list(xor(R[k],R[r]))
        pivot.append(j);r+=1
    if any(not any(row[:-1]) and row[-1] for row in R):return None
    x=[0]*n
    for i,j in enumerate(pivot):x[j]=R[i][-1]
    assert mv(A,x)==tuple(b)
    return tuple(x)
# Exact circuit symbolic rows
def extract(n,gates,outputs):
    ands=sum(op=='and' for op,a,b in gates);width=n+ands+1
    forms=[tuple(int(i==j) for i in range(width)) for j in range(n)]
    forms+=[tuple(0 for _ in range(width)),tuple(int(i==width-1) for i in range(width))]
    L=[];z=0
    for op,a,b in gates:
        if op=='xor':forms.append(xor(forms[a],forms[b]))
        elif op=='not':forms.append(xor(forms[a],forms[n+1]))
        else:
            assert op=='and';L += [forms[a][:n],forms[b][:n]]
            forms.append(tuple(int(i==n+z) for i in range(width)));z+=1
    L += [forms[i][:n] for i in outputs]
    return L
def run(y,gates,outputs):
    v=list(y)+[0,1]
    for op,a,b in gates:
        v.append(v[a]^v[b] if op=='xor' else 1-v[a] if op=='not' else v[a]&v[b])
    return tuple(v[i] for i in outputs)
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
obs=affine=raw=aliases=joint=barrier=0
# Two exact alias groups, each uses one live witness with x0,x1 old core and z0,z1 slack.
# Repeated uses of masked wire are uses of same group's actual content (merged inputs).
for _ in range(160):
    core=rng.choice(W(2));A=[((i,b),) for i,b in enumerate(core)]
    assert Nw.raw_verify(Nw.encode_formula(A),core)
    n=8;G=[];masked=[]
    for j in range(2):
        for i in range(2):
            G.append(('xor',4*j+i,4*j+2+i));masked.append(n+2+len(G)-1)
    pool=masked+[n,n+1]
    for __ in range(8):
        a,b=rng.choice(pool),rng.choice(pool);op=rng.choice(['and','xor','not'])
        G.append((op,a,b));pool.append(n+2+len(G)-1)
    # three argument output tuples, first and third syntactically duplicate same actual complete b.
    o0=rng.sample(pool,3);o1=rng.sample(pool,3);outputs=o0+o1+o0
    L=extract(n,G,outputs);q=(0,)*n
    baseline=run(q,G,outputs);assert baseline[:3]==baseline[6:]
    for y in W(n):
        if mv(L,y)==mv(L,q):assert run(y,G,outputs)==baseline;obs+=1
    base=core+(0,0)+core+(0,0)
    free=[2,3,6,7]
    R=[tuple(row[i] for i in free) for row in L]
    t=gauss(R,xor(mv(L,q),mv(L,base)),len(free));assert t is not None;affine+=1
    y=list(base)
    for i,b in zip(free,t):y[i]=b
    y=tuple(y);assert mv(L,y)==mv(L,q) and run(y,G,outputs)==baseline
    for j in range(2):
        tag=baseline[j]
        F=A+[((2,0),(2,1)),((3,tag),(3,1-tag))]
        assert Nw.raw_verify(Nw.encode_formula(F),y[4*j:4*j+4]);raw+=1
    assert run(y,G,outputs)[:3]==run(y,G,outputs)[6:];aliases+=1
# Joint row cancellation succeeds when one group alone cannot match proxy block.
for _ in range(80):
    old=rng.choice(W(1))[0];L=[(1,1)];q=(0,0)
    assert gauss([(0,)],(old,),1) is None if old else True
    z=gauss([(1,)],(old,),1);assert z is not None
    y=(old,z[0]);assert mv(L,y)==mv(L,q);joint+=1
# Exact real witness unit x=1, no slack, proxy x=0. Observation preservation impossible.
A=[((0,1),)];assert Nw.raw_verify(Nw.encode_formula(A),(1,))
assert gauss([()],(1,),0) is None;barrier+=1
print(f"exact extracted observation controls {obs}; simultaneous affine solves {affine}; genuine raw anchor+slack witnesses {raw}; merged repeated argument controls {aliases}; joint cancellation {joint}; no-slack obstruction {barrier}")
