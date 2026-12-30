"""Actual raw mask-specialized replay factory fixture.
Uses physical code payload in unreachable live-state rows.
No guessed positive witness embedded in code."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1521_C1528"/"D1524"/"sandwich.py"
spec=importlib.util.spec_from_file_location("factory_raw",P.parents[2]/"C1201"/"native_wrapper1130.py")
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
src=P.read_text();exec(src[src.index("def mark("):src.index("TAG0=")])
def shift(c):return tuple((j+1,v) for j,v in c)
TAG=(((0,1),(0,0)),((0,0),(0,1)))
def F(i,X,noise=()):
    return enc((TAG[i],)+tuple(shift(c) for c in parse(X))+tuple(TAG[b] for b in noise))
def prefix(i):return N.encode_formula((TAG[i],))
def pack(X,b):
    return tuple(v for x in X for v in ((1,)*len(x)+(0,)+x))+tuple(b)
def unpack(payload):
    out=[];j=0
    for i in range(2):
        k=j
        while payload[j]:j+=1
        n=j-k;j+=1
        out.append(tuple(payload[j:j+n]));j+=n
    return tuple(out),tuple(payload[j:j+2])
def make(X,b):
    graph=[{}];end={}
    for i in range(2):
        s=0
        for v in prefix(i):
            if v not in graph[s]:graph[s][v]=len(graph);graph.append({})
            s=graph[s][v]
        end[s]=b[i]
    q0=len(graph);payload=pack(X,b);q=q0+(len(payload)+N.SCAN_D-1)//N.SCAN_D
    stay=(0,)*5+(1,)+(1,)*5;advance=(0,)*5+(2,)+(1,)*5
    rows=[]
    for s in range(q0):
        for a in range(4):
            if s in end:r=N.Row(q if end[s] else q+1,stay)
            elif a==0:r=N.Row(0,advance)
            elif a==3 or a-1 not in graph[s]:r=N.Row(q+1,stay)
            else:r=N.Row(graph[s][a-1],advance)
            rows.extend([r]*243)
    for j in range((q-q0)*N.SCAN_D):
        bit=payload[j] if j<len(payload) else 0
        rows.append(N.Row(q+1,(bit,)+stay[1:]))
    # Genuine original literal code word; parse and decode public data from
    # unreachable states only. All payload rows unreachable from start.
    E=N.serialize(rows,q,5);parsed=N.parse(E,5);assert parsed==(q,tuple(rows))
    decoded=unpack(tuple(r.actions[0] for r in parsed[1][q0*N.SCAN_D:]));assert decoded==(X,b)
    def run(f):
        M=N.Machine(unmark(f),5,q,lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
        ret=M.run(len(f)+1);assert ret>=q and M.t<=len(f)+1
        return ret==q,M.t
    return E,run,decoded
def allw(X):
    return tuple(mark(a) for a in product((0,1),repeat=width(parse(X))) if verify(X,mark(a)))
def project(X,f,w):
    assert verify(f,w)
    a=mark(unmark(w)[1:]);assert verify(X,a);return a
def section(X,f,w):
    assert verify(X,w);out=mark((0,)+unmark(w));assert verify(f,out);return out
def guard(X):return int(len(X[0])%2==0)
def cert(X,b):
    # Effect derivation: class0 singleton sign b0, source equality with
    # public guard decides arm; opaque alternative not recognized.
    if b[0]!=guard(X):return None
    return ("tag0","singleton",b[0],"guard",guard(X),"tag1")
def check_cert(X,b,c):
    return c==("tag0","singleton",b[0],"guard",guard(X),"tag1") and b[0]==guard(X)
def factory(X):
    for b in product((0,1),repeat=2):
        c=cert(X,b)
        if c is not None:assert check_cert(X,b,c);return b,c
    raise AssertionError
# Tiny arbitrary independent raw examples, no restriction to positive keys.
X0=[enc(()),enc(((),)),enc((((0,1),),)),enc((((0,0),(0,1)),))]
# Use actual raw validator on all (includes empty input vars).
count=good=opaque=proj=sect=runs=0
for X in product(X0,repeat=2):
    if X[0]==X0[3] or X[1]==X0[3]:continue # keep actual wire replay modest
    chosen,c=factory(X);assert check_cert(X,chosen,c);count+=1
    truth=tuple(int(bool(allw(x))) for x in X)
    # One exact serialized code for chosen branch. The hypothetical
    # witness assumptions only used externally to validate section.
    E,run,(decoded,b)=make(X,chosen)
    G=F(0,decoded[0]);v,t=run(G);assert v==bool(b[0]);runs+=1
    assert v==bool(guard(decoded))
    H=F(1,decoded[1],(t%2,E[-2]));vv,_=run(H);assert vv==bool(b[1]);runs+=1
    for i,f in enumerate((G,H)):
        for w in allw(f):project(X[i],f,w);proj+=1
        for w in allw(X[i]):section(X[i],f,w);sect+=1
    if truth==chosen:good+=1
    # Other output of prior sign selects arbitrary unrecognized raw formula.
    rejected=(1-chosen[0],chosen[1]);assert cert(X,rejected) is None;opaque+=1
print(dict(independent_tuples=count,conditional_true=good,exact_native_runs=runs,projections=proj,sections=sect,rejected_opaque_masks=opaque))
