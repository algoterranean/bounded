"""Actual block-coordinate Q student and finite prefix/averaging extractor."""
from pathlib import Path
import sys
from itertools import product
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3241_C3248'/'G3244'))
from source3244 import *
# Memoize only fixture carriers; their exact native parser already checks each
# distinct seed/output encoding. Use bytes to avoid tuple-memory overhead.
@lru_cache(maxsize=64)
def cached_carrier(x,b):
    E,ep=carrier(x,b)
    return bytes(E),ep

def bit(x,J,i):a,b=J[i];return x[a]^x[b]
def coord_bundle(x,J,b,idx):
    C=[];a=[]
    for j,i in enumerate(idx):
        s=3*j;u,v=x[J[i][0]],x[J[i][1]]
        C+=xor_gate(s,s+1,s+2)+[((s,u),),((s+1,v),),((s+2,b[i]),)]
        a.extend((u,v,b[i]))
    return raw(C),tuple(a)

def order(x,b,prefix,used,B):
    start=0 if not prefix else (sum(x)+sum(b)+sum(map(len,prefix)))%len(b)
    return tuple(i for t in range(len(b))for i in [(start+t)%len(b)]if i not in used)[:B]

def student(x,J,b,B,teacher,hook=None):
    E,ep=cached_carrier(x,b);assert decode_carrier(E,ep,len(x),len(b))==(x,b)
    prefix=[];trace=[];checks=0
    while len(trace)<len(b):
        idx=order(x,b,prefix,trace,B);a=[]
        for i in idx:
            trace.append(i)
            if hook is not None:hook(tuple(trace))
            val,w=teacher(i,x)
            if val!=b[i]:return tuple(trace),checks
            a.extend(w)
        F,expected=coord_bundle(x,J,b,idx);assert tuple(a)==expected
        z,ok=real_reply(E,ep,len(x),F,a);assert ok
        checks+=1;prefix.append(z)
    raise AssertionError('outside-range output passed every coordinate')

def honest(J):
    def go(i,x):
        u,v=x[J[i][0]],x[J[i][1]];return u^v,(u,v,u^v)
    return go

def prefix_mass(traces,m):
    """Choose terminal-dominant prefix exactly; no probabilistic float."""
    P=tuple();N=len(traces);base=N
    while True:
        T=sum(t==P for t in traces);U=sum(t[:len(P)]==P for t in traces)
        assert U==N
        if 3*T>=2*N and P:
            C=N-T
            assert (T-C)*(3*m)**len(P)>=base
            return P,T,C
        counts=Counter(t[len(P)]for t in traces if len(t)>len(P)and t[:len(P)]==P)
        i,c=max(counts.items(),key=lambda a:a[1])
        assert 3*m*c>=N
        P=P+(i,);N=c

def fill_seed(n,J,i,a,u):
    y=[None]*n
    for j,b in zip(J[i],u):y[j]=b
    it=iter(a)
    return tuple(next(it)if b is None else b for b in y)

def choose_fill(traces,J,P,n):
    final=P[-1];best=None
    for a in product((0,1),repeat=n-len(J[final])):
        us=list(product((0,1),repeat=len(J[final])))
        vals=[traces[fill_seed(n,J,final,a,u)]for u in us]
        T=sum(t==P for t in vals);C=sum(t[:len(P)]==P and len(t)>len(P)for t in vals)
        if best is None or T-C>best[0]:best=(T-C,a,T,C)
    assert best[0]>0
    return best

class StopPredict(Exception):
    def __init__(self,bit):self.bit=bit

def predictor(J,b,B,P,a,base,table,u,n):
    """Actual physical replay using prior-coordinate tables only; final
    coordinate never receives a graph witness or queries f."""
    x=fill_seed(n,J,P[-1],a,u)
    def hook(tr):
        if tr!=P[:len(tr)]:raise StopPredict(base)
        if tr==P:raise StopPredict(1-b[P[-1]])
    def teach(i,x):
        key=tuple(x[z]for z in J[i]);return table[i][key]
    try:student(x,J,b,B,teach,hook)
    except StopPredict as z:return z.bit
    return base
