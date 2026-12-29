"""Actual raw restriction/renaming tree, fixed k-bit padded language and error projection."""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1793pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def enc_fixed(G,k):
    if A.parse(G) is None or 2*len(G)+1>k:return None
    return (1,)*len(G)+(0,)+tuple(G)+(0,)*(k-2*len(G)-1)
def dec_fixed(x):
    try:n=x.index(0)
    except ValueError:return None
    G=x[n+1:2*n+1]
    if len(G)!=n or any(x[2*n+1:]) or A.parse(G) is None:return None
    return G
def restrict(F,a):
    cs=A.parse(F);out=[]
    for C in cs:
        if any(i in a and a[i]==b for i,b in C):continue
        D=tuple(sorted(set((i,b) for i,b in C if i not in a)))
        # Drop tautological clauses, remove repeated identical clauses.
        if any((i,1-b) in D for i,b in D):continue
        if D not in out:out.append(D)
    ids=sorted(set(i for C in out for i,b in C));ren={i:j for j,i in enumerate(ids)}
    return A.encode(tuple(tuple((ren[i],b) for i,b in C) for C in out)),tuple(ids)
def witness(G):
    for w in itertools.product((0,1),repeat=A.width(A.parse(G))):
        if A.verify(G,A.mark(w)):return tuple(w)
    return None
def lift(F,a,ids,w):
    u=[0]*A.width(A.parse(F))
    for i,b in a.items():u[i]=b
    for i,b in zip(ids,w):u[i]=b
    return A.mark(tuple(u))
def leaves(F,T,k,a=None):
    a={} if a is None else a
    if T[0]=="leaf":
        G,ids=restrict(F,a);x=enc_fixed(G,k);assert x is not None
        return [(a,G,ids,x)]
    _,v,L,R=T
    assert v not in a and v<A.width(A.parse(F))
    return leaves(F,L,k,a|{v:0})+leaves(F,R,k,a|{v:1})
def check(F,T,k,D,pi):
    L=leaves(F,T,k)
    return len(L)==len(pi) and all(D(x,c) for (a,G,ids,x),c in zip(L,pi))
def unsafe(F,T,k,D,pi,w):
    assert A.verify(F,w) and check(F,T,k,D,pi)
    bits=A.unmark(w)
    for i,(a,G,ids,x) in enumerate(leaves(F,T,k)):
        if all(bits[j]==b for j,b in a.items()):
            gw=A.mark(tuple(bits[j] for j in ids))
            assert A.verify(G,gw) and D(x,pi[i])
            return x,gw
    raise AssertionError("missing covered assignment")
def teacher(F,T,k,D):
    L=leaves(F,T,k)
    for a,G,ids,x in L:
        w=witness(G)
        if w is not None:
            fw=lift(F,a,ids,w);assert A.verify(F,fw)
            return ("SAT",fw)
    pi=[]
    for a,G,ids,x in L:
        if not D(x,1):return ("ERR",x)
        pi.append(1)
    assert check(F,T,k,D,pi)
    return ("NEG",pi)
def truth(x):
    G=dec_fixed(x)
    return G is not None and witness(G) is None
def corr(x,c):return c==1 and truth(x)
leaf=("leaf",);tree=("branch",0,leaf,leaf);k=128
taut=((20,0),(20,1));cs=(((0,1),(2,1)),((0,0),(2,1)),((2,0),))
U=A.encode(cs+(taut,)*20)
S=A.encode(cs[:2]+(taut,)*20)
assert len(U)>k and len(S)>k
assert teacher(U,tree,k,corr)[0]=="NEG"
assert teacher(S,tree,k,corr)[0]=="SAT"
# Deliberately false-negative D: actual error at a genuine negative leaf.
bad0=lambda x,c:False
r=teacher(U,tree,k,bad0);assert r[0]=="ERR" and truth(r[1])
# Deliberately false-positive D: safety violation projects through actual tree.
bad1=lambda x,c:c==1
r=teacher(S,tree,k,corr);pi=[1,1];x,gw=unsafe(S,tree,k,bad1,pi,r[1]);assert not truth(x)
assert dec_fixed(x) is not None and A.verify(dec_fixed(x),gw)
# For every actual satisfying assignment of small source, project into unique leaf.
checks=0
Small=A.encode(cs[:2])
for w in itertools.product((0,1),repeat=A.width(A.parse(Small))):
    w=A.mark(w)
    if A.verify(Small,w):
        x,ww=unsafe(Small,tree,k,bad1,[1,1],w);assert not truth(x);checks+=1
print(dict(actual_raw_lengths=(len(U),len(S)),fixed_domain_bits=k,leaves=2,
           negative_coverage=True,positive_witness_lift=True,false_negative_error=True,
           false_positive_projection=True,actual_small_assignment_projections=checks))
