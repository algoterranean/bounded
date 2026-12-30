from pathlib import Path
from itertools import product
import importlib.util,sys
from random import Random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys1715',p)
K=importlib.util.module_from_spec(sp);sys.modules[sp.name]=K;sp.loader.exec_module(K)
r=Random(1715)
def wit(F):
    return [K.mark(w) for w in product((0,1),repeat=K.width(K.parse(F))) if K.verify(F,K.mark(w))]
def accept(v,F,c,L=None):
    return c==(1,) and F in v and (L is None or max(len(F),len(c))<=L)
def bad(v,L):
    # This FIXTURE verifier has exactly one fixed accepted record per listed raw key.
    fs=[F for F in v if accept(v,F,(1,),L)]
    if not fs:return K.encode(((),)),fs,0
    n=max(K.width(K.parse(F)) for F in fs)
    clauses=[tuple((n+j,True) for j in range(len(fs)))]
    for j,F in enumerate(fs):
        clauses += [c+((n+j,False),) for c in K.parse(F)]
    return K.encode(tuple(clauses)),fs,n
def lift(v,L,F,a):
    B,fs,n=bad(v,L);j=fs.index(F)
    assert accept(v,F,(1,),L) and K.verify(F,a)
    bits=list(K.unmark(a));z=K.mark(tuple(bits+[0]*(n-len(bits))+[int(k==j) for k in range(len(fs))]))
    assert K.verify(B,z);return z
def project(v,L,a):
    B,fs,n=bad(v,L);assert K.verify(B,a)
    bits=K.unmark(a);j=next(j for j in range(len(fs)) if bits[n+j])
    F=fs[j];w=K.mark(tuple(bits[:K.width(K.parse(F))]))
    assert accept(v,F,(1,),L) and K.verify(F,w);return F,w
def dag(root,target,D):
    if not D or D[-1][0]!=target:return False
    for j,row in enumerate(D):
        G,v,c,L,i=row
        if K.parse(G) is None:return False
        if i is None:
            if not accept(root,G,c):return False
        elif not (0<=i<j and 0<L and accept(v,G,c,L) and D[i][0]==bad(v,L)[0]):return False
    return True
fs=[K.encode(cs)for cs in ((),((),),(((0,True),),),(((0,False),),),(((0,True),),((0,False),)),(((0,True),(0,False)),))]
for _ in range(15):
    fs.append(K.encode(tuple(tuple((r.randrange(2),bool(r.randrange(2)))for _ in range(r.randrange(3)))for _ in range(r.randrange(3)))))
W={F:wit(F) for F in fs}
wcontrols=0
for _ in range(300):
    v=r.sample(fs,r.randrange(1,4));L=r.randrange(1,max(map(len,fs))+2)
    B,inc,n=bad(v,L);ws=wit(B)
    assert bool(ws)==any(W[F] for F in inc)
    for F in inc:
        for a in W[F]:lift(v,L,F,a);wcontrols+=1
    for a in ws:project(v,L,a);wcontrols+=1
# Multi-level genuine guard DAG: recursively construct a guard of one exact
# accepted UNSAT input. Root table is fixed containing only the outer guard.
dcontrols=reject=0
for levels in range(1,10):
    target=fs[1];prior=target; edges=[]
    for _ in range(levels):
        v=[prior];L=max(len(prior),1);G,_,_=bad(v,L)
        edges.append((prior,v,(1,),L));prior=G
    root=[prior];D=[(prior,root,(1,),0,None)]
    for G,v,c,L in reversed(edges):
        D.append((G,v,c,L,len(D)-1))
    assert dag(root,target,D)
    assert all(not wit(row[0]) for row in D);dcontrols+=len(D)
    Dbad=D[:];G,v,c,L,i=Dbad[-1];Dbad[-1]=(G,v,c,L,len(Dbad)-1)
    assert not dag(root,target,Dbad);reject+=1
    Dbad=D[:];Dbad[-1]=(G,v,c,max(0,L-1),i)
    assert not dag(root,target,Dbad);reject+=1
    # Attempt to use an actual accepting record of an UNSAFE fixture verifier.
    T=fs[0];v=[T];L=max(len(T),1)
    assert W[T] and wit(bad(v,L)[0])
    assert not dag(root,T,D+[(T,v,(1,),L,0)]);reject+=1
print('actual raw guard lift/projection controls',wcontrols,'genuine toy guard DAG nodes',dcontrols,'rejected malformed/cyclic/unsafe attempts',reject)
