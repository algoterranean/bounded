from pathlib import Path
import importlib.util,sys
from itertools import product
from random import Random
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('proofkeys1685',p)
K=importlib.util.module_from_spec(sp);sys.modules[sp.name]=K;sp.loader.exec_module(K)
rng=Random(1685)
def witnesses(F):
    return [K.mark(w) for w in product((0,1),repeat=K.width(K.parse(F))) if K.verify(F,K.mark(w))]
def join(F,G):
    f,g=K.parse(F),K.parse(G);b=max(K.width(f),K.width(g))
    return K.encode(tuple(c+((b,False),) for c in f)+tuple(c+((b,True),) for c in g)+(((b,True),(b,False)),)),b
def intro(F,G,a,left):
    O,b=join(F,G)
    assert K.verify(F if left else G,a)
    v=list(K.unmark(a))
    w=K.mark(tuple(v+[0]*(b-len(v))+[int(left)]))
    assert K.verify(O,w);return w
def elim(F,G,a):
    O,b=join(F,G);assert K.verify(O,a)
    v=K.unmark(a);left=bool(v[b]);X=F if left else G
    w=K.mark(tuple(v[:K.width(K.parse(X))]))
    assert K.verify(X,w);return left,w
fs=[K.encode(cs) for cs in ((),((),),(((0,True),),),(((0,False),),),(((0,True),),((0,False),)),(((0,True),(0,False)),))]
for _ in range(26):
    fs.append(K.encode(tuple(tuple((rng.randrange(3),bool(rng.randrange(2))) for _ in range(rng.randrange(4))) for _ in range(rng.randrange(4)))))
W={F:witnesses(F) for F in fs}
ctrl=0
for F,G in product(fs,repeat=2):
    O,b=join(F,G);wo=witnesses(O)
    assert bool(wo)==bool(W[F] or W[G])
    for a in W[F]:intro(F,G,a,True);ctrl+=1
    for a in W[G]:intro(F,G,a,False);ctrl+=1
    for a in wo:elim(F,G,a);ctrl+=1
# Finite controls: a checked toy mapper for both ORs to one actual representative.
# Brute witness lookup is used ONLY to synthesize test maps, not any claimed FP generic checker.
collision=blocked=0
for _ in range(800):
    R,S,T=(rng.choice(fs) for _ in range(3))
    if W[T] and (W[R] or W[S]):
        A,_=join(R,T);B,_=join(R,S)
        # Shared representative is a marked tautology, with constant witness transforms
        H=fs[0];assert W[H]
        w=intro(R,T,W[T][0],False);assert K.verify(A,w)
        h=W[H][0];assert K.verify(H,h)
        v=intro(R,S,(W[R] or W[S])[0],bool(W[R]));assert K.verify(B,v)
        elim(R,S,v);collision+=1
    if W[R]:
        s=rng.randrange(1,5);others=[rng.choice(fs) for _ in range(s+1)]
        accepted=set(rng.sample(range(s+1),rng.randrange(s+1)))
        missing=next(i for i in range(s+1) if i not in accepted)
        O,_=join(R,others[missing]);a=intro(R,others[missing],W[R][0],True)
        assert K.verify(O,a);blocked+=1
print('pinned raw selector/transport controls',ctrl,'collision marked witness moves',collision,'blocked genuine positive OR controls',blocked)
