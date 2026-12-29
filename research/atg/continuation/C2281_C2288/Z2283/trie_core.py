from pathlib import Path
from itertools import product
import random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def enc(C): return tuple(raw.unmark(raw.encode(tuple(tuple(c) for c in C))))
# States: initial left-marker state and actual trie prefixes. Add unreachable
# junk states to exercise extraction from large code and full one-hot history.
def compile_trie(Fs, junk=0):
    prefixes=sorted({F[:i] for F in Fs for i in range(len(F)+1)},key=lambda x:(len(x),x))
    ids={x:i+1 for i,x in enumerate(prefixes)}
    true={F for F,w in Fs.items() if w is not None}
    q=1+len(prefixes)+junk
    states={i:x for x,i in ids.items()}
    rows=[]
    for s in range(q):
      for a in range(4):
       for w in product(range(3),repeat=5):
        if s==0:
            dest=ids[()] if a==0 else q+1
        elif s in states:
            p=states[s]
            if a==3: dest=q if p in true else q+1
            elif a in (1,2): dest=ids.get(p+(a-1,),q+1)
            else: dest=q+1
        else: dest=s
        rows.append(N.Row(dest,tuple(w)+(2,)+(1,)*5))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,tuple(rows))
    return E,q,tuple(rows)

def run(F,q,rs):
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    history=[P.snap(M)]
    while M.s<q:
        M.step();history.append(P.snap(M));assert M.t<=len(F)+2
    return history
