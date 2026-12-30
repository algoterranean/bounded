"""Actual historical raw-CNF width/length-preserving involution controls."""
from pathlib import Path
import functools, itertools, sys, collections
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
src=(base/'C2977_C2984/G2980/controls.py').read_text()
ns={"itertools":itertools}
exec(src[src.index('def lle(v,L):'):src.index('def build(n,L,targets):')],ns)
Builder,lle=ns['Builder'],ns['lle']
def taut(v=0,b=False):return [(v,not b),(v,b)]
def header(x,tag):return [taut(0,b) for b in (tag,)+(True,)*len(x)+(False,)+x]
def width(rows):return max((i for c in rows for i,b in c),default=-1)+1
def enc(rows):return tuple(N.encode_formula(rows))
def toks(rows):return len(enc(rows))//3
def payload(F):
    a,b=enc([taut(0,False)]),enc([taut(0,True)])
    bits=[]
    for i in range(0,len(F),len(a)):
        c=F[i:i+len(a)]
        if c==a:bits.append(False)
        elif c==b:bits.append(True)
        else:break
    if len(bits)<2:return None
    k=1
    while k<len(bits) and bits[k]:k+=1
    if k==len(bits) or len(bits)<2*k:return None
    return bits[0],tuple(bits[k+1:2*k])
def fixture(x):
    if x==(True,True,True,True):
        B=Builder(4,1);a=range(4);b=range(4,8)
        out=B.mult(list(a),list(b));B.rows += [[(j,v)] for j,v in zip(out,lle(15,8))]
        # genuine full binary factor computation; finite bound for pair
        for I in (a,b):
            for k in (0,1,15):B.rows.append([(j,not v) for j,v in zip(I,lle(k,4))])
        return B.rows,B.lift(((3,5),))
    # Several lengths and variable capacities; actual simple satisfiable guard
    W=2+len(x)%4
    rows=[[(j,bool((j+len(x))%2))] for j in range(W)]
    for i,b in enumerate(x):
        rows.append([(i%W,bool(b)),(i%W,not b)])
    return rows,tuple(bool((j+len(x))%2) for j in range(W))
@functools.lru_cache(None)
def pair(x):
    raw,w=fixture(x)
    W=max(2,width(raw))
    core=raw+[taut(),taut()]
    M=toks(core)
    b=(M-8)%3
    a=(M-8-4*b)//3
    assert a>=0 and 8+3*a+4*b==M
    pad=taut()+[(0,True)]*a+[(1,True)]*b
    assert toks([pad])==M
    high=taut(W-1)
    E=header(x,False)+[pad,high]
    G=header(x,True)+core+[high]
    assert width(E)==width(G)==W
    e,g=enc(E),enc(G)
    assert len(e)==len(g) and e!=g
    we=(False,)*W; wg=w+(False,)*(W-len(w))
    assert N.raw_verify(e,we) and N.raw_verify(g,wg)
    return e,g,we,wg,W
def recognize(F):
    h=payload(F)
    if h is None:return None
    tag,x=h; e,g,*_=pair(x)
    return (tag,x) if F==(g if tag else e) else None
def swap(F):
    h=recognize(F)
    if h is None:return F
    tag,x=h; e,g,*_=pair(x)
    return e if tag else g
c=collections.Counter()
for n in range(6):
    for x in itertools.product((False,True),repeat=n):
        e,g,we,wg,W=pair(x)
        assert recognize(e)==(False,x) and recognize(g)==(True,x)
        assert swap(e)==g and swap(g)==e and swap(swap(e))==e
        assert len(e)==len(g) and len(we)==len(wg)==W
        # Real nonmember sharing the prefix and payload: never spuriously swapped.
        bad=e+enc([[(0,True)],[(0,False)]])
        assert recognize(bad) is None and swap(bad)==bad
        c['native_pairs']+=1; c['valid_exact_width_assignments']+=2
        c['nonmember_fixed']+=1
for F in [(),(1,),enc([[]]),enc([[(0,True)]]),enc([[(0,True)],[(0,False)]])]:
    assert swap(F)==F
    c['guard_fixed']+=1
for M in range(16,10000):
    b=(M-8)%3;a=(M-8-4*b)//3
    assert a>=0 and 8+3*a+4*b==M
    c['pad_identity']+=1
e,g,we,wg,W=pair((True,)*4)
# actual factor compilers above, same complete assignment capacity.
print('factor fixture raw bits',len(e),len(g),'width',W)
print(dict(c))
