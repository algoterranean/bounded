"""Exact old marked ConePack framing + native raw Val checks of finite layered traces.
This is a small fixed verifier fixture, not general oracle TM compiler or nonstandard test."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

# Historical ConePack grammar (A2974).
def enc(ws):
    z=(1,)
    for w in reversed(ws):
        z=(1,)*len(w)+(0,)+tuple(w)+z+(1,)
    return z
def dec(w):
    items=[]
    while w!=(1,):
        if not w or not w[-1]:return None
        raw=w[:-1]
        try:n=raw.index(0)
        except ValueError:return None
        raw=raw[n+1:]
        if n>len(raw):return None
        items.append(raw[:n]);w=raw[n:]
    return items
def levword(l):return tuple([1]*l)
def flip(x):return x[:-1]+(1-x[-1],)
def rawcheck(l,x,y,child_answers):
    if l==0:
        rows=[[(0,True),(0,False)]]
    elif l==1:
        a=child_answers[0][0] ^ (sum(x)%2)
        rows=[[(0,bool(a))],[(1,True),(1,False)]]
    elif l==2:
        b=child_answers[0][1]^child_answers[1][0]^child_answers[2][1]
        rows=[[(0,bool(b))]]
    else:return False
    return bool(N.raw_verify(N.encode_formula(rows),y))
def expected(l,x):
    if l==0:return []
    if l==1:return [(0,x)]
    if l==2:return [(1,x),(0,x),(1,flip(x)),(1,x)]
    raise ValueError(l)
def tree(l,x,P,seed):
    cs=[tree(k,z,P,seed) for k,z in expected(l,x)]
    aa=[dec(w)[2] for w in cs]
    key=(l,x)
    if key not in P:
        if l==0:y=((seed+sum(x))%2,)
        elif l==1:y=(aa[0][0]^(sum(x)%2),(seed+x[0])%2)
        else:y=(aa[0][1]^aa[1][0]^aa[2][1],)
        P[key]=y
    y=P[key]
    assert rawcheck(l,x,y,aa)
    return enc([levword(l),x,y,enc(cs)])
def check(w,table,want=None):
    p=dec(w)
    if p is None or len(p)!=4:return False
    u,x,y,csword=p
    l=len(u)
    if not all(u) or l>2 or not x or any(b not in (0,1) for b in x):return False
    if want is not None and (l,x)!=want:return False
    if len(y)!=(2 if l==1 else 1):return False
    cs=dec(csword)
    ex=expected(l,x)
    if cs is None or len(cs)!=len(ex):return False
    # all descendants must agree in one common map, including repeated oracle keys
    for c,xf in zip(cs,ex):
        if not check(c,table,xf):return False
    aa=[dec(c)[2] for c in cs]
    if not rawcheck(l,x,y,aa):return False
    key=(l,x)
    if key in table and table[key]!=y:return False
    table[key]=y
    return True
def checkpack(w):
    p=dec(w)
    if p is None:return None
    tab={}
    for t in p:
        if not check(t,tab):return None
    return tab

nvalid=reject=coherence=0; maxbits=0
for n in range(1,5):
    for seed in (0,1):
        maps={};ts=[]
        for x in itertools.product((0,1),repeat=n):
            w=tree(2,x,maps,seed)
            ts.append(w)
            tab=checkpack(enc(ts))
            assert tab==maps
            nvalid+=1
            maxbits=max(maxbits,len(enc(ts)))
            # opposite lower-layer selector gives an independently legitimate tree
            oth=tree(2,x,{},1-seed)
            assert checkpack(enc([oth])) is not None
            assert checkpack(enc(ts+[oth])) is None
            coherence+=1
            # tamper top output, child key, reverse child order, truncated marker
            p=dec(w)
            child=dec(p[3])
            c=dec(child[0])
            c[1]=flip(c[1])
            badchild=enc(c)
            bads=[w[:-1],enc([p[0],p[1],(1-p[2][0],),p[3]]),
                  enc([p[0],p[1],p[2],enc([badchild]+child[1:])]),
                  enc([p[0],p[1],p[2],enc(list(reversed(child)))])]
            for bad in bads:
                assert checkpack(enc([bad])) is None
                reject+=1
            # A relative strict demand for the opposite bit at a previously
            # committed lower selector has no compatible witness/tree.
            low=tree(0,x,maps,seed)
            opp=tree(0,x,{},1-seed)
            assert checkpack(enc(ts+[low])) is not None
            assert checkpack(enc(ts+[opp])) is None
            # Positive and negative obligations preserved after unrelated entry.
            z=x+(0,)
            q=tree(2,z,maps,seed)
            assert checkpack(enc(ts+[q,low])) is not None
            assert checkpack(enc(ts+[q,opp])) is None
            # q's temporary maps not retained in next external stage
            maps=checkpack(enc(ts))
print("layered actual ConePack/native Val schedules",nvalid,"cross-tree conflicts rejected",coherence,
      "tamper rejects",reject,"max physical packed bits",maxbits)
print("positive/negative strict demand persistence checks",2*nvalid)
