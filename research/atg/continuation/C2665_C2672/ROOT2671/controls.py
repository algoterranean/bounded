"""Actual tag-free relative proof receipts: input witness only, no F or proof.
Native ER checks the literal bad implication formula; controls use easy anchor."""
from pathlib import Path
import sys,itertools,random
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,encode_proof,check_er_native
src=(C/'C2641_C2648/A2646/cover_receipts.py').read_text()
exec(src[src.index('class RUP:'):src.index('def producer(')])
def raw(F):
    return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,int(x>0)) for x in cl] for cl in F])))
def parse_literal(F):
    p=Q.unmark(F)
    assert p is not None and len(p)%3==0
    t=[4*p[j]+2*p[j+1]+p[j+2] for j in range(0,len(p),3)]
    out=[];i=0
    while i<len(t):
        assert t[i]==0;i+=1;cl=[]
        while i<len(t) and t[i]!=1:
            s=t[i];assert s in (2,3);i+=1;j=i
            while i<len(t) and t[i]==4:i+=1
            assert i>j and i<len(t) and t[i]==5
            cl.append((i-j)*(1 if s==2 else -1));i+=1
        assert i<len(t);i+=1;out.append(cl)
    return out
def width(F):return max((abs(x) for c in F for x in c),default=0)
def sat(F,w):return Q.val(raw(F),Q.mark(w))
def shift(cl,q):return [(abs(x)+q)*(1 if x>0 else -1) for x in cl]
def decode(H,w):
    k=width(H)
    for j in range(len(w)-k+1):
        v=w[j:j+k]
        if sat(H,v):return v
    return None
def bad(F,H):
    # Exact original F, with all original literal orders retained.
    a=parse_literal(F);h=parse_literal(H);n,k=width(a),width(h);rows=[list(c) for c in a];V={}
    z=n
    for t in range(max(0,n-k+1)):
        vs=[]
        for c in h:
            z+=1;vs.append(z)
            cl=shift(c,t)
            # v iff original window clause satisfied.
            rows.extend([[-x,z] for x in cl])
            rows.append([-z]+cl)
        rows.append([-v for v in vs]);V[t]=vs
    return raw(rows),V
def cert_verify(F,H,p):
    try:
        G,_=bad(F,H);return check_er_native(G,p)
    except (AssertionError,ValueError,IndexError):return False
def source(H,starts,space):
    n=max(starts)+width(H)+space
    sels=[n+i+1 for i in range(len(starts))]
    F=[sels]
    # An ordinary positive family with overlapping enabled windows allowed.
    for t,y in zip(starts,sels):
        F.extend([[-y]+shift(c,t) for c in H])
    return F,sels
def produce(F,H,starts,sels):
    G,V=bad(raw(F),raw(H));P=RUP(G)
    for t,y in zip(starts,sels):
        for v in V[t]:P.prove((-y,v))
        P.prove((-y,))
    proof=P.finish();assert cert_verify(raw(F),raw(H),proof)
    return proof,P
# The support of the anchor here is deliberately easy: no empirical hardness claim.
rng=random.Random(2671)
anchors=[[[1,2],[-1,-2]],[[1,-2],[-1,2],[1]],[[1,2,3],[-1,2],[-2,3]]]
rows=proofbits=rawbits=checks=actualw=badchecked=tamper=0
for H in anchors:
    W=[list(w) for w in itertools.product((0,1),repeat=width(H)) if sat(H,w)]
    assert W
    for starts in ([0,2],[1,4,7],[0,1,3]):
        F,S=source(H,starts,2);p,P=produce(F,H,starts,S)
        rows+=1;proofbits+=len(p);rawbits+=len(raw(F));badchecked+=len(bad(raw(F),raw(H))[0])
        for i,t in enumerate(starts):
            for w in W:
                a=[0]*width(F);a[t:t+len(w)]=w;a[S[i]-1]=1
                assert sat(F,a);actualw+=1;v=decode(H,a)
                assert v is not None and sat(H,v)
                # Exact literal residual selector appends irrelevant bytes.
                assert decode(H,a+[0,1,0]) is not None;checks+=3
        for _ in range(100):
            a=[rng.randrange(2) for _ in range(width(F))]
            if sat(F,a):
                assert decode(H,a) is not None;actualw+=1
            checks+=1
        assert not cert_verify(raw(F),raw(H),p[:-1]);tamper+=1
        # Removing all gated clauses permits genuinely bad assignments for XOR-like anchor,
        # and the old proof cannot certify a different malformed literal raw.
        assert not cert_verify(raw(F),raw(H),[]);tamper+=1
print("native rows",rows,"raw bits",rawbits,"bad implication raw bits",badchecked,"actual ER proof bits",proofbits)
print("genuine satisfying witnesses",actualw,"direct decoder/Val controls",checks,"tamper rejections",tamper)

# Historical literal Selector.family (shares low prefix, guards every clause).
def disj(F,G):
    k=max(width(F),width(G))+1
    return [[k]+list(c) for c in F]+[[-k]+list(c) for c in G]+[[k,-k]]
def family(Fs):
    r=[[]]
    for f in reversed(Fs):r=disj(f,r)
    return r
def paths(Fs):
    if not Fs:return [[]]
    k=max(width(Fs[0]),width(family(Fs[1:])))+1
    return [[-k]]+[[k]+p for p in paths(Fs[1:])]
def lift_row(Fs,j,w):
    k=max(width(Fs[0]),width(family(Fs[1:])) )
    a=lift_row(Fs[1:],j-1,w) if j else list(w)
    assert len(a)<=k
    return a+[0]*(k-len(a))+[int(j!=0)]
def produce_family(H,items):
    Fs=[a[0] for a in items];F=family(Fs);G,V=bad(raw(F),raw(H));P=RUP(G);ps=paths(Fs)
    for (row,starts,sels),p in zip(items,ps):
        no=tuple(-x for x in p)
        if starts is None:
            # Actual cheap contradiction, checked within literal enabled branch.
            P.prove(no);continue
        for t,y in zip(starts,sels):
            for v in V[t]:P.prove(no+(-y,v))
            P.prove(no+(-y,))
        P.prove(no)
    P.prove(tuple(-x for x in ps[-1])) # explicit terminal empty row
    p=P.finish();assert cert_verify(raw(F),raw(H),p)
    return F,p
mixbits=mixproof=mx=0
for H in anchors:
    items=[]
    for starts in ([0,3],[1,4]):
        F,S=source(H,starts,1);items.append((F,starts,S))
    items.insert(1,([[1],[-1]],None,None))
    F,p=produce_family(H,items);mixbits+=len(raw(F));mixproof+=len(p)
    w=next(list(a) for a in itertools.product((0,1),repeat=width(H)) if sat(H,a))
    for j,(row,starts,sels) in enumerate(items):
        if starts is None:continue
        for t,y in zip(starts,sels):
            a=[0]*width(row);a[t:t+len(w)]=w;a[y-1]=1
            b=lift_row([r[0] for r in items],j,a)
            assert sat(F,b) and decode(H,b) is not None;mx+=1
print("mixed relative+absolute exact historical selector rosters",len(anchors),"raw bits",mixbits,
      "native ER implication proof bits",mixproof,"ambient valid residual lifts",mx)
