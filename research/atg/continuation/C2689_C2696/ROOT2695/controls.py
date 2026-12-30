"""Actual historical two-tape bounded census calibration.
Tiny literal finite front approximates only the tested code list, not full C(N).
No NP-machine/BRCP assumption simulated."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,check_er_native,encode_proof
T=(C/'C2641_C2648/A2646/cover_receipts.py').read_text()
exec(T[T.index('class RUP:'):T.index('def producer(')])
def raw(F):return bytes(Q.mark(N.encode_formula([[(abs(x)-1,int(x>0)) for x in c] for c in F])))
def bits(a):return [((a>>i)&1) for i in range(max(1,a.bit_length()))]
def frame(m,a):
    w=bits(a)
    # Chosen ordinary FP input format, NOT historical nested ConePack.
    return [1]*m+[0]+[1]*m+[1]*len(w)+[0]+w+[1]
def make(q,f):
    rows=[]
    for s,a,b,c in product(range(q),range(4),range(3),range(3)):
        dest,move,e=f(s,a)
        rows.append(N.Row(dest,(b,c,move,1,1,e)))
    return bytes(N.serialize(rows,q,2))
def constant(w):
    q=len(w)
    return make(q,lambda s,a:(s+1,1,1+w[s]))
def choose(w0,w1):
    assert len(w0)==len(w1);k=len(w0);q=4+2*k
    def f(s,a):
        if s==0:return 1,2,0
        if s in (1,2):
            if a==1:return s+1,2,0
            return (s,2,0) if a==2 else (q+1,1,0)
        if s==3:return (4+(a==2)*k,1,0) if a in (1,2) else (q+1,1,0)
        j=s-4;v,b=divmod(j,k);w=(w0,w1)[v]
        return (q if b+1==k else s+1,1,1+w[b])
    return make(q,f)
def timeout():return make(1,lambda s,a:(s,1,0))
def legal(w):
    try:parse_raw(w);return True
    except (ValueError,IndexError,TypeError):return False
def run(E,m,a,B):
    p=N.parse(E,2)
    if p is None:return None
    q,rs=p;M=N.Machine(frame(m,a),2,q,lambda s,x,v:rs[N.scan_index(s,x,v)])
    M.run(B)
    w=bytes(M.out)
    return w if M.s==q and legal(w) else None
def full_code_list(B):
    # Full canonical ordinary census: direct physical binary words of length
    # at most floor(log2(B+2)). Each code parsed; no untrusted oracle.
    for L in range((B+2).bit_length()):
        for w in product((0,1),repeat=L):yield bytes(w)
def census(B,front=None,max_seed=None,max_advice=None):
    # Front/max bounds only for independent finite coverage calibration.
    # They are omitted in the mathematical full census.
    codes=full_code_list(B) if front is None else front
    rows=[]
    for j,E in enumerate(codes):
        if N.parse(E,2) is None:continue
        for m in range(1,(B if max_seed is None else max_seed)+1):
            for a in range((B if max_advice is None else max_advice)+1):
                F=run(E,m,a,B)
                if F is not None:rows.append((j,m,a,F))
    return rows
def width(F):return max((abs(x) for cl in F for x in cl),default=0)
def disj(F,G):
    k=max(width(F),width(G))+1
    return [[k]+list(c) for c in F]+[[-k]+list(c) for c in G]+[[k,-k]]
def family(Fs):
    z=[[]]
    for f in reversed(Fs):z=disj(f,z)
    return z
def paths(Fs):
    if not Fs:return [[]]
    k=max(width(Fs[0]),width(family(Fs[1:])))+1
    return [[-k]]+[[k]+p for p in paths(Fs[1:])]
def residual_neg(Fs):
    if len(Fs)==1:
        G=raw(Fs[0]);P=RUP(G);p=P.finish();assert check_er_native(G,p);return G,p
    G=raw(family(Fs));P=RUP(G)
    for path in paths(Fs):P.prove(tuple(-x for x in path))
    p=P.finish();assert check_er_native(G,p);return G,p
sat0=raw([[-1]]);sat1=raw([[1]]);neg=raw([[1],[-1]])
front=[constant(sat0),constant(neg),choose(sat0,sat1),constant(sat1),timeout(),constant(bytes([1,1]))]
B=32;rows=census(B,front,max_seed=3,max_advice=3)
assert len(rows)==48 and all(len(F)<=B for j,m,a,F in rows)
assert all(F==(sat1 if a%2 else sat0) for j,m,a,F in rows if j==2)
# Literal raw membership from fixed native recipe/address and matching by actual
# formula equality; duplicates deliberately present. Positive fixture witnesses
# selected by exhaustive tiny controls, not a general census-pack producer.
mask=[];ws=[]
for _,_,_,F in rows:
    w=next((list(v) for v in product((0,1),repeat=width(parse_raw(F))) if Q.val(F,Q.mark(v))),None)
    mask.append(w is not None);ws.append(w)
# An arbitrary subroster with repeats and reordered advice choices, including
# both marked and unmarked rows. The checker uses actual census occurrences.
query=[run(front[j],m,a,B) for j,m,a in [(2,3,3),(1,2,0),(0,1,2),(2,2,2),(2,3,3),(3,1,0)]]
match=[next(i for i,(_,_,_,F) in enumerate(rows) if F==f) for f in query]
assert [mask[i] for i in match]==[True,False,True,True,True,True]
for f,i in zip(query,match):
    if mask[i]:assert Q.val(f,Q.mark(ws[i]))
for i,(_,_,_,f) in enumerate(rows):
    for j,(_,_,_,g) in enumerate(rows):
        if f==g:assert mask[i]==mask[j]
U=[parse_raw(F) for i,(_,_,_,F) in enumerate(rows) if not mask[i]]
G,p=residual_neg(U);assert check_er_native(G,p) and not check_er_native(G,p[:-1])
# Actual D2410 threshold projection on a small census subroster; verifies
# one extra valid raw witness can extend a known partial pack.
old=C/'C2409_C2416/D2410/check.py';s=old.read_text()
ctx={'__file__':str(old)};exec(s[:s.index('def simple(')],ctx)
rs=[query[0],query[1],query[2],query[5]]
M=[1,0,0,1];W=[ws[match[0]],None,None,ws[match[5]]]
M[2]=1;W[2]=ws[match[2]]
F,w=ctx['lift'](rs,3,M,W)
assert Q.val(F,w)
M0,W0=ctx['project'](rs,3,F,w)
assert list(M0)==M and all(W0[i] is not None for i in range(4) if M[i])
# Genuine full code census enumeration tiny budgets: exact number/code cap,
# no actual legal native codes at tiny lengths (intended, not claimed proof).
exact=0
for n in [1,2,4,8,16,32,64,128]:
    cs=list(full_code_list(n))
    assert len(cs)<=2*(n+2)
    assert all(len(x)<=(n+2).bit_length()-1 for x in cs)
    exact+=len(cs)
print("actual finite-front census rows",len(rows),"physical raw bits",sum(len(f) for j,m,a,f in rows),
      "literal matches",len(match),"unmarked actual rows",len(U),"residual raw bits",len(G),"native ER bits",len(p))
print("duplicate pair checks",len(rows)**2,"full code enumeration cases",exact,
      "actual threshold packed proof of witness",len(w),"threshold raw bits",len(F))

# Exact selected-row projection and lift between a genuine subroster residual
# and census residual. Use ambient-positive toy hard anchor rows here ONLY
# to verify witness transport, not to assert their global safety.
def project_family(Fs,w):
    if len(Fs)==1:return 0,list(w[:width(Fs[0])])
    k=max(width(Fs[0]),width(family(Fs[1:])))
    if not w[k]:return 0,list(w[:width(Fs[0])])
    j,a=project_family(Fs[1:] if len(Fs)>2 else Fs[1:]+[[]],w[:k]) if False else project_tail(Fs[1:],w[:k])
    return j+1,a
def project_tail(Fs,w):
    # Historical family includes explicit final empty row at each descent.
    assert Fs
    k=max(width(Fs[0]),width(family(Fs[1:])))
    if not w[k]:return 0,list(w[:width(Fs[0])])
    j,a=project_tail(Fs[1:],w[:k]);return j+1,a
def lift_tail(Fs,j,w):
    k=max(width(Fs[0]),width(family(Fs[1:])))
    a=lift_tail(Fs[1:],j-1,w) if j else list(w)
    return a+[0]*(k-len(a))+[int(bool(j))]
# Native literal rows in a census pack (known positive row removed);
# negative residual has an ordinary contradiction and two copies of a
# toy anchor which are intentionally marked relative-NO.
cRows=[[[1],[-1]],[[1],[-2]],[[1],[-2]],[[1],[-1]]]
sRows=[cRows[2],cRows[0],cRows[1],cRows[3]]
match=[2,0,1,3]
CR=raw(family(cRows));SR=raw(family(sRows))
trans=0
for j in [0,2]:
    w=lift_tail(sRows,j,[1,0]);assert Q.val(SR,Q.mark(w))
    k,a=project_tail(sRows,w);assert k==j and Q.val(raw(sRows[k]),Q.mark(a))
    b=lift_tail(cRows,match[k],a);assert Q.val(CR,Q.mark(b))
    trans+=1
print("literal projected subroster witnesses lifted to census residual",trans,
      "census raw bits",len(CR),"subroster raw bits",len(SR))
