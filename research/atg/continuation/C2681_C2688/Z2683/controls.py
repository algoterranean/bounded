"""Literal native DP resolution/refutation/EF conversion and affine interface controls."""
from pathlib import Path
import sys,itertools,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2537_C2544/D2538'))
import ef_signed as EF
sys.path.insert(0,str(R/'C2009_C2016/G2012'))
import outer as Q
rng=random.Random(2683)
val_checks=dp_cases=dp_unsat=dp_recs=ef_cases=ef_bits=er_bits=affine_cases=affine_certs=interfaces=0
def raw(cs):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,x>0) for x in sorted(c)] for c in cs])))
def taut(c):return any(-x in c for x in c)
def width(cs):return max([abs(x) for c in cs for x in c]+[0])
def witness(a,w):return bytes(Q.mark(tuple((a>>j)&1 for j in range(w))))
def vcheck(cs):
    global val_checks
    r=raw(cs);w=width(cs);out=[]
    for a in range(1<<w):
        v=bool(Q.val(r,witness(a,w)))
        ref=all(any(bool(a>>(abs(x)-1)&1)==(x>0) for x in c) for c in cs)
        assert v==ref
        val_checks+=1
        if v:out.append(a)
    return out
def eliminate(cs,order):
    db=list(map(frozenset,cs));idx={c:i for i,c in enumerate(db)}
    active={c for c in db if not taut(c)};rec=[];maxw=0
    if frozenset() in active:return rec,idx[frozenset()],maxw
    for x in order:
        pos=[c for c in active if x in c];neg=[c for c in active if -x in c]
        neigh={abs(v) for c in pos+neg for v in c if abs(v)!=x}
        maxw=max(maxw,len(neigh));new={c for c in active if x not in c and -x not in c}
        bucket=set()
        for a in pos:
            for b in neg:
                c=(a-{x})|(b-{-x})
                if taut(c):continue
                bucket.add(c);new.add(c)
                if c not in idx:
                    rec.append(['s',idx[a],idx[b],x,sorted(c)])
                    idx[c]=len(db);db.append(c)
        assert len(bucket)<=3**len(neigh)
        active=new
        if frozenset() in active:return rec,idx[frozenset()],maxw
    assert not active
    return rec,None,maxw
def check_dp(cs,order=None,convert=False):
    global dp_cases,dp_unsat,dp_recs,ef_cases,ef_bits,er_bits
    w=width(cs);order=order or list(range(1,w+1))
    sat=bool(vcheck(cs));r,t,k=eliminate(cs,order)
    assert sat==(t is None)
    assert len(r)<=w*3**k
    dp_cases+=1;dp_recs+=len(r)
    if t is not None:
        dp_unsat+=1
        rr=raw(cs);p=EF.N.encode_proof(r,t)
        assert EF.N.check_er_native(rr,p)
        er_bits+=len(p)
        if convert:
            e=EF.convert(rr,p)
            assert EF.check_ef(rr,e) and not EF.check_ef(rr,e[:-1])
            ef_cases+=1;ef_bits+=len(e)
    return sat,k
# Random concrete small CNFs and structured path contradictions.
for k in range(36):
    w=2+k%4
    cs=[frozenset((w,-w))]
    for _ in range(2+k%8):
        vs=rng.sample(range(1,w+1),rng.randrange(1,min(w,3)+1))
        cs.append(frozenset(v if rng.randrange(2) else -v for v in vs))
    check_dp(cs,convert=k<3)
for w in (2,3,4,5):
    cs=[frozenset((1,)),frozenset((-w,))]
    cs += [frozenset((-i,i+1)) for i in range(1,w)]
    sat,k=check_dp(cs,convert=w<=4)
    assert not sat and k<=1
# GF2 equations to literal truth-table clauses. Rows are masks/rhs.
def eq_clauses(mask,rhs):
    vs=[j+1 for j in range(mask.bit_length()) if mask>>j&1]
    out=[]
    for a in range(1<<len(vs)):
        if a.bit_count()%2!=rhs:
            out.append(frozenset(v if not (a>>j&1) else -v for j,v in enumerate(vs)))
    return out
def gaussian_cert(rows):
    basis={}
    for i,(v,b) in enumerate(rows):
        select=1<<i
        while v:
            j=v.bit_length()-1
            if j not in basis:
                basis[j]=(v,b,select);break
            z,c,s=basis[j];v^=z;b^=c;select^=s
        if not v and b:return select
    return None
for k in range(24):
    w=2+k%3
    rows=[(rng.randrange(1,1<<w),rng.randrange(2)) for _ in range(2+k%5)]
    cs=[frozenset((w,-w))]+[c for v,b in rows for c in eq_clauses(v,b)]
    cert=gaussian_cert(rows);sat=bool(vcheck(cs));assert (cert is None)==sat
    affine_cases+=1
    if cert is not None:
        av=ab=0
        for i,(v,b) in enumerate(rows):
            if cert>>i&1:av^=v;ab^=b
        assert (av,ab)==(0,1)
        affine_certs+=1
    check_dp(cs,convert=k==0)
# One nonlinear guard/backdoor; two actual restricted affine systems,
# each branch contradicts a repeated parity row with opposite RHS.
left=eq_clauses(0b110,0)+eq_clauses(0b110,1)
right=eq_clauses(0b1100,0)+eq_clauses(0b1100,1)
cs=[c|{1} for c in left]+[c|{-1} for c in right]
assert not check_dp(cs,order=[2,3,4,1],convert=True)[0]
for a in (0,1):
    # Literal restriction deletes true clauses and false gate literal.
    gate=1 if a else -1
    restricted=[c-{-gate} for c in cs if gate not in c]
    assert not vcheck(restricted);interfaces+=1
# Affine tree interface s (bit 1), private x and y bits 2 and 3.
# Left x=0,x+s=0 => s=0. Right y=0,y+s=1 => s=1.
left=eq_clauses(0b10,0)+eq_clauses(0b11,0)
right=eq_clauses(0b100,0)+eq_clauses(0b101,1)
lvals=vcheck(left);rvals=vcheck(right)
assert {a&1 for a in lvals}=={0} and {a&1 for a in rvals}=={1}
assert not check_dp(left+right,order=[2,3,1],convert=True)[0]
interfaces+=2
# Physically wide duplicated shared inputs with only one independent
# syndrome: both literal copies compute parity of the four common bits.
# Local requirements s_left=0, s_right=1 contradict that rank-one map.
inputs=4
def parity_block(first,rhs):
    clauses=[]
    prev=1
    for j in range(2,inputs+1):
        z=first+j-2
        mask=(1<<(prev-1))^(1<<(j-1))^(1<<(z-1))
        clauses+=eq_clauses(mask,0)
        prev=z
    clauses+=eq_clauses(1<<(prev-1),rhs)
    return clauses
left=parity_block(5,0);right=parity_block(8,1)
lvals=vcheck(left);rvals=vcheck(right)
assert {a&15 for a in lvals}=={a for a in range(16) if a.bit_count()%2==0}
assert {a&15 for a in rvals}=={a for a in range(16) if a.bit_count()%2==1}
assert not check_dp(left+right,order=[5,6,7,8,9,10,1,2,3,4])[0]
interfaces+=1
print("actual raw Val assignments",val_checks,"DP cases",dp_cases,"DP unsat",dp_unsat,
      "actual resolution records",dp_recs,"native ER bits",er_bits)
print("actual DP EF conversions and truncated rejections",ef_cases,
      "total selected converted EF bits",ef_bits)
print("actual affine instances",affine_cases,"GF2 zero-row/one-rhs certificates",affine_certs,
      "literal backdoor/affine-tree interfaces",interfaces)
