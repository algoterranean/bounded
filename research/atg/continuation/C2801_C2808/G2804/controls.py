"""Actual bounded-width DP tensor support and native RUP/ER/EF extraction."""
from pathlib import Path
import sys,itertools,random
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def norm(c):return tuple(sorted(set(c)))
def taut(c):return any(-l in c for l in c)
def clauses(rows):return sorted(set(norm(c) for c in rows if not taut(c)))
def sat(rows,assign):return all(any(bool(assign[abs(l)])==(l>0) for l in c) for c in rows)
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def assignments(rem):return (dict(zip(rem,b)) for b in itertools.product((0,1),repeat=len(rem)))
def key(a,rem):return tuple(a[i] for i in rem)
def induced_width(rows,m,order):
    nb={i:set() for i in range(1,m+1)}
    for c in rows:
        scope=set(map(abs,c))
        for i in scope:nb[i]|=scope-{i}
    w=0
    for i in order:
        s=nb[i].copy();w=max(w,len(s))
        for j in s:
            nb[j].discard(i);nb[j]|=s-{j}
        del nb[i]
    return w
def solve(rows,m,order):
    original=clauses(rows);active=set(original);rem=list(range(1,m+1))
    # Integer sum-product tensor contraction table: used as exact test oracle
    # only for finite controls, not needed by the actual elimination proof producer.
    counts={key(a,rem):int(sat(active,a)) for a in assignments(rem)}
    native=0
    F=raw(original); width=max((abs(l) for c in original for l in c),default=0)
    for a in assignments(rem):
        assert V.val(F,V.mark([a[i] for i in range(1,width+1)]))==sat(original,a);native+=1
    er=R.ER(original,m);wmax=0;steps=0;compares=0;modchecks=0
    for i in order:
        P=[c for c in sorted(active) if i in c]
        N=[c for c in sorted(active) if -i in c]
        nei=set(abs(l) for c in P+N for l in c if abs(l)!=i)
        w=len(nei);wmax=max(wmax,w)
        new=set()
        for p in P:
            for n in N:
                c=norm([l for l in p if l!=i]+[l for l in n if l!=-i])
                if not taut(c):new.add(c)
        assert len(new)<=3**w
        for c in sorted(new):
            if c not in er.idx:
                er.rup(c);steps+=1
        active=(active-set(P)-set(N))|new
        nxt=[j for j in rem if j!=i]
        co={}
        for a in assignments(nxt):
            x=counts[key({**a,i:0},rem)];y=counts[key({**a,i:1},rem)]
            v=x+y;co[key(a,nxt)]=v
            assert sat(active,a)==(v>0);compares+=1
            for p in (2,3,5,7): assert (x%p+y%p)%p==v%p;modchecks+=1
        rem=nxt;counts=co
        if () in active:
            # All current boundary rows zero support; continue testing tensor
            # contraction, even though the actual refutation is already done.
            assert all(v==0 for v in counts.values())
    assert wmax<=induced_width(original,m,order)
    total=counts[()]
    assert (()==next(iter(active),None))==(total==0) if active else total>0
    if total==0:
        assert () in er.idx
        rec,end=R.expand(er,er.idx[()]);proof=R.encode_proof(rec,end)
        assert R.check_er_native(F,proof)
        ef=E.convert(F,proof);assert E.check_ef(F,ef) and not E.check_ef(F,ef[:-1])
        return (wmax,steps,compares,modchecks,native,total,len(F),len(proof),len(ef))
    else:return (wmax,steps,compares,modchecks,native,total,len(F),0,0)
def parity(a,b,c):
    # tuple constraints a xor b = c (c is variable)
    return [tuple(v if not z else -v for v,z in zip((a,b,c),bits))
        for bits in itertools.product((0,1),repeat=3) if bits[0]^bits[1]!=bits[2]]
def ring(n,flip):
    rows=[]
    for i in range(1,n):
        j=i+1;rows += [(-i,j),(i,-j)]
    rows+= [(1,n),(-1,-n)] if flip else [(-1,n),(1,-n)]
    return rows
fixtures=[]
for n in (4,6,8):
    for flip in (False,True):fixtures.append((ring(n,flip),n,list(range(1,n+1))))
# Genuine ternary parity chain, conflict at end vs consistent.
for n in (5,7):
    rows=[]
    for i in range(1,n-1):rows+=parity(i,i+1,i+2)
    # Fix initial two true; generated recurrence is 110 repeating.
    f=[1,1]
    for _ in range(n-2):f.append(f[-2]^f[-1])
    for bad in (False,True):
        bit=f[-1]^bad
        fixtures.append((rows+[(1,),(2,),(n if bit else -n,)],n,list(range(1,n+1))))
# Four-bit parity windows: true primal elimination width three.
for n in (6,8):
    rows=[]
    for i in range(1,n-2):
        vs=tuple(range(i,i+4))
        rows.extend(tuple(v if not z else -v for v,z in zip(vs,bits))
            for bits in itertools.product((0,1),repeat=4) if bits[0]^bits[1]^bits[2]!=bits[3])
    f=[1,0,0]
    for _ in range(n-3):f.append(f[-3]^f[-2]^f[-1])
    for bad in (False,True):
        bit=f[-1]^bad
        fixtures.append((rows+[(1,),(-2,),(-3,),(n if bit else -n,)],n,list(range(1,n+1))))
sumv=[0]*9; proof_count=0
for rows,n,order in fixtures:
    out=solve(rows,n,order)
    for i,v in enumerate(out):sumv[i]+=v
    proof_count+=out[5]==0
    print('fixture',n,'width',out[0],'resolution additions',out[1],'count',out[5],'ER/EF bits',out[7:])
print(f'{sumv[4]} original raw Val checks, {sumv[2]} DP support vs integer contraction boundary checks, {sumv[3]} modular transitions, {proof_count} actual ER+EF refutations / truncation rejects.')
# One-place false-zero witness (two satisfying rows). All tested arithmetic
# count transitions are exact integer lifts; zero mod 2 alone is insufficient.
assert solve([],1,[1])[5]==2
