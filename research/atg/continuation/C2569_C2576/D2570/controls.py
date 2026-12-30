"""Repack exact archived marked native ER proof, preserving DB occurrence indices."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import Decode,parse_raw,check_er_native
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
proof=(base/'C2537_C2544/R2537/prefix4.er.bits').read_bytes()
assert check_er_native(raw,proof)
db=parse_raw(raw)
n=max((abs(x) for c in db for x in c),default=0)
def idx(l):return 2*abs(l)+int(l>0)
def mask(c):return sum({1<<idx(x) for x in c})
rows=list(map(mask,db))
D=Decode(proof)
count=D.nat();w=((max(len(db)+3*count,2*(n+count)+2)+7)//8)*8
B=1<<w
frame=4*w
hist=bytearray();record_bytes=frame//8
def add(row):
    assert 0<=row<B**4
    hist.extend(row.to_bytes(record_bytes,'little'))
for r in rows:add(r)
def get(j):
    assert j<len(rows)
    t=int.from_bytes(hist[j*record_bytes:(j+1)*record_bytes],'little')
    assert t==rows[j]
    return t%B
def packed_check(r,i):
    c,a,b,p=((r//B**k)%B for k in range(4))
    if not(i<=w and a<i and b<i):return False
    A,C=get(a),get(b)
    return bool((A>>p)&1 and (C>>(p^1))&1 and ((A&~(1<<p))|(C&~(1<<(p^1))))==c)
stats=[0,0,0,0]
for _ in range(count):
    tag=D.nat();stats[tag]+=1
    if tag==0:
        z,a,b=D.nat(),D.lit(),D.lit()
        assert z==n+1 and max(abs(a),abs(b))<=n
        n=z
        for c in (frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))):
            r=mask(c);rows.append(r);db.append(c);add(r)
        continue
    if tag==1:
        c=D.clause();r=mask(c)
        assert any(r>>(k^1)&1 for k in map(idx,c))
    elif tag==2:
        i,j,p,c=D.nat(),D.nat(),D.lit(),D.clause();r=mask(c)
        ip=idx(p);A,Bm=get(i),get(j)
        assert A>>ip&1 and Bm>>(ip^1)&1
        assert ((A&~(1<<ip))|(Bm&~(1<<(ip^1))))==r
        # Encode four actual fields; verify exact decoder, old indices, range.
        r+=B*(i+B*(j+B*ip))
        assert tuple((r//B**k)%B for k in range(4))==(mask(c),i,j,ip)
        assert i<len(rows) and j<len(rows)
        # Invalid future reference can't masquerade as old absent zero.
        assert packed_check(r,len(rows))
        assert not packed_check(r+(len(rows)-i)*B,len(rows))
    elif tag==3:
        i,c=D.nat(),D.clause();r=mask(c)
        assert (get(i)&~r)==0
    else:raise AssertionError(tag)
    assert all(0<abs(x)<=n for x in c)
    rows.append(r);db.append(c);add(r)
terminal=D.nat();assert D.done() and get(terminal)==0
assert len(db)==len(rows) and all(get(j)==mask(c) for j,c in enumerate(db))
print('native records',count,'extension/tautology/resolution/weakening',stats)
print('actual occurrence rows',len(rows),'terminal',terminal,'paid field width',w,'physical dense bytes',len(hist))
print('literal occurrence extraction and original refutation terminal PASS')
