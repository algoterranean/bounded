"""Actual source-derived initial state binding + independent radix append controls."""
from pathlib import Path
import sys,random
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import parse_raw,encode_proof,check_er_native
def raw_tokens(ts):return bytes([b for t in ts for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
def packed_db(db,w):
    return sum(sum({1<<(2*abs(x)+int(x>0)) for x in c})<<(4*w*j) for j,c in enumerate(db))
def raw_parse_scan(raw):
    x=sum(b<<i for i,b in enumerate(raw))
    w=2*x.bit_length()+3;B=1<<(4*w)
    mode=name=sign=c=n=k=q=0
    for j in range((x.bit_length()-1)//3):
        t=4*((x>>(3*j))&1)+2*((x>>(3*j+1))&1)+((x>>(3*j+2))&1)
        if mode==0 and t==0:mode,c=1,0
        elif mode==1 and t==1:q+=c<<(4*w*k);k+=1;mode=name=sign=c=0
        elif mode==1 and t in (2,3):mode,name,sign=2,0,int(t==2)
        elif mode==2 and t==4:name+=1
        elif mode==2 and t==5 and name>0:
            c|=1<<(2*name+sign);n=max(n,name);mode,name,sign=1,0,0
        else:mode,name,sign,c,n,k,q=3,0,0,0,0,0,0
    assert mode==0
    return w,q,k,n
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
db=parse_raw(raw);w,q,k,n=raw_parse_scan(raw)
assert (q,k,n)==(packed_db(db,w),len(db),max(abs(p) for c in db for p in c))
H=4*w*w
assert q.bit_length()<=H and k.bit_length()<=H and n.bit_length()<=H
print('archived source raw bits',len(raw),'exact outer fields: DB bits',q.bit_length(),'count',k,'max variable',n,'paid per-state field bits',H)
small=raw_tokens([0,2,4,5,1,0,3,4,5,1])
small_proof=encode_proof([('s',0,1,1,[])],2)
assert check_er_native(small,small_proof)
w,q,k,n=raw_parse_scan(small);H=4*w*w;B=1<<H;outer=B**7
init=q+k*B+n*B**2
assert (init%B,(init//B)%B,(init//B**2)%B)==(q,k,n)
assert init<outer
def source_step_zero(r):return r==init and r<outer
assert source_step_zero(init)
for bad in (init^1,init+B,init+B**2,init+B**3,outer):
    assert not source_step_zero(bad)
print('small native raw proof initial literal row accepted; five corrupted initializations rejected')
rng=random.Random(2602);checks=0
for _ in range(1024):
    s=rng.randrange(1,6);B=1<<(4*s*s*7)
    k=rng.randrange(0,5);p=rng.randrange(B**k);r=rng.randrange(B)
    z=p+r*B**k
    assert z<B**(k+1)
    for j in range(k):
        assert z%B**j==p%B**j
        assert (z//B**j)%B==(p//B**j)%B
        checks+=2
    assert z%B**k==p and (z//B**k)%B==r
    checks+=3
print('packed old-prefix/digit, last-row and capacity identities',checks)
