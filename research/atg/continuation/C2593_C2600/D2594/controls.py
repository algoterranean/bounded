"""Actual literal raw-CNF token producer analogue, independent source parser."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import parse_raw,check_er_native
def raw_tokens(ts):
    return bytes([b for t in ts for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
def mask(c):
    return sum({1<<(2*abs(x)+int(x>0)) for x in c})
def scan(raw):
    assert raw and raw[-1]==1 and (len(raw)-1)%3==0
    x=sum(b<<i for i,b in enumerate(raw));s=2*len(raw)+3;frame=4*s;radix=1<<(frame*s)
    mode=name=sign=c=n=k=q=0
    bit=lambda j:(x>>j)&1
    for i in range((len(raw)-1)//3):
        t=4*bit(3*i)+2*bit(3*i+1)+bit(3*i+2)
        assert 0<=k<=s and 2*name+sign<=s
        if mode==0 and t==0:mode,c=1,0
        elif mode==1 and t==1:
            q+=c<<(frame*k);k+=1;mode=name=sign=c=0
        elif mode==1 and t in (2,3):mode,name,sign=2,0,int(t==2)
        elif mode==2 and t==4:name+=1
        elif mode==2 and t==5 and name>0:
            j=2*name+sign
            c=c if (c>>j)&1 else c+(1<<j)
            n=max(n,name);mode,name,sign=1,0,0
        else:mode,name,sign,c,n,k,q=3,0,0,0,0,0,0
        assert all(0<=v<radix for v in (mode,name,sign,c,n,k,q))
    return mode,n,k,q,frame
def verify(raw):
    db=parse_raw(raw);m,n,k,q,f=scan(raw)
    assert m==0 and k==len(db) and n==max((abs(l) for c in db for l in c),default=0)
    assert all((q>>(f*j))% (1<<f)==mask(c) for j,c in enumerate(db))
    assert q<(1<<(f*k))
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
proof=(base/'C2537_C2544/R2537/prefix4.er.bits').read_bytes()
assert check_er_native(raw,proof);verify(raw)
m,n,k,q,f=scan(raw)
print('actual raw bits',len(raw),'clauses',k,'maxvar',n,'packed initial DB bits',q.bit_length(),'all occurrence masks exact')
# duplicate literal clause repeated twice, and empty formula/clause.
verify(raw_tokens([0,2,4,5,2,4,5,1,0,2,4,5,2,4,5,1]))
verify(raw_tokens([]));verify(raw_tokens([0,1]))
passed=failed=0
for l in range(5):
    for ts in product(range(8),repeat=l):
        raw=raw_tokens(ts)
        try:
            parse_raw(raw)
        except ValueError:
            assert scan(raw)[0]!=0;failed+=1
        else:
            verify(raw);passed+=1
print('short complete token words',passed,'accepted;',failed,'malformed rejected under terminal-mode guard')
