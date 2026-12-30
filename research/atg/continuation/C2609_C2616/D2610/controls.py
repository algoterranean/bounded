"""Replay actual archived ER proof with independent compact-instruction producer."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import Decode,parse_raw,check_er_native,encode_proof
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
proof=(base/'C2537_C2544/R2537/prefix4.er.bits').read_bytes()
assert check_er_native(raw,proof)
db=parse_raw(raw);D=Decode(proof);count=D.nat()
n=max((abs(x) for c in db for x in c),default=0)
w=((max(len(db)+3*count,2*(n+count)+2)+7)//8)*8
frame=4*w;B=1<<frame;field=(1<<w)-1
def idx(l):return 2*abs(l)+int(l>0)
def mask(c):return sum({1<<idx(x) for x in c})
def row(c,a=0,b=0,t=0):return c|(a<<w)|(b<<(2*w))|(t<<(3*w))
def field0(q,i):return (q>>(frame*i))&field
def add(q,k,r):return q+(r<<(frame*k))
def instr(t,a,b,c):
    assert all(0<=x<B for x in (t,a,b,c))
    return t+B*(a+B*(b+B*c))
def gen(st,u):
    q,k,n=st;t,a,b,c=((u//B**j)%B for j in range(4))
    Q=add(q,k,a)
    if t==3:return (add(add(Q,k+1,b),k+2,c),k+3,n+1,t,a,b,c)
    return (Q,k+1,n,t,a,b,c)
q=0;k=len(db)
for j,c in enumerate(db):q=add(q,j,mask(c))
stats=[0]*4;maxIns=0;changed=0
for _ in range(count):
    tag=D.nat();t={0:3,1:2,2:0,3:1}[tag];stats[t]+=1;b=c=0
    if tag==0:
        z,l,m=D.nat(),D.lit(),D.lit()
        clauses=[frozenset((-z,l)),frozenset((-z,m)),frozenset((z,-l,-m))]
        a=row(mask(clauses[0]),idx(l),idx(m),z)
        b,c=map(mask,clauses[1:])
        assert z==n+1 and max(abs(l),abs(m))<=n
        expected=(add(add(add(q,k,a),k+1,b),k+2,c),k+3,z,t,a,b,c)
    else:
        if tag==1:
            C=D.clause();assert any(-x in C for x in C);a=row(mask(C),t=n)
        elif tag==2:
            i,j,p,C=D.nat(),D.nat(),D.lit(),D.clause()
            assert (db[i]-{p})|(db[j]-{-p})==C
            a=row(mask(C),i,j,idx(p))
        else:
            i,C=D.nat(),D.clause();assert db[i]<=C;a=row(mask(C),i,t=n)
        clauses=[C];expected=(add(q,k,a),k+1,n,t,a,b,c)
    u=instr(t,a,b,c);assert u<B**4
    out=gen((q,k,n),u)
    assert out==expected
    maxIns=max(maxIns,u.bit_length())
    # Change metadata claim; unique canonical output must differ.
    assert gen((q,k,n),u^B)!=out;changed+=1
    db.extend(clauses);q,k,n=out[:3]
    assert k==len(db)
terminal=D.nat();assert D.done() and field0(q,terminal)==0
assert all(field0(q,j)==mask(c) for j,c in enumerate(db))
print('actual native transitions',count,'resolution/weak/taut/ext',stats,'all canonical rows agree')
print('max compact instruction bits',maxIns,'fixed paid cap bits',4*frame,'full outer row cap bits',28*w*w)
print('changed metadata yields different generated rows',changed,'native terminal',terminal)
# Tiny literal source with complete physical outer states.
small=bytes([b for t in [0,2,4,5,1,0,3,4,5,1] for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
pr=encode_proof([('s',0,1,1,[])],2);assert check_er_native(small,pr)
w=2*len(small)+3;frame=4*w;B=1<<frame;field=(1<<w)-1;R=1<<(4*w*w)
q=sum(mask(c)<<(frame*j) for j,c in enumerate(parse_raw(small)))
def encode(st):return sum(a*R**j for j,a in enumerate(st))
init=encode((q,2,1,0,0,0,0))
u=instr(0,row(0,0,1,idx(1)),0,0)
out=gen((q,2,1),u);packed=encode(out)
assert tuple((packed//R**i)%R for i in range(7))==out
assert packed<R**7 and init<R**7 and field0(out[0],2)==0
print('small physical complete state row reconstruction PASS')
