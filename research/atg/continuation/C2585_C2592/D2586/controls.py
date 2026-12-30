"""Actual archived native ER proof, full stateful dense dispatcher analogue."""
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
from native_prefix import Decode,parse_raw,check_er_native
raw=(base/'C2537_C2544/R2537/prefix4.raw.bits').read_bytes()
proof=(base/'C2537_C2544/R2537/prefix4.er.bits').read_bytes()
assert check_er_native(raw,proof)
db=parse_raw(raw);D=Decode(proof);count=D.nat()
n=max((abs(x) for c in db for x in c),default=0)
w=((max(len(db)+3*count,2*(n+count)+2)+7)//8)*8
frame=4*w;cell=(1<<frame)-1;field=(1<<w)-1
def idx(l):return 2*abs(l)+int(l>0)
def mask(c):return sum({1<<idx(x) for x in c})
def fields(c,a=0,b=0,p=0):
    assert all(0<=x<=field for x in (c,a,b,p))
    return c|(a<<w)|(b<<(2*w))|(p<<(3*w))
def get(r,j):return (r>>(w*j))&field
def row(q,j):return (q>>(frame*j))&cell
def add(q,k,r):return q+(r<<(frame*k))
def legal(x,n):return x&3==0 and x.bit_length()<=2*(n+1)
def taut(c):return any((c>>i)&1 and (c>>(i^1))&1 for i in range(c.bit_length()))
def transition(q,k,n,Q,K,N,t,r,u,v):
    if not(0<=k<=w and 0<=K<=w and 0<=q<(1<<(frame*k)) and all(0<=x<=cell for x in (r,u,v))):return False
    c,a,b,p=(get(r,j) for j in range(4))
    if t==3:
        if not(N==n+1==p and K==k+3 and Q==add(add(add(q,k,r),k+1,u),k+2,v)
               and 2*p+1<w and 2<=a<2*(n+1) and 2<=b<2*(n+1)):return False
        return c==((1<<(2*p))|(1<<a)) and get(u,0)==((1<<(2*p))|(1<<b)) and get(v,0)==((1<<(2*p+1))|(1<<(a^1))|(1<<(b^1)))
    if not(N==n and K==k+1 and Q==add(q,k,r) and u==v==0 and legal(c,n)):return False
    if t==0:
        if not(a<k and b<k):return False
        A,B=get(row(q,a),0),get(row(q,b),0)
        return bool((A>>p)&1 and (B>>(p^1))&1 and ((A&~(1<<p))|(B&~(1<<(p^1))))==c)
    if t==1:
        return a<k and p==n and (get(row(q,a),0)&~c)==0
    if t==2:
        return p==n and taut(c)
    return False
q=0;k=len(db)
for j,c in enumerate(db):
    assert legal(mask(c),n);q=add(q,j,fields(mask(c)))
stats=[0]*4;negative=0
for _ in range(count):
    tag=D.nat();t={0:3,1:2,2:0,3:1}[tag];stats[t]+=1;u=v=0
    if tag==0:
        z,a,b=D.nat(),D.lit(),D.lit()
        clauses=[frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))]
        r=fields(mask(clauses[0]),idx(a),idx(b),z)
        u,v=fields(mask(clauses[1])),fields(mask(clauses[2]))
        Q=add(add(add(q,k,r),k+1,u),k+2,v);K,N=k+3,z
    else:
        if tag==1:
            C=D.clause();r=fields(mask(C),p=n)
        elif tag==2:
            a,b,p,C=D.nat(),D.nat(),D.lit(),D.clause();r=fields(mask(C),a,b,idx(p))
        else:
            a,C=D.nat(),D.clause();r=fields(mask(C),a,p=n)
        clauses=[C];Q,K,N=add(q,k,r),k+1,n
    assert transition(q,k,n,Q,K,N,t,r,u,v)
    assert not transition(q,k,n,Q^1,K,N,t,r,u,v)
    assert not transition(q,k,n,Q,K+1,N,t,r,u,v)
    assert not transition(q,k,n,Q,K,N+1,t,r,u,v)
    assert not transition(q,k,n,Q,K,N,4,r,u,v)
    negative+=4
    if t==3:
        assert not transition(q,k,n,Q,K,N,t,r,u^1,v);negative+=1
    elif t in (0,1):
        R=(r&~(field<<w))|(k<<w)
        assert not transition(q,k,n,add(q,k,R),K,N,t,R,0,0);negative+=1
    db.extend(clauses);q,k,n=Q,K,N
    assert k==len(db) and get(row(q,k-1),0)==mask(db[-1])
terminal=D.nat();assert D.done() and get(row(q,terminal),0)==0
assert all(get(row(q,j),0)==mask(c) for j,c in enumerate(db))
print('resolution,weakening,tautology,extension',stats)
print('final DB count',k,'fresh variable bound',n,'terminal',terminal,'paid field width',w)
print('corrupted transitions rejected',negative)
# Small exact native source fixture: two opposite unit clauses, one
# resolution. Verify adjacent state extraction using actual outer radix;
# avoid materializing a 28GB overpaid outer history for the large case.
from native_prefix import encode_proof
def raw_tokens(ts):
    return bytes([b for t in ts for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
small_raw=raw_tokens([0,2,4,5,1,0,3,4,5,1])
small_proof=encode_proof([('s',0,1,1,[])],2)
assert check_er_native(small_raw,small_proof)
w=8;frame=4*w;cell=(1<<frame)-1;field=(1<<w)-1
h=4*w*w;outerWidth=7*h;outerField=(1<<h)-1
def state_record(q,k,n,t,r,u,v):
    assert all(0<=x<=outerField for x in (q,k,n,t,r,u,v))
    return sum(x<<(h*j) for j,x in enumerate((q,k,n,t,r,u,v)))
def sd(r,i):return (r>>(h*i))&outerField
def prev_row(i,q):return (q>>(outerWidth*(i-1)))&((1<<outerWidth)-1)
def step_check(i,q,r):
    if not(1<=i<=w and 0<=r<(1<<outerWidth)):return False
    o=prev_row(i,q)
    return transition(*(sd(o,j) for j in range(3)),*(sd(r,j) for j in range(7)))
def initialized(i,q,r,init):
    return r==init and r<(1<<outerWidth) if i==0 else step_check(i,q,r)
q=0
for i,c in enumerate(parse_raw(small_raw)):q=add(q,i,mask(c))
init=state_record(q,2,1,0,0,0,0)
r=fields(0,0,1,idx(1));Q=add(q,2,r)
end=state_record(Q,3,1,0,r,0,0)
assert initialized(0,0,init,init) and not initialized(0,0,init^1,init)
assert initialized(1,init,end,init) and not initialized(1,init,end^1,init)
assert not step_check(0,init,end)
full=init|(end<<outerWidth)
assert prev_row(2,full)==end and sd(prev_row(2,full),0)==Q
print('small actual native raw init + outer adjacent state fixture PASS; initial and transitioned forgery rejected')
