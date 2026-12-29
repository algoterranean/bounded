from pathlib import Path
from itertools import product
from fractions import Fraction as F
from math import isqrt
import sys,random
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import Q,N,P,enc
rng=random.Random(2351)
def bstr(v):return tuple(map(int,bin(v)[2:]))
def code(v):
    b=bstr(v);return (1,)*len(b)+(0,)+b
def label(i,n,m):
    k=isqrt(m);b=code(i)+code(n)
    return b+(0,)*(k-len(b)) if len(b)<=k else None
def decode_tag(x):
    k=isqrt(len(x));b=x[:k];p=0;vals=[]
    for _ in range(2):
        q=p
        while p<k and b[p]:p+=1
        if p==k or p==q:return None
        width=p-q;p+=1
        if p+width>k:return None
        z=b[p:p+width];p+=width
        if width>1 and not z[0]:return None
        vals.append(int(''.join(map(str,z)),2))
    if any(b[p:]):return None
    return tuple(vals)
checks=0
for m in (16,36,64,100,225,400,1024):
    seen={}
    for i in range(1,20):
        for n in range(1,80):
            tag=label(i,n,m)
            if tag is None:continue
            x=tag+(0,)*(m-len(tag))
            assert decode_tag(x)==(i,n)
            assert tag not in seen
            seen[tag]=(i,n);assert n<2**isqrt(m);checks+=1
print('exact tagged many-to-one distinct label checks',checks,flush=True)

# A finite dyadic calibration of all-block account funding and low-density gain.
bets=blocks=0
for m in range(1,10):
    k=isqrt(m);weight=F(1,2**(m+k+1))
    assert weight*2**k==F(1,2**(m+1))
    B=2**(m-k)
    for ones in set((0,min(B,B//4),B//2,B)):
        z=weight
        for _ in range(B-ones):z*=F(3,2);bets+=1
        for _ in range(ones):z*=F(1,2);bets+=1
        assert z==weight*F(3,2)**(B-ones)*F(1,2)**ones
        if B%4==0 and ones<=B//4:assert z>=weight*F(27,16)**(B//4)
        blocks+=1
# Exact fair split on selector capital.
for i in range(1,50):
    c=F(i,2**(i%9));assert (F(3,2)*c+F(1,2)*c)/2==c
print('fair tagged-block tests',blocks,'dyadic updates',bets,flush=True)

# Genuine raw toy language: all words with last bit1. A fixed tagged formula
# enforces actual prefix and last bit, no claim this easy language is measure-hard.
# Same output length 100 for all (i,n), hence genuinely many-to-one scenario.
m=100
pairs=[(1,1),(1,2),(2,1),(2,2)]
ws=[];fs=[]
for i,n in pairs:
    tag=label(i,n,m);assert tag is not None
    w=tag+(0,)*(m-len(tag)-1)+(1,)
    raw=enc(tuple(((j,b),) for j,b in enumerate(tag))+(((m-1,1),),))
    assert Q.val(raw,Q.mark(w)) and decode_tag(w)==(i,n)
    ws.append(w);fs.append(raw)
cells=0
for i,raw in enumerate(fs):
    for j,w in enumerate(ws):
        assert Q.val(raw,Q.mark(w))==(i==j);cells+=1
    # Advice can freely change unrelated private bits; decoded tagged key stable.
    for a in product((0,1),repeat=4):
        x=list(ws[i]);x[20:24]=a;x=tuple(x)
        assert Q.val(raw,Q.mark(x)) and decode_tag(x)==pairs[i];cells+=1
print('actual tagged raw Val and arbitrary advice cells',cells,flush=True)

# Native polarity calibration on same actual raw, one state plus physical terminal.
# Genuine YES separate witness and genuine NO passing invalid dummy yet failing
# original ambient witness, exactly the PCM represented-omission distinction.
raw=fs[0];w=Q.mark(ws[0]);rawbits=Q.unmark(raw);bits=0
for yes in (False,True):
    q=1;rows=(N.Row(q if yes else q+1,(0,)*5+(1,)*6),)*972
    e=N.serialize(rows,q,5);ep=N.parse(e,5);u=Q.mark((1,)*2)
    M=N.Machine(rawbits,5,q,lambda s,a,v:rows[N.scan_index(s,a,v)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=Q.packet(P.build(e,rawbits,hist,2,ws[0] if yes else None))
    assert Q.qcheck(e,u,raw,bytearray(),z,ep)
    assert Q.qcheck(e,u,raw,w,z,ep)==yes
    bits+=len(z)
print('actual tagged raw historical Q packets',2,'bits',bits,flush=True)
# Abstract finite capped thinning fixture: each fixed row has finitely many
# conflicts, activation schedule slowly admits declared exponents.
Nlimit=300;rows=[]
for j in range(1,13):
    rows.append(set(rng.sample(range(1,Nlimit+1),rng.randrange(0,28))))
def activation(m):
    budget=max(1,m.bit_length()-1)
    return min(len(rows),budget)
picked=[];idx=1
for m in range(1,Nlimit+1):
    if idx<=activation(m) and m%2 and all(m not in rows[j-1] for j in range(1,idx+1)):
        picked.append(m);idx+=1
for j in range(1,len(rows)+1):
    assert len(set(picked)&rows[j-1])<=j-1
    if len(picked)>=j:assert not(set(picked[j-1:])&rows[j-1])
print('finite clock-activated thinning',len(picked),'selected','count rows',len(rows),flush=True)
