"""Finite raw-grammar, native terminal, clock rectangle, and fiber packing controls.
Uses literal raw parser and five-work-tape row format from C1201's source-checked
C1130 compiler. Does NOT verify arbitrary textbook PV/KPT or complete records.
"""
from pathlib import Path
from itertools import product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import encode_formula,raw_verify,Machine,Row,serialize,parse,scan_index

def mark(x):return tuple(x)+(1,)
def marked_verify(f,w):return bool(f and w and f[-1]==w[-1]==1 and raw_verify(f[:-1],w[:-1]))
def taut(M):
    f=mark(encode_formula([[(M-1,True),(M-1,False)]]))
    assert len(f)==6*M+19
    return f

def pack(f,w,M):
    p=(1,)*len(f)+(0,)+f+(1,)*len(w)+(0,)+w
    assert len(p)<=M
    return mark(p+(0,)*(M-len(p)))

def decode(a):
    a=a[:-1]; n=a.index(0); f=a[n+1:n+1+n]; q=a[n+1+n:];m=q.index(0)
    return f,q[m+1:m+1+m]

# actual well-formed constant-YES decision code, one transition on any input
q=1; rows=[Row(q,(0,)*5+(1,)*6)]*(q*4*3**5)
e=serialize(rows,q,5); assert parse(e,5)==(q,tuple(rows))
def actual_yes(f,d):
    M=Machine(f,5,q,lambda z,a,w: rows[scan_index(z,a,w)])
    assert M.run((len(f)+2)**d)==q and M.t==1
    # Physical one-hot capped rectangle, same recurrence and shape as C1171.
    t=M.t;b=len(f)+2;vals=[1]
    for _ in range(d):vals.append(min(t,b*vals[-1]))
    W=[0]*((d+1)*(t+1)+1)
    for i,v in enumerate(vals):W[i*(t+1)+v]=1
    W[-1]=1
    assert vals[-1]==t and len(W)>d
    return W

cnt=0; termcnt=0; packcnt=0
for M in range(1,13):
    f=taut(M)
    for a in product((0,1),repeat=M):
        assert marked_verify(f,mark(a)); cnt+=1
    W=actual_yes(f,2);termcnt+=1
assert marked_verify((1,),(1,))
assert actual_yes((1,),2)

rng=random.Random(1223)
# Generating arbitrary legal bounded targets, not random proof histories.
for _ in range(250):
    v=rng.randrange(1,9)
    clauses=[[(v-1,True),(v-1,False)]]
    a=tuple(rng.randrange(2) for _ in range(v))
    for _ in range(rng.randrange(0,4)):
        inds=[rng.randrange(v) for _ in range(rng.randrange(1,4))]
        lits=[(i,bool(rng.randrange(2))) for i in inds]
        if not any(a[i]==b for i,b in lits):lits[0]=(lits[0][0],bool(a[lits[0][0]]))
        clauses.append(lits)
    f=mark(encode_formula(clauses));w=mark(a)
    assert marked_verify(f,w) and len(w)<=len(f)
    M=4*len(f)+2;T=taut(M)
    alt=pack(f,w,M)
    assert marked_verify(T,alt) and decode(alt)==(f,w)
    # A single true terminal computation can be combined with many optional
    # separate validating assignments; the parser never links a to its output.
    assert actual_yes(T,3); packcnt+=1;termcnt+=1
print(f'{cnt} arbitrary-width tautology assignment controls; {packcnt} exact marked pair packing/decoding controls; {termcnt+1} one-step physical YES + literal clock rectangle controls.')
