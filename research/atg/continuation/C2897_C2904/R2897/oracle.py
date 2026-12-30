"""Finite rational-grid CAPP control and actual public sample-bank native-code attack."""
from itertools import product
from fractions import Fraction
from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
def gap_answers(p,k,j):
    t=Fraction(j,2*k);eps=Fraction(1,4*k)
    if p>=t+eps:return (1,)
    if p<=t-eps:return (0,)
    return (0,1)
checks=0
for n in range(1,7):
    for count in range(2**n+1):
        p=Fraction(count,2**n)
        for k in range(1,17):
            possibilities=[(1,)]+[gap_answers(p,k,j) for j in range(1,2*k+1)]
            for ans in product(*possibilities):
                q=Fraction(max(j for j,b in enumerate(ans) if b),2*k)
                assert 0<=q<=1 and abs(p-q)<=Fraction(3,4*k)
                checks+=1
print('exact dyadic CAPP grid/adversarial ambiguous comparator checks',checks)

# Literal historical dense native code: bank bits in unreachable scan rows.
def payload_code(raw):
    q=len(raw)+1;rows=[N.Row(q,(1,0,0,0,0,1,1,1,1,1,1))]*972
    for b in raw:rows.extend([N.Row(q,(2 if b else 1,0,0,0,0,1,1,1,1,1,1))]*972)
    return N.serialize(rows,q,5)
def read(E):
    q,rows=N.parse(E,5)
    return tuple(int(rows[j*972].actions[0]==2) for j in range(1,q)),(q,rows)
# Straight-line actual paid NAND codec D2626.
def pack(N,G,rows):
    w=(N+G).bit_length()
    return sum(a<<(w*(2*j+i)) for j,row in enumerate(rows) for i,a in enumerate(row))
def physical(N,G,code,x):
    w=(N+G).bit_length();mask=(1<<w)-1;q=x%(1<<N)
    for j in range(G):
        a=(code>>(w*2*j))&mask;b=(code>>(w*(2*j+1)))&mask
        v=1-(((q>>a)&1)*((q>>b)&1))
        q=(q+(v<<(N+j)))%(1<<(N+G))
    return (q>>(N+G-1))&1
def membership(n,bank):
    R=[]
    def nad(a,b):
        R.append((a,b));return n+len(R)-1
    def neg(a):return nad(a,a)
    def and_(a,b):return neg(nad(a,b))
    def or_(a,b):return nad(neg(a),neg(b))
    outs=[]
    for x in bank:
        ls=[i if x[i] else neg(i) for i in range(n)]
        s=ls[0]
        for a in ls[1:]:s=and_(s,a)
        outs.append(s)
    s=outs[0]
    for v in outs[1:]:s=or_(s,v)
    assert s==n+len(R)-1
    return R
nchecks=0;nativebits=0;gatebits=0;Qchecks=0
for n,entries in [(4,[0,3,7,15]),(5,[1,7,7,19,31]),(6,[0,2,4,8,16,32,63])]:
    bank=[tuple((j>>i)&1 for i in range(n)) for j in entries]
    raw=tuple(b for v in bank for b in v)
    E=payload_code(raw)
    decoded,parsed=read(E);assert decoded==raw
    B=[decoded[i:i+n] for i in range(0,len(decoded),n)]
    R=membership(n,B);C=pack(n,len(R),R)
    true_count=0;empirical=0
    for x in range(2**n):
        b=physical(n,len(R),C,x);truth=tuple((x>>i)&1 for i in range(n)) in B
        assert b==truth;nchecks+=1;true_count+=b
    for v in B:
        j=sum(b<<i for i,b in enumerate(v));empirical+=physical(n,len(R),C,j)
    assert empirical==len(B)
    assert Fraction(true_count,2**n)<=Fraction(1,4)
    assert 1-Fraction(true_count,2**n)>Fraction(1,4)
    F=N.encode_formula([[(0,True)]])
    q,rows=parsed;M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
    rec=Q.build(E,F,hist,1,[1]);assert Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(()),rec,parsed)
    Qchecks+=1;nativebits+=len(E);gatebits+=2*len(R)*(n+len(R)).bit_length()
    print('public bank n',n,'literal code bits',len(E),'NAND gates',len(R),'true/empirical',Fraction(true_count,2**n),1)
print('actual native sample-bank code bits',nativebits,'literal NAND wire bits',gatebits,'truth checks',nchecks,'Q checks',Qchecks)
