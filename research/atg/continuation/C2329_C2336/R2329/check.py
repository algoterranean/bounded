"""R2329 actual physical binary counter, time-only repeat-upgrade and exact compact length."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P

def make(m,raw,verify=True):
    # states: 0 sentinel start; 1..m init; m+1 init rewind; m+2 rewind;
    # m+3 carry; m+4.. metadata (unreachable from counter).
    q=m+4+len(raw);initrew=m+1;rew=m+2;carry=m+3;rows=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                value=w[0];mv=1;dest=q+1
                if s==0:dest=1;mv=2
                elif 1<=s<=m:
                    value=1;mv=2;dest=s+1
                elif s==initrew:
                    mv=0;dest=rew
                elif s==rew:
                    if value==0:dest=carry;mv=2
                    else:dest=rew;mv=0
                elif s==carry:
                    if value==2:value=1;dest=carry;mv=2
                    elif value==1:value=2;dest=rew;mv=0
                    else:dest=q+1;mv=1
                else:
                    value=raw[s-m-4]+1
                row=N.Row(dest,(value,)+w[1:]+(1,mv,1,1,1,1))
                rows.append(row)
    E=N.serialize(rows,q,5);ep=(q,tuple(rows))
    if verify:assert N.parse(E,5)==ep
    u=Q.mark((1,)*(2*m+4))
    return E,ep,u

def extract(E,ep,u):
    d=len(Q.unmark(u));assert d>=6 and d%2==0
    m=(d-4)//2;q,rows=ep;assert q==E.index(0)
    b=[]
    for s in range(m+4,q):
        a=rows[N.scan_index(s,0,(0,)*5)].actions[0]
        assert a in (1,2)
        b.append(a-1)
    return m,Q.mark(b)
def run(E,ep,u,F,m,full=True):
    q,rows=ep;raw=tuple(Q.unmark(F))
    M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[P.snap(M)] if full else None
    while M.s<q:
        assert M.s<m+4 # actual path never touches raw metadata
        M.step()
        if full:H.append(P.snap(M))
    T=4*(1<<m)+m
    assert M.t==T and M.s==q+1
    d=len(Q.unmark(u));assert T<=(len(raw)+2)**d
    if not full:return T,None
    z=Q.packet(P.build(E,raw,H,d,None))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    return T,z

def compact_length(m,rawlen,q):
    T=4*(1<<m)+m;d=2*m+4
    trace=P.shape(q,rawlen,T);clock=(d+1)*(T+1)+1
    return 2*(T.bit_length()+1+trace+clock+1)+6

def W1(E,ep,u):
    m,F=extract(E,ep,u);return F,bytearray()
def W2(E,ep,u,z):
    m,F=extract(E,ep,u)
    # The actual term receives z; the only property used is its explicit length.
    lim=min(1<<m,len(z));trials=0
    for i in range(lim):
        w=Q.mark(tuple(map(int,format(i,f'0{m}b'))));trials+=1
        if Q.val(F,w):return F,w,trials
    return F,bytearray(),trials

def toy(x):
    return tuple(v if i==0 else v^x[i-1] for i,v in enumerate(x))
def toy_cnf(y):
    # Complete triangular XOR inverse relation; easy toy, not claimed one-way.
    cs=[[(0,y[0])]]
    for i,t in enumerate(y):
        if i==0:continue
        # forbid pairs whose xor differs from target: clause false exactly on that pair.
        for a,b in product((0,1),repeat=2):
            if a^b!=t:cs.append([(i-1,1-a),(i,1-b)])
    return tuple(tuple(c) for c in cs)

def run_case(m,cs,expect_sat):
    raw=N.encode_formula(cs);F=Q.mark(raw);E,ep,u=make(m,raw)
    F1,w=W1(E,ep,u);assert F1==F and not Q.val(F,w)
    T,z=run(E,ep,u,F,m)
    assert len(z)==compact_length(m,len(raw),ep[0])
    F2,w2,k=W2(E,ep,u,z);assert F2==F
    assert bool(Q.val(F,w2))==expect_sat
    assert bool(Q.qcheck(E,u,F2,w2,z,ep))==(not expect_sat)
    if expect_sat:assert k<=2**m and len(z)>=2**m and Q.unmark(w2) is not None
    return len(z),k,T,len(E)
bits=trials=packets=0
for x in ((0,),(1,),(0,1),(1,1),(1,0,1)):
    zs,k,t,ec=run_case(len(x),toy_cnf(toy(x)),True)
    bits+=zs;trials+=k;packets+=1
    print('actual delay toy preimage',x,'T',t,'full Q bits',zs,'native code bits',ec,'trials',k,flush=True)
# Genuine arbitrary raw CNF includes satisfiable multi-clause and unsat case.
for m,C,S in ((2,(((0,0),(1,1)),((1,0),)),True),(2,(((0,1),),((0,0),),((1,1),(1,0))),False)):
    zs,k,t,ec=run_case(m,C,S);bits+=zs;trials+=k;packets+=1
print('actual time-only full native packets',packets,'packet bits',bits,'actual literal Val trials',trials,flush=True)
# Independently verify counter T and off-path invariance on several lengths, avoid huge Q allocation.
clock=0
for m in range(1,9):
    # shortest physical code independent of test raw query: metadata includes one unit key marker
    raw=N.encode_formula((((m-1,1),),));E,ep,u=make(m,raw,verify=False)
    for f in (Q.mark(()),Q.mark(raw),Q.mark((0,1,1,0))):
        T,_=run(E,ep,u,f,m,False);assert T>=1<<m;clock+=1
print('additional exact native counter/off-path elapsed checks',clock,flush=True)
# Independent closed-form sum of trailing-ones work for all n<=12.
for m in range(1,13):
    s=2*m+3
    for x in range((1<<m)-1):
        t=0
        while x>>t&1:t+=1
        s+=2*t+2
    s+=m+1
    assert s==4*(1<<m)+m
print('counter closed elapsed sum tests',12)
