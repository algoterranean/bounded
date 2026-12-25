"""Finite combinatorial and physical-trace controls for D280."""
from itertools import product
from random import Random
rng=Random(280)
checks=0
for _ in range(900):
    M=rng.randrange(1,5)
    a=tuple(rng.randrange(2) for _ in range(M))
    C=[]
    for _ in range(rng.randrange(1,5)):
        c=[(rng.randrange(M),rng.randrange(2),bool(rng.randrange(2))) for _ in range(rng.randrange(1,4))]
        if not any(a[i]==s for i,s,f in c):
            i,s,f=c[0];c[0]=(i,a[i],f)
        C.append(c)
    H=[c for c in C if not any(f for i,s,f in c)]
    vals=list(product(range(2),repeat=M))
    core=[b for b in vals if all(any(b[i]==s for i,s,f in c) for c in H)]
    count=sum(f for c in C for i,s,f in c)
    for p in range(M+1):
        T={i for c in C if any(f for i,s,f in c)
           and all(i<p and (f or a[i]!=s) for i,s,f in c)
           for i,s,f in c}
        pred=any(b[i]!=a[i] for b in core for i in T)
        actual=False
        for bits in product(range(2),repeat=count):
            it=iter(bits)
            G=[[(i,next(it) if f else s) for i,s,f in c] for c in C]
            if (any(all(i<p and a[i]!=s for i,s in c) for c in G)
                and any(all(any(b[i]==s for i,s in c) for c in G) for b in vals)):
                actual=True; break
        assert actual==pred
        checks+=1
print('D280 prefix sign profiles',checks)

# Native scan-level finite scanner: emit J ones at left wall, then use
# position-indexed states and the previous scan bit to distinguish both
# symbols while stepping right. All work writes/heads unchanged.
def lit(j,s): return ('010' if s else '011')+'100'*j+'101'
def clause(j,s,t): return '000'+lit(j,s)+lit(j,t)+'001'
def run(F,J):
    x='<'+F+'>'; n=len(F); Q=(n+2)**2
    state=('out',0);p=0;y='';trace=[]
    for t in range(1,Q+1):
        scan=x[p];before=(state,p,y)
        if state[0]=='out':
            y+='1';j=state[1]+1
            if j==J:state=('scan',1,'<');p+=1
            else:state=('out',j)
        else:
            assert state[0]=='scan' and state[1]==p
            if scan=='>':
                state=('accept',)
            else:
                state=('scan',p+1,scan);p+=1
        trace.append((before,scan,(state,p,y)))
        if state[0]=='accept':return y,t,trace
    raise AssertionError('timeout')
J=7
F=clause(J,1,0)+clause(1,1,0)
G=clause(J,0,0)+clause(1,1,0)
assert len(F)==len(G)
y,t,A=run(F,J);z,t2,B=run(G,J)
assert y==z=='1'*J and t==t2==J+len(F)+1
assert A[:J]==B[:J]
# Both seed sign bits get an effective differing successor at scan,
# but only after the full answer was output. Distinct config states
# at every positive input coordinate preclude crossing equality.
signs=[6,6+3*(J+2)]
for pos in signs:
    r=next(q for q in A if q[0][1]==pos)
    assert r[0][2]==y and r[1] in '01'
    assert r[2][0][2]==r[1]
assert len({r[0][0] for r in A if r[0][1]>0})==len(F)+1
# G's explicit assignment with last bit zero satisfies duplicate negative
# literal and immutable tag. Machine's all-ones string fails.
assert not z.endswith('0')
b='1'*(J-1)+'0'
assert len(b)==J and b[J-1]=='0'
print('D280 native late discrimination',J,len(F),t)
