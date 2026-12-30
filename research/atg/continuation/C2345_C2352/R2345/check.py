"""Actual owner-prefix certificate and distinct-unary-length conflict-count calibration."""
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Fr
from random import Random
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2297_C2304/L2302'))
from portfolio import compile_portfolio,run_portfolio,enc,Q,N

def key(n,b):
    m=n*n
    return enc([[(0,b)],[(m-1,0),(m-1,1)]])
def witness(n,b):return (b,)+(0,)*(n*n-1)

def owner_native(n,A):
    E,ep,u=compile_portfolio(A);q,rows=ep
    # Genuine code-dependent ordering and physical candidate lookahead.
    for b in (q%2,1-q%2):
        F=key(n,b);raw=tuple(Q.unmark(F))
        M=N.Machine(raw,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
        M.run(2*q*(len(raw)+2)+1);assert M.s>=q
        if M.s==q+1:break
    w0=Q.mark(witness(n,1-b))
    assert not Q.val(F,w0)
    z,hit,_=run_portfolio(E,ep,u,A,F)
    assert Q.qcheck(E,u,F,w0,z,ep)
    rec=Q.decode(E,F,u,z,ep);T=rec.t;rawlen=len(raw)
    off=(q+2)*N.width(q)+T*(q+2+rawlen+2+15*(T+1))+q+1
    no=Q.fields(z)[2][off];assert no==int(not rec.yes)
    later=Q.mark(witness(n,b if no else 1-b))
    z2,h2,_=run_portfolio(E,ep,u,A,F)
    assert z==z2 and h2==hit
    fail=not Q.qcheck(E,u,F,later,z2,ep)
    if fail:
        assert hit is None and Q.val(F,later) and all(not Q.val(F,Q.mark(a)) for a in A)
    # finite owner cert = literal code, degree, raw and both challenge/actual packets
    cert=(E,u,F,w0,z,later,z2,ep,A,n)
    return fail,cert,len(z)+len(z2)

def check_owner(c):
    E,u,F,w0,z,w,z2,ep,A,n=c
    # Replay actual source query order independently; each candidate physical run paid.
    q,rs=ep;assert N.parse(E,5)==ep
    expectedE,expectedEp,expectedU=compile_portfolio(A,verify_code=False)
    if (E,ep,u)!=(expectedE,expectedEp,expectedU):return False
    for b in (q%2,1-q%2):
        F0=key(n,b);raw=tuple(Q.unmark(F0))
        M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        M.run(2*q*(len(raw)+2)+1)
        if M.s==q+1:break
    assert F==F0 and bytes(w0)==bytes(Q.mark(witness(n,1-b)))
    if not Q.qcheck(E,u,F,w0,z,ep) or z!=z2:return False
    if Q.qcheck(E,u,F,w,z2,ep):return False
    assert bytes(w)==bytes(Q.mark(witness(n,b))) and Q.val(F,w)
    assert all(not Q.val(F,Q.mark(a)) for a in A)
    return True

packets=bits=accepted=0;native_rows=[]
for n in (1,2):
    for A in ((),(witness(n,0),),(witness(n,1),)):
        fail,c,sz=owner_native(n,A)
        assert fail and check_owner(c)
        native_rows.append((n,c[2]));accepted+=1;packets+=2;bits+=sz
        print('actual Q_owner n',n,'witness width',n*n,'port',A,'q',c[7][0],flush=True)
fail,c,sz=owner_native(1,(witness(1,0),witness(1,1)))
assert not fail and not check_owner(c);packets+=2;bits+=sz
print('genuine native owner certificate replays',accepted,'reject repaired',1,'native full Q',packets,'bits',bits,flush=True)
# Old h_j(1^n) fixed unary result. Many accepted keys/ports at same n can
# satisfy same h_j; conflict count is DISTINCT n. Toy projected L easy.
# Use a bounded toy index range, with all raw SAT checks literal historical.
Ns=range(1,9)
rows=[]
for n in Ns:
    for b in (0,1):
        F=key(n,b)
        # 3 genuine synthetic owner-key copies, not arbitrary source W proof.
        rows.extend([(n,F,b)]*3)
# Make labels with finite masks ensuring every row covered (for graded tests).
rng=Random(2345);labels=[]
for b in (0,1):
    for i in range(6):
        mask={n for n in Ns if rng.randrange(2)}
        labels.append((b,mask))
# Ensure both signs cover all n. These are fixed toy routine masks.
labels.extend([(0,set(Ns)),(1,set(Ns))])
def hj(j,n):
    b,S=labels[j]
    return Q.mark(witness(n,b)) if n in S else bytearray()
V=[[int(Q.val(F,hj(j,n))) for j in range(len(labels))] for n,F,_ in rows]
assert all(any(r) for r in V)
counts=[len({n for k,(n,F,b) in enumerate(rows) if V[k][j]}) for j in range(len(labels))]
hits=[sum(row[j] for row in V) for j in range(len(labels))]
assert all(h==3*b for h,b in zip(hits,counts))
# Each successful projected x at exact m=n^2 unique across different n,
# while multiple context hits may collapse to same actual word.
iC=12;capital=[]
for j in range(len(labels)):
    proj={tuple(Q.unmark(hj(j,n))) for k,(n,F,b) in enumerate(rows) if V[k][j]}
    assert len(proj)==counts[j]
    for x in proj:assert len(x) in {n*n for n in Ns}
    i=j+1;account=Fr(2**len(proj),2**i)
    assert account<=2**iC and counts[j]<=i+iC
    capital.append(account)
print('actual literal owner-conflict crossed Val',len(rows)*len(labels),'distinct length count',len(list(Ns)),
      'max context duplicates',max(hits),'max distinct conflicts',max(counts),'toy finite accounts',len(capital),flush=True)
def rank(A,p):
    A=[list(row) for row in A];r=0
    for j in range(len(A[0]) if A else 0):
        k=next((i for i in range(r,len(A)) if A[i][j]%p),None)
        if k is None:continue
        A[r],A[k]=A[k],A[r];b=pow(A[r][j]%p,-1,p);A[r]=[b*x%p for x in A[r]]
        for i in range(r+1,len(A)):
            b=A[i][j]%p
            if b:A[i]=[(x-b*y)%p for x,y in zip(A[i],A[r])]
        r+=1
        if r==len(A):break
    return r
def minbasis(V,counts,p):
    r=rank(V,p);chosen=[]
    for j in sorted(range(len(counts)),key=lambda j:counts[j]):
        if rank([[row[i] for i in chosen+[j]] for row in V],p)>len(chosen):chosen.append(j)
    assert len(chosen)==r and all(any(row[j] for j in chosen) for row in V)
    return chosen,sum(counts[j] for j in chosen)
for p in (2,3,5):
    J,B=minbasis(V,counts,p);assert B>=len(list(Ns))
    print('finite actual literal count-weighted basis p',p,'rank',len(J),'capacity',B,'distinct n',len(list(Ns)),flush=True)
# General independent finite grouped row/rank count capacity, including repeated contexts.
checks=0;duplicate_counterexample=0
for p in (2,3,5):
    for _ in range(90):
        N=rng.randrange(2,7);R=rng.randrange(N,3*N+1);C=rng.randrange(2,9)
        ns=list(range(N))+[rng.randrange(N) for _ in range(R-N)]
        V=[]
        for i in range(R):
            row=[rng.randrange(p) for j in range(C)]
            if not any(row):row[rng.randrange(C)]=1
            V.append(row)
        Bs=[len({ns[i] for i in range(R) if V[i][j]%p}) for j in range(C)]
        J,B=minbasis(V,Bs,p);assert B>=N
        if B<R:duplicate_counterexample+=1
        checks+=1
print('grouped distinct-length capacity checks',checks,'counterexamples to naive context-count capacity',duplicate_counterexample)
