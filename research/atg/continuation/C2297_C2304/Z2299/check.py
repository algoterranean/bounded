"""Real historic Q-based source padding and assignment-only normalization.
No hypothetical winning W executed; the winning preservation is mathematical.
"""
from pathlib import Path
from itertools import product
from dataclasses import replace
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
dummy=bytearray()

def yes_machine():
    q=1
    rows=[N.Row(q,tuple(w)+(1,)+(1,)*5)
          for a in range(4) for w in product(range(3),repeat=5)]
    E=N.serialize(rows,q,5)
    assert N.parse(E,5)==(q,tuple(rows))
    return E,(q,tuple(rows))

def encode(C):return Q.mark(N.encode_formula(C))
def tau(n,flip):return encode(tuple(((j,flip),(j,1-flip)) for j in range(n)))

def degree(u):
    v=Q.unmark(u)
    return len(v) if v and all(v) else None

# Actual ordinary finite learner terms. First two queries use degree's paid
# unary length n, third copies the actual packet assignment fields as units.
def qfirst(E,u):
    n=degree(u)
    return (tau(n,0),dummy) if n else (Q.mark(()),dummy)

def qsecond(E,u,z1):
    n=degree(u)
    return (tau(n,1),dummy) if n else (Q.mark(()),dummy)

def witness_from_packet(z,n):
    F=Q.fields(z)
    if F is None or F[1]!=bytearray((1,)):return None
    w=Q.unmark(F[-1])
    return tuple(w) if w is not None and len(w)==n else None

def qthird(E,u,z1,z2):
    n=degree(u)
    if not n:return Q.mark(()),dummy
    x=witness_from_packet(z1,n)
    y=witness_from_packet(z2,n)
    if x is None or y is None:return Q.mark(()),dummy
    # no equality decision, comparison, NEQ gate, or witness search;
    # literal clause order is a-prefix followed by b-prefix.
    C=tuple(((j,x[j]),) for j in range(n))+tuple(((j,y[j]),) for j in range(n))
    return encode(C),dummy

def history(E,parsed,F,u,w):
    q,rows=parsed
    machine=N.Machine(Q.unmark(F),5,q,lambda s,a,t:rows[N.scan_index(s,a,t)])
    h=[P.snap(machine)]
    machine.step();h.append(P.snap(machine))
    assert machine.s==q and machine.t==1
    rec=P.build(E,Q.unmark(F),h,len(Q.unmark(u)),w)
    return rec,Q.packet(rec)

# Actual FP substitution: for the known easy formula, replace the assignment
# only when resulting packet genuinely passes Q (checks rather than assumes).
def canonicalize(E,parsed,u,F,w,z,n,known):
    if F!=known:return z
    if not Q.qcheck(E,u,F,w,z,parsed):return z
    rec=Q.decode(E,F,u,z,parsed)
    if rec is None or not rec.yes:return z
    a=Q.mark((0,)*n)
    if not Q.val(F,a):return z
    result=Q.packet(replace(rec,assignment=a))
    assert Q.qcheck(E,u,F,w,result,parsed)
    assert Q.fields(result)[:-1]==Q.fields(z)[:-1]
    return result

def rank_mod(A,p):
    B=[[x%p for x in row] for row in A];r=0
    for j in range(len(B[0])):
        i=next((i for i in range(r,len(B)) if B[i][j]),None)
        if i is None:continue
        B[r],B[i]=B[i],B[r]
        inv=pow(B[r][j],-1,p)
        B[r]=[(x*inv)%p for x in B[r]]
        for i in range(r+1,len(B)):
            B[i]=[(a-B[i][j]*b)%p for a,b in zip(B[i],B[r])] if B[i][j] else B[i]
        r+=1
    return r

E,parsed=yes_machine()
all_prefix=0;all_sub=0;all_pair=0;all_val=0;all_third=0;all_bytes=0;all_tensor=0
for n in range(1,5):
    u=Q.mark((1,)*n)
    words=list(product((0,1),repeat=n));Nn=len(words)
    F1,w1=qfirst(E,u);F2,w2=qsecond(E,u,dummy)
    assert F1!=F2 and len(F1)==len(F2)
    Z1=[];Z2=[];C1=[];C2=[]
    traces=set()
    for x in words:
        for F,w,A,B in [(F1,w1,Z1,C1),(F2,w2,Z2,C2)]:
            rec,z=history(E,parsed,F,u,x)
            assert Q.qcheck(E,u,F,w,z,parsed)
            assert Q.val(F,Q.mark(x))
            assert witness_from_packet(z,n)==x
            A.append(z)
            traces.add(bytes(rec.trace))
            B.append(canonicalize(E,parsed,u,F,w,z,n,F))
            all_prefix+=1;all_sub+=1;all_bytes+=len(z)
    assert len(traces)==1
    assert all(z==C1[0] for z in C1) and all(z==C2[0] for z in C2)
    M=[];raw_lengths=set();third_traces=set()
    for i,a in enumerate(words):
        row=[]
        for j,b in enumerate(words):
            F,w=qthird(E,u,Z1[i],Z2[j])
            raw_lengths.add(len(F))
            # Complete enumeration only a small control, the mathematical
            # reason is two unit clauses per variable with exact raw width.
            nvalid=0
            for x in words:
                valid=Q.val(F,Q.mark(x));nvalid+=int(valid);all_val+=1
                assert valid==(x==a and x==b)
            rec,z=history(E,parsed,F,u,a)
            ok=Q.qcheck(E,u,F,w,z,parsed)
            all_third+=1;all_bytes+=len(z)
            assert ok==bool(nvalid)==(i==j)
            row.append(nvalid)
            third_traces.add(bytes(rec.trace))
            # After normalization the third query is literally the same
            # SAT formula on every pair, with actual zero assignment.
            Fc,wc=qthird(E,u,C1[i],C2[j])
            assert Fc==qthird(E,u,C1[0],C2[0])[0] and Q.val(Fc,Q.mark((0,)*n))
            all_pair+=1
        M.append(row)
    assert len(raw_lengths)==1 and len(third_traces)==1
    Ffail=[[1-x for x in row] for row in M]
    for p in (2,3,5,7):
        assert rank_mod(M,p)==Nn
        assert rank_mod(Ffail,p)==Nn-int((Nn-1)%p==0)
    # The exact phase is 2*M mod 4; its tensor powers are 2^k I mod 2^(k+1).
    for i,j,a,b in product(range(Nn),repeat=4):
        assert (2*M[i][j]*2*M[a][b])%8==(4 if i==j and a==b else 0)
        all_tensor+=1
    print('source width',n,'actual prefix words',Nn,'paired raw length',next(iter(raw_lengths)),
          'exact Q-existence rank',Nn,'first-failure rank mod2',rank_mod(Ffail,2),
          'normalized rank',1,flush=True)
print('actual prefix packets',all_prefix,'exact assignment retractions',all_sub,
      'actual third packets',all_third,'raw Val controls',all_val,'pair checks',all_pair,
      'packed packet bits',all_bytes,'two-copy phase controls',all_tensor,flush=True)

# One-sided exact finite-ring rank-height tradeoff for the essential triangular
# source matrix: arbitrary upper triangle in Z/p^s.
def make_sharp_blocks(p,s,n):
    r=(n+s-1)//s;mod=p**s
    U=[[p**(i%s) if i//s==k else 0 for k in range(r)] for i in range(n)]
    V=[[p**(s-1-j%s) if j//s==k else 0 for j in range(n)] for k in range(r)]
    B=[[sum(a*b for a,b in zip(row,col))%mod
        for col in zip(*V)] for row in U]
    return U,V,B

blocks=0;cells=0;sumtests=0;tensorbad=0
for p in (2,3,5):
    for s in range(1,5):
        for n in range(1,9):
            U,V,B=make_sharp_blocks(p,s,n);r=(n+s-1)//s;mod=p**s
            assert len(U[0])==r and len(V)==r
            for i,j in product(range(n),repeat=2):
                if i==j: assert B[i][j]==p**(s-1)
                elif i>j: assert B[i][j]==0
                cells+=1
            if p**n<=10000:
                images={tuple(sum(B[i][j]*digits[j] for j in range(n))%mod
                              for i in range(n))
                        for digits in product(range(p),repeat=n)}
                assert len(images)==p**n and p**n<=p**(s*r)
                sumtests+=len(images)
            blocks+=1
    # Rank-one un-reduced lift of the s=2 sharp block.
    A=[[p,1],[p*p,p]]
    assert A[0][0]*A[1][1]==A[1][0]*A[0][1] and A[1][0]%(p*p)==0
    # The tensor lex-lower entry is no longer zero at the proper new precision.
    assert A[1][0]*A[0][1]%(p**3)==p*p
    assert A[1][1]*A[0][0]%(p**3)==p*p
    tensorbad+=1
print('one-sided sharp modular block factorizations',blocks,'matrix cells',cells,
      'injective p-ary coefficient sums',sumtests,'tensor-lift precision counterexamples',tensorbad)
