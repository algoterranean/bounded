"""Same-code two-round actual Q counter-delay and literal positive/negative second CNF.
Finite toy parity language, not an implementation of an exponential NEXP verifier.
"""
import sys,itertools
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def rowtable(x,m):
    # Actual native machine ignores the raw input on both rounds.
    # State 1 is unreachable header, m+6,... are unreachable payload bits.
    start=m+6; q=start+len(x)
    def tr(s,a,w):
        W=list(w); moves=[1]*5; im=1; dest=q+1
        if s==0: moves[0]=2; dest=2
        elif s==1: dest=start
        elif 2<=s<m+2: W[0]=1; moves[0]=2; dest=s+1
        elif s==m+2: moves[0]=0; dest=m+3
        elif s in (m+3,m+5):
            if w[0]==0: moves[0]=2; dest=m+4
            else: moves[0]=0; dest=s
        elif s==m+4:
            if w[0]==0: dest=q
            elif w[0]==1: W[0]=2; moves[0]=0; dest=m+5
            else: W[0]=1; moves[0]=2; dest=s
        elif s>=start: dest=q if x[s-start] else q+1
        return N.Row(dest,tuple(W)+(im,)+tuple(moves))
    rows=[tr(s,a,w) for s in range(q) for a in range(4) for w in itertools.product(range(3),repeat=5)]
    E=N.serialize(rows,q,5);p=N.parse(E,5);assert p==(q,tuple(rows))
    return E,p

def decode(p):
    q,rows=p
    start=rows[N.scan_index(1,0,(0,)*5)].dest
    assert 6<start<=q
    x=tuple(rows[N.scan_index(s,0,(0,)*5)].dest==q for s in range(start,q))
    return x,start-6

def history(p,F):
    q,rows=p; M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q:
        M.step();H.append(Q.snap(M))
    assert M.s==q
    return H

def parity_cnf(x,pad):
    clauses=[[(i,b)] for i,b in enumerate(x)]
    vals=list(x); cur=0
    for j in range(1,len(x)):
        k=len(vals)
        for a,b in itertools.product((False,True),repeat=2):
            clauses.append([(cur,not a),(j,not b),(k,a!=b)])
        vals.append(vals[cur]!=vals[j]);cur=k
    clauses.append([(cur,True)])
    clauses += [[(0,True),(0,False)]]*pad
    return N.encode_formula(clauses),tuple(vals)

pass1=pass2=fail2=0; maxT=0; totaltrace=0
for n in range(1,4):
    for x in itertools.product((False,True),repeat=n):
        E,p=rowtable(x,n);y,m=decode(p);assert (y,m)==(x,n)
        first=N.encode_formula([[(0,True)]])
        d=10*(m+1);w=(True,);H1=history(p,first);T=len(H1)-1;assert T>=2**m
        z1=Q.build(E,first,H1,d,w)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*d),Q.mark(w),z1,p)
        pass1+=1
        # Fixed second source consumes the actual recorded time, not fabricated future history.
        second,assignment=parity_cnf(y,z1.t//4)
        H2=history(p,second);assert len(H2)==len(H1)
        z2=Q.build(E,second,H2,d,assignment)
        got=Q.check_q(E,Q.mark(second),Q.mark([1]*d),Q.mark(()),z2,p)
        truth=sum(x)%2==1
        assert got==truth and N.raw_verify(second,assignment)==truth
        # Exhaust all assignments on toy matrix independently.
        assert any(N.raw_verify(second,a) for a in itertools.product((False,True),repeat=len(assignment)))==truth
        pass2+=got;fail2+=not got;maxT=max(maxT,T);totaltrace+=len(z1.trace)+len(z2.trace)
print('same-code two-round fixtures',pass1,'first Q passes',pass1,'second Q passes',pass2,'second Q rejects',fail2)
print('maximum actual delay',maxT,'total physical trace bits',totaltrace,'exact decoded unreachable payloads',pass1)
