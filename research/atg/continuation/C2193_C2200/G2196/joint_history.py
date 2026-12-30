"""Both matrix coordinates come from ONE genuine standard passing Q packet:
row from fixed terminal tape, column from arbitrary actual satisfying witness.
Only one physical trace per row replayed; reuse is exactly old Q's YES branch."""
from actual_history import *
from dataclasses import replace
import sys
sys.path.insert(0,str(base/'C1505_C1512/A1510'))
import closure2sat as raw
# Reuse actual conservative canonical normalizer without running prior suite.
p=base/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize']
def positive(n):
    C=tuple(sorted(((0,1),(i,b)) for i in range(1,n+1) for b in (0,1)))
    F=N.encode_formula(C)
    assert tuple(raw.unmark(normalize(raw.mark(F),count=False)[0]))==F
    return F
def witness(n,j):
    return (1,)+tuple((j>>i)&1 for i in range(n))
def run_row(F,n,i,long):
    E,q=compile_counter(n,i,long);parsed=N.parse(E,5);assert parsed is not None
    M=N.Machine(F,5,q,lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    d=2*n+5 if long else 1
    while M.s<q:M.step();hist.append(Q.snap(M))
    assert M.s==q
    r=Q.build(E,F,hist,d,witness(n,0))
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)*d),bytearray(),r,parsed)
    return E,r

def packet_label(E,r):
    n,i=read_label(E,r)
    w=Q.unmark(r.assignment)
    assert len(w)==n+1 and w[0]==1
    j=sum(b<<k for k,b in enumerate(w[1:]))
    return n,i,j
def joint_entry(E,r,B):
    n,i,j=packet_label(E,r);L=n+4
    if i//B!=j//B:return Fraction(0)
    x=L*((i%B)-(j%B))-1
    return Fraction(1<<x) if x>=0 else Fraction(1,1<<(-x))
def make_matrix(F,n,records,B):
    N0=1<<n;A=[]
    full=0;reuse=0
    for i,(E,r) in enumerate(records):
        row=[]
        for j in range(N0):
            z=replace(r,assignment=Q.mark(witness(n,j)))
            # Actual old Q acceptance: complete trace/clock already
            # independently verified for these exact same E,F,d/r fields.
            # YES record acceptance depends only on this genuine assignment
            # and ignored submitted challenge. No hypothetical witness.
            assert r.yes and z.trace is r.trace and z.clock is r.clock
            assert N.raw_verify(F,Q.unmark(z.assignment))
            if n<=2:
                assert Q.check_q(E,Q.mark(F),Q.mark((1,)*r.d),bytearray(),z);full+=1
            else:reuse+=1
            assert packet_label(E,z)==(n,i,j)
            row.append(joint_entry(E,z,B))
        A.append(row)
    h=(n+4)*(B-1)
    assert all(nearest_gap(A[i][j],Fraction(int(i==j),2))<=Fraction(1,16*N0)
        for i in range(N0) for j in range(N0))
    r=rank(A);assert r==(N0+B-1)//B
    assert 4**N0 <= ((1<<h)*(16*N0))**r
    return r,h,full,reuse

if __name__=='__main__':
  for n in range(1,5):
    F=positive(n);N0=1<<n
    # Two genuinely passing native history families, each a single
    # fixed positive canonical input for every row and every column.
    long=[run_row(F,n,i,True) for i in range(N0)]
    short=[run_row(F,n,i,False) for i in range(N0)]
    print('joint n',n,'canonical raw bits',len(F),'N',N0,
      'long elapsed',long[0][1].t,'short elapsed',short[0][1].t,
      'long (rank,h,full pair Q,verified trace reuse)',make_matrix(F,n,long,N0),
      'short block',min(n,N0),'(rank,h,full pair Q,verified trace reuse)',make_matrix(F,n,short,min(n,N0)),flush=True)
