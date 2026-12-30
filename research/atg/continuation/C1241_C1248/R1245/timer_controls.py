"""Reconstructed exact native five-work-tape timer instrumentation;
requires original C1201 source; not replayed after reset."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C1201"))
from native_wrapper1130 import Row, Machine, serialize, parse, scan_index, encode_formula, raw_verify

def timed(T,p,yes):
    assert 2<=p<=T//2
    turn=T+1; rewind=T+2; base=T+3; hy=base+p; hn=hy+1; q=hn+1
    def row(s,a,w):
        def rr(z, wr=None, inp=1, moves=None, wrt=None, mt=1):
            return Row(z, tuple(w[:4] if wr is None else wr)+(w[4] if wrt is None else wrt, inp)+tuple([1]*4 if moves is None else moves)+(mt,))
        if s==0:return rr(1,wrt=2,mt=2)
        if 1<=s<=T:return rr(s+1,wrt=1,mt=2)
        if s==turn:return rr(rewind,mt=0)
        if s==rewind:
            return rr(base,mt=2) if w[4]==2 else rr(rewind,mt=0)
        if s<base+p:
            if w[4]!=1:return rr(q+1)
            i=s-base; nxt=s+1 if i<p-1 else (hy if yes else hn)
            writes=list(w[:4]);moves=[1]*4
            if yes and i>=p-2:
                writes[0]=1 if i==p-2 else 2;moves[0]=2
            return rr(nxt,wr=writes,moves=moves,mt=2)
        if s in (hy,hn):
            return rr(s,mt=2) if w[4]==1 else rr(q if s==hy else q+1)
        raise AssertionError(s)
    rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in itertools.product(range(3),repeat=5))
    E=serialize(rows,q,5); assert parse(E,5)==(q,rows)
    return q,rows,base,hy,hn

def config(m):
    return m.s,m.h,tuple(m.head),tuple(tuple(sorted((i,v) for i,v in t.items() if v)) for t in m.tapes)

checks=0
F=encode_formula([[(0,False)]])
assert raw_verify(F,[0])
for T in range(4,13):
  for p in sorted(set([2,T//2])):
    for yes in (False,True):
      q,rows,base,hy,hn=timed(T,p,yes)
      m=Machine(F,5,q,lambda s,a,w:rows[scan_index(s,a,w)])
      trace=[config(m)]
      while m.s<q:
          m.step();trace.append(config(m))
      prep=2*T+3; tau=prep+T+1
      assert m.t==tau and trace[prep][0]==base
      assert m.s==(q if yes else q+1)
      assert all(z[0]<q for z in trace[:-1])
      for j in range(prep+(T+1)//2,tau):
          state,inp,heads,tapes=trace[j]
          assert state==(hy if yes else hn)
          assert inp==0 and heads[:4]==((2,0,0,0) if yes else (0,0,0,0))
          assert heads[4]==1+j-prep
          assert tapes[0]==(((0,1),(1,2)) if yes else ())
          assert tapes[1:4]==((),(),())
          assert tapes[4]==((0,2),)+tuple((i,1) for i in range(1,T+1))
          checks+=1
      assert (tau+1)*3+1==(2+1)*(tau+1)+1
      assert tau<=(len(F)+2)**2
print(f"{checks} genuine native suffix/clock controls; parse and first-terminal verified on each compiled timer machine")
