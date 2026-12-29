"""Actual next canonical query key encoding explicit dyadic numerator and
denominator from one genuine prior packet. A finite prefix, not winning W."""
from joint_history import *
def bits_of(x):return tuple(int(c) for c in bin(x)[2:])
def key_of(a):
    u,v=bits_of(a.numerator),bits_of(a.denominator)
    payload=(1,)*len(u)+(0,)+u+v
    # Each bit uses its own forced literal plus two-polarity free guard.
    # Greatest guard is non-total on its fixed-bit predecessor, so the
    # actual conservative normalizer stops and retains canonical key.
    C=tuple(sorted(((2*i,b),(2*i+1,s)) for i,b in enumerate(payload) for s in (0,1)))
    F=N.encode_formula(C);w=tuple(x for b in payload for x in (b,0))
    assert N.raw_verify(F,w)
    assert tuple(raw.unmark(normalize(raw.mark(F),count=False)[0]))==F
    return F,w

def nextQ(E,r,B):
    a=joint_entry(E,r,B);F,w=key_of(a)
    parsed=N.parse(E,5)
    M=N.Machine(F,5,parsed[0],lambda s,a,w:parsed[1][N.scan_index(s,a,w)])
    hist=[Q.snap(M)]
    while M.s<parsed[0]:M.step();hist.append(Q.snap(M))
    assert M.s==parsed[0] and M.t==r.t
    c=Q.build(E,F,hist,r.d,w)
    assert Q.check_q(E,Q.mark(F),Q.mark((1,)*r.d),bytearray(),c,parsed)
    return a,F,c

if __name__=='__main__':
    seen={};cnt=steps=packed=0
    for n in (1,2):
      F=positive(n);N0=1<<n
      # Short-record observer, fixed external elapsed degree1, same
      # candidate and degree for each possible prior separate witness.
      for i in range(N0):
        E,r=run_row(F,n,i,False)
        for j in range(N0):
          z=replace(r,assignment=Q.mark(witness(n,j)))
          assert Q.check_q(E,Q.mark(F),Q.mark((1,)*z.d),bytearray(),z)
          a,K,c=nextQ(E,z,min(n,N0))
          if a in seen:assert seen[a]==K
          else:assert K not in seen.values();seen[a]=K
          cnt+=1;steps+=z.t+c.t;packed+=len(z.trace)+len(c.trace)
    print('actual complete two-query passing prefixes',cnt,'distinct rational-key pairs',len(seen),'physical steps',steps,'actual packed trace bits',packed)
