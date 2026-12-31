import rank_codec as C
from itertools import product
from random import Random
rng=Random(3231);checks=[0,0,0,0,0]
for f in [0b11,0b111,0b1011]:
 e=f.bit_length()-1;q=1<<e
 for d in [(1,1,1),(1,2,2),(2,2,1),(2,2,2)]:
  a,b,c=d; r=a*b
  for _ in range(12):
   T=tuple(rng.randrange(q)for _ in range(a*b*c));W=C.canonical(T,d)
   for k in [r,r+3,1<<500]:
    F=C.inputword(T,d,k,e,True);w=C.witnessword(W,r,e,True)
    assert C.verify(F,w,f,True)
    assert C.parse_input(F,e,True)==(T,d,k)
    assert C.verify(C.to_unary(F,e),C.bin_to_clamped(F,w,f),f,False)
    assert C.verify(F,C.clamped_to_bin(F,C.bin_to_clamped(F,w,f),f),f,True)
    checks[0]+=1
   for k in [r,r+2]:
    F=C.inputword(T,d,k,e,False);w=C.witnessword(W+(0,)*(sum(d)*(k-r)),k,e,False)
    assert C.verify(F,w,f,False)
    wb=C.unary_to_bin_w(F,w,f)
    assert C.verify(C.to_binary(F,e),wb,f,True)
    assert C.verify(F,C.bin_to_original_unary(F,wb,f),f,False)
    checks[1]+=1
  # actual all candidate coefficients at small paid k=1, scalar
  for k in [0,1]:
   for v in range(q):
    T=(v,);base=(1,1,1)
    F=C.inputword(T,base,k,e,False);Fb=C.to_binary(F,e)
    for w0 in product(range(q),repeat=3*k):
     w=C.witnessword(w0,k,e,False);wb=C.witnessword(w0,k,e,True)
     p=C.verify(F,w,f,False);p2=C.verify(Fb,wb,f,True)
     assert p==p2
     if p:
      assert C.verify(Fb,C.unary_to_bin_w(F,w,f),f,True)
      assert C.verify(F,C.bin_to_original_unary(F,wb,f),f,False)
     else:assert C.unary_to_bin_w(F,w,f)==()
     checks[2]+=1
 # malformed raw and forged huge rank count
 for invalid in [(),(0,),(1,),C.mark(C.frame([C.nb(1<<500),C.nb(1),C.nb(1),C.nb(0),(0,)*e]))]:
  assert C.parse_input(invalid,e,True) is None
  F=C.to_unary(invalid,e)
  assert not C.verify(F,C.mark(()),f,False)
  checks[3]+=1
 F=C.inputword((0,),(1,1,1),1<<500,e,True)
 forged=C.mark(C.frame([C.nb(1<<499),()]))
 assert not C.verify(F,forged,f,True)
 checks[4]+=1
print('binary/clamped round trips, unary/binary round trips, scalar witness checks, malformed guard controls, huge forged count rejects',checks)
