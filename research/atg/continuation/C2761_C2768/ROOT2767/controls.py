from itertools import product
n=0
for v in range(40):
 for c in range(1,8):
  for f in range(v+1):
   assert 2**(c*(f+1)) <= (f+2)**(c*(v+2)+1)
   n+=1
print(n,'exact exhaustive clock comparisons')
n=0
for h in range(8,17):
 m=1<<h
 for j in range(1,17):
  max_bits=m**j
  assert max_bits.bit_length()==h*j+1<m
  for bits in (1,max_bits//2,max_bits):
   assert bits.bit_length()<=h*j+1<m
   n+=1
print(n,'exact finite full-cut length bounds')
n=0
for v in range(1,1024):
 k=v.bit_length();paid_bits=1<<(k-1)
 # an actual marker chosen only as finite diagnostic; desired exponent word
 # is a single 1 at index v on a doubled carrier.
 beta=1<<(paid_bits-1)
 assert beta.bit_length().bit_length()==k and v<2*beta.bit_length()
 y=1<<v; assert y.bit_count()==1 and y.bit_length()==v+1<=2*beta.bit_length()
 n+=1
print(n,'finite one-hot exponentiation from doubled paid carrier')
