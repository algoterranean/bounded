from sparse_compiler import *
from random import Random
rng=Random(26581);tests=0
for _ in range(100):
    a=unary(rng.randrange(100)).add(short(rng.randrange(100)))
    b=unary(rng.randrange(100)).add(short(rng.randrange(100)))
    y=a.mul(b).add(a.mul(a)).add(short(1))
    s=rng.randrange(250);z=msp_expr(y,s)
    assert z.value()==(a.value()*b.value()+a.value()**2+1)>>s
    assert len_expr(z).value()==z.value().bit_length()
    assert smash_expr(a,b).value()==1<<(a.value().bit_length()*b.value().bit_length())
    tests+=3
print('sparse formed operations',tests)
