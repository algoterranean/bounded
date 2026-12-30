"""Finite controls for exact common-prefix simulation and descriptor size.
No oracle language lower bound or full protected model mechanized.
"""
from itertools import product
from random import Random
r=Random(1701)
# Program opcode + binary dense IDs, all arity fixed. Bound applies to
# canonical definition list without arbitrary literals.
for q in range(1,101):
    width=max(1,q.bit_length())
    defs=[f'{j%4:02b}'+format(max(0,j-1),f'0{width}b')*2 for j in range(q)]
    assert len(''.join(defs))==q*(2+2*width)
    root=format(q-1,'b')
    assert int(root,2)==q-1

# Fixed sequential transition interpreter's arbitrary read/guess/left/right
# finite trajectories see only the common first T+1 symbols.
checks=0
for T in range(1,9):
    for _ in range(40):
        p=[r.randrange(2) for _ in range(3*T+1)]
        pre=p[:T+1];alt=pre+[1-x for x in p[T+1:]]
        for choices in product((0,1),repeat=T):
            def run(tape):
                h=0;s=0;obs=[]
                for b in choices:
                    a=tape[h];obs.append(a);s=(s+2*a+b)%7
                    h=max(0,h+(-1 if (a^b)==0 else 1))
                return h,s,obs
            assert run(p)==run(pre)==run(alt);checks+=1

# One random-address table can distinguish arbitrary finite inputs at length n.
# This is a data fixture, not an efficient SAT algorithm.
random_reads=0
for n in range(1,10):
    table=[r.randrange(2) for _ in range(2**(n+1))]
    for b in product('01',repeat=n):
        i=int('1'+''.join(b),2)
        assert 2**n<=i<2**(n+1) and len(bin(i)[2:])==n+1
        assert table[i] in (0,1)
        random_reads+=1
print(f'100 dense descriptor checks; {checks} common-prefix trajectories; {random_reads} random-access indices')
