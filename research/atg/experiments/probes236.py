from itertools import product
from math import ceil
checks=0
for h in range(1,4):
    words=[''.join(x) for l in range(h+1) for x in product('01',repeat=l)]
    B=len(words); C=sum(2**l for l in range(1,h))
    slots=ceil(B**3/9)+2*ceil(B**3/3)+ceil(C/9)
    assert B**3 <= 9*ceil(B**3/9)
    assert B**3 <= 3*ceil(B**3/3)
    # Exact acceptance allows matching output even when it differs from original;
    # verify the clock separately for each chosen word/tail.
    for p,z,avail in product(('', '0','1'),words,range(1,h+3)):
        circuit=[p] + (list(z) if z else [''])
        assert ''.join(circuit)==p+z
        assert (len(circuit)<=avail)==(1+max(1,len(z))<=avail)
        checks+=1
    assert slots >= 1
for n in range(5):
    for bits in product('01',repeat=n):
        tape=('<',)+bits+('>',)
        for i in range(len(tape)):
            for delta in [-1,0,1]:
                j=max(0,min(i+delta,len(tape)-1))
                assert tape[j] in '<01>'
                if delta==-1: assert tape[j] != '>'
                if delta==1: assert tape[j] != '<'
                checks+=1
for cells in product(range(3),repeat=4):
    for i,x,d in product(range(3),range(3),[-1,0,1]):
        after=list(cells); after[i]=x; j=max(0,i+d)
        assert after[j] == (x if j==i else cells[j])
        checks+=1
print('E236',checks)
