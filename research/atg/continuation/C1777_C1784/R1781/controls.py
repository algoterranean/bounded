from itertools import product
# Numerical transfer checks for fixed-degree paid record upper bounds.
# Each triple is a finite analogue of actual fixed polynomial construction bounds.
checks=0
for B,a,d,A in product(range(2,18), range(1,5), range(1,7), [1,2,7,17]):
    z=B**d
    K=a*d+(A*3**a-1).bit_length()+2
    assert A*(B+z+2)**a<=B**K
    checks+=1
# Padding and projection: fixed k, b, c, coefficients absorbed in constant d.
for B,b,c,k,C,C2 in product([2,3,5,17],range(1,4),range(1,4),range(1,5),[1,3],[1,7]):
    H=C*B**b; H0=B**b
    b0=b+(C-1).bit_length()
    d=c*k*b0+(C2*5**c-1).bit_length()+2
    pi=H**k
    assert H<=B**b0
    assert C2*(H+pi+H0+2)**c<=B**d
    checks+=1
# Finite toy KPT prefix certificate check: valid prefix and universal disjunction
# imply no counterresponse at the terminal stage. Exhaust all finite truth tables
# for a two-round learner with binary teacher replies.
for bits in product([False,True], repeat=6):
    first=bits[:2]; second=[bits[2:4],bits[4:6]]
    if all(not(first[a] and second[a][b]) for a,b in product(range(2),repeat=2)):
        for a in range(2):
            if first[a]:
                assert not any(second[a]); checks+=1
print('passed',checks,'paid-width, padding projection and terminal-prefix controls')
