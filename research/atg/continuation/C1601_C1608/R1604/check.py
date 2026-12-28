from itertools import product,combinations
# Finite powerset distributive lattices. Ideals are lower intervals under OR join.
checks=0
for m in range(1,5):
    top=(1<<m)-1; L=range(top+1)
    for k in range(1,min(4,len(L))+1):
        for N in combinations(L,k):
            meet=top
            for x in N:meet &= x
            if meet==0:continue
            choices=[i for i in L if meet & ~i]
            maximal=[i for i in choices if all(not(i & ~j==0 and i!=j) for j in choices)]
            assert maximal
            for i in maximal:
                for g in L:
                    if g & ~i:assert meet & ~(i|g)==0
                    else:assert g & ~i==0
                    checks+=1
arith=0
for n in (16,32,64,128,256):
    smash=2**(n.bit_length()**2)
    for k in range(1,n.bit_length()+1):assert n**k<=smash;arith+=1
print('protected family relative maximality',checks,'numeric domination',arith)
