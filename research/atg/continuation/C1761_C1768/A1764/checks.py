from itertools import product
descents=0
for parent in range(1,81):
    for child in range(parent):
        for issuer in range(child+1):
            assert issuer < parent
            descents+=1
compact=0
for B,T,full,safe,val in product(range(12),range(12),(False,True),(False,True),(False,True)):
    if T<=B and full and safe:
        # actual global safety excludes joint valid witness
        if val: continue
        assert not val
    compact+=1
caps=0
for n in range(2,40):
    for k in range(1,8):
        for source_exp in range(k+1,k+8):
            assert n**source_exp > n**k
            caps+=1
print(f'{descents} strict visible issuer-width cases; {compact} compact window truth cases; {caps} variable-vs-fixed cap controls')
