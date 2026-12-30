from itertools import product
rank=lambda width,special:2*width+special
ordinary=extra=0
for width in range(1,129):
    for child in range(width):
        for special in (0,1):
            assert rank(child,special)<rank(width,0)
            ordinary+=1
    for child in range(width+1):
        assert rank(child,0)<rank(width,1)
        extra+=1
priority=0
for M in range(1,25):
    for i in range(1,M):
        for j in range(i):
            assert (M+1)*7+j < (M+1)*7+i
            priority+=1
logic=0
for window,val,cert in product((False,True),repeat=3):
    if window and not val and not cert:
        assert not ((not window) or val or cert)
    logic+=1
print(f'{ordinary} ordinary descending cases; {extra} extra-to-ordinary ties/descents; {priority} extra priority cases; {logic} readout truth assignments')
