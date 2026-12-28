from itertools import product
# Complete theories represented by finite atoms; every nonempty atom subset is a basic open.
checks=0
for m in range(1,5):
    U=(1<<m)-1;L=range(U+1)
    for legal,c1,c2 in product(L,repeat=3):
        O=(U^legal)|c1|c2;D=U^O
        for theta in L[1:]:
            isolating=(theta & ~D)==0
            extendible=bool(theta&O)
            assert isolating==(not extendible);checks+=1
# Explicit phase patterns. Infinity means no accepted certificate in catalogue.
patterns=[(2,3,None),(2,4,None),(2,5,None),(2,6,None),(2,7,None)]
assert len({x[0] for x in patterns})==1 and all(x[-1] is None for x in patterns)
for b,x in zip(range(2,7),patterns):
    assert b<x[1];assert all(k<x[1] for k in range(1,b+1))
# Actual logical trace rejection condition for first b slots: no earlier accepted row permitted.
traces=0
for i in range(1,9):
    for seq in product((False,True),repeat=i):
        first=next((j+1 for j,x in enumerate(seq) if x),None)
        for b in range(0,i+1):
            trace=not any(seq[:b]);assert trace==(first is None or b<first);traces+=1
print('finite Stone checks',checks,'fixed preceding phase patterns',len(patterns),'trace prefix controls',traces)
