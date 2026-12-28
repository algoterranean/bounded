from itertools import product, combinations
# Finite analogue of a promised hitting list. Verify every condition dense
# enough that it cannot avoid the list for all small domains.
hits=0
for n in range(1,4):
    domain=range(1<<n)
    for listmask in range(1<<(1<<n)):
        L={x for x in domain if (listmask>>x)&1}
        threshold=(1<<n)-len(L)+1
        for acc in range(1<<(1<<n)):
            A={x for x in domain if (acc>>x)&1}
            if len(A)>=threshold:
                assert A & L
                hits+=1
# Union avoidance for finite collections of designated bad masks whose
# total cardinality is less than domain width.
avoid=0
for m in range(1,7):
    subsets=[set(i for i in range(m) if (bits>>i)&1) for bits in range(1<<m)]
    for A in subsets:
        for B in subsets:
            if len(A)+len(B)<m:
                assert set(range(m))-(A|B);avoid+=1
# Finite distributive chain with prime bottom; insert one new least positive
# below all old positives, preserving all old order relations. Meet with
# the new degree is a strict nonzero split of every old positive.
order=split=0
for m in range(2,80):
    embed=lambda x:0 if x==0 else x+1
    for a in range(m):
        for b in range(m):
            assert (a<=b)==(embed(a)<=embed(b))
            assert embed(min(a,b))==min(embed(a),embed(b))
            assert embed(max(a,b))==max(embed(a),embed(b))
            order+=1
        if a:
            assert 0<min(embed(a),1)<embed(a);split+=1
print('finite dense-hitting implications',hits,'finite union-avoidance controls',avoid)
print('old order/lattice comparisons',order,'strict positive splits',split)
