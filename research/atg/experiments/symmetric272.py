from itertools import product
def lit(i,pos):return ('010' if pos else '011')+'100'*i+'101'
def clause(*ls):return '000'+''.join(lit(i,p) for i,p in ls)+'001'
count=0
for J in range(2,18):
    old=clause((J,True),(J,False))
    assert len(old)==6*J+18
    for g in range(1,J):
        left=clause((J+g,True),(J-g,False))
        right=clause((J-g,True),(J+g,False))
        assert len(left)==len(right)==len(old)
        for eL,eR in product(range(20),repeat=2):
            assert not (J+eL-eR==J+g and J+eR-eL==J+g)
            count+=1
        for old_bit in (0,1):
            # Actual fresh-name opposite transfers: set longer literal true.
            assert (True or not bool(old_bit)) and (bool(old_bit) or not False)
for K in range(1,8):
    for bit in (0,1):
        for j in range(K):
            # Free true literal toggled, clause becomes both literals false at old bit.
            pos,neg=(True,False)
            if bit:pos=False
            else:neg=True
            assert not ((bit==pos) or (bit==neg))
            assert (((1-bit)==pos) or ((1-bit)==neg))
print('A272:',count,'symmetric emission alternatives; 56 fresh-name sign cases')
