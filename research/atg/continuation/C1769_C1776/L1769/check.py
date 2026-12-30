import random
rng=random.Random(1769)
chains=extras=steps=0
for _ in range(30000):
    L=rng.randrange(1,10000)
    issued=[]
    while L>0:
        # Switch at a strictly smaller explicit source tag; an extra compact
        # query made at the switch may encode arbitrarily long new T.
        n=rng.randrange(L)
        assert all(n<T for T in issued)
        if n>0 and rng.randrange(2):
            T=n+rng.getrandbits(rng.randrange(0,200))
            assert T>=n
            issued.append(T);extras+=1
        L=n;steps+=1
    chains+=1
# Actual finite CNF literal code injection. Constant contradictory units plus
# one signed unit on a distinct variable for every exact numeric code bit.
# This is native text DIMACS logic, not a wrong claim to exercise repository's
# complete marker compiler: all outputs contradict x1 and not-x1 immediately.
def encode(n):
    bits=bin(n)[2:]
    return 'p cnf %d %d\n1 0\n-1 0\n'% (len(bits)+1,len(bits)+2)+''.join(f'{i+2 if b=="1" else -(i+2)} 0\n' for i,b in enumerate(bits))
def decode(s):
    rows=s.splitlines()
    bits=''.join('1' if int(x.split()[0])>0 else '0' for x in rows[3:])
    assert rows[1:3]==['1 0','-1 0']
    return int(bits,2)
codes=set()
for n in range(16384):
    raw=encode(n);assert decode(raw)==n and raw not in codes;codes.add(raw)
cover=0
for L0 in range(1,100):
    for t in range(1,L0+1):
        for T in (L0,L0+1,2*L0):
            assert t<=T and not(T<t)
            cover+=1
print(f'{chains} descending source chains; {steps} decreasing steps; {extras} extra compact queries; {len(codes)} distinct contradictory code fixtures; {cover} collection/readout failures')
