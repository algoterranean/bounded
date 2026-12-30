# Audited route implication graph. Edge direction: premise entails target premise.
# This checks transitive closure only, not mathematical proofs of each edge.
edges={(2,1),(3,7),(4,3),(4,5),(5,7),(9,2),(9,7),(10,2),(10,7),(11,9),(12,3),(13,3),(14,8)}
inc={(4,9),(4,11),(4,14),(5,9),(5,11),(5,14),(12,13),(12,14)}
reach={(i,i) for i in range(1,15)}|edges
for k in range(1,15):
    for i in range(1,15):
        for j in range(1,15):
            if (i,k) in reach and (k,j) in reach:reach.add((i,j))
# No claimed pair of assumptions entails two mutually incomparable worlds.
for i in range(1,15):
    for a,b in inc:
        assert not ((i,a) in reach and (i,b) in reach)
# Check inherited contradictions include no self; close incompatibilities.
incomp={(a,b) for a,b in inc}|{(b,a) for a,b in inc}
for i in range(1,15):
    for j in range(1,15):
        if any((i,a) in reach and (j,b) in reach for a,b in incomp.copy()):
            incomp.add((i,j))
assert all((i,i) not in incomp for i in range(1,15))
hubs={i for i in range(1,15) if not any((i,j) in reach and i!=j for j in range(1,15))}
print('Hubs',sorted(hubs))
print('Implication matrix (I=known implication, X=incompatible, .=unclassified):')
print('      '+' '.join(f'{i:>2}' for i in range(1,15)))
for i in range(1,15):
    print(f'B{i:<2}   '+' '.join(f'{("I" if (i,j) in reach else "X" if (i,j) in incomp else "."):>2}' for j in range(1,15)))
print('Known nontrivial implications',len(reach)-14,'incompatible unordered pairs',len(incomp)//2)
