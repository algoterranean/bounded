from itertools import product
# Padded compact program and unary generator indices; toy deterministic oracle outputs
def enc(machine,n,j,c):
    core=f"{machine:03b}|{n:b}|{j:b}|"
    N=c*(n.bit_length()+1)
    assert len(core)<=N
    return core+'0'*(N-len(core))
checks=0
for a in range(3,10):
    n=2**a; hi=20*a
    for M,c in [(0,5),(1,7),(2,9)]:
        for j in (0,n//2,n-1):
            q=enc(M,n,j,c)
            assert a<=len(q)<=hi
            assert int(q.split('|')[1],2)==n and int(q.split('|')[2],2)==j
            checks+=1
# exact earliest matching generator semantics, all preceding wrong keys ignored;
# each toy bit solver has correct truth of its generated Boolean witness table.
tables=[tuple(product([0,1],repeat=w)) for w in (0,1,2)]
forms=[tuple(vals) for w in range(1,4) for vals in product([False,True],repeat=w)]
runs=0
for gs in product(forms[:5],repeat=3):
 for target in set(gs):
    found=next(i for i,g in enumerate(gs) if g==target)
    ans=next((j for j,ok in enumerate(gs[found]) if ok),None)
    assert (ans is not None)==any(target)
    if ans is not None: assert target[ans]
    runs+=1
print("compact padded output-bit controls",checks,"first matching generator controls",runs)
