from guarded import *
from random import Random
rng=Random(2706)
witnesses=0;vals=0;physical_count=0;tamper=0;free=0
for case in range(12):
    m=3+case%3
    clauses=[(m,-m)]
    for _ in range(2+case%6):
        row=rng.sample(range(1,m+1),rng.randrange(1,min(3,m)+1))
        clauses.append(tuple(x if rng.randrange(2) else -x for x in row))
    if case%5==0:clauses.extend([(1,),(-1,)])
    N=32;G=N*N;w=(N+G).bit_length();M=N*G
    for a in range(1<<m):
        bits=[bool((a>>j)&1) for j in range(m)]
        val=actual_witness(clauses,bits)
        assert val==all(any(bits[abs(x)-1]==(x>0) for x in row) for row in clauses)
        vals+=1
        c=build(N,clauses,bits,G)
        assert decode(N,G,c,m)==bits and guard(N,G,clauses,c)
        assert c.bit_length()<=2*w*G<M
        assert receipt(N,G,clauses,c)==val
        witnesses+=val
        for j in [0,1,N-1,M-1,rng.randrange(M)]:
            assert physical(N,G,c,j)==(not val)
            physical_count+=1
        # Flip only second field of a selector; decoded bit unchanged
        # but guard rejects noncanonical selector pair.
        bad=c^(1<<(w*(2*3+1)))
        assert not guard(N,G,clauses,bad)
        assert not guard(N,G,clauses,c^(1<<(2*w*G)))
        # Change actual validator output gate parent.
        assert not guard(N,G,clauses,c^(1<<(2*w*(G-1))))
        tamper+=3
    # Unguarded target has a completely unrelated easy preimage.
    d=DAG(N);z,o=d.consts();out=d.band(z,o);e=pad(d,out,G)
    assert not guard(N,G,clauses,e)
    assert all(physical(N,G,e,j)==0 for j in [0,1,M-1]);free+=1;physical_count+=3
print('actual native Val comparisons',vals,'guarded success witnesses',witnesses,
      'physical prefix samples',physical_count,'tamper rejects',tamper,'unguarded zero witnesses',free,flush=True)
