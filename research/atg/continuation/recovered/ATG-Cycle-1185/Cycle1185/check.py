from itertools import product
from random import Random

checks=0
def verify_all(c,nxt,start):
    global checks
    memo=set()
    def visit(lo,hi,w,failed):
        global checks
        key=lo,hi,w,failed
        if key in memo:return
        memo.add(key)
        assert lo<hi and c[w]<=hi
        assert (lo==0 and not failed) or (failed and lo>0)
        checks+=1
        if hi==lo+1:
            if c[nxt[w]]<c[w]:
                assert failed and lo>0 and c[nxt[w]]<=lo
            else:
                assert c[w]<=c[nxt[w]]
            checks+=1
            return
        b=(lo+hi)//2
        assert 2*(hi-b-1)<=hi-lo-1 and 2*(b-lo-1)<=hi-lo-1
        # Oracle can return no/invalid assignment for every query,
        # even when a satisfying threshold witness exists.
        visit(b,hi,w,True)
        for v,cv in enumerate(c):
            if cv<=b:
                visit(lo,b,v,failed)
    visit(0,c[start],start,False)

# Exhaustively enumerate small cost tables, successors and starts.
for n in range(1,5):
    for c in product(range(1,5),repeat=n):
        for nxt in product(range(n),repeat=n):
            verify_all(c,nxt,0)

r=Random(1185)
for _ in range(1200):
    n=r.randrange(1,20)
    c=[r.randrange(1,1<<r.randrange(1,11)) for _ in range(n)]
    nxt=[r.randrange(n) for _ in range(n)]
    # test one adversarial random transcript, plus elapsed query bound
    lo,hi,w=0,c[0],0; failed=False; count=0; limit=(hi-1).bit_length()
    while lo+1<hi:
        b=(lo+hi)//2; options=[None]+[v for v in range(n) if c[v]<=b]
        v=r.choice(options); old=hi-lo-1
        if v is None:lo=b;failed=True
        else:hi=b;w=v
        assert 2*(hi-lo-1)<=old;count+=1;checks+=1
    assert count<=limit
    assert c[w]<=c[nxt[w]] or (failed and c[nxt[w]]<=lo)
    checks+=2
print(f"{checks:,} finite adversarial transcript controls passed")
