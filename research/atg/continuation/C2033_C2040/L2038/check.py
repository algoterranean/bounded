from random import Random
rng=Random(2038)
R={}
S={}
deps={}
reads=[]
def rbit(a):
    if a not in R:R[a]=rng.randrange(2)
    return R[a]
def sbit(a):return S.get(a,0)
def address(n,i,typ,j,L):return (n,i,typ,j,L)
def gen(n,i,B,earlier):
    # Genuine finite diagnostic oracle relation with 3-bit assignment.
    # Earlier sign field may be read, current/future fields cannot be.
    inputs=[('R',n,i,j,B-1) for j in range(8)]
    ans=[rbit(a) for a in inputs]
    if earlier:
        key=earlier[-1];assert key[-1]<B
        reads.append((key,sbit(key)))
        if sbit(key): ans=[v^1 for v in ans]
    return ans
stages=records=checks=0
for j,n in enumerate((10,1000,100000,10000000),1):
    earlier=[]
    for i in range(1,j+1):
        B=n*(i+1)**2; L=B**2
        # earlier sign readability in this diagnostic chosen explicitly:
        # prior field may be long, so only genuinely available ones.
        avail=[a for a in earlier if a[-1]<B]
        rel=gen(n,i,B,avail)
        seen=next((w for w,v in enumerate(rel) if v),None)
        sign=address(n,i,'s',0,L)
        assert sign not in S
        S[sign]=int(seen is not None);deps[sign]=B
        if seen is not None:
            for k in range(3):
                field=address(n,i,'w',k,L)
                S[field]=(seen>>k)&1;deps[field]=B
            recovered=sum(sbit(address(n,i,'w',k,L))<<k for k in range(3))
            assert rel[recovered]==1;records+=1
        assert all(sbit(a)==v for a,v in reads)
        assert all(v<k[-1] for k,v in deps.items())
        earlier.append(sign);checks+=1
    stages+=1
print(f'{stages} finite delayed stages; {checks} exact sign classifications; {records} separately retrieved valid witnesses; {len(deps)} field dependency checks')
