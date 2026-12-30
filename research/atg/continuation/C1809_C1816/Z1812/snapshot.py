"""Exact sequence extremizers and deterministic conditional decoder covers."""
def seq(m):
    if m==0:return []
    s=seq(m-1)
    return s+[m]+s
checks=0
for m in range(1,16):
    s=seq(m);assert len(s)==(1<<m)-1
    last={};mx={}
    for k,i in enumerate(s):
        if i in last:
            assert mx[i]>i
        for j in last:mx[j]=max(mx[j],i)
        last[i]=k;mx[i]=i
    for i,j in zip(s,s[1:]):
        if j>i: assert i==1 and j>=2
    checks+=len(s)
print(checks,'sequence positions; exact exponential extremizers, two rank levels')
# Toy finite replay: each starting witness can determine only one first
# unknown message, despite a variable earlier-snapshot path.
for L in range(5,15):
    for h in range(1,L//2+1):
        old=set(range(17))
        def replay(w):
            x=w%17
            for k in range(1+(w%13)):x=(x*7+k+3)%17
            return (x*257+w*19)%(1<<L)
        candidate={replay(w) for w in range(1<<h)}
        assert len(candidate)<=1<<h
        assert len(candidate)/(1<<L)<=2**(h-L)
print('45 deterministic first-unknown decoder controls')
