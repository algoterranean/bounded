import random, math
r=random.Random(1133)
checks=0
g=lambda x:2*x+1
B=[2]
for _ in range(15): B.append(g(B[-1]))
def it(x,k):
    for _ in range(k): x=g(x)
    return x
for _ in range(40000):
    j=r.randrange(0,8); k=r.randrange(0,5)
    d=r.randint(B[j]+1,B[j+1])
    a=r.randint(1,100)
    gamma=lambda x:x//a
    if gamma(it(d,k+1))<=d: assert gamma(B[j+1+k])<=B[j+1]; checks+=1
    assert it(B[j],k)==B[j+k]; checks+=1
for _ in range(20000):
    j=r.randrange(8); k=r.randrange(j+1)
    assert B[(j+k)//2]<=B[j]; checks+=1
    d,n,q,b,t=[r.randrange(100) for _ in range(5)]
    assert (d+1)*(t+1)+1<=(d+t+2)**2+1
    assert (q+2)*b+(t+1)*(q+2+n+2+15*(t+1))+1<=20*(q+b+n+t+2)**2+1
    checks+=2
def tower(x,k):
    for _ in range(k): x=2**x
    return x
for x in range(5):
    for y in range(4-x+1):
        assert tower(x,y)<=tower(1,x+y); checks+=1
for _ in range(10000):
    d=r.randint(1,50); n=r.randrange(1,100)
    g2=lambda r:r*r+1
    h=next(i for i in range(1,100) if n<g2(i))
    if n<g2(d):
        assert (n+2)**h<=(n+2)**d; checks+=1
print(f'{checks:,} finite arithmetic controls passed; illustrative only, not evidence for SAT runtime assumptions.')
