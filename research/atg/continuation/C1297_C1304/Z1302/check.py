"""Finite controls: homogeneous affine powering, periodic composition, certified finite quotient.
Not actual native source replay; toy exact finite transition systems only."""
import random
R = random.Random(1302)
def mul(A,B,p):
    n=len(A)
    return [[sum(A[i][k]*B[k][j] for k in range(n))%p for j in range(n)] for i in range(n)]
def ident(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def power(A,t,p):
    B=ident(len(A))
    while t:
        if t&1: B=mul(A,B,p)
        A=mul(A,A,p)
        t>>=1
    return B
def apply(A,v,p):
    return [sum(a*b for a,b in zip(row,v))%p for row in A]
def advance_period(mats,v,t,p):
    n=len(v)
    cycle=ident(n)
    for M in mats: cycle=mul(M,cycle,p)
    loops,rem=divmod(t,len(mats))
    v=apply(power(cycle,loops,p),v,p)
    for M in mats[:rem]: v=apply(M,v,p)
    return v
checks=0
for p in [2,3,8,16]:
    for s in range(1,7):
        for _ in range(30):
            v=[R.randrange(p) for _ in range(s)]+[1]
            period=R.randrange(1,5)
            mats=[[[R.randrange(p) for _ in range(s+1)] for _ in range(s)]+[[0]*s+[1]]
                  for _ in range(period)]
            t=R.randrange(0,301)
            slow=v[:]
            for i in range(t): slow=apply(mats[i%period],slow,p)
            assert advance_period(mats,v,t,p)==slow
            checks+=1
print("periodic affine controls",checks)

# Deterministic finite quotient with hidden states that move independently
# of observed component. The quotient is exactly closed.
checks=0
for blocks in range(1,12):
    for hidden in range(1,8):
        trans=[R.randrange(blocks) for _ in range(blocks)]
        hidden_trans=[[R.randrange(hidden) for _ in range(hidden)] for _ in range(blocks)]
        for _ in range(20):
            b,h=R.randrange(blocks),R.randrange(hidden)
            t=R.randrange(1,500)
            trace=[]; pos={}
            z=b
            while z not in pos:
                pos[z]=len(trace);trace.append(z);z=trans[z]
            cyc=pos[z]
            pred=trace[t] if t<len(trace) else trace[cyc+(t-cyc)%(len(trace)-cyc)]
            bb,hh=b,h
            for i in range(t): bb,hh=trans[bb],hidden_trans[bb][hh]
            assert bb==pred
            checks+=1
print("finite quotient controls",checks)
