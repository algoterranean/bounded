from math import isqrt
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as Q

def code(m,k):return (m+k)**2+m+1
def decode(t):
    if t<1:return None
    z=t-1;s=isqrt(z);m=z-s*s
    return (m,s-m) if m<=s else None

def scale(m):return m*m+1
def ratio(t,m):return scale(m)//max(1,t.bit_length())

seen=set();checks=0
for m in range(80):
    for k in range(40):
        t=code(m,k);assert t not in seen;seen.add(t)
        assert decode(t)==(m,k);assert code(m,k+1)<=4*t+4
        checks+=1

def selected(N,S):
    rank=0;last=0;chosen=[]
    for t in range(1,N+1):
        d=decode(t)
        if d is None:continue
        m,k=d
        if S(t,m,k) and m>last and ratio(t,m)>=rank+1:
            chosen.append((t,m,ratio(t,m)));rank+=1;last=m
    for i,(_,m,r) in enumerate(chosen):
        assert r>=i+1 and (i==0 or m>chosen[i-1][1])
    return chosen
for title,S in [('diagonal',lambda t,m,k:k==0),('bounded polynomial orbit',lambda t,m,k:m%2==0 and k<=m*m),('fixed fiber',lambda t,m,k:m==3),('all valid',lambda t,m,k:True)]:
    A=selected(20000,S)
    assert all(decode(t)[0]==m for t,m,_ in A)
    # Membership reproduced by a fresh scan through the candidate seed.
    for t,m,r in A[::max(1,len(A)//10)]:
        assert selected(t,S)[-1]==(t,m,r)
    print(title,'record positive finite fixture',len(A),flush=True)

def formula(n):
    bits=tuple(j%2==0 for j in range(n))
    f=bytes(Q.mark(Q.N.encode_formula([[(j,b)] for j,b in enumerate(bits)])))
    w=bytes(Q.mark(bits))
    return f,w

# Actual native marked raw rows for a growing scaled roster. Simulate
# a finite ordered first-hit singleton menu, distinguishing local
# witness safety of only first selected row from any later row.
covered=conflicts=positive=0
for l in range(2,12):
    rows=[formula(isqrt(i*l)) for i in range(1,l+1)]
    # roster includes duplicates by occurrence; first match is raw
    # formula equality. Correct first rows supplied by positive packs.
    hits_good=[(f,True,w) for f,w in rows[:max(1,l//2)]]
    hits_good += [(f,False,None) for f,w in rows]
    hits_bad=[(rows[0][0],False,None)]+hits_good
    for i,(f,w) in enumerate(rows):
        assert Q.val(f,w)
        a=next(x for x in hits_good if x[0]==f)
        b=next(x for x in hits_bad if x[0]==f)
        covered+=1
        if i<max(1,l//2):
            assert a[1] and Q.val(f,a[2]);positive+=1
        if f==rows[0][0]:
            assert not b[1] and Q.val(f,w);conflicts+=1
print('square-shell pair/succ checks',checks,'actual raw growing roster occurrences',covered,
      'positive first-hit checks',positive,'first-hit conflicts despite later positive rows',conflicts,flush=True)
