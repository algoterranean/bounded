"""Actual native Val rows for common-period certified transfer and nested periodic cap/mask obstruction."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
import native_prefix as P
def lit(v,b):return v+1 if b else -v-1
def val(raw,w):
    rows=P.parse_raw(raw)
    return all(any(w[abs(l)-1]==(l>0) for l in c) for c in rows)
def bits(x):return [(x>>j)&1!=0 for j in range(2)]
def path(m,s):
    return [b for t in range(m+1) for b in bits((s+t)%3)]
def raw_cycle(m):
    # Exact truth-table gate rows for each native 2-bit state transition.
    # Invalid code 3 is excluded at every row. Terminal state forced 0.
    rows=[]
    for t in range(m+1):
        rows.append({lit(2*t,False),lit(2*t+1,False)})
    for t in range(m):
        for a in range(3):
            guard={lit(2*t+j,not b) for j,b in enumerate(bits(a))}
            for j,b in enumerate(bits((a+1)%3)):
                rows.append(guard|{lit(2*(t+1)+j,b)})
    rows += [{lit(2*m,False)},{lit(2*m+1,False)}]
    return P.raw([[(abs(x)-1,x>0) for x in sorted(c)] for c in rows])
# finite explicit candidate-state schedule: delay then periodic initial
# phase (period 6). Positive row and two finite-only rows. Compute exact
# actual transfer truth via given finite signature.
def initial(j,m):
    if j==0:return 0
    N=j+4
    return (-m+(0 if m<N and m%2==0 else 1))%3
checks=0;rejects=0;raws=0
for m in range(1,49):
    raw=raw_cycle(m);raws+=1
    for j in range(4):
        s=initial(j,m);w=path(m,s)
        good=(s+m)%3==0
        assert val(raw,w)==good
        checks+=1
        if m>=j+4:
            assert good==((m%6)%3==0 if j==0 else False)
        if good:
            w2=w.copy();w2[-1]=not w2[-1]
            assert not val(raw,w2);rejects+=1
    # Truth of generated raw checked on each complete deterministic path.
    assert sum(val(raw,path(m,s)) for s in range(3))==1
# Real constant unit raw and actual explicit nested witness routines, where
# all unbounded period row patterns are periodic on positive naturals.
unit=P.raw([[(0,True)]])
def level(m):
    return (m&-m).bit_length()-1
def quotient(m):
    return ((m>>level(m))-1)//2
# Simulated bounded halt fixtures; actual proof uses universal ordinary
# bounded simulation, not access to the complete halt oracle.
halts={0:None,1:2,2:5,3:1,4:4,5:None,6:3}
def bounded(j,u):
    t=halts[j]
    return t if t is not None and t<=u else None
def mask(m):
    j=level(m);u=quotient(m)
    if u==0:return True
    t=bounded(j,u)
    return t is not None and t+2<=u<=2*t+1
def row(a,m):return [level(m)<=a]
count_checks=0;nested=0;counts=[]
for a in range(7):
    hits=[]
    for m in range(1,1<<(a+6)):
        if level(m)>6:continue
        accept=val(unit,row(a,m));count_checks+=1
        assert accept==(m%(1<<(a+1))!=0)
        if accept:
            assert val(unit,row(a+1,m));nested+=1
        if mask(m) and accept:hits.append(m)
    expected=sum(1+(halts[j] or 0) for j in range(a+1))
    assert len(hits)==expected,(a,len(hits),expected)
    counts.append(len(hits))
print('actual cyclic transfer raw families',raws,'Val row checks',checks,'tamper rejects',rejects)
print('actual nested native unit Val checks',count_checks,'nested checks',nested,'finite mask counts',counts)
