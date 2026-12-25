#!/usr/bin/env python3
"""E765 finite exact flat-decision controls (D408 physical 972-row format)."""
from itertools import product
SCANS=list(product(range(4), *([range(3)]*5)))
F0="000001"   # open, close: genuine empty clause
EXPECTED=[0]+[int(b)+1 for b in F0]+[3]
# Distinct live preamble states, then one fresh trap state; nonmatches NO.
RSTATE=len(EXPECTED); Q=RSTATE+1
def encode(drift=True, corrupt=False):
    w=(Q+1).bit_length()
    chunks=["1"*Q+"0"]
    for state,sc in product(range(Q),SCANS):
        if state==RSTATE:
            dest=state
            # corrupt exactly one unvisited scan row; observed drifting trajectory unchanged.
            if corrupt and sc==(3,2,2,2,2,2): dest=Q
            moves=(1,2,1,1,1,1) if drift else (1,)*6
        elif sc[0]==EXPECTED[state]:
            dest=state+1
            moves=(2,1,1,1,1,1) if state<len(EXPECTED)-1 else (1,)*6
        else:
            dest=Q+1; moves=(1,)*6
        writes=sc[1:]   # copy all scanned symbols
        chunks.append(format(dest,f"0{w}b")+"".join(format(x,"02b") for x in (*writes,*moves)))
    return "".join(chunks)
def decode(raw):
    q=raw.index("0"); w=(q+1).bit_length(); stride=w+22
    assert len(raw)==q+1+q*972*stride
    t={}
    for h,(state,sc) in enumerate(product(range(q),SCANS)):
        k=q+1+h*stride
        d=int(raw[k:k+w],2)
        acts=tuple(int(raw[j:j+2],2) for j in range(k+w,k+stride,2))
        assert d<=q+1 and len(acts)==11 and all(0<=x<3 for x in acts)
        t[state,sc]=(d,acts[:5],acts[5:])
    return q,t
def walk(q,T,F,steps):
    tape=[0]+[int(x)+1 for x in F]+[3]
    s=0; h=[0]*6; W=[{} for _ in range(5)]; rows=[]
    for k in range(steps+1):
        rows.append((s,tuple(h),tuple(tuple(sorted(x.items())) for x in W)))
        if k==steps or s>=q: continue
        sc=(tape[h[0]],)+tuple(W[i].get(h[i+1],0) for i in range(5))
        s,w,m=T[s,sc]
        for i,x in enumerate(w):
            if x: W[i][h[i+1]]=x
            else: W[i].pop(h[i+1],None)
        h=[max(0,x+y-1) for x,y in zip(h,m)]
        h[0]=min(h[0],len(tape)-1)
    return rows
def trap_check(q,T,mask,start):
    if not (0<=start<q and mask[start]): return False
    return all(0<=T[s,sc][0]<q and mask[T[s,sc][0]]
               for s in range(q) if mask[s] for sc in SCANS)
def lasso(rows,q):
    live=[r for r in rows if r[0]<q]
    return len(set(live))!=len(live)
mask=[s==RSTATE for s in range(Q)]
q,t=decode(encode()); drift=walk(q,t,F0,512)
assert all(r[0]<q for r in drift)
assert all(drift[i][0]==i for i in range(RSTATE+1))
assert all(r[0]==RSTATE and r[1][1]==i-RSTATE
           for i,r in enumerate(drift) if i>=RSTATE)
assert not lasso(drift,q)
assert trap_check(q,t,mask,drift[RSTATE][0])
q,t_bad=decode(encode(corrupt=True)); bad=walk(q,t_bad,F0,512)
assert bad==drift and not trap_check(q,t_bad,mask,RSTATE)
q,t_stat=decode(encode(drift=False)); stationary=walk(q,t_stat,F0,512)
assert lasso(stationary,q) and trap_check(q,t_stat,mask,RSTATE)
print("E765 exact D408 trap control",Q,"states",Q*972,"actual scan rows;",
      len(drift),"distinct drifting configurations, no lasso;",
      "singleton trap all 972 rows; unreachable single-row mutation rejected;",
      "stationary lasso control PASS")
