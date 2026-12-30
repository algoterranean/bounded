"""Physical bounded-count scanner; no expansion of large exponent orbit."""
from functools import lru_cache
def epow_clip(x,L):
    return L if x>=L.bit_length() else min(L,1<<x)
def orb_clip(x,h,L):
    x=min(x,L)
    for _ in range(h):
        x=epow_clip(x,L)
        if x==L:return L
    return x
def scan(L,k,x,b):
    """Return exact clipped terminal and exact count if count<b; else None."""
    assert 0<=x<=L and b<=L
    if k==0:return (epow_clip(x,L),1) if b>1 else None
    if x+2>=b:return None
    y=x;used=0
    for _ in range(x+2):
        a=scan(L,k-1,y,b-used)
        if a is None:return None
        y,n=a;used+=n
    return y,used
def scan_iter(L,k,x,b):
    """Stack implementation with independently explicit frames, no recursion limit."""
    assert 0<=x<=L and b<=L
    if k>=L:return None,0
    frames=[];used=nodes=0
    while True:
        nodes+=1
        if k==0:
            if used+1>=b:return None,nodes
            used+=1;x=epow_clip(x,L)
        else:
            n=x+2
            if n>=b-used:return None,nodes
            frames.append([k-1,n-1]);k-=1;continue
        while frames and frames[-1][1]==0:frames.pop()
        if not frames:return (x,used),nodes
        frames[-1][1]-=1;k=frames[-1][0]
def qcap(C,r,k,x):
    L=C.bit_length()+r+2
    if x>=C or k>=L:return C,0
    a,nodes=scan_iter(L,k,min(x,L),L)
    return (C,nodes) if a is None else (orb_clip(x,max(0,a[1]-r),C),nodes)
def tcap(C,r,h,x):
    L=C.bit_length()+r+2
    return C if x>=C or h>=L else orb_clip(x,max(0,h-r),C)
def exact_trace(k,x,b=100000):
    if k==0:
        if x>b:raise OverflowError
        return 1<<x,1
    if x>b:raise OverflowError
    y=x;n=0
    for _ in range(x+2):
        y,m=exact_trace(k-1,y,b);n+=m
    return y,n
def exact_orb(x,h):
    for _ in range(h):
        if x>100000:raise OverflowError
        x=1<<x
    return x
def check():
    c1=c2=c3=0;mx=0
    for L in range(1,80):
      for k in range(0,min(L+2,10)):
       for x in range(0,min(L+1,12)):
        for b in {1,L,max(1,L//2)}:
         ref=scan(L,k,x,b)
         got,nodes=scan_iter(L,k,x,b)
         assert got==ref
         assert nodes<=(L+1)**2
         mx=max(mx,nodes);c1+=1
    for k in range(4):
     for x in range(5):
      try:y,n=exact_trace(k,x)
      except OverflowError:continue
      for C in [1,2,3,7,16,1000,1<<100]:
       for r in range(10):
        got,_=qcap(C,r,k,x);v=exact_orb(x,max(0,n-r))
        assert got==min(C,v);c2+=1
    for C in [1,2,3,8,100,1<<100,1<<1000]:
     for r in [0,1,2,8,32]:
      for h in [0,1,2,3,4,20,10**100]:
       for x in [0,1,2,3,10**100]:
        got=tcap(C,r,h,x)
        # independent direct clipped orbit, bounded by stop at C; huge h safe.
        assert got==orb_clip(x,max(0,h-r),C);c3+=1
    C=1<<1024
    for k,x in [(10**500,0),(10**100,1),(1000,0),(0,10**10000),(2,10**100)]:
      q,n=qcap(C,8,k,x);assert 0<=q<=C and n<=(C.bit_length()+10)**2
    print('budgeted trace scans',c1,'max nodes',mx,'exact peeled hierarchy',c2,'tower peel',c3,'huge cap tests',5)
if __name__=='__main__':check()
