"""Exact least common closure for literal source transaction descriptor.
Adversarial common range realized by all actual valid native YES histories."""
from pathlib import Path
from collections import deque
from itertools import product
base=Path(__file__).resolve().parents[2]
s=(base/'C3105_C3112/A3110/controls.py').read_text()
exec(compile(s[:s.index('first=N.encode_formula')],'nonlinear3110','exec'),globals())

def reach(seed,maps,cap):
    seen=set(seed);todo=deque(seed);parent={x:None for x in seed}
    while todo:
        x=todo.popleft()
        for k,f in enumerate(maps):
            y=f(x)
            if y is None:return None,parent,'undefined'
            if y not in seen:
                seen.add(y);parent[y]=(x,k)
                if len(seen)>cap:return None,parent,'overflow'
                todo.append(y)
    assert all(f(x) in seen for x in seen for f in maps)
    assert all(maps[e[1]](e[0])==y for y,e in parent.items() if e is not None)
    return seen,parent,'closed'

def affine_closure(seed,maps,cap):
    off=seed[0];B=gaussian([x^off for x in seed])
    while True:
        if len(B)>cap:return None,len(B),'overflow'
        current={off^x for x in xor_span(B)}
        extra=[]
        for x in current:
            for f in maps:
                y=f(x)
                if y is None:return None,len(B),'undefined'
                if y not in current:extra.append(y^off)
        if not extra:return current,len(B),'closed'
        new=gaussian(B+extra);assert len(new)>len(B)
        B=new

def descriptor_txns(m):
    n=2*m+5
    # Exact family determined by actual key width, independently of prior history.
    identity=(n,[('in',i) for i in range(n)],list(range(n)))
    return [buildTxn(m,0),[identity]]
first=N.encode_formula([[(0,True)]])
qs=checks=menu_checks=updates=closure_tests=0;maxraw=0;reach_sizes=[];aff_ranks=[];hits=[];miss=[]
for m in (1,2):
    C,n,Basis,off,_=family(m,False)
    DS=descriptor_txns(m);maps=[lambda x,T=T:txn(T,x) for T in DS]
    seed=off^((1<<(m+1))-1)
    R,cert,tag=reach([seed],maps,16);assert tag=='closed' and len(R)==2
    A,r,tag=affine_closure([seed],maps,4);assert tag=='closed' and R==A
    reach_sizes.append(len(R));aff_ranks.append(r);closure_tests+=len(R)*len(maps)
    for q,sgn in ((1,True),(2,False),(3,True)):
        E=code(q,sgn);p=N.parse(E,5);z=packet(E,p,first,m,[1],sgn)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z,p);qs+=1
        D=descriptor(m,z);C,n,Basis,off,_=family(m,q!=1)
        B,G,W,ok=block(m,D,C);F=graft(B,C);maxraw=max(maxraw,len(F))
        menu=[G+bits(x,n) for x in sorted(R)]
        flags=[N.raw_verify(F,a) for a in menu];menu_checks+=len(flags)
        assert any(flags)==(q==1)
        (hits if any(flags) else miss).append((m,q))
        x=seed;H=list(z.trace)+list(z.clock)+list(z.assignment)
        for i,b in enumerate(H):
            # actual arbitrary previous history chooses literal map index only
            idx=int(bool(b and H[i-1])) if i else 0
            x=maps[idx](x);assert x in R;updates+=1
        full=G+bits(x,n);assert full in menu
        a=[1]*n;a[-1]=int(q!=1)
        assert N.raw_verify(F,G+a);assert N.raw_verify(F,W+a)==ok;checks+=2
        submitted=full if sgn else W+a
        hv=N.raw_verify(F,submitted);checks+=1
        z2=packet(E,p,F,m,G+a,sgn)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(submitted),z2,p)==(sgn or not hv);qs+=1
print('native least reachable sizes',reach_sizes,'affine ranks',aff_ranks,
      'closure transition checks',closure_tests,'actual history updates',updates,
      'actual menu Val',menu_checks,'ordinary raw Val',checks,'actual Q',qs,'max raw',maxraw,
      'positive',hits,'SAT/no reachable hit',miss)

# Polynomial descriptor maps, exponential common reachable set, though
# every particular finite history has only one output (and n+1 trajectory).
n=9;bitmaps=[lambda x,i=i:x|(1<<i) for i in range(n)]
R,cert,status=reach([0],bitmaps,16);assert status=='overflow' and len(cert)==17
R,cert,status=reach([0],bitmaps,2**n);assert status=='closed' and R==set(range(2**n))
_,r,status=affine_closure([0],bitmaps,4);assert status=='overflow' and r==n
reset=[lambda x,v=v:v for v in [0]+[1<<i for i in range(n)]]
R,_,status=reach([0],reset,16);assert status=='closed' and len(R)==n+1
_,r,status=affine_closure([0],reset,4);assert status=='overflow' and r==n
print('common all-bit states',2**n,'cap16 witness states',17,'reset common states',n+1,
      'reset affine rank',r)

# Actual history—not hypothetical input bits—contains every chosen witness
# of one tautological first core. Same machine, same real query, different
# genuine YES receipt.assignment. Later raw core/descriptor held fixed.
n=4;C=N.encode_formula([[(i,True),(i,False)] for i in range(n)])
E=code(1,True);p=N.parse(E,5)
head=header(C)+[1,0] # literal self-identifying key and fixed descriptor
B=N.encode_formula([[(i,bool(b))] for i,b in enumerate(head)])
F=graft(B,C);realouts=set();hist_q=0;hist_val=0;maxpath=0
for a in product(range(2),repeat=n):
    z=packet(E,p,C,1,a,True)
    assert Q.check_q(E,Q.mark(C),Q.mark([1]),Q.mark([]),z,p);hist_q+=1
    H=Q.unmark(z.assignment);assert tuple(H)==a
    x=0;path={0}
    for i,b in enumerate(H):
        if b:x|=1<<i
        path.add(x)
    out=tuple(head)+tuple(bits(x,n));assert N.raw_verify(F,out);hist_val+=1
    realouts.add(out);maxpath=max(maxpath,len(path))
assert len(realouts)==2**n
print('actual varying YES receipts',hist_q,'distinct valid fallback outputs fixed generator',len(realouts),
      'actual wrapped Val',hist_val,'largest individual history trajectory',maxpath)
