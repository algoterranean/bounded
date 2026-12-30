"""Actual two-stage controller envelope and missing-boundary counterexample."""
from pathlib import Path
from collections import deque
from itertools import product
base=Path(__file__).resolve().parents[2]
src=(base/'C3121_C3128/A3126/controls.py').read_text()
exec(compile(src[:src.index('# Exact product cap')],'product3126','exec'),globals())

def second_live(n,i,p):
    k,c=p
    return (c==1 and k<=n) or (c==0 and any(j!=i for j in range(k,n)))

def second_step(n,i,s,b):
    p,x=s;k,c=p
    if b and k==i:return None
    return product_step(n,s,b)

def secondBFS(n,i):
    start=((0,0),1<<i);S={start};todo=deque([start])
    while todo:
        x=todo.popleft()
        for b in (0,1):
            z=second_step(n,i,x,b)
            if z is None or not second_live(n,i,z[0]):continue
            if z not in S:S.add(z);todo.append(z)
    assert all(second_step(n,i,x,b) in S or second_step(n,i,x,b) is None or
        not second_live(n,i,second_step(n,i,x,b)[0]) for x in S for b in (0,1))
    A={x for p,x in S if accept(n,p)}
    assert A=={(1<<i)|(1<<j) for j in range(n) if j!=i}
    return S,A

def q_second(n,i):
    return N.encode_formula(decode(onehot(n))+[[(i,False)]])

qs=badqs=rawchecks=menuchecks=updates=boundary=0;maxraw=0;sizes=[]
for m in (1,2):
    n=m+3;S1,R1=menu(n);common=set();total=0
    for x in R1:
        i=x.bit_length()-1
        S,A=secondBFS(n,i);total+=len(S);common|=A;boundary+=1
    assert common=={(1<<i)|(1<<j) for i in range(n) for j in range(i+1,n)}
    sizes.append((n,len(S1),total,len(common)))
    # Actual first and second native Q for every ordered legal pair.
    E=code(1,True);p=N.parse(E,5);C=onehot(n)
    z0=packet(E,p,C,m,bits(1,n),True);D=descriptor(m,z0)
    core2=N.encode_formula([[(0,True)],[(1,True)],[(n-1,True),(n-1,False)]])
    core3=N.encode_formula([[(0,True)],[(1,True)],[(2,True)],[(n-1,True),(n-1,False)]])
    blocks=[]
    for Ccore in (core2,core3):
        B,G,W,ok=block(m,D,Ccore);F=graft(B,Ccore);maxraw=max(maxraw,len(F))
        flags=[N.raw_verify(F,G+bits(x,n)) for x in sorted(common)];menuchecks+=len(flags)
        assert any(flags)==(Ccore==core2)
        a=[1]*n;assert N.raw_verify(F,G+a);assert N.raw_verify(F,W+a)==ok;rawchecks+=2
        blocks.append((F,G,W,a,ok))
    reached=set()
    for i in range(n):
        a=bits(1<<i,n);z1=packet(E,p,C,m,a,True)
        assert Q.check_q(E,Q.mark(C),Q.mark([1]*m),Q.mark([]),z1,p);qs+=1
        x=interpret(n,z1.assignment,z1.yes);assert x==1<<i;updates+=n
        idx=x.bit_length()-1 # actual retained first-stage boundary datum
        C2=q_second(n,idx)
        for j in range(n):
            a2=bits(1<<j,n);z2=packet(E,p,C2,m,a2,True)
            valid=Q.check_q(E,Q.mark(C2),Q.mark([1]*m),Q.mark([]),z2,p)
            y=interpret(n,z2.assignment,z2.yes)
            if y is None or y&x:
                assert not valid and j==i;badqs+=1;continue
            assert valid;qs+=1;updates+=n
            out=x|y;assert out in common;reached.add(out)
            F,G,W,known,ok=blocks[0];hv=N.raw_verify(F,G+bits(out,n));rawchecks+=1
            assert hv==(out==3)
    assert reached==common
    # Actual final Q on both positive and no-menu SAT cores, authentic
    # separate witness; guard rejects illegal same-index selector before
    # fallback even though physically formed invalid prior receipt exists.
    for F,G,W,known,ok in blocks:
        z3=packet(E,p,F,m,G+known,True)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(G+bits(3,n)),z3,p);qs+=1
print('native two-stage product sizes (n,first,second union,final)',sizes,
      'boundary seeds',boundary,'physical Q pass',qs,'invalid selected Q',badqs,
      'controller updates',updates,'final menu Val',menuchecks,'raw Val',rawchecks,'max raw',maxraw)

# Missing-boundary counterexample at TWO stages, all actual valid histories:
# first core onehot on n bits plus arbitrarily many free selected witness bits.
# First local controller sees only onehot part, second seed uses hidden tail.
n=3;s=4
baseC=decode(onehot(n));prior=N.encode_formula(baseC+[[(n+i,True),(n+i,False)] for i in range(s)])
later=N.encode_formula([[(i,True),(i,False)] for i in range(s)])
head=header(later)+[1,0];B=N.encode_formula([[(i,bool(v))] for i,v in enumerate(head)])
F=graft(B,later);E=code(1,True);p=N.parse(E,5);outputs=set();histories=0;hqs=0
for tail in product(range(2),repeat=s):
    body=bits(1,n)+list(tail);z1=packet(E,p,prior,1,body,True)
    assert Q.check_q(E,Q.mark(prior),Q.mark([1]),Q.mark([]),z1,p);hqs+=1
    actual=Q.unmark(z1.assignment);first_out=interpret(n,Q.mark(actual[:n]),z1.yes)
    assert first_out==1 # exact first boundary if only onehot bit retained
    hidden=actual[n:];assert tuple(hidden)==tail
    z2=packet(E,p,later,1,hidden,True)
    assert Q.check_q(E,Q.mark(later),Q.mark([1]),Q.mark([]),z2,p);hqs+=1
    final=tuple(head)+tuple(Q.unmark(z2.assignment));assert N.raw_verify(F,final)
    outputs.add(final);histories+=1
assert len(outputs)==2**s
print('missing boundary: same first local output',1,'actual histories',histories,
      'physical Q pass',hqs,'distinct final valid outputs fixed raw generator',len(outputs))
