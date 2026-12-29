from trellis import *
from itertools import product
import random
N=Q.N;P=Q.P
rng=random.Random(2242)
def raw(cs):return bytes(Q.mark(N.encode_formula(tuple(cs))))
def pay(m):return [((i,0),(i,1)) for i in range(m)]
def dense_change(cols,s):
    # invertible row operations; preserves equality of syndromes and j_t.
    cols=list(cols)
    for _ in range(s*4):
        i,j=rng.sample(range(s),2)
        cols=[x^((x>>i&1)<<j) for x in cols]
    return tuple(cols)
checks=complete=unknown=0
for m in range(1,8):
    for _ in range(16):
        cs=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(0,5))) for _ in range(rng.randrange(0,6))]
        F=raw(cs+pay(m));s=rng.randrange(0,m+1);L=tuple(rng.randrange(1<<s) for _ in range(m));b=rng.randrange(1<<s)
        order=list(range(m));rng.shuffle(order)
        yes=[u for u in product((0,1),repeat=m) if Q.val(F,Q.mark(u)) and dotcols(L,u)==b]
        status,w,st=repair(F,L,b,s,m+len(cs),order)
        assert (status=='yes')==bool(yes);assert status in ('yes','no')
        if yes:
            assert tuple(Q.unmark(w)) in yes;complete+=1
        checks+=1
        small,w,st=repair(F,L,b,s,0,order)
        assert small=='unknown' or (small=='yes')==bool(yes)
        unknown+=small=='unknown'
assert repair(raw([()]),(),0,0,0)[0]=='no'
assert repair(raw([]),(),0,0,0)[0]=='yes'
assert repair(b'',(),0,0,0)[0]=='malformed'
print('random actual raw syndrome repairs',checks,'positive',complete,'paid width-zero unknown',unknown)
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=Q.mark((1,))
packetbits=packets=changed=0
def actual(F,u,L,b,s,h):
    global packetbits,packets,changed
    assert Q.val(F,Q.mark(u)) and dotcols(L,u)==b
    M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,u)))
    assert Q.qcheck(E,clock,F,b'',z,ep)
    marked=Q.fields(z)[-1];assert tuple(Q.unmark(marked))==tuple(u)
    # Actual source relaxation compares only syndrome; the full accepted
    # physical witness remains existential. Decoder receives no packet.
    c=dotcols(L,Q.unmark(marked));assert c==b
    status,w,st=repair(F,L,c,s,h)
    assert status=='yes' and dotcols(L,Q.unmark(w))==b and Q.val(F,w)
    assert paid_repair(F,L,c,s)[0]=='yes'
    # A different valid witness can be placed into the actual separate
    # assignment field, rebuilding the unchanged genuine physical YES trace.
    z2=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,Q.unmark(w))))
    assert Q.qcheck(E,clock,F,b'',z2,ep)
    assert Q.fields(z2)[:-1]==Q.fields(z)[:-1]
    changed+=int(z2!=z)
    packets+=2;packetbits+=len(z)+len(z2)
    return st
# High equation rank and kernel, no small full-reference partial assignment:
# pair equality constraints, then each pair OR forces both 1. Dense
# equivalent syndrome basis verifies rank rather than count of live rows.
m=64;s=m//2
L=dense_change(tuple(1<<(i//2) for i in range(m)),s)
F=raw([((2*i,1),(2*i+1,1)) for i in range(s)]+pay(m))
st=actual(F,(1,)*m,L,0,s,2)
assert st['kernel']==s and st['equation_rank']==s and st['budget']==2
print('dense row basis paired actual repair',st)
# Many live clauses with the same suffix (z): one state bit rather than m.
m=80;s=0;L=(0,)*m
F=raw([((i,1),(m-1,1)) for i in range(m-1)]+pay(m))
st=actual(F,(1,)*m,L,0,s,1)
assert st['kernel']==m and st['max_k']==1 and st['budget']==1
print('many live actual raw clauses merged by duplicate suffix',st)
# One huge live clause: needs one state bit rather than many variable bits.
F=raw([tuple((i,1) for i in range(m))]+pay(m))
st=actual(F,(1,)*m,L,0,s,1)
assert st['budget']==1
print('single wide actual clause repair',st)
assert changed>=1
print('genuine historical Q packets',packets,'total bits',packetbits,'changed repaired assignment packets',changed)
