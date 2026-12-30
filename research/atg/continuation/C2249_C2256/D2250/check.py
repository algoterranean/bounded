from hybrid import *
from itertools import product
import random
N=Q.N;P=Q.P
rng=random.Random(2250)
def raw(cs):return bytes(Q.mark(N.encode_formula(tuple(cs))))
def pay(m):return [((i,0),(i,1)) for i in range(m)]
checks=pairs=valids=decodechecks=0
for m in range(1,7):
    for _ in range(10):
        cs=[tuple((rng.randrange(m),rng.randrange(2)) for j in range(rng.randrange(1,5))) for i in range(rng.randrange(1,6))]
        F=raw(cs+pay(m));s=rng.randrange(m+1);L=tuple(rng.randrange(1<<s) for i in range(m));b=rng.randrange(1<<s)
        order=list(range(m));rng.shuffle(order);order=tuple(order)
        fw=state_layers(F,L,b,order,m+len(cs));bw=state_layers(F,L,b,order[::-1],m+len(cs))
        valid=[w for w in product((0,1),repeat=m) if Q.val(F,Q.mark(w)) and dotcols(L,w)==b]
        for u in valid:
            valids+=1
            for a,e in [(0,m),(m//3,2*m//3),(m//2,m//2)]:
                pre=tuple(u[i] for i in order[:a]);rev=tuple(u[i] for i in order[e:][::-1])
                ps=statesig(F,L,b,order,pre);rs=statesig(F,L,b,order[::-1],rev)
                pc=fw[a][ps];rc=bw[m-e][rs]
                M=middle(F,L,b,s,order,a,e,pc,rc);assert M is not None
                # Verify EVERY middle word has same true completion using
                # original outside words, then chosen representatives.
                for z in product((0,1),repeat=e-a):
                    x=list(u);y=list(u)
                    for i,v in zip(order[a:e],z):x[i]=y[i]=v
                    for i,v in zip(order[:a],pc):y[i]=v
                    for i,v in zip(order[e:][::-1],rc):y[i]=v
                    xok=Q.val(F,Q.mark(x)) and dotcols(L,x)==b
                    yok=Q.val(F,Q.mark(y)) and dotcols(L,y)==b
                    assert xok==yok;checks+=1
                pairs+=1
        for tape in product((0,1),repeat=m):
            w,stats=decode(F,L,b,s,order,tape,m+len(cs))
            assert w is None or tuple(Q.unmark(w)) in valid
            decodechecks+=1
print('random actual valid assignments',valids,'paired state comparisons',pairs,'all-middle truth substitutions',checks,'decoder checks',decodechecks)
# Fixed native chronology hard for full-coordinate approaches:
# h forced units on each end, middle h cross clauses with distinct
# suffixes in both directions, shared final-in-middle z. Uniform
# original conditional fiber mass <=2^(-2h), but outside states cost 0.
h=18;m=4*h+1
left=list(range(h));xs=list(range(h,2*h));ys=list(range(2*h,3*h));z=3*h;right=list(range(3*h+1,4*h+1))
cs=[((i,1),) for i in left+right]+[((x,1),(y,1),(z,1)) for x,y in zip(xs,ys)]
F=raw(cs+pay(m));L0=[0]*m;s=h;b=0
for i,(x,y) in enumerate(zip(xs,ys)):L0[x]=L0[y]=1<<i
L=tuple(L0);order=tuple(range(m))
# Full trellis required width >=h at the x/y cut, both ends through
# the outside forced clauses exact width zero.
data=coord_setup(F,L,b,order);combined=max(j+k for j,k in zip(data[3],data[4]));assert combined==2*h
fw=state_layers(F,L,b,order,0);bw=state_layers(F,L,b,order[::-1],0)
assert h in fw and h in bw
pre=next(iter(fw[h].values()));rev=next(iter(bw[h].values()))
M=middle(F,L,b,s,order,h,m-h,pre,rev)
assert M is not None and len(M[2][1])==h+1
# z=1 yields all remaining clauses, no other middle bit required.
for tape in [(0,)*(m), (1,)*(m)]:
    w,stats=decode(F,L,b,s,order,tape,0)
    if tape[0]:assert w is not None
w,stats=decode(F,L,b,s,order,(1,)*m,0)
assert w is not None
# Actual original source full passing old packet on an alternative
# assignment, then replace only its genuine separate witness field.
u=[1 if i in left+right or i==z else 0 for i in range(m)]
assert Q.val(F,Q.mark(u)) and dotcols(L,u)==b;assert tuple(Q.unmark(w))!=tuple(u)
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);clock=Q.mark((1,))
Mach=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
hist=[P.snap(Mach)];Mach.step();hist.append(P.snap(Mach))
p0=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,u)))
p1=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,Q.unmark(w))))
assert Q.qcheck(E,clock,F,b'',p0,ep) and Q.qcheck(E,clock,F,b'',p1,ep)
assert Q.fields(p0)[:-1]==Q.fields(p1)[:-1] and p0!=p1
print('hybrid actual forced-end family',m,'variables, full trellis width',combined,
      'outside width 0, middle plan rank1, full uniform mass <=2^-'+str(2*h),stats)
print('actual genuine original+changed repaired Q packets',2,'bits',len(p0)+len(p1))
