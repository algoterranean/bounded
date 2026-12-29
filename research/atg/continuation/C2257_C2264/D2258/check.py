from tree import *
from itertools import product
import random
rng=random.Random(2258)
checks=pos=unknown=states=pairs=0
for m in range(1,7):
    for _ in range(10):
        cs=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,6))]
        F=makeRaw(m,cs);s=rng.randrange(m+1);cols=tuple(rng.randrange(1<<s) for _ in range(m));b=rng.randrange(1<<s)
        order=list(range(m));rng.shuffle(order)
        # arbitrary noncontiguous variable partition leaves
        leaves=[tuple(order[i:i+2]) for i in range(0,m,2)]
        tree=balanced(leaves)
        tapes=list(product((0,1),repeat=m))
        yes=[w for w in tapes if Q.val(F,Q.mark(w)) and dotcols(cols,w)==b]
        out,st=solve_leaves(F,cols,b,s,tree,tapes)
        assert (out is not None)==bool(yes)
        if out is not None:assert tuple(Q.unmark(out)) in yes;pos+=1
        checks+=1;states+=st.get('leaf_states',0);pairs+=st.get('pairs',0)
        limited,z=solve_leaves(F,cols,b,s,tree,tapes,0)
        assert limited is None or tuple(Q.unmark(limited)) in yes
        unknown+=z.get('unknown',False)
print('random raw tree exact full-tape controls',checks,'positive',pos,'leaf states',states,'merge pairs',pairs,'budget-zero unknown',unknown)

# Each group local middle chronology has expensive x/y syndrome cut,
# and an independent forced z. Cross-group parity of boundary a bits
# and actual clause (a_i OR a_(i+1)) require coordinated boundaries.
h=8;t=10;m=h*(2*t+2);leaves=[];col=[0]*m;cs=[];target=0;zs=[];aa=[]
for g in range(h):
    a0=g*(2*t+2);xs=range(a0,a0+t);ys=range(a0+t,a0+2*t);z=a0+2*t;a=z+1
    zs.append(z);aa.append(a);leaves.append(tuple(range(a0,a0+2*t+2)))
    cs.append(((z,1),))
    for i,(x,y) in enumerate(zip(xs,ys)):
        col[x]=col[y]=1<<(g*t+i)
        cs.append(((x,1),(y,1),(z,1)))
for g in range(h-1):
    bit=1<<(h*t+g);col[aa[g]]^=bit;col[aa[g+1]]^=bit;target^=bit
    cs.append(((aa[g],1),(aa[g+1],1)))
F=makeRaw(m,cs);s=h*t+h-1;tree=balanced(leaves)
tapes=[tuple(rng.randrange(2) for _ in range(m)) for _ in range(12)]
w,st=solve_leaves(F,col,target,s,tree,tapes,4)
assert w is not None and st['max_budget']<=4
print('actual grouped local mass tree',h,'leaves',m,'variables',st)
# Original accepted assignment distinct from repaired one, actual old Q.
u=[0]*m
for g in range(h):u[zs[g]]=1;u[aa[g]]=g&1
assert Q.val(F,Q.mark(u)) and dotcols(col,u)==target
assert tuple(Q.unmark(w))!=tuple(u)
P=Q.P;E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=Q.mark((1,))
M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
hist=[P.snap(M)];M.step();hist.append(P.snap(M))
p0=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,u)))
p1=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,Q.unmark(w))))
assert Q.qcheck(E,clock,F,b'',p0,ep) and Q.qcheck(E,clock,F,b'',p1,ep)
assert Q.fields(p0)[:-1]==Q.fields(p1)[:-1]
print('actual original+changed separate assignment Q packets',2,'bits',len(p0)+len(p1))
