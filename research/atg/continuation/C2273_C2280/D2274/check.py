from localslice import *
import random
rng=random.Random(2274)
checks=pos=lostB=states=slices=skips=0
for m in range(1,8):
    for _ in range(12):
        cs=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for _ in range(rng.randrange(1,7))]
        F=makeRaw(m,cs);r=rng.randrange(m+1);e=rng.randrange(1,m+1)
        R=tuple(rng.randrange(1<<r) for _ in range(m));E=tuple(rng.randrange(1<<e) for _ in range(m));b=rng.randrange(1<<r)
        order=list(range(m));rng.shuffle(order);tree=balanced([tuple(order[i:i+2]) for i in range(0,m,2)])
        tapes=list(product((0,1),repeat=m))
        yes=[w for w in tapes if Q.val(F,Q.mark(w)) and dotcols(R,w)==b]
        out,st=repair(F,R,b,r,E,e,tree,tapes)
        assert (out is not None)==bool(yes)
        if out is not None:
            u=tuple(Q.unmark(out));assert u in yes;pos+=1
            # An arbitrary unknown old column may fix another genuine
            # point; output need not obey its point (actual Val is target).
            old=rng.choice(yes)
            lostB+=dotcols(E,u)!=dotcols(E,old)
        checks+=1;states+=st.get('leaf_states',0);slices+=st.get('slices_tried',0)
        limited,ss=repair(F,R,b,r,E,e,tree,tapes,localcap=0)
        assert limited is None or tuple(Q.unmark(limited)) in yes
        skips+=ss.get('overbudget_local',0)
print('random actual row-only repair',checks,'positive',pos,'different genuine old projected point',lostB,
      'leaf states',states,'local slices tried',slices,'overbudget local skipped',skips)
# Conditional leaf projection bound can hold only on the useful
# boundary state, not every possible state. False crossing flag of one
# huge actual clause fixes all 39 projected bits; true flag leaves full
# affine image and is skipped at cap0, without rejecting the useful state.
m0=40
F0=makeRaw(m0,[tuple((i,1) for i in range(m0))])
R0=(0,)*m0;E0=tuple(1<<i for i in range(m0-1))+(0,)
tree0=balanced([tuple(range(m0-1)),(m0-1,)])
w0,st0=repair(F0,R0,0,0,E0,m0-1,tree0,[(1,)*m0],1,0)
assert w0 is not None and tuple(Q.unmark(w0))==(0,)*(m0-1)+(1,)
assert st0['overbudget_local']>=1 and st0['max_local_dim']==m0-1
print('actual false-boundary-conditioned leaf: global dimension39, useful state dimension0',st0)
# Large independent projected selector per group, global point image
# dimension h. Actual public row equations only pair equality and
# boundary alternating a; old unknown B=arbitrary invertible mix fixing
# every selector to a different preferred row-dependent point.
h=10;t=10;m=h*(2*t+3);r=h*t+h-1;e=h
R=[0]*m;E=[0]*m;rowb=0;cs=[];leaves=[];aa=[];zz=[];ee=[];xx=[];yy=[]
preferred=[rng.randrange(2) for _ in range(h)]
for g in range(h):
    a0=g*(2*t+3);xs=tuple(range(a0,a0+t));ys=tuple(range(a0+t,a0+2*t));z=a0+2*t;q=z+1;a=q+1
    zz.append(z);ee.append(q);aa.append(a);xx.append(xs);yy.append(ys)
    leaves.append(tuple(range(a0,a0+2*t+3)));E[q]=1<<g
    cs.append(((z,1),))
    for i,(x,y) in enumerate(zip(xs,ys)):
        R[x]=R[y]=1<<(g*t+i)
        cs.append(((q,preferred[g]),(x,1)))
for g in range(h-1):
    bit=1<<(h*t+g);R[aa[g]]^=bit;R[aa[g+1]]^=bit;rowb^=bit
    cs.append(((aa[g],1),(aa[g+1],1)))
F=makeRaw(m,cs);tree=balanced(leaves)
# Construct actual witness in unknown old point (all selectors easy).
u=[0]*m
for g in range(h):u[zz[g]]=1;u[ee[g]]=preferred[g];u[aa[g]]=g&1
assert Q.val(F,Q.mark(u)) and dotcols(R,u)==rowb
point=dotcols(E,u)
# Verify entire row-relaxation image projection dimension h, not
# merely global rank E abstractly (all e_g unconstrained by R).
S=system(m,equations(R,rowb,r));assert len(basis(bit_contrib(E,k) for k in S[1]))==h
# Dense invertible old B equations make same actual point, never passed
# to repair. Row-side public E and R are the sole decoder inputs.
B=[1<<i for i in range(h)]
for _ in range(4*h):
    i,j=rng.sample(range(h),2);B[i]^=B[j]
assert len(basis(B))==h
oldlabel=sum(par(a&point)<<i for i,a in enumerate(B))
assert oldlabel.bit_length()<=h
tapes=[tuple(rng.randrange(2) for i in range(m)) for _ in range(14)]
w,st=repair(F,R,rowb,r,E,e,tree,tapes,3,1)
assert w is not None and Q.val(F,w) and dotcols(R,Q.unmark(w))==rowb
assert tuple(Q.unmark(w))!=tuple(u)
assert st['max_local_dim']==1 and st['max_tree_budget']<=3
# Actual local preferred-point fibers have mass1/2 (z required);
# nonpreferred branch also forces every t x_i. Rank check for one leaf.
v=leaves[0]
for pref in (preferred[0],1-preferred[0]):
    a=list(u);a[ee[0]]=pref
    y0=dotcols([R[i] for i in v],[a[i] for i in v]);z0=dotcols([E[i] for i in v],[a[i] for i in v])
    eq=equations([R[i] for i in v],y0,r)+equations([E[i] for i in v],z0,e)
    V=system(len(v),eq);assert V is not None
    units=[(1<<v.index(zz[0]),1)]+([(1<<v.index(x),1) for x in xx[0]] if pref!=preferred[0] else [])
    G=system(len(v),eq+units);assert G is not None and G[2]-V[2]==(1 if pref==preferred[0] else t+1)
print('actual public row tree',h,'leaves',m,'variables, global projected image dimension',h,
      'local dimension1, unknown dense B omitted',st)
P=Q.P;D=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(D,5);clock=Q.mark((1,))
M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
hist=[P.snap(M)];M.step();hist.append(P.snap(M))
p0=bytes(Q.packet(P.build(D,Q.unmark(F),hist,1,u)))
p1=bytes(Q.packet(P.build(D,Q.unmark(F),hist,1,Q.unmark(w))))
assert Q.qcheck(D,clock,F,b'',p0,ep) and Q.qcheck(D,clock,F,b'',p1,ep)
assert Q.fields(p0)[:-1]==Q.fields(p1)[:-1] and p0!=p1
print('genuine old unknown-column and new column-free repaired Q packets',2,'bits',len(p0)+len(p1))
# Dropping old column constraints need not preserve row-only cut
# width even when every conditional leaf E image is a point. Old full
# rank fixing x and y kills the inter-leaf XOR coupling; R alone does not.
from tree import solve_leaves
t0=12;m0=2*t0
R0=tuple(1<<(i%t0) for i in range(m0))
E0=tuple(1<<i for i in range(t0))+(0,)*t0
old0=tuple(a|(b<<t0) for a,b in zip(R0,E0))
F0=makeRaw(m0,[]);T0=balanced([tuple(range(t0)),tuple(range(t0,m0))])
def cut_j(L):
    return len(basis(L[:t0]))+len(basis(L[t0:]))-len(basis(L))
assert cut_j(R0)==t0 and cut_j(old0)==0
# R_X is identity so fixing leaf syndrome makes x a single word;
# E_Y=0. Every conditional local projection dimension is zero.
for v in (tuple(range(t0)),tuple(range(t0,m0))):
    s0=system(len(v),equations([R0[i] for i in v],0,t0));assert not s0[1]
    assert not basis(bit_contrib([E0[i] for i in v],k) for k in s0[1])
wold,stold=solve_leaves(F0,old0,0,2*t0,T0,[(0,)*m0],0)
assert wold is not None and Q.val(F0,wold)
wnew,stnew=repair(F0,R0,0,t0,E0,t0,T0,[(0,)*m0],3,0)
assert wnew is None and stnew['max_tree_budget']==t0
print('actual row-only budget necessity: old cut0, row cut12, conditional local projection0')
