from refine import *
import random
rng=random.Random(2266)
cases=nodeschecks=leafchecks=decodechecks=masspaths=mass_tapes=0
for m in range(1,8):
    for _ in range(14):
        cs=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,5))) for j in range(rng.randrange(1,6))]
        F=makeRaw(m,cs);r=rng.randrange(m+1);e=rng.randrange(1,4)
        R=tuple(rng.randrange(1<<r) for i in range(m));E=tuple(rng.randrange(1<<e) for i in range(m))
        B=tuple(rng.randrange(1<<e) for j in range(rng.randrange(e+1)))
        old,new=columns(R,E,B,r);d=len(basis(new))-len(basis(old))
        order=list(range(m));rng.shuffle(order)
        tree=balanced([tuple(order[i:i+2]) for i in range(0,m,2)])
        _,parsed=normalized(F)
        for S in nodes(tree):
            j,k=cutwidth(old,S,parsed);jj,kk=cutwidth(new,S,parsed)
            assert k==kk and abs(jj-j)<=d;nodeschecks+=1
        allw=list(product((0,1),repeat=m))
        # old syndrome chosen by any real witness, not always available.
        valid=[u for u in allw if Q.val(F,Q.mark(u))]
        if not valid:continue
        u=rng.choice(valid);u0,h=construct(F,R,E,B,r,u,tree)
        leafchecks+=h
        y=dotcols(E,u0);oldb=dotcols(old,u)
        assert oldb==dotcols(R,u0)|(xorB(B,y)<<r)
        newb=dotcols(R,u0)|(y<<r)
        assert dotcols(new,u0)==newb
        neww,st=solve_leaves(F,new,newb,r+e,tree,allw)
        assert neww is not None and Q.val(F,neww) and dotcols(new,Q.unmark(neww))==newb
        decodechecks+=1;cases+=1
        if m<=4:
            # Finite exact old sampler probability -> existence of a
            # coordinated path avoiding every low-mass local state.
            dens=[]
            for tape in allw:
                oldw,_=solve_leaves(F,old,oldb,r+len(B),tree,[tape])
                if oldw is None:continue
                local=[]
                for S in leaves(tree):
                    fs,g,_=leaf_fiber(parsed,S,old,Q.unmark(oldw))
                    local.append(Fraction(len(g),len(fs)))
                dens.append(min(local))
            mass_tapes+=len(allw)
            if dens:
                delta=Fraction(len(dens),len(allw))
                Nstate=sum(2**sum(cutwidth(old,S,parsed)) for S in leaves(tree))
                assert max(dens)>=delta/(2*Nstate)
                masspaths+=1
print('random actual point-refined tree rows',cases,'cut rank checks',nodeschecks,
      'exact leaf slice mass and set equalities',leafchecks,'public only refined decodes',decodechecks)
print('old shared tape success to all-good path',masspaths,'exact cases',mass_tapes,'tapes')

# Sharp gating family: old local mass >=1/4, point y=0 can choose every
# e_g=0 with mass1/2; y=1 genuinely SAT but has at least one e_g=1 leaf
# whose actual local mass =2^{-(t+1)}. Old affine syndrome includes
# within-group x/y pair parity and linked a_g xor a_{g+1}=1.
def fixture(h,t):
    m=h*(2*t+3);leaves=[];R=[0]*m;E=[0]*m;cs=[];rb=0;zs=[];aa=[];ee=[];xx=[];yy=[]
    for g in range(h):
        a0=g*(2*t+3);xs=range(a0,a0+t);ys=range(a0+t,a0+2*t);z=a0+2*t;e=z+1;a=e+1
        zs.append(z);aa.append(a);ee.append(e);xx.append(tuple(xs));yy.append(tuple(ys))
        E[e]=1;leaves.append(tuple(range(a0,a0+2*t+3)))
        cs.append(((z,1),))
        for i,(x,y) in enumerate(zip(xs,ys)):
            R[x]=R[y]=1<<(g*t+i)
            cs.append(((e,0),(x,1)))
    for g in range(h-1):
        bit=1<<(h*t+g);R[aa[g]]^=bit;R[aa[g+1]]^=bit;rb^=bit
        cs.append(((aa[g],1),(aa[g+1],1)))
    s=h*t+h-1;F=makeRaw(m,cs);tree=balanced(leaves)
    return F,R,E,s,rb,tree,zs,aa,ee,xx,yy

def witness(F,zs,aa,ee,xx,yy,hard=False):
    m,_=normalized(F);u=[0]*m
    for g in range(len(zs)):u[zs[g]]=1;u[aa[g]]=g&1
    if hard:
        u[ee[0]]=1
        for x in xx[0]+yy[0]:u[x]=1
    assert Q.val(F,Q.mark(u))
    return tuple(u)

smallchecks=0
for h in (2,3):
    for t in (1,2,3):
        F,R,E,s,rb,tree,zs,aa,ee,xx,yy=fixture(h,t)
        old,new=columns(R,E,(),s)
        u=witness(F,zs,aa,ee,xx,yy,True)
        assert dotcols(old,u)==rb and dotcols(new,u)==rb|(1<<s)
        _,cs=normalized(F)
        for g,S in enumerate(leaves(tree)):
            fs,good,_=leaf_fiber(cs,S,new,u)
            assert Fraction(len(good),len(fs))==(Fraction(1,2**(t+1)) if g==0 else Fraction(1,2))
            smallchecks+=1
        u0,h0=construct(F,R,E,(),s,u,tree)
        assert dotcols(E,u0)==0
        smallchecks+=h0
print('small genuine bad-point vs locally chosen good-point leaf fibers',smallchecks)
h=8;t=12
F,R,E,s,rb,tree,zs,aa,ee,xx,yy=fixture(h,t)
old,new=columns(R,E,(),s)
m,cs=normalized(F)
d=len(basis(new))-len(basis(old));assert d==1
oldcap=max(sum(cutwidth(old,S,cs)) for S in nodes(tree))
newcap=max(sum(cutwidth(new,S,cs)) for S in nodes(tree))
assert newcap<=oldcap+1
u=witness(F,zs,aa,ee,xx,yy,True)
assert dotcols(old,u)==rb and dotcols(new,u)==rb|(1<<s)
# Structural local rank check at first (hard) leaf: state fixes its a
# and e, x/y pairs constrain equalities, z free. Required good units
# z=1 and all x_i=1 cost t+1; easy e=0 only z=1.
S=leaves(tree)[0];n=len(S);ix={i:j for j,i in enumerate(S)}
for hard in (False,True):
    uv=witness(F,zs,aa,ee,xx,yy,hard)
    y=dotcols([new[i] for i in S],[uv[i] for i in S])
    eq=[(sum(((new[i]>>j)&1)<<k for k,i in enumerate(S)),y>>j&1) for j in range(s+1)]
    sol=system(n,eq);assert sol is not None
    units=[(1<<ix[zs[0]],1)]+([(1<<ix[x],1) for x in xx[0]] if hard else [])
    good=system(n,eq+units);assert good is not None and good[2]-sol[2]==(t+1 if hard else 1)
# Refined decoder knows only public point y0 and row equations, not old B.
tapes=[tuple(rng.randrange(2) for _ in range(m)) for j in range(12)]
w,st=solve_leaves(F,new,rb,s+1,tree,tapes,newcap)
assert w is not None and dotcols(E,Q.unmark(w))==0
assert Q.val(F,w) and tuple(Q.unmark(w))!=u
print('actual sharp gating tree',h,'leaves',m,'variables', 'old/new cap',oldcap,newcap,
      'bad point hard-leaf mass 2^-'+str(t+1),'good point mass1/2',st)
P=Q.P;D=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(D,5);clock=Q.mark((1,))
M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
history=[P.snap(M)];M.step();history.append(P.snap(M))
p0=bytes(Q.packet(P.build(D,Q.unmark(F),history,1,u)))
p1=bytes(Q.packet(P.build(D,Q.unmark(F),history,1,Q.unmark(w))))
assert Q.qcheck(D,clock,F,b'',p0,ep) and Q.qcheck(D,clock,F,b'',p1,ep)
assert Q.fields(p0)[:-1]==Q.fields(p1)[:-1] and p0!=p1
print('genuine old bad-point original and good-point repaired Q packets',2,'bits',len(p0)+len(p1))
