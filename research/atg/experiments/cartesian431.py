"""G431 stronger physical Cartesian tuple sample: marginal counts p, joint p^3."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,V
from repeat414 import shorttrace,records,pump
partials=['','0','1','00','01','10','11']
canonical=('',True,0,False)
normal=[canonical]+[(p,f,k,r) for p in partials for f in (False,True) for k in range(4)
                    for r in (False,True) if (p,f,k,r)!=canonical]
states=normal+list(range(1,25));idx={s:i for i,s in enumerate(states)};q=len(states)
def rule(s,i,a,b):
    st=states[s]
    if i==0:return 0,a,b,2,1,1,0
    if i==3:return q+1,a,b,1,1,1,0
    if isinstance(st,int):
        return (idx[st-1],a,b,1,1,1,0) if st>1 else (idx['',False,0,False],a,b,2,1,1,0)
    p,first,k,ramp=st;p+=str(i-1);dj=2 if ramp else 1;em=0
    if len(p)==3:
        tok=int(p,2);p=''
        if tok in (0,1):first=True;k=0;ramp=False
        elif tok in (2,3):
            if first and tok==3:return idx[24],a,b,1,1,1,0
            first=False;k=0
        elif tok==4:
            if k==1:em=1
            k=min(3,k+1);ramp=ramp or k==3
        elif tok==5:k=0
    return idx[p,first,k,ramp],a,b,2,dj,1,em
e=table(q,rule)
A=cnf([[1,-1]]);B=cnf([[-1,1]]);C=cnf([[2,-2]]);M=cnf([[200]]);D=A
F=A+B+C+M+D;witness='0'*199+'1';assert V(F,witness)
z=shorttrace(e,F);cuts=records(z)
g=[len(A),len(B),len(C),len(D)]
lefts=[0,len(A),len(A+B),len(A+B+C+M)]
T=[];E=[]
for l,gg in zip(lefts,g):
    r=l+gg
    assert len(cuts[l])==len(cuts[r])==1 and [x for _,x in cuts[l]]==[x for _,x in cuts[r]]
    hs=[h for h in range(len(z)-1) if l<z[h][1]<=r]
    T.append(len(hs));E.append(sum(len(z[h+1][-1])-len(z[h][-1]) for h in hs))
assert g==[24,24,30,24] and T[:3]==[24,48,30] and E[:3]==[0,0,2]
ml=len(A+B+C);mr=ml+len(M)
ramp=[h for h in range(len(z)-1) if ml<z[h][1]<=mr and ml<z[h+1][1]<=mr
      and z[h+1][2]==z[h][2]+1 and z[h+1][1]==z[h][1]+1 and len(z[h+1][-1])==len(z[h][-1])]
assert ramp==list(range(min(ramp),max(ramp)+1));b=min(ramp);L=len(ramp)
H=g[:3]+[0];P=T[:3]+[0];O=E[:3]+[0]
VEC=[(-2,1,0,1),(1,0,0,-1),(-5,0,4,0)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert all(dot(g,v)==0 for v in VEC)
assert [dot(a,v) for v in VEC for a in (H,P,O)]==[-24,0,0,24,24,0,0,0,8]
size=5;r0=(7*(size-1)+1,1,1,size)
grid=list(itertools.product(range(size),repeat=3))
def alloc(I):return tuple(r0[k]+sum(i*v[k] for i,v in zip(I,VEC)) for k in range(4))
def shift(I):return [x-1 for x in alloc(I)]
h=b+max(dot(P,shift(I)) for I in grid)+5
assert max(h-b-dot(P,shift(I)) for I in grid)<=L
assert min(h-b-dot(P,shift(I)) for I in grid)>=0
tuples=set();words=set();compared=0;target=None
for I in grid:
    r=alloc(I);assert min(r)>0
    G,zz=F,z;pos=0
    for blk,k in zip((A,B,C),r[:3]):
        G,zz,_=pump(zz,G,pos,pos+len(blk),k);pos+=len(blk)*k
    pos+=len(M);G,zz,_=pump(zz,G,pos,pos+len(D),r[3])
    assert zz==shorttrace(e,G);compared+=len(zz)
    if target is None:target=len(G)
    assert len(G)==target and V(G,witness) and h<=(len(G)+2)**2 and zz[-1][0]==q+1
    u=h-b-dot(P,shift(I));old=z[b+u]
    got=(zz[h][1],len(zz[h][-1]),zz[h][2])
    assert got==(old[1]+dot(H,shift(I)),len(old[-1])+dot(O,shift(I)),old[2])
    tuples.add(got);words.add(G)
assert len(tuples)==len(words)==size**3
marginal=[len({v[i] for v in tuples}) for i in range(3)]
assert marginal==[size]*3
assert tuples==set(itertools.product(*[{v[i] for v in tuples} for i in range(3)]))
print(f"passed {len(words)} true Cartesian native tuples, marginals {marginal}, Segre rank {len(tuples)}, chart bound {(len(tuples)+7)//8}; {compared} actual matched replay rows")
