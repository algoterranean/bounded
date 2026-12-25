"""Actual serialized native rank-three checkpoint transport (not a D reply)."""
import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,V
from repeat414 import shorttrace,records,pump
partials=['','0','1','00','01','10','11']
canonical=('',True,0,False,False)
states=[canonical]+[(p,f,k,r,d) for p in partials for f in (False,True) for k in range(4)
                    for r in (False,True) for d in (False,True) if (p,f,k,r,d)!=canonical]
idx={s:i for i,s in enumerate(states)}
q=len(states)
def rule(s,i,a,b):
    p,first,k,ramp,delay=states[s]
    if i==0:return 0,a,b,2,1,1,0
    if i==3:return q+1,a,b,1,1,1,0
    if delay:return idx[p,first,k,ramp,False],a,b,2,1,1,0
    p+=str(i-1);di=2;dj=2 if ramp else 1;em=0
    if len(p)==3:
        tok=int(p,2);p=''
        if tok in (0,1):first=True;k=0;ramp=False
        elif tok in (2,3):
            if first:
                if tok==2:em=1
                else:di=1;delay=True
            first=False;k=0
        elif tok==4:
            k=min(3,k+1);ramp=ramp or k==3
        elif tok==5:k=0
    return idx[p,first,k,ramp,delay],a,b,di,dj,1,em
e=table(q,rule)
A=cnf([[1,-1]]);B=cnf([[-1,1]]);C=cnf([[2,-2]]);M=cnf([[200]]);D=A
F=A+B+C+M+D;witness='0'*199+'1'
assert V(F,witness)
z=shorttrace(e,F);assert z[-1][0]==q+1
pre=[A,B,C];g=list(map(len,pre+[D]))
lefts=[0,len(A),len(A)+len(B),len(A+B+C+M)]
blocks=[(l,l+gg) for l,gg in zip(lefts,g)]
cuts=records(z)
T=[];E=[];vis=[]
for l,r in blocks:
    assert len(cuts[l])==len(cuts[r])==1
    assert [v for _,v in cuts[l]]==[v for _,v in cuts[r]]
    hs=[h for h in range(len(z)-1) if l<z[h][1]<=r]
    assert hs==list(range(min(hs),max(hs)+1))
    T.append(len(hs));E.append(sum(len(z[h+1][-1])-len(z[h][-1]) for h in hs));vis.append(hs)
assert g==[24,24,30,24] and T[:3]==[24,25,30] and E[:3]==[1,0,1]
ml=len(A+B+C);mr=ml+len(M)
ramp=[h for h in range(len(z)-1) if ml<z[h][1]<=mr and ml<z[h+1][1]<=mr and z[h+1][2]==z[h][2]+1]
assert ramp==list(range(min(ramp),max(ramp)+1))
b=min(ramp);L=len(ramp)
assert max(vis[2])<b and b+L<min(vis[3])
H=g[:3]+[0];P=T[:3]+[0];O=E[:3]+[0]
VEC=[(1,0,0,-1),(0,1,0,-1),(0,0,4,-5)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert all(dot(g,v)==0 for v in VEC)
rows=[[dot(a,v) for v in VEC] for a in (H,P,O)]
def det(M):
    a,b,c=M
    return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
assert det(rows)==-24
size=3;r0=(1,1,1,1+7*(size-1))
grid=list(itertools.product(range(size),repeat=3))
def alloc(I):return tuple(r0[k]+sum(i*v[k] for i,v in zip(I,VEC)) for k in range(4))
def shift(I):return [x-1 for x in alloc(I)]
h=b+max(dot(P,shift(I)) for I in grid)+5
offsets=[h-b-dot(P,shift(I)) for I in grid]
assert min(offsets)>=0 and max(offsets)<=L
assert len({z[b+u][2] for u in range(min(offsets),max(offsets)+1)})==max(offsets)-min(offsets)+1
tuples=set();words=set();compared=0;target=None
for I in grid:
    r=alloc(I);assert min(r)>0
    G,zz=F,z;pos=0
    for block,k in zip(pre,r[:3]):
        G,zz,_=pump(zz,G,pos,pos+len(block),k);pos+=len(block)*k
    pos+=len(M)
    G,zz,_=pump(zz,G,pos,pos+len(D),r[3])
    independent=shorttrace(e,G)
    assert zz==independent
    compared+=len(zz)
    if target is None:target=len(G)
    assert len(G)==target and V(G,witness) and h<=(len(G)+2)**2
    assert zz[-1][0]==q+1 and len(zz)-1<=(len(G)+2)**2
    u=h-b-dot(P,shift(I))
    xold=z[b+u]
    expected=(xold[1]+dot(H,shift(I)),len(xold[-1])+dot(O,shift(I)),xold[2])
    got=(zz[h][1],len(zz[h][-1]),zz[h][2])
    assert expected==got
    tuples.add(got);words.add(G)
assert len(words)==len(tuples)==size**3
print(f"passed {len(words)} actual canonical-width misses; common-row rank {len(tuples)}, affine cover bound {(len(tuples)+7)//8}; {compared} reconstructed/real rows; determinant {det(rows)}")
labels=[len({t[j] for t in tuples}) for j in range(3)]
strong=max((len(tuples)+7)//8,max((s+1)//2 for s in labels))
print(f"actual factor label counts {labels}; combined G415 affine lower bound {strong}")
