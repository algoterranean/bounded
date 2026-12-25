"""G447 actual native verifier derivative rank and R414 history incidence control."""
import sys,itertools,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,V
from repeat414 import shorttrace,records,pump
# Genuine G431 Cartesian parser and work-head ramp.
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
A=cnf([[1,-1]]);B=cnf([[-1,1]]);C=cnf([[2,-2]]);Marker=cnf([[200]]);D=A
hchart=4;r=1;pts=[0b0011,0b0101,0b1001,0b0110];L=len(pts)
def w(z):return ''.join(str(z>>k&1) for k in range(hchart))+'0'*(199-hchart)+'1'
def ev(F,z):return int(V(F,w(z)))
F=[]
for p in pts:
    pins=cnf([[(k+1) if p>>k&1 else -(k+1)] for k in range(hchart)])
    F.append(A+B+C+Marker+D+pins)
for i,f in enumerate(F):
    assert ev(f,pts[i])
    assert all(not ev(f,z) for z in range(1<<hchart) if z.bit_count()<=r)
    assert all(not ev(f,pts[j]) for j in range(i))
def rank(rows):
    basis={}
    for x in rows:
        while x:
            j=x.bit_length()-1
            if j not in basis:basis[j]=x;break
            x^=basis[j]
    return len(basis)
def bits(v):return sum(x<<j for j,x in enumerate(v))
M=[[ev(f,p) for p in pts] for f in F]
assert rank(map(bits,M))==L
# Actual derivative evaluation at explicit squarefree cube.
def deriv(fn,I,z):
    sub=I;s=0
    while True:
        s^=fn(z^sub)
        if sub==0:return s
        sub=(sub-1)&I
def findcube(fn,y):
    I=0
    for _ in range(r+1):
        assert deriv(fn,I,y)==1 and deriv(fn,I,0)==0
        z=0
        for j in range(hchart):
            if y>>j&1:
                yn=z^(1<<j)
                if deriv(fn,I,yn):
                    I^=1<<j;y=z;break
                z=yn
        else:raise AssertionError("missing adjacent change")
        assert y&I==0
    return I,y
columns=[];cubes=[]
for k in range(L):
    # Small-control nullspace search; theorem uses Gaussian elimination.
    c=next(c for c in range(1,1<<L) if all((c&col).bit_count()%2==0 for col in columns))
    fc=lambda z:sum(ev(F[i],z) for i in range(L) if c>>i&1)%2
    y=next(p for p in pts if fc(p))
    I,z=findcube(fc,y);cubes.append((I,z))
    col=bits([deriv(lambda x:ev(f,x),I,z) for f in F])
    assert (c&col).bit_count()%2==1
    columns.append(col);assert rank(columns)==k+1
K=[[deriv(lambda x:ev(f,x),I,z) for I,z in cubes] for f in F]
assert rank(map(bits,K))==L
# Actual common literal span hchart, quotient cap.
assert L<=(1<<hchart)-sum(1 for z in range(1<<hchart) if z.bit_count()<=r)
assert sum(1 for z in range(4) if z.bit_count()>1)==1
g=[len(A),len(B),len(C),len(D)];lefts=[0,len(A),len(A+B),len(A+B+C+Marker)]
VEC=[(-2,1,0,1),(1,0,0,-1),(-5,0,4,0)]
size=3;r0=(7*(size-1)+1,1,1,size);grid=list(itertools.product(range(size),repeat=3))
def alloc(I):return tuple(r0[k]+sum(i*v[k] for i,v in zip(I,VEC)) for k in range(4))
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
def shift(I):return [x-1 for x in alloc(I)]
rows=[];words=set();target=None;common=None;allh=None;compared=0
for i,f in enumerate(F):
    z=shorttrace(e,f);cuts=records(z);Te=[];Ee=[]
    for l,gg in zip(lefts,g):
        rr=l+gg
        assert len(cuts[l])==len(cuts[rr])==1 and [x for _,x in cuts[l]]==[x for _,x in cuts[rr]]
        hs=[j for j in range(len(z)-1) if l<z[j][1]<=rr]
        Te.append(len(hs));Ee.append(sum(len(z[j+1][-1])-len(z[j][-1]) for j in hs))
    assert Te[:3]==[24,48,30] and Ee[:3]==[0,0,2]
    ml=len(A+B+C);mr=ml+len(Marker)
    ramp=[j for j in range(len(z)-1) if ml<z[j][1]<=mr and ml<z[j+1][1]<=mr
          and z[j+1][2]==z[j][2]+1 and z[j+1][1]==z[j][1]+1 and len(z[j+1][-1])==len(z[j][-1])]
    assert ramp==list(range(min(ramp),max(ramp)+1));b=min(ramp);lenr=len(ramp)
    H=g[:3]+[0];P=Te[:3]+[0];O=Ee[:3]+[0]
    h=b+max(dot(P,shift(I)) for I in grid)+5
    if allh is None:allh=h
    assert h==allh
    tuples=set()
    for I in grid:
        a=alloc(I);assert min(a)>0
        G,zz=f,z;pos=0
        for blk,k in zip((A,B,C),a[:3]):
            G,zz,_=pump(zz,G,pos,pos+len(blk),k);pos+=len(blk)*k
        pos+=len(Marker);G,zz,_=pump(zz,G,pos,pos+len(D),a[3])
        assert zz==shorttrace(e,G);compared+=len(zz)
        if target is None:target=len(G)
        assert len(G)==target and V(G,w(pts[i])) and zz[-1][0]==q+1 and h<=(len(G)+2)**2
        actualrow=[deriv(lambda x:ev(G,x),I0,z0) for I0,z0 in cubes]
        assert actualrow==K[i]
        u=h-b-dot(P,shift(I));assert 0<=u<=lenr;old=z[b+u]
        lam=(zz[h][1],zz[h][2],len(zz[h][-1]))
        assert lam==(old[1]+dot(H,shift(I)),old[2],len(old[-1])+dot(O,shift(I)))
        tuples.add(lam);words.add(G);rows.append((lam,actualrow))
    assert len(tuples)==size**3
    if common is None:common=tuples
    assert tuples==common
labels={lam:j for j,lam in enumerate(sorted(common))}
tensor=[bits(row)<<(L*labels[lam]) for lam,row in rows]
assert len(words)==len(rows)==rank(tensor)==L*size**3
print(f"passed {L} actual in-span epoch rows, derivative rank {rank(columns)}, {L} actual order-{r+1} selected cubes; {len(words)} actual canonical misses, physical tuple rank {len(common)}, derivative/history rank {rank(tensor)}, {compared} actual replay row comparisons")
