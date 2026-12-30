"""Actual two-round physical-Q source with signed spectral row residuals.
Fixture uses literal native first replies; for theorem every complete
fixed-cap replay follows one of the same syntactic branches."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
src=(base/'C3057_C3064/A3062/controls.py').read_text().split('checks=0;')[0]
src=src.replace('def build(m):','def build(m,tag):')
src=src.replace('    raw=N.encode_formula(F)', '''    tags=[(tag>>i)&1 for i in range(2)]
    F.extend([[(nv+i,bool(tags[i]))] for i in range(2)])
    raw=N.encode_formula(F)''')
src=src.replace('        return bits','        return bits+tags')
exec(compile(src,'tagged_adder3070','exec'),globals())
def mm(A,B):return tuple(tuple(sum(a*b for a,b in zip(row,col)) for col in zip(*B)) for row in A)
def mp(A,n):
    R=tuple(tuple(int(i==j) for j in range(len(A))) for i in range(len(A)))
    while n:
        if n%2:R=mm(R,A)
        A=mm(A,A);n//=2
    return R
J=((2,1),(0,2))
B=((2,1),(0,2))
I=((2,1),(1,1))
def f0(m):
    X=mp(J,m);return 2*X[0][1]-4*X[1][1]
def f1(m):
    X=mp(B,m);return 2*X[0][1]-6*X[1][1]+mp(((-2,),),m)[0][0]
def f2(m):return mp(I,m)[0][0]-13
fs=[f0,f1,f2]
for m in range(1,15):
    assert f0(m)==(m-4)*2**m and f1(m)==(m-6)*2**m+(-2)**m
assert [m for m in range(1,15) if f0(m)==0]==[4]
assert [m for m in range(1,15) if f1(m)==0]==[7]
assert [m for m in range(1,15) if f2(m)==0]==[3]
# exact tensor scalar identity; dimension paid as product.
K=tuple(tuple(a*b for a in row for b in rr) for row in J for rr in I)
for m in range(1,9):
    X,Y=mp(J,m),mp(I,m);T=mp(K,m)
    assert all(T[i*2+j][k*2+l]==X[i][k]*Y[j][l] for i,j,k,l in product(range(2),repeat=4))
qs=checks=0;hits=[[],[],[]];reached=[]
def packet(E,parsed,F,m,w,sign):
    q,tab=parsed
    M=N.Machine(F,5,q,lambda s,a,v:tab[N.scan_index(s,a,v)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M))
    z=Q.build(E,F,H,m,w if sign else None)
    return z
for m in range(3,9):
    F=[];W=[];A=[]
    target=2**m+3**m
    for tag,f in enumerate(fs):
        raw,assign=build(m,tag);F.append(raw)
        W.append(assign(target+f(m),0));A.append(assign(target,0))
    for i,j in product(range(3),repeat=2):
        ok=N.raw_verify(F[i],W[j]);checks+=1
        assert ok==(i==j and fs[i](m)==0)
        if ok:hits[i].append(m)
    sign=(m%2==0)
    E=N.serialize([N.Row(1 if sign else 2,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
    p=N.parse(E,5)
    z=packet(E,p,F[0],m,A[0],sign)
    assert Q.check_q(E,Q.mark(F[0]),Q.mark([1]*m),Q.mark(W[0]),z,p)
    qs+=1
    # Actual second challenge branches on literal decoded first sign,
    # independent of every other history field. Tag binds the branch.
    tag=1 if z.yes else 2;reached.append((m,tag))
    z2=packet(E,p,F[tag],m,A[tag],sign)
    ok=Q.check_q(E,Q.mark(F[tag]),Q.mark([1]*m),Q.mark(W[tag]),z2,p)
    assert ok==(sign or fs[tag](m)!=0)
    qs+=1
assert hits==[[4],[7],[3]]
print('actual two-round Q checks',qs,'cross-tag Val checks',checks,'matrix residual hits',hits,'paid tensor matrix comparisons',8*16,'reached branches',reached)
