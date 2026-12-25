"""G423 actual serialized wall-reading rank-two transport control."""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V
from repeat414 import shorttrace,records,pump
# Forward emits on raw ones; backward parses triples and stops at name>=3 marker.
partials=['','0','1','00','01','10','11']
states=['forward']+[(p,k,m) for p in partials for k in range(4) for m in (False,True)]
q=len(states)
def action(s,i,a,b):
    if s==0:
        if i==3:return states.index(('',0,False)),a,b,0,1,1,0
        return 0,a,b,2,1,1,int(i==2)
    p,k,m=states[s]
    if i==0:return q+1,a,b,1,1,1,0
    if i==3:return states.index(('',0,False)),a,b,0,1,1,0
    p+=str(i-1)
    if len(p)==3:
        tok=int(p[::-1],2);p=''
        if tok==4:k=min(3,k+1)
        elif tok in (2,3):m=m or k==3;k=0
        elif tok==0:
            if m:return q+1,a,b,1,1,1,0
            k=0;m=False
        elif tok in (1,5):k=0
    return states.index((p,k,m)),a,b,0,1,1,0
e=table(q,action)
A=cnf([[1,-1]]);M=cnf([[3]]);B=cnf([[-1,1]]);C=cnf([[2,-2]])
F=A+M+B+C;a='001'
assert V(F,a)
z=shorttrace(e,F)
assert z[-1][0]==q+1
cuts=records(z)
blocks=[(0,len(A)),(len(A)+len(M),len(A)+len(M)+len(B)),(len(A)+len(M)+len(B),len(F))]
E=[];T=[];H=[]
for l,r in blocks:
    assert [x for _,x in cuts[l]]==[x for _,x in cuts[r]]
    assert len(cuts[l])<=2
    ts=[h for h in range(len(z)-1) if l<z[h][1]<=r]
    E.append(sum(len(z[h+1][-1])-len(z[h][-1]) for h in ts));T.append(len(ts))
    assert not l<z[-1][1]<=r and not l<z[-2][1]<=r
    H.append((r-l) if r<z[-1][1] else 0)
assert E==[10,10,12] and H==[24,0,0]
v=(1,-1,0);w=(0,5,-4)
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert dot(H,v)*dot(E,w)-dot(H,w)*dot(E,v)==48
size=5
r0=(1,size,4*(size-1)+1)
pairs=set();words=set();compared=0;target=None
for i,j in itertools.product(range(size),repeat=2):
    r=tuple(r0[k]+i*v[k]+j*w[k] for k in range(3))
    assert min(r)>0
    G,zz,_=pump(z,F,0,len(A),r[0])
    b0=r[0]*len(A)+len(M)
    G,zz,_=pump(zz,G,b0,b0+len(B),r[1])
    c0=b0+r[1]*len(B)
    G,zz,_=pump(zz,G,c0,c0+len(C),r[2])
    independent=shorttrace(e,G)
    assert zz==independent
    compared+=len(zz)
    if target is None:target=len(G)
    assert len(G)==target and V(G,a)
    assert zz[-1][0]==q+1 and len(zz)-1<=(len(G)+2)**2
    expected=(z[-1][1]+dot(H,[x-1 for x in r]),len(z[-1][-1])+dot(E,[x-1 for x in r]))
    assert (zz[-1][1],len(zz[-1][-1]))==expected
    assert len(zz)-1==len(z)-1+dot(T,[x-1 for x in r])
    pairs.add(expected);words.add(G)
assert len(words)==len(pairs)==size**2
print(f"passed {len(words)} actual same-width translated misses; Segre tuple rank {len(pairs)}, affine chart bound {(len(pairs)+3)//4}; {compared} reconstructed/real native row comparisons")
