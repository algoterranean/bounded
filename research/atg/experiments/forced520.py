"""D520 actual small forced-tag cube and clipped remote-bit counting controls."""
from pathlib import Path
from itertools import product
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V,parse
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
def pad(n):
    b=next(b for b in range(8) if (n-33*b)%24==0 and n>=33*b)
    return T*b+P*((n-33*b)//24)
F=cnf([[-1]]);m=1;h=4;L=R=300;N=900
# Raw unit signs occur at fixed coordinates; scan machine emits base zero and
# first fresh bit before cut, all remaining fresh bits on actual right wall.
positions=[len(F)+6,len(F)+len(cnf([[2]]))+6,L+6,L+len(cnf([[3]]))+6]
last=positions[-1]+1
states=[]
for p in range(last+1):
    j=sum(s<=p for s in positions)
    states.extend(('scan',p,a) for a in product((0,1),repeat=j))
states.extend(('out',a,j) for a in product((0,1),repeat=4) for j in range(3))
ids={z:i for i,z in enumerate(states)};q=len(states)
def row(s,i,a,b):
    st=states[s]
    if st[0]=='scan':
        _,p,x=st
        if i==0:return 0,a,b,2,1,1,1
        if i==3:
            if len(x)!=4:return q+1,a,b,1,1,1,0
            # emit y1,x2,y2 after base 0 and x1
            return ids[('out',x,1)],a,b,1,1,1,1+x[2]
        p=min(p+1,last);emit=0
        if p in positions:
            x=x+(2-i,)
            if p==positions[0]:emit=1+x[0]
        return ids[('scan',p,x)],a,b,2,1,1,emit
    _,x,j=st
    if j==1:return ids[('out',x,2)],a,b,1,1,1,1+x[1]
    return q,a,b,1,1,1,1+x[3]
e=table(q,row);q,rs=read_table(e)
def runhist(G):
    raw=[0]+[int(v)+1 for v in G]+[3];i=s=0;out='';records=[];owner=[];cuts=[]
    for _ in range((len(G)+2)**2):
        d,a,b,di,dj,dk,x=rs[((s*4+raw[i])*3)*3]
        j=min(len(raw)-1,max(0,i+di-1))
        if x:
            out+=str(x-1)
            owner.append('L' if i<=L else 'R')
        if d<q and (i<=L)!=(j<=L):cuts.append((d,max(0,min(h,len(out)-m))))
        i,s=j,d
        if s>=q:break
    assert s==q and V(G,out)
    return out,owner,tuple(cuts)
H={};groups=defaultdict(list)
for x,y in product(product((0,1),repeat=2),repeat=2):
    left=F+cnf([[2 if x[0] else -2],[4 if x[1] else -4]])
    right=cnf([[3 if y[0] else -3],[5 if y[1] else -5]])
    G=left+pad(L-len(left))+right+pad(R-len(right))+pad(N-L-R)
    assert len(G)==N and parse(G)[1]==m+h
    witness='0'+''.join(map(str,(x[0],y[0],x[1],y[1])))
    assert V(G,witness)
    out,owner,sig=runhist(G);assert out==witness
    H[x,y]=(out,owner,sig);groups[sig].append((x,y))
assert len(H)==16 and all(len(sig)==1 for sig in groups)
for sig,items in groups.items():
    sides=H[items[0]][1][m:];assert all(H[x,y][1][m:]==sides for x,y in items)
    rL=[j//2 for j,v in enumerate(sides) if j%2==0 and v=='R']
    rR=[j//2 for j,v in enumerate(sides) if j%2==1 and v=='L']
    assert len(rL)+len(rR)>=(h-len(sig)-1)/2
    for y in {y for x,y in items}:
        assert len({tuple(x[j] for j in rL) for x,y2 in items if y2==y})<=1
    for x in {x for x,y in items}:
        assert len({tuple(y[j] for j in rR) for x2,y in items if x2==x})<=1
    assert len(items)<=2**(h-max(len(rL),len(rR)))
for C,k in ((1,1),(2,8),(3,32)):
    hh=2
    while hh<=2*C+1 or 2**(hh-1)<k or 2**((hh-2*C-1)//4)<=2*(2*C+1)*(C*(hh+1))**(2*C):
        hh+=2
    assert (2*C+1)*(C*(hh+1))**(2*C)*2**(hh-(hh-2*C-1)//4)<2**(hh-1)
print('actual positive cube',len(H),'actual cut signature groups',len(groups),'remote constraints passed; example budgets checked')
