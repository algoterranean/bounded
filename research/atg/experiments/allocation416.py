"""D416 exact-width two-block allocation on actual serialized wall-reading tables."""
from pathlib import Path
from collections import defaultdict
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V,table,read_table,run
P=cnf([[1,-1]]);N=cnf([[-1,1]])
assert len(P)==len(N)==24

def trace(e,F,horizon=None):
    q,rs=read_table(e);tape=[0]+[int(x)+1 for x in F]+[3]
    maxsteps=horizon if horizon is not None else (len(F)+2)**2
    i=j=k=u=0;A={};B={};out='';rows=[];cuts=defaultdict(list)
    for t in range(1,maxsteps+1):
        scan=tape[i]
        d,a,b,di,dj,dk,x=rs[((u*4+scan)*3+A.get(j,0))*3+B.get(k,0)]
        A[j]=a;B[k]=b
        i2=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        rows.append((i,i2,scan,d,x))
        if i2!=i:cuts[min(i,i2)].append((i2-i,d,j,k,tuple(sorted((p,v) for p,v in A.items() if v)),tuple(sorted((p,v) for p,v in B.items() if v))))
        if x:out+=str(x-1)
        i=i2;u=d
        if u>=q:return u==q,out,rows,cuts,True
    return False,out,rows,cuts,False

def make_parser(reject):
    partials=['','0','1','00','01','10','11']
    states=[(p,f) for p in partials for f in (False,True)]
    q=len(states)
    def row(s,i,a,b):
        p,f=states[s]
        if i==0:return s,a,b,2,1,1,0
        if i==3:return q+int(reject),a,b,1,1,1,0
        p+=str(i-1);x=0
        if len(p)==3:
            tok=int(p,2);p=''
            if tok==0:f=True
            elif tok in (2,3):
                if f and tok==2:x=1
                f=False
        return states.index((p,f)),a,b,2,1,1,x
    return table(q,row)

def fixedwrong(m):
    def row(s,i,a,b):
        if i==3:return m+1,a,b,1,1,1,0
        return min(m,s+1),a,b,2,1,1,2 if s<m else 0
    return table(m+1,row)

def control(e,L,A,M,B,R,m,r0,s0,u,v,k,mode):
    F=L+A+M+B+R;n=len(F)
    aa=len(L);ab=aa+len(A);ba=ab+len(M);bb=ba+len(B)
    ok,out,rows,cuts,halt=trace(e,F)
    assert halt and not(ok and V(F,out)) and rows[-1][2]==3
    assert cuts[aa]==cuts[ab] and cuts[ba]==cuts[bb]
    Arows=[x for x in rows if aa<x[0]<=ab];Brows=[x for x in rows if ba<x[0]<=bb]
    EA=sum(bool(x[-1]) for x in Arows); EB=sum(bool(x[-1]) for x in Brows)
    words=[];bad=0;right=0
    for t in range(k+1):
        r=r0+t*u;s=s0-t*v;assert r>=0 and s>=0
        G=L+A*r+M+B*s+R
        words.append(G)
        predicted=len(out)+(r-1)*EA+(s-1)*EB
        time=len(rows)+(r-1)*len(Arows)+(s-1)*len(Brows)
        a2,o2,rr,cc,h2=trace(e,G,time)
        assert h2 and a2==ok and len(rr)==time and len(o2)==predicted
        assert rr[-1][2]==3 and rr[-1][0]==len(G)+1
        right+=1
        assert V(G,'0'*m)
        actual=run(e,G);err=not(actual[0] and V(G,actual[1]))
        if mode=='slope':
            if predicted!=m:assert err
            bad+=not err
        elif mode=='preserve':
            assert out==o2 and err
        else:assert err
    assert len({len(f) for f in words})==1 and len(set(words))==k+1
    assert bad<=1
    return right,bad
J=7;L=cnf([[J,-J]]);M=cnf([[-J,J]]);A=P*2;B=N*3
x,y=control(make_parser(False),L,A,M,B,'',J,0,12,3,2,6,'slope')
assert y==1
z,_=control(make_parser(True),L,A,M,B,'',J,1,12,3,2,6,'reject')
w,_=control(fixedwrong(J),cnf([[-J]]),A,'',B,P,J,0,12,3,2,6,'preserve')
print('exact-width wall-reading allocations',x+z+w,'unique forbidden correct-length slope case',y)
