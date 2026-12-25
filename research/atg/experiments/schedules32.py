"""Finite replication extracted from results/Z/cycle34.md. Run with assertions enabled."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf, read_table, run, table
from itertools import product
count = 0
for g,d in [(0,0),(0,2),(2,0),(1,1),(1,2),(2,1)]:
    for bits in product(range(2), repeat=g+d*g*(1+g)):
        data = iter(bits)
        want = [tuple(next(data) for _ in range(g))]
        prog = [(0,b,0) for b in want[0]] + [(2,0,0)]*g
        for z in range(d):
            row = []
            for x in range(g):
                p,op = z%2,next(data)
                sel = [next(data) for _ in range(g)]
                row.append(int((all if op else any)(v for v,r in zip(want[-1],sel) if r)))
                prog += [(3,op,p)] + [(5,r,p) for r in sel] + [(2,0,p)]*g + [(7,0,p)]
            prog += [(8,0,z%2)]*g + [(9,0,z%2)]
            want.append(tuple(row))
        N = len(prog)
        q = 4*(N+1)
        def step(s,c,a,b):
            j,u = divmod(s,4)
            if j==N: return q+1,a,b,1,1,1,0
            m,h = divmod(u,2)
            op,r,p = prog[j]
            v,t = [a,b],[1,1]
            if op==0: v[p],t[p]=1+r,2
            if op==2: t[p]=0
            if op==3: m=h=r
            if op==5:
                t[p]=2
                if r:
                    bit=int(v[p]==2)
                    h=h&bit if m else h|bit
            if op==7: v[1-p],t[1-p]=1+h,2
            if op==8: t[1-p]=0
            return 4*(j+1)+2*m+h,*v,1,*t,0
        code = table(q,step)
        assert read_table('1'*q+'0') is None
        _,rules = read_table(code)
        assert run(code,cnf([[1]])) == (False,'',N+1)
        A,B = [0]*(g+1),[0]*(g+1)
        s=i=j=0
        H=g*(2*g+2)+g+1
        for t in range(N+1):
            assert s//4==t
            if t>=2*g and (t-2*g)%H==0:
                z=(t-2*g)//H
                assert i==j==0
                assert [1+b for b in want[z]]==[A,B][z%2][:g]
            s,A[i],B[j],move,da,db,out = rules[36*s+3*A[i]+B[j]]
            assert move==1 and out==0
            i,j=max(0,i+da-1),max(0,j+db-1)
        assert s==q+1
        count+=1
print('Z34 native schedules',count)
