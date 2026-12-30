from itertools import product
from random import Random
from native_wrapper1130 import Row, Machine, serialize, parse, scan_index

# Native two-work-tape search code. Each loader emits its selected literal
# into work tape 0, and the stub evaluator copies that word to output.
# Testing only the dispatcher / loader interface, not a SAT circuit evaluator.
class Dispatcher:
    def __init__(self,short,long):
        self.m=len(short)-1
        assert self.m>=0
        self.words=list(map(tuple,short))+[tuple(long)]
        self.states=[('start',)]
        self.states.extend(('count',i) for i in range(self.m+1))
        for j,w in enumerate(self.words):
            self.states.extend([('inrew',j),('marker',j)])
            self.states.extend(('load',j,i) for i in range(len(w)))
            self.states.extend([('seal',j),('wrew',j),('copyenter',j),('copy',j)])
        self.index={s:i for i,s in enumerate(self.states)};self.q=len(self.states)
        assert self.index[('start',)]==0
        assert len(self.index)==self.q
    def row(self,state,a,w):
        s=self.states[state];t=s[0];x,y=w
        im=1;wm=1;v=x;out=0
        if t=='start':
            dest=('count',0);im=2
        elif t=='count':
            i=s[1]
            if a==3:dest=('inrew',i);im=0
            elif a in (1,2):
                if i==self.m:dest=('inrew',self.m+1);im=0
                else:dest=('count',i+1);im=2
            else:dest='NO'
        elif t=='inrew':
            if a==0:dest=('marker',s[1])
            else:dest=s;im=0
        elif t=='marker':
            j=s[1];v=2;wm=2
            dest=('load',j,0) if self.words[j] else ('seal',j)
        elif t=='load':
            j,i=s[1:];v=self.words[j][i];wm=2
            dest=('load',j,i+1) if i+1<len(self.words[j]) else ('seal',j)
        elif t=='seal':
            v=2;wm=0;dest=('wrew',s[1])
        elif t=='wrew':
            if x==2:dest=('copyenter',s[1])
            else:dest=s;wm=0
        elif t=='copyenter':
            wm=2;dest=('copy',s[1])
        elif t=='copy':
            if x==2:dest='YES'
            else:dest=s;out=x+1;wm=2
        else:raise AssertionError(s)
        z=self.q if dest=='YES' else self.q+1 if dest=='NO' else self.index[dest]
        return Row(z,(v,y,im,wm,1,out))
    def rows(self):
        return tuple(self.row(s,a,w) for s in range(self.q) for a in range(4)
                    for w in product(range(3),repeat=2))

rng=Random(1165)
checks=0;serialized=0;rowschecked=0
for m in [0,1,2,3,4,6,8,12,18,24,35]:
    short=[[rng.randrange(2) for j in range(n*n+3)] for n in range(m+1)]
    long=[rng.randrange(2) for j in range(m*m+7)]
    d=Dispatcher(short,long)
    # Test serialized row parsing for practical cutoff sizes as well as direct
    # exact native-step execution for all sizes.
    if m<=12:
        rs=d.rows()
        E=serialize(rs,d.q,2)
        q,parsed=parse(E,2)
        assert q==d.q and parsed==rs
        rowschecked+=len(rs)
        tr=lambda st,a,w:parsed[scan_index(st,a,w)]
        serialized+=len(E)
    else:
        tr=d.row
    for n in range(0,max(50,m+20)):
        out=short[n] if n<=m else long
        for i in range(12):
            F=tuple(rng.randrange(2) for _ in range(n))
            machine=Machine(F,2,d.q,tr)
            # Actual physical traversal/rewind/loader/copy bound independent m
            # in short branch. In long branch its literal size≤n²+7.
            bound=2*n+3*len(out)+12
            assert machine.run(bound)==d.q
            assert machine.out==out
            assert machine.t<=bound
            # Fixed inclusive polynomial clock (dummy evaluator only).
            assert machine.t<=(n+2)**5
            checks+=4
print('Exact native dispatch / loader / stub controls:',checks)
print('Serialized native transition rows checked:',rowschecked)
print('Serialized code bits checked:',serialized)

arith=0
for m in range(2,14):
    for n,c,k,u in product(range(m,25),range(1,4),range(1,4),range(1,4)):
        a=m**c;b=n+2
        assert m+a+n+2<=3*b**c
        assert 2**u*(3*b**c)**k<=b**(u+(c+2)*k)
        arith+=2
    for C,q,p in product(range(1,5),repeat=3):
        e=m**C
        assert ((e+2)**q+2)**p<=m**(((C+2)*q+2)*p)
        arith+=1
print('Exact arithmetic controls:',arith)
print('Total controls (excluding serialized bits):',checks+rowschecked+arith)
