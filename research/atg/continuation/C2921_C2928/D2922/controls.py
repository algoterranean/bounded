"""Literal dense native circuit-dispatch compiler for finite raw length windows."""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
class Asm:
    def __init__(self):self.ops=[]
    def add(self,fn):i=len(self.ops);self.ops.append(fn);return i
    # Every native step explicitly preserves nonactive scanned cells.
    @staticmethod
    def instr(w,d,inp=1,mv=1,write=None):
        return (d, ((w[0] if write is None else write),*w[1:],inp,mv,1,1,1,1))
    def move(self,a,b,target,inp=False):
        d=2 if b>a else 0
        for _ in range(abs(b-a)):
            old=target
            target=self.add(lambda x,w,old=old,d=d,inp=inp:self.instr(w,old,inp=d if inp else 1,mv=1 if inp else d))
        return target
    def read_path(self,n,gates,out):
        # Wire names 0..n-1 input bits, then implicit gate ids.
        m=n+len(gates);assert 0<=out<m
        ret=self.add(lambda x,w:self.instr(w,'Y' if w[0]==2 else 'N'))
        target=self.move(m,out,ret)
        for j,g in reversed(list(enumerate(gates,n))):
            if isinstance(g,int):
                old=target
                target=self.add(lambda x,w,old=old,g=g:self.instr(w,old,mv=2,write=g+1))
            else:
                a,b=g;assert max(a,b)<j
                paths=[]
                for av in (0,1):
                    choices=[]
                    for bv in (0,1):
                        v=1-(av&bv);old=target
                        wr=self.add(lambda x,w,v=v,old=old:self.instr(w,old,mv=2,write=v+1))
                        choices.append(self.move(b,j,wr))
                    readb=self.add(lambda x,w,ch=tuple(choices):self.instr(w,ch[int(w[0]==2)]))
                    paths.append(self.move(a,b,readb))
                reada=self.add(lambda x,w,ch=tuple(paths):self.instr(w,ch[int(w[0]==2)]))
                target=self.move(j,a,reada)
        for _ in range(n):
            old=target
            target=self.add(lambda x,w,old=old:self.instr(w,old,inp=2,mv=2,write=x) if x in (1,2) else self.instr(w,'N'))
        old=target
        return self.add(lambda x,w,old=old:self.instr(w,old,inp=2))
    def compile(self,cs):
        maxn=len(cs)-1
        branches=[self.read_path(n,*spec) for n,spec in enumerate(cs)]
        nxt='N'
        for n in reversed(range(maxn+1)):
            recv=self.move(n+1,0,branches[n],True)
            old=nxt
            nxt=self.add(lambda x,w,recv=recv,old=old:self.instr(w,recv) if x==3 else self.instr(w,old,inp=2))
        old=nxt
        entry=self.add(lambda x,w,old=old:self.instr(w,old,inp=2))
        order=[entry]+[i for i in range(len(self.ops)) if i!=entry];q=len(order)
        ids={i:j for j,i in enumerate(order)}|{'Y':q,'N':q+1}
        rows=[]
        for i in order:
            for a in range(4):
              for w in product(range(3),repeat=5):
                d,act=self.ops[i](a,w);rows.append(N.Row(ids[d],act))
        E=N.serialize(rows,q,5);p=N.parse(E,5);assert p==(q,tuple(rows))
        return E,p

def ref(s,cs):
    g,o=cs[len(s)];v=list(s)
    for x in g:v.append(x if isinstance(x,int) else 1-(v[x[0]]&v[x[1]]))
    return bool(v[o])
def execute(E,p,s):
    q,rows=p;M=N.Machine(s,5,q,lambda z,a,w:rows[N.scan_index(z,a,w)])
    hist=[Q.snap(M)]
    while M.s<q and M.t<10000:M.step();hist.append(Q.snap(M))
    assert M.s>=q
    return M.s==q,hist
cs=[([1],0), ([(0,0)],1), ([(0,1)],2), ([(0,1),(3,2)],4)]
E,p=Asm().compile(cs);times=[]
for n in range(4):
  for s in product((0,1),repeat=n):
    y,h=execute(E,p,s);assert y==ref(s,cs);times.append(len(h)-1)
print('actual compiled NAND dispatch',p[0],'states',len(E),'code bits',len(times),'exhaustive inputs, max physical time',max(times))
# Native legal raw empty conjunction (SAT), empty clause (UNSAT). This
# finite window uses exact constant circuits by raw length, no fake solver.
C=[([int(n==0)],n) for n in range(7)]
E,p=Asm().compile(C)
for rows,expected in [([],True),([[]],False)]:
    f=N.encode_formula(rows);y,h=execute(E,p,f)
    assert y==expected==N.raw_verify(f,())
    d=p[0]+1; rec=Q.build(E,f,h,d,() if y else None)
    assert Q.check_q(E,Q.mark(f),Q.mark((1,)*d),Q.mark(()),rec,p)
    assert not Q.check_trace(E,Q.mark(f),rec.t,rec.trace[:-1],rec.yes,p)
    print('actual raw length',len(f),'sign',y,'physical time',rec.t,'code bits',len(E),'trace bits',len(rec.trace),'clock bits',len(rec.clock),'degree',d)
