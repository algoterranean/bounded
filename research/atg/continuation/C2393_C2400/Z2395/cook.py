"""Concrete gate-to-historical-raw-SAT compiler and subset sum instance reduction.
Witness map computes all actual gate values; reverse takes exact input prefix.
"""
from pathlib import Path
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N=Q.N
class Circuit:
    def __init__(self,n):
        assert n>=0
        self.n=n;self.g=[]
    def add(self,op,*args):
        assert all(0<=a<self.n+len(self.g) for a in args)
        assert len(args)=={'0':0,'1':0,'NOT':1,'AND':2,'OR':2,'XOR':2}[op]
        z=self.n+len(self.g);self.g.append((op,args));return z
    def evaluate(self,w):
        assert len(w)==self.n and set(w)<={0,1}
        v=list(w)
        for op,ins in self.g:
            vs=[v[i] for i in ins]
            y=(0 if op=='0' else 1 if op=='1' else 1-vs[0] if op=='NOT' else
               vs[0]&vs[1] if op=='AND' else vs[0]|vs[1] if op=='OR' else vs[0]^vs[1])
            v.append(y)
        return tuple(v)
    def cnf(self,o):
        """Tseitin clauses from exact disallowed input/output triples.
        Repeated gate input indices are allowed; generated tautologies harmless.
        """
        from itertools import product
        assert 0<=o<self.n+len(self.g)
        C=[]
        for j,(op,args) in enumerate(self.g,self.n):
            for bs in product((0,1),repeat=len(args)+1):
                vs=bs[:-1];y=bs[-1]
                want=(0 if op=='0' else 1 if op=='1' else 1-vs[0] if op=='NOT' else
                      vs[0]&vs[1] if op=='AND' else vs[0]|vs[1] if op=='OR' else vs[0]^vs[1])
                if y!=want:C.append(tuple((i,1-b) for i,b in zip(args+(j,),bs)))
        C.append(((o,1),))
        # Exact highest-name width even for unused input/gate.
        last=self.n+len(self.g)-1
        C.append(((last,0),(last,1)))
        return tuple(C)
    def raw(self,o):return Q.mark(N.encode_formula(self.cnf(o)))
    def forward(self,o,w):
        if len(w)!=self.n or not set(w)<={0,1}:return bytearray()
        a=self.evaluate(w)
        return Q.mark(a) if a[o] else bytearray()
    def backward(self,o,a):
        F=self.raw(o)
        assert Q.val(F,a)
        w=tuple(Q.unmark(a))[:self.n]
        assert self.evaluate(w)[o]
        return w

def subset(weights,goal):
    assert all(isinstance(w,int) and w>=0 for w in weights) and goal>=0
    C=Circuit(len(weights));z=C.add('0');one=C.add('1')
    B=max(1,(sum(weights)+goal).bit_length()+1)
    sums=[z]*B
    for i,w in enumerate(weights):
        carry=z;new=[]
        for j,s in enumerate(sums):
            a=i if w>>j&1 else z
            axb=C.add('XOR',s,a)
            new.append(C.add('XOR',axb,carry))
            g1=C.add('AND',s,a);g2=C.add('AND',axb,carry)
            carry=C.add('OR',g1,g2)
        sums=new
    # Enough width for all sums, no modular wrap.
    eq=one
    for j,s in enumerate(sums):
        e=s if goal>>j&1 else C.add('NOT',s)
        eq=C.add('AND',eq,e)
    return C,eq,B
