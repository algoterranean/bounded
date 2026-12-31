"""Literal finite-field rank→CNF with forward and reverse witnesses."""
from itertools import product
from pathlib import Path
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3209_C3216/D3210'))
import spectrum3210 as S
N=S.N
class CNF:
    def __init__(self,nb):
        self.nb=nb;self.next=nb;self.clauses=[];self.gates=[]
        self.zero=self.const(0);self.one=self.const(1)
    def fresh(self):i=self.next;self.next+=1;return i
    def const(self,b):
        w=self.fresh();self.clauses.append([(w,bool(b))]);self.gates.append(('c',w,b,None));return w
    def AND(self,a,b):
        if a==self.zero or b==self.zero:return self.zero
        if a==self.one:return b
        if b==self.one:return a
        w=self.fresh()
        self.clauses.extend([[(w,False),(a,True)],[(w,False),(b,True)],[(w,True),(a,False),(b,False)]])
        self.gates.append(('a',w,a,b));return w
    def XOR(self,a,b):
        if a==self.zero:return b
        if b==self.zero:return a
        if a==b:return self.zero
        w=self.fresh()
        self.clauses.extend([[(a,True),(b,True),(w,False)],[(a,True),(b,False),(w,True)],[(a,False),(b,True),(w,True)],[(a,False),(b,False),(w,False)]])
        self.gates.append(('x',w,a,b));return w
    def sx(self,ls):
        z=self.zero
        for a in ls:z=self.XOR(z,a)
        return z
    def eval(self,bits):
        assert len(bits)==self.nb and all(x in (0,1)for x in bits)
        v=list(bits)
        for op,w,a,b in self.gates:
            assert w==len(v)
            v.append(a if op=='c' else v[a]&v[b] if op=='a' else v[a]^v[b])
        assert len(v)==self.next
        return tuple(v)
    def literal_gate_check(self,v):
        if len(v)!=self.next or any(b not in (0,1)for b in v):return False
        # Exact native clause satisfaction of actual raw will force this.
        return self.eval(v[:self.nb])==tuple(v)
class Reduction:
    def __init__(self,T,d,k,fld):
        if type(k)is not int or k<0 or len(d)!=3 or any(type(t)is not int or t<1 for t in d):raise ValueError
        a,b,c=d;e=fld.bits;q=fld.q;L=sum(d)
        if len(T)!=a*b*c or any(type(x)is not int or not 0<=x<q for x in T):raise ValueError
        self.T=tuple(T);self.d=d;self.k=k;self.fld=fld;self.e=e;self.n=k*L
        self.C=CNF(self.n*e);C=self.C
        def OR(a,b):return C.XOR(C.XOR(a,b),C.AND(a,b))
        def neg(a):return C.XOR(a,C.one)
        def select(bits,v):
            z=C.one
            for j,a in enumerate(bits):z=C.AND(z,a if v>>j&1 else neg(a))
            return z
        def op(x,y,f):
            # Actual fixed truth table; invalid input codes return zero (guards below).
            z=[C.zero]*e
            U=[select(x,u)for u in range(q)];V=[select(y,v)for v in range(q)]
            for u in range(q):
                for v in range(q):
                    a=C.AND(U[u],V[v]);t=f(u,v)
                    for j in range(e):
                        if t>>j&1:z[j]=C.XOR(z[j],a)
            return z
        def coord(l,h):
            p=(l*L+h)*e
            return list(range(p,p+e))
        # Explicit range guards forbid every unused binary codeword.
        for l,h in product(range(k),range(L)):
            x=coord(l,h)
            for u in range(q,1<<e):
                C.clauses.append([(a,not bool(u>>j&1))for j,a in enumerate(x)])
        for i,j,h in product(range(a),range(b),range(c)):
            t=T[(i*b+j)*c+h]
            out=[C.zero]*e
            for l in range(k):
                prod=op(op(coord(l,i),coord(l,a+j),fld.mul),coord(l,a+b+h),fld.mul)
                out=op(out,prod,fld.add)
            C.clauses.extend([[(out[z],bool(t>>z&1))]for z in range(e)])
        C.clauses.extend([[(i,True),(i,False)]for i in range(C.next)])
        self.raw=N.encode_formula(C.clauses)
    def cp(self,w):
        f=self.fld
        if len(w)!=self.n or any(type(x)is not int or not 0<=x<f.q for x in w):return False
        a,b,c=self.d;L=sum(self.d)
        for i,j,h in product(range(a),range(b),range(c)):
            z=0
            for l in range(self.k):z=f.add(z,f.mul(f.mul(w[l*L+i],w[l*L+a+j]),w[l*L+a+b+h]))
            if z!=self.T[(i*b+j)*c+h]:return False
        return True
    def bits(self,w):
        if len(w)!=self.n or any(type(x)is not int or not 0<=x<self.fld.q for x in w):raise ValueError
        return tuple(x>>i&1 for x in w for i in range(self.e))
    def up(self,w):
        v=self.C.eval(self.bits(w))
        assert N.raw_verify(self.raw,v)==self.cp(w)
        return v
    def down(self,v):
        if not N.raw_verify(self.raw,v):return None
        assert self.C.literal_gate_check(v)
        w=tuple(sum(v[i+j]<<j for j in range(self.e))for i in range(0,self.n*self.e,self.e))
        assert self.cp(w)
        return w
    def decode(self,wire):
        if len(wire)!=self.n*self.e+1 or wire[-1]!=1 or any(b not in (0,1)for b in wire):return None
        w=tuple(sum(wire[i+j]<<j for j in range(self.e))for i in range(0,len(wire)-1,self.e))
        return w if all(x<self.fld.q for x in w)else None
