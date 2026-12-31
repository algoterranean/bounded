"""Fixed polynomial-basis field, with exhaustive fixed-size field validation."""
from itertools import product
class Field:
    def __init__(self,p,f):
        assert p>=2 and all(p%d for d in range(2,p)) and len(f)>=2 and f[-1]==1 and all(0<=x<p for x in f)
        self.p=p;self.f=tuple(f);self.e=len(f)-1;self.q=p**self.e
        self.bits=(self.q-1).bit_length()
        # Fixed-field table validation; every nonzero element invertible iff no zero divisors.
        A=[[self.add(x,y)for y in range(self.q)]for x in range(self.q)];M=[[self.mul(x,y)for y in range(self.q)]for x in range(self.q)];N=[self.neg(x)for x in range(self.q)]
        self.add=lambda x,y:A[x][y]
        self.mul=lambda x,y:M[x][y]
        self.neg=lambda x:N[x]
        self.inverses={x:next((y for y in range(1,self.q)if self.mul(x,y)==1),None)for x in range(1,self.q)}
        assert all(v is not None for v in self.inverses.values())
    def digits(self,a):return [(a//self.p**i)%self.p for i in range(self.e)]
    def pack(self,a):return sum((x%self.p)*self.p**i for i,x in enumerate(a))
    def add(self,a,b):return self.pack([x+y for x,y in zip(self.digits(a),self.digits(b))])
    def neg(self,a):return self.pack([-x for x in self.digits(a)])
    def sub(self,a,b):return self.add(a,self.neg(b))
    def mul(self,a,b):
        t=[0]*(2*self.e-1)
        for i,x in enumerate(self.digits(a)):
            for j,y in enumerate(self.digits(b)):t[i+j]=(t[i+j]+x*y)%self.p
        for i in range(len(t)-1,self.e-1,-1):
            for j in range(self.e):t[i-self.e+j]=(t[i-self.e+j]-t[i]*self.f[j])%self.p
        return self.pack(t[:self.e])
    def inv(self,a):return self.inverses[a]
