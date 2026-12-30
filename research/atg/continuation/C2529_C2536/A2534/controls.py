"""Actual persistent gate-code teacher for adaptive modular residual proposals."""
from pathlib import Path
import sys,struct,random,hashlib
C=Path(__file__).resolve().parents[2]
# Load original literal ROOT2527 gate-code parser independently.
scope={"__name__":"root2527_parser"}
exec((C/"C2521_C2528/ROOT2527/controls.py").read_text(),scope)
eval_code=scope["eval_code"]

class DAG:
    def __init__(self,n):
        self.n=n;self.gates=[];self.z=self.add(0);self.o=self.add(1,self.z)
    def add(self,op,a=0,b=0):
        self.gates.append((op,a,b))
        return self.n+len(self.gates)-1
    def NOT(self,a):return self.add(1,a)
    def AND(self,a,b):return self.add(2,a,b)
    def OR(self,a,b):return self.add(3,a,b)
    def XOR(self,a,b):return self.AND(self.OR(a,b),self.NOT(self.AND(a,b)))
    def mux(self,bit,a,b):return self.OR(self.AND(self.NOT(bit),a),self.AND(bit,b))
    def const(self,v,t):return tuple(self.o if (v>>j)&1 else self.z for j in range(t))
    def plus(self,A,B):
        c=self.z;R=[]
        for a,b in zip(A,B):
            x=self.XOR(a,b);R.append(self.XOR(x,c))
            c=self.OR(self.AND(a,b),self.AND(x,c))
        return tuple(R)
    def mulconst(self,k,X):
        t=len(X);R=self.const(0,t)
        for j in range(t):
            if k>>j&1:R=self.plus(R,(self.z,)*j+X[:t-j])
        return R
    def mv(self,M,V):
        t=len(V[0]);R=[]
        for row in M:
            a=self.const(0,t)
            for k,v in zip(row,V):a=self.plus(a,self.mulconst(k,v))
            R.append(a)
        return R
    def term(self,T,t):
        order,mat,init,row=T
        V=[self.const(x,t) for x in init]
        for i in order:
            A=self.mv(mat[i][0],V);B=self.mv(mat[i][1],V)
            V=[tuple(self.mux(i,a,b) for a,b in zip(X,Y)) for X,Y in zip(A,B)]
        return self.mv([row],V)[0]
    def nonzero(self,V):
        z=self.z
        for i in V:z=self.OR(z,i)
        return z
    def sparse(self,points,ell):
        z=self.z
        neg=[self.NOT(i) for i in range(ell)]
        for x in points:
            a=self.o
            for i in range(ell):a=self.AND(a,i if (x>>i)&1 else neg[i])
            z=self.OR(z,a)
        return z
    def code(self,out):
        return struct.pack('<III',self.n,len(self.gates),out)+b''.join(struct.pack('<BII',*g) for g in self.gates)

def dot(a,b,M):return sum(x*y for x,y in zip(a,b))%M
def value(T,k,M):
    order,mat,init,row=T;v=init
    for i in order:v=tuple(dot(a,v,M) for a in mat[i][(k>>i)&1])
    return dot(row,v,M)

def descriptor(n,L,history,round):
    """Fixed deterministic adaptive Student source: its transcript-dependent
    coefficients and edits are computed from literal prior teacher bytes."""
    ell=(L-1).bit_length()
    rng=random.Random(int.from_bytes(hashlib.sha256(b''.join(history)+bytes([round])).digest(),"big"))
    t=2+round%2;M=2**t
    terms=[]
    for q in range(2):
        r=1+(round+q)%2
        order=list(range(ell));rng.shuffle(order)
        mat={i:tuple([[rng.randrange(M) for j in range(r)] for l in range(r)] for b in (0,1)) for i in order}
        init=tuple(rng.randrange(M) for l in range(r))
        # p-divisible row on every other term tests nonunit full-precision support
        row=tuple((rng.randrange(M)*(2 if q==0 else 1))%M for l in range(r))
        terms.append((order,mat,init,row))
    use=[i for i in range(len(history)) if rng.randrange(2)]
    points=rng.sample(range(L),min(round+1,3))
    return t,terms,use,points

checks=0;stability=0;hidden=0
for n,L in ((7,19),(10,39)):
    ell=(L-1).bit_length();D=DAG(n);history=[];outwires=[]
    for rr in range(4):
        t,terms,use,points=descriptor(n,L,history,rr);M=2**t
        # Student proposal directly evaluates actual previous teacher codes.
        prop=[]
        for j in range(L):
            base=sum(eval_code(history[i],j) for i in use)%2
            res=sum(value(T,j,M) for T in terms)%M
            hidden+=int(res!=0 and res%2==0)
            prop.append(base ^ int(res!=0) ^ int(j in points))
        # Teacher builds one persistent DAG with original previous outputs retained.
        start=len(D.gates);base=D.z
        for i in use:base=D.XOR(base,outwires[i])
        V=D.const(0,t)
        for T in terms:V=D.plus(V,D.term(T,t))
        out=D.XOR(D.XOR(base,D.nonzero(V)),D.sparse(points,ell))
        code=D.code(out)
        for j,b in enumerate(prop):
            assert eval_code(code,j)==b;checks+=1
        for i,old in enumerate(history):
            # Reuse prior output wire against enlarged DAG; literal readback
            # independently confirms the older circuit's entire prefix.
            enlarged=D.code(outwires[i])
            for j in range(L):
                assert eval_code(enlarged,j)==eval_code(old,j);stability+=1
        overhead=len(D.gates)-start
        bound=128*(ell+1)*sum(len(T[2])**2*t*t for T in terms)+32*len(use)+8*(len(points)+1)*(ell+1)+128
        assert overhead<=bound
        history.append(code);outwires.append(out)
        print("actual adaptive round",n,rr+1,"new gates",overhead,"cumulative",len(D.gates),"paid bound",bound)
    # Additional actual replies reuse old outwires; no new gates per round.
    before=len(D.gates)
    for rr in range(20):
        i=rr%len(outwires);code=D.code(outwires[i])
        for j in range(L):
            assert eval_code(code,j)==eval_code(history[i],j);stability+=1
    assert len(D.gates)==before
print("actual adaptive KPT proposal/preimage checks",checks)
print("literal persistent previous-output checks",stability,"positive even residual values",hidden)
