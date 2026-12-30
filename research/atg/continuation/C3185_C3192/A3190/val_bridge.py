"""Exact paid F-to-Val circuit specialization certificates in old ER grammar.
No proof that any positive raw is UNSAT; each miter includes the negative
output assertion on the deterministic direct Val circuit.
"""
from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2537_C2544/R2537'))
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
from native_prefix import encode_proof,check_er_native
import packed_q as Q
N=Q.N

class Bridge:
    def __init__(self,F):
        self.n=max(abs(l)for c in F for l in c)
        self.initial=[frozenset(c)for c in F];self.db=None;self.rec=[];self.gates=[]
    def gate(self,a,b):
        self.n+=1;z=self.n
        loc=len(self.initial);self.initial += [frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))]
        self.gates.append((z,a,b))
        return z,(loc,loc+1,loc+2)
    def make_or(self,C):
        assert C
        x=C[0];steps=[]
        for y in C[1:]:
            z,ds=self.gate(-x,-y);steps.append((x,y,-z,ds[0],ds[1]));x=-z
        return x,steps
    def make(self,F):
        ordata=[self.make_or(C)for C in F];x=ordata[0][0];anddata=[]
        for a,_ in ordata[1:]:
            z,ds=self.gate(x,a);anddata.append((x,a,z,ds[2]));x=z
        self.output=x;negout=len(self.initial);self.initial.append(frozenset((-x,)))
        self.db=self.initial.copy()
        return ordata,anddata,negout
    def add(self,c,r):
        self.db.append(frozenset(c));self.rec.append(r);return len(self.db)-1
    def taut(self,a):
        return self.add({a,-a},['t',[-a,a]])
    def resolve(self,i,j,p):
        A=self.db[i];B=self.db[j];assert p in A and -p in B
        c=(A-{p})|(B-{-p})
        return self.add(c,['s',i,j,p,sorted(c)])
    def clause_implications(self,C,steps):
        # For each original literal l, derive ¬l∨final_OR.
        out=C[0];imp={out:self.taut(out)}
        for x,y,z,dx,dy in steps:
            assert x==out
            imp={l:self.resolve(r,dx,x)for l,r in imp.items()}
            imp[y]=dy;out=z
        return out,imp
    def prove(self,F):
        ordata,andsteps,negout=self.make(F);units={}
        for i,C in enumerate(F):
            out,imp=self.clause_implications(C,ordata[i][1])
            assert out==ordata[i][0]
            cur=i
            if len(C)>1:
                for l in set(C):
                    cur=self.resolve(cur,imp[l],l)
            assert self.db[cur]=={out}
            units[out]=cur
        for x,y,z,i in andsteps:
            cur=self.resolve(i,units[x],-x)
            if -y in self.db[cur]:cur=self.resolve(cur,units[y],-y)
            assert self.db[cur]=={z};units[z]=cur
        last=self.resolve(units[self.output],negout,self.output)
        assert not self.db[last]
        raw=Q.mark(N.encode_formula([[(abs(x)-1,x>0)for x in sorted(c)]for c in self.initial]))
        proof=encode_proof(self.rec,last)
        assert check_er_native(raw,proof)
        return raw,proof,len(self.gates),len(self.rec)

def eval_gate(F,A,Z):
    x=dict(zip(range(1,len(A)+1),map(bool,A)))
    def val(l):return x[abs(l)]==(l>0)
    for z,a,b in Z.gates:x[z]=val(a)and val(b)
    return val(Z.output)
