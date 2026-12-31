"""Actual marked ER proofs of fixed Boolean identities used by CP lift.
Each proof resolves full local truth table only (constant arity), NOT source SAT."""
from pathlib import Path
from itertools import product
import sys
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C2537_C2544/R2537'))
sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
from native_prefix import encode_proof,check_er_native
import update3247 as U
N=U.N
class CNF:
    def __init__(self,n):self.n=n;self.C=[];self.zero=self.fresh();self.one=self.fresh();self.add(-self.zero);self.add(self.one)
    def fresh(self):self.n+=1;return self.n
    def add(self,*l):self.C.append(frozenset(l))
    def AND(self,a,b):
        z=self.fresh();self.add(-z,a);self.add(-z,b);self.add(z,-a,-b);return z
    def XOR(self,a,b):
        z=self.fresh();self.add(a,b,-z);self.add(a,-b,z);self.add(-a,b,z);self.add(-a,-b,-z);return z
    def eq(self,a,b):self.add(-a,b);self.add(a,-b)
    def ne(self,a,b):self.add(a,b);self.add(-a,-b)
    def proof(self):
        db=self.C.copy();rec=[]
        def save(c,r):db.append(c);rec.append(r);return len(db)-1
        ids={}
        for a in product((0,1),repeat=self.n):
            B=frozenset(-i-1 if b else i+1 for i,b in enumerate(a))
            k=next(i for i,c in enumerate(self.C)if c<=B)
            if db[k]!=B:k=save(B,['w',k,sorted(B)])
            ids[a]=k
        for i in reversed(range(self.n)):
            new={}
            for a in product((0,1),repeat=i):
                l=ids[a+(0,)];r=ids[a+(1,)];p=i+1
                C=(db[l]-{p})|(db[r]-{-p})
                new[a]=save(C,['s',l,r,p,sorted(C)])
            ids=new
        k=ids[()];assert not db[k]
        raw=tuple(N.encode_formula([[(abs(x)-1,x>0)for x in sorted(c)]for c in self.C]))+(1,)
        word=encode_proof(rec,k);assert check_er_native(raw,word)
        return len(raw),len(word),len(rec),self.n
# Actual normalized ST block equation templates (not invented matrix shape).
cases=[('add',2,0,1),('mul',2,0,1),('eq',2,0,None),('const',2,0,None),('const',2,1,None)]
total=[0]*4
def report(name,C):
    out=C.proof()
    for i,x in enumerate(out):total[i]+=x
    print(name,out,flush=True)
for eq in cases:
    R=U.ST.compile_system([eq]);op,w,u,v=R.normalized[0];M0=R.blocks[0]
    vs=sorted({s[1]for row in M0 for s in row if isinstance(s,tuple)})
    C=CNF(len(vs));ix={x:i+1 for i,x in enumerate(vs)}
    def bit(x):return ix[x[1]]if isinstance(x,tuple)else C.one if x else C.zero
    M=[[bit(x)for x in row]for row in M0]
    rhs= C.XOR(ix[u],ix[v]) if op=='add' else C.AND(ix[u],ix[v])if op=='mul' else ix[u]if op=='eq' else C.one if u else C.zero
    C.eq(ix[w],rhs)
    rhs2=C.XOR(C.AND(M[2][0],M[0][2]),C.AND(M[2][1],M[1][2]))
    C.ne(M[2][2],rhs2);report('ST '+str(eq),C)
for mode in ('xor_assoc','xor_comm','xor_cancel','xor_zero','xor_self','and_assoc','and_comm','and_idem','and_one','and_zero','distrib'):
    C=CNF(3);a,b,c=1,2,3
    if mode=='xor_assoc':l=C.XOR(C.XOR(a,b),c);r=C.XOR(a,C.XOR(b,c))
    if mode=='xor_comm':l=C.XOR(a,b);r=C.XOR(b,a)
    if mode=='xor_cancel':l=C.XOR(C.XOR(a,b),b);r=a
    if mode=='xor_zero':l=C.XOR(a,C.zero);r=a
    if mode=='xor_self':l=C.XOR(a,a);r=C.zero
    if mode=='and_assoc':l=C.AND(C.AND(a,b),c);r=C.AND(a,C.AND(b,c))
    if mode=='and_comm':l=C.AND(a,b);r=C.AND(b,a)
    if mode=='and_idem':l=C.AND(a,a);r=a
    if mode=='and_one':l=C.AND(a,C.one);r=a
    if mode=='and_zero':l=C.AND(a,C.zero);r=C.zero
    if mode=='distrib':l=C.AND(a,C.XOR(b,c));r=C.XOR(C.AND(a,b),C.AND(a,c))
    C.ne(l,r);report(mode,C)
print("total raw bits, ER proof bits, explicit proof records, local vars",total)
