"""Actual ROOT3247 original-clause -> final-good guarded DAG implication,
explicit marked native ER source proof (not whole dense rank verifier)."""
from pathlib import Path
import sys
D0=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D0/'C3241_C3248/ROOT3247'))
sys.path.insert(0,str(D0/'C2537_C2544/R2537'))
import update3247 as U
from native_prefix import encode_proof,check_er_native
N=U.N
class Proof:
    def __init__(self,clauses,skip):self.db=list(map(frozenset,clauses));self.rec=[];self.skip=skip
    def add(self,c,r):self.db.append(frozenset(c));self.rec.append(r);return len(self.db)-1
    def resol(self,i,j,p):
        assert p in self.db[i]and -p in self.db[j]
        C=(self.db[i]-{p})|(self.db[j]-{-p})
        return self.add(C,['s',i,j,p,sorted(C)])
    def rup(self,C):
        C=frozenset(C)
        for i,c in enumerate(self.db):
            if i!=self.skip and c<=C:
                return i if c==C else self.add(C,['w',i,sorted(C)])
        env={abs(l):l<0 for l in C};forced=[]
        while True:
            go=False
            for j,D in enumerate(self.db):
                if j==self.skip:continue
                if any(abs(x)in env and env[abs(x)]==(x>0)for x in D):continue
                free=[x for x in D if abs(x)not in env]
                if not free:
                    cur=j
                    for v,r in reversed(forced):
                        if -v in self.db[cur]:cur=self.resol(cur,r,-v)
                    assert self.db[cur]<=C
                    return cur if self.db[cur]==C else self.add(C,['w',cur,sorted(C)])
                if len(free)==1:
                    v=free[0];env[abs(v)]=v>0;forced.append((v,j));go=True;break
            assert go,('RUP failed',C)
def build(clauses):
    raw=N.encode_formula(clauses);n,D=U.dag(raw);F=U.S.Raw.parse_raw(tuple(raw)+(1,))
    cs=[list(sorted(c))for c in F]
    cs.extend([[n+1],[-(D.t+1)]])
    for op,w,u,v in D.gates:
        w+=1
        if op=='const':cs.append([w if u else -w]);continue
        u+=1;v+=1
        if op=='mul':cs.extend([[-w,u],[-w,v],[w,-u,-v]])
        else:cs.extend([[u,v,-w],[u,-v,w],[-u,v,w],[-u,-v,-w]])
    bad=D.gates[-1][1]+1
    cs.append([bad]);sidx=len(cs)-1;P=Proof(cs,sidx)
    # Identify actual clause product/satisfied wire positions from exact DAG.
    idx=5+4*D.n;prev=n
    for C in F:
        for l in sorted(C):idx+=1+(l>0)
        op,s,_,_=D.gates[idx];assert op=='add'
        op,good,old,sat=D.gates[idx+1];assert(op,old,sat)==('mul',prev,s);prev=good
        cur=P.rup(C)
        if not C:return finish(cs,P,cur)
        for l in sorted(C):
            # Under literal l, the actual clause falsifier product vanishes.
            imp=P.rup([-l,s+1])
            if l in P.db[cur]:cur=P.resol(cur,imp,l)
        if P.db[cur]!={s+1}:cur=P.rup([s+1])
        idx+=2
    assert D.gates[idx][0]=='add' and D.gates[idx][3]==prev
    neg=P.rup([-bad]);last=P.resol(sidx,neg,bad)
    return finish(cs,P,last)
def finish(cs,P,last):
    assert not P.db[last]
    raw=tuple(N.encode_formula([[(abs(l)-1,l>0)for l in sorted(set(C))]for C in cs]))+(1,)
    z=encode_proof(P.rec,last);assert check_er_native(raw,z)
    return len(raw),len(z),len(P.rec)
tot=[0,0,0]
for C in [[],[[(0,1)]],[[(0,1),(1,1)],[(0,0),(2,1)]],[[(0,0),(0,1)]],[[]]]:
    x=build(C);print('actual source residual miter',x,flush=True)
    for i,k in enumerate(x):tot[i]+=k
print('total source raw bits, explicit ER bits, records',tot)
