"""Actual affine profile refutations with checked traces, plus ER XOR addition templates."""
from pathlib import Path
import itertools,random
here=Path(__file__).resolve().parent
p=here.parents[1]/'C1985_C1992/Z1987/check.py'
ns={'__file__':str(p),'__name__':'z1987_support'}
exec(p.read_text().rsplit('for _ in range(100):',1)[0],ns)
a=ns['a'];solve=ns['solve'];dot=ns['dot'];basis=ns['basis'];rng=random.Random(2003)
S=dict(negative_proofs=0,positive_controls=0,trace_nodes=0,affine_steps=0,split_steps=0,
       dead_leaves=0,forged_reject=0,er_lines=0,er_gates=0,er_additions=0,
       wide_parity=0,budget_unknown=0)
def groups(F):
    G={}
    for i,C in enumerate(a.parse(F)):
        ids=tuple(sorted({v for v,b in C}))
        G.setdefault(ids,[]).append((i,C))
    return list(G.items())
def profile(AB,ids,C,n):
    rows,rhs=zip(*AB) if AB else ((),())
    allowed=[];att=[]
    for z in range(1<<len(ids)):
        if solve(tuple(rows)+tuple(1<<v for v in ids),tuple(rhs)+tuple((z>>j)&1 for j in range(len(ids))),n) is not None:
            att.append(z)
            if all(any(((z>>ids.index(v))&1)==b for v,b in c) for _,c in C):allowed.append(z)
    return att,allowed
def row_form(mask,ids):return sum(1<<v for j,v in enumerate(ids) if mask>>j&1)
def generate(F,cap=10000):
    n=a.width(a.parse(F));G=groups(F);used=0
    if any(len(ids)>3 for ids,C in G):return None
    def rec(AB):
        nonlocal used
        used+=1
        if used>cap:return None
        first=None
        for i,(ids,C) in enumerate(G):
            att,allow=profile(AB,ids,C,n)
            if not allow:return ('dead',i)
            if len(allow)==len(att):continue
            if first is None:first=(ids,att,allow)
            # derive all local affine consequences; take first strict shrink.
            for h in range(1,1<<len(ids)):
                b=dot(h,allow[0])
                if all(dot(h,z)==b for z in allow) and any(dot(h,z)!=b for z in att):
                    child=rec(AB+((row_form(h,ids),b),))
                    return None if child is None else ('aff',i,h,b,child)
        if first is None:return None # complete satisfying cell
        ids,att,allow=first
        H=[z^att[0] for z in att if all((v^z^att[0]) in allow for v in allow)]
        for h in range(1,1<<len(ids)):
            if any(dot(h,z) for z in H) or len({dot(h,z) for z in att})<2:continue
            r=row_form(h,ids)
            L=rec(AB+((r,0),));R=rec(AB+((r,1),))
            if L is None or R is None:return None
            return ('split',r,L,R)
        raise AssertionError('must split')
    return rec(())
def verify(F,T,report=False):
    n=a.width(a.parse(F));G=groups(F);seen=0
    if any(len(ids)>3 for ids,C in G):return False
    def rec(AB,t):
        nonlocal seen
        if not isinstance(t,tuple) or not t:return False
        seen+=1
        if t[0]=='dead' and len(t)==2:
            i=t[1]
            if not isinstance(i,int) or not 0<=i<len(G):return False
            ids,C=G[i];att,allow=profile(AB,ids,C,n)
            if report:S['dead_leaves']+=1
            return not allow
        if t[0]=='aff' and len(t)==5:
            _,i,h,b,ch=t
            if not isinstance(i,int) or not 0<=i<len(G):return False
            ids,C=G[i]
            if not isinstance(h,int) or not 0<h<1<<len(ids) or b not in (0,1):return False
            att,allow=profile(AB,ids,C,n)
            if not allow or any(dot(h,z)!=b for z in allow) or not any(dot(h,z)!=b for z in att):return False
            if report:S['affine_steps']+=1
            return rec(AB+((row_form(h,ids),b),),ch)
        if t[0]=='split' and len(t)==4:
            _,r,L,R=t
            if not isinstance(r,int) or not 0<r<1<<n:return False
            rows,rhs=zip(*AB) if AB else ((),())
            if any(solve(tuple(rows)+(r,),tuple(rhs)+(b,),n) is None for b in (0,1)):return False
            if report:S['split_steps']+=1
            return rec(AB+((r,0),),L) and rec(AB+((r,1),),R)
        return False
    ok=rec((),T)
    if report:S['trace_nodes']+=seen
    return ok
for _ in range(100):
    n=rng.randrange(1,7);C=[]
    for j in range(rng.randrange(1,11)):
        C.append(tuple((v,rng.randrange(2)) for v in rng.sample(range(n),rng.randrange(1,min(n,3)+1))))
    F=a.encode(tuple(C));m=a.width(a.parse(F))
    sat=any(a.verify(F,a.mark(w)) for w in itertools.product((0,1),repeat=m))
    T=generate(F)
    if sat:assert T is None;S['positive_controls']+=1
    else:assert T and verify(F,T,True);S['negative_proofs']+=1
# Actual nonlinear pigeonhole contradiction: no initial affine contraction;
# genuine split and both branches closed.
C=[((2*i,1),(2*i+1,1)) for i in range(3)]
C.extend(((2*i+h,0),(2*j+h,0)) for i,j in itertools.combinations(range(3),2) for h in (0,1))
F=a.encode(tuple(C));T=generate(F);assert T and T[0]=='split' and verify(F,T,True)
S['negative_proofs']+=1
assert not verify(F,('split',T[1],T[2],('dead',999)));S['forged_reject']+=1
def parity_cl(ids,b):
    return tuple(tuple((v,1-((z>>j)&1)) for j,v in enumerate(ids))
                 for z in range(1<<len(ids)) if z.bit_count()%2!=b)
# Large actual inconsistent XOR cycle encoded as raw width-two clauses;
# no root assignment enumeration, one contraction per edge.
for n in (8,16,32):
    C=[]
    for i in range(n-1):C.extend(parity_cl((i,i+1),0))
    C.extend(parity_cl((0,n-1),1))
    F=a.encode(tuple(C));T=generate(F);assert T and verify(F,T,True)
    S['wide_parity']+=1
    if T[0]=='aff':
        bad=(T[0],T[1],T[2],T[3]^1,T[4]);assert not verify(F,bad);S['forged_reject']+=1
    assert generate(F,1) is None;S['budget_unknown']+=1
# Actual ER gate addition proof compiler. All clauses explicit and checked.
def canon(C):return frozenset(C)
def taut(C):return any((v,b^1) in C for v,b in C)
def evalcl(C,d):return any(d[v]==b for v,b in C)
class ER:
    def __init__(self,n):
        self.n=n;self.log=[];self.gates=[];self.cache={};self.orig=[]
        self.zero=self.fresh();self.z=self.input(((self.zero,0),))
    def fresh(self):
        v=self.n;self.n+=1;return v
    def input(self,C):
        C=canon(C);i=len(self.log);self.log.append((C,('input',len(self.orig))));self.orig.append(C);return i
    def xor(self,x,y):
        z=self.fresh();ids=[]
        for q in itertools.product((0,1),repeat=3):
            if q[2]!=q[0]^q[1]:
                C=canon(((x,1-q[0]),(y,1-q[1]),(z,1-q[2])))
                i=len(self.log);self.log.append((C,('gate',len(self.gates),q)));ids.append(i)
        self.gates.append((x,y,z));return z,ids
    def wk(self,i,C):
        C=canon(C);assert self.log[i][0]<=C
        j=len(self.log);self.log.append((C,('wk',i)));return j
    def res(self,i,j,v,b):
        P=self.log[i][0];Q=self.log[j][0]
        assert (v,b) in P and (v,b^1) in Q
        C=(P-{(v,b)})|(Q-{(v,b^1)})
        k=len(self.log);self.log.append((C,('res',i,j,v,b)));return k
    def tau(self,C):
        C=canon(C);assert taut(C);k=len(self.log);self.log.append((C,('tau',)));return k
    def derive(self,target,ps):
        # Constant local truth-table template, with checked resolution.
        target=canon(target)
        if taut(target):return self.tau(target)
        vs=sorted({v for i in ps for v,b in self.log[i][0]}|{v for v,b in target})
        fixed={v:b^1 for v,b in target};free=[v for v in vs if v not in fixed]
        def rec(j,d):
            if j==len(free):
                d=fixed|d
                hit=next((i for i in ps if not evalcl(self.log[i][0],d)),None)
                assert hit is not None,(target,ps,d)
                return self.wk(hit,((v,b^1) for v,b in d.items()))
            v=free[j];L=rec(j+1,d|{v:0});R=rec(j+1,d|{v:1})
            return self.res(L,R,v,1)
        ans=rec(0,{});assert self.log[ans][0]==target;return ans
    def par(self,row,n):
        if row in self.cache:return self.cache[row]
        W=[self.zero];D=[[]]
        for j in range(n):
            if row>>j&1:u,ids=self.xor(W[-1],j)
            else:u,ids=W[-1],[]
            W.append(u);D.append(ids)
        self.cache[row]=(W,D);return W,D
    def add(self,A,B,n):
        C=A^B;X,DX=self.par(A,n);Y,DY=self.par(B,n);Z,DZ=self.par(C,n)
        last=[]
        for q in range(8):
            if q.bit_count()%2:
                cl=canon((v,1-((q>>i)&1)) for i,v in enumerate((X[0],Y[0],Z[0])))
                last.append(self.derive(cl,[self.z]))
        for j in range(1,n+1):
            now=[]
            for q in range(8):
                if q.bit_count()%2:
                    cl=canon((v,1-((q>>i)&1)) for i,v in enumerate((X[j],Y[j],Z[j])))
                    now.append(self.derive(cl,last+DX[j]+DY[j]+DZ[j]))
            last=now
        return X[-1],Y[-1],Z[-1],last
    def check(self):
        gs=[z for x,y,z in self.gates]
        if len(set(gs))!=len(gs) or any(z<=self.zero or z<=max(x,y) for x,y,z in self.gates):return False
        if gs!=sorted(gs):return False
        for k,(cl,r) in enumerate(self.log):
            t=r[0]
            if t=='input':
                if cl!=self.orig[r[1]]:return False
            elif t=='gate':
                _,j,q=r;x,y,z=self.gates[j]
                if z<=max(x,y) or q[2]==q[0]^q[1]:return False
                if cl!=canon(((x,1-q[0]),(y,1-q[1]),(z,1-q[2]))):return False
            elif t=='wk':
                if not 0<=r[1]<k or not self.log[r[1]][0]<=cl:return False
            elif t=='tau':
                if not taut(cl):return False
            elif t=='res':
                _,i,j,v,b=r
                if not 0<=i<k or not 0<=j<k:return False
                P,Q=self.log[i][0],self.log[j][0]
                if (v,b) not in P or (v,b^1) not in Q:return False
                if cl!=(P-{(v,b)})|(Q-{(v,b^1)}):return False
            else:return False
        return True
for n in (5,8,16):
    E=ER(n)
    for _ in range(4):
        A=rng.randrange(1<<n);B=rng.randrange(1<<n)
        x,y,z,proof=E.add(A,B,n);assert E.check()
        # Actual joint units A=0,B=1 imply sum row C=1.
        i=E.input(((x,0),));j=E.input(((y,1),))
        k=E.derive(((z,1),),proof+[i,j]);assert E.log[k][0]==canon(((z,1),))
        assert E.check();S['er_additions']+=1
    S['er_lines']+=len(E.log);S['er_gates']+=len(E.gates)
print(S)
