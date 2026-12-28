"""Checked finite-basis EF-to-A1518 signed-AND ER compiler.
Actual raw CNF codec and existing ER checker. No SAT search over arbitrary inputs:
bounded local consequence resolution only for finite axiom/MP skeletons."""
from pathlib import Path
import importlib.util,sys
from random import Random
from itertools import product
from contextlib import redirect_stdout
from io import StringIO
q=Path(__file__).resolve().parents[2]/"C1649_C1656/L1654/check.py"
s0=importlib.util.spec_from_file_location("cross1654",q);M=importlib.util.module_from_spec(s0)
with redirect_stdout(StringIO()):s0.loader.exec_module(M)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
spec=importlib.util.spec_from_file_location('proofkeys1662',p);K=importlib.util.module_from_spec(spec);sys.modules[spec.name]=K;spec.loader.exec_module(K)
V=lambda i:('v',i)
N=lambda a:('n',a)
I=lambda a,b:('i',a,b)
L=lambda l:V(l) if l>0 else N(V(-l))
def formula_clause(ls):
    if len(ls)==1:return L(ls[0])
    return I(L(-ls[0]),formula_clause(ls[1:]))
P=('p',0);Q=('p',1);R=('p',2)
schemas=(I(P,I(Q,P)), I(I(P,I(Q,R)),I(I(P,Q),I(P,R))), I(I(N(P),N(Q)),I(Q,P)))
def subst(t,ss):
    if t[0]=='p':return ss[t[1]]
    if t[0]=='n':return N(subst(t[1],ss))
    return I(subst(t[1],ss),subst(t[2],ss))
def neg_lit_value(l,d):return d.get(abs(l))==(l<0)
class Compiler:
    def __init__(self,n,C):
        self.base=n;self.n=n;self.C=list(C);self.rows=list(C);self.out=[];self.lines=[]
        self.alias={i:i for i in range(1,n+1)};self.cache={};self.gates={}
        self.local_calls=0;self.local_maxvars=0;self.local_res=0;self.prem_res=0
    def land(self,a,b):
        key=tuple(sorted((a,b)))
        if key in self.cache:return self.cache[key][0]
        self.n+=1;z=self.n;j=len(self.rows)
        self.out.append(['e',a,b]);self.rows.extend([frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))])
        self.cache[key]=(z,(j,j+1,j+2));self.gates[z]=(a,b,(j,j+1,j+2));return z
    def lit(self,t):
        assert type(t) is tuple
        if t[0]=='v' and len(t)==2:return self.alias[t[1]]
        if t[0]=='n' and len(t)==2:return -self.lit(t[1])
        if t[0]=='i' and len(t)==3:return -self.land(self.lit(t[1]),-self.lit(t[2]))
        raise ValueError('invalid formula')
    def addres(self,a,b,p):
        c=self.rows[a];d=self.rows[b];assert p in c and -p in d
        self.out.append(['r',a,b,p]);self.rows.append((c-{p})|(d-{-p}));return len(self.rows)-1
    def gate(self,t):
        assert t[0]=='i';z=-self.lit(t)
        return self.gates[z][2]
    def scope(self,pattern,ss):
        if pattern[0]=='p':return []
        if pattern[0]=='n':return self.scope(pattern[1],ss)
        return list(self.gate(subst(pattern,ss)))+self.scope(pattern[1],ss)+self.scope(pattern[2],ss)
    def local(self,idx,target):
        # All selected clauses are actual already-derived rows. Prove a
        # subclause of target unit using a constant-variable split tree.
        idx=tuple(dict.fromkeys(idx))
        vs=sorted(set(abs(l) for j in idx for l in self.rows[j])-{abs(target)})
        assert len(vs)<=20  # finite Hilbert basis skeleton bound, independent of substituted formula size
        self.local_calls+=1;self.local_maxvars=max(self.local_maxvars,len(vs)+1);start=len(self.out)
        def rec(k,d):
            if k==len(vs):
                for j in idx:
                    if all(neg_lit_value(l,d) for l in self.rows[j]):return j
                raise ValueError('not entailed local step')
            v=vs[k];a=rec(k+1,d|{v:False})
            if v not in self.rows[a]:return a
            b=rec(k+1,d|{v:True})
            if -v not in self.rows[b]:return b
            return self.addres(a,b,v)
        j=rec(0,{abs(target):target<0});self.local_res+=len(self.out)-start
        assert self.rows[j]<=frozenset({target})
        return j
    def premise(self,i,ls):
        assert frozenset(ls)==self.C[i] and len(set(ls))==len(ls) and ls
        f=formula_clause(ls);self.lit(f);j=i;tail=L(ls[-1]);b=self.lit(tail)
        for a in reversed(ls[:-1]):
            f0=I(L(-a),tail);z=self.lit(f0);r1,r2,r3=self.gate(f0)
            assert frozenset((z,-a))==self.rows[r1] and frozenset((z,-b))==self.rows[r2]
            j=self.addres(j,r1,a);j=self.addres(j,r2,b);self.prem_res+=2
            tail=f0;b=z
        assert tail==f and self.rows[j]==frozenset({b})
        self.lines.append((f,j));return len(self.lines)-1
    def ax(self,k,ss,f):
        assert k in range(3) and f==subst(schemas[k],ss)
        z=self.lit(f);j=self.local(self.scope(schemas[k],ss),z)
        self.lines.append((f,j));return len(self.lines)-1
    def mp(self,i,j,f):
        a,ra=self.lines[i];b,rb=self.lines[j]
        assert b==I(a,f)
        z=self.lit(f);k=self.local([ra,rb,*self.gate(b)],z)
        self.lines.append((f,k));return len(self.lines)-1
    def extend(self,k,f):
        assert k not in self.alias
        self.alias[k]=self.lit(f)  # substitution sound, no new ER gate
        a=V(k);ret=[]
        for u,v in ((a,f),(f,a)):
            g=I(u,v);z=self.lit(g);j=self.local(self.gate(g),z)
            self.lines.append((g,j));ret.append(len(self.lines)-1)
        return tuple(ret)
    def finish(self,i,j):
        a,ra=self.lines[i];b,rb=self.lines[j];assert b==N(a)
        if self.rows[ra] and self.rows[rb]:
            p=self.lit(a);self.addres(ra,rb,p)
        assert K.check_er(self.base,self.C,self.out)
# Actual raw control formulas use two left or right literals constrained to
# contradictory conjunction plus another side genuine unit; mixed proof
# uses MP through other-side antecedent before the final contradiction.
rng=Random(1662)
def random_formula(n,depth):
    if depth==0:return V(rng.randrange(1,n+1))
    a=random_formula(n,depth-1)
    return N(a) if rng.randrange(3)==0 else I(a,random_formula(n,depth-1))
def flatten(c):
    # Hoist actual extension axioms; they reference only earlier variables,
    # not resolution rows. Renumber every resolution reference.
    init=list(c.C);mapping={i:i for i in range(len(init))};old=len(init);n=c.base
    gseq=[]
    for op in c.out:
        if op[0]=='e':
            n+=1;a,b=op[1:];j=len(init)
            gseq.append((n,a,b));init.extend([frozenset((-n,a)),frozenset((-n,b)),frozenset((n,-a,-b))])
            mapping.update({old+k:j+k for k in range(3)});old+=3
        else:old+=1
    assert tuple((v,a,b)for v,(a,b,_)in c.gates.items())==tuple(gseq)
    steps=[];old=len(c.C)
    for op in c.out:
        if op[0]=='e':old+=3
        else:
            _,i,j,l=op;mapping[old]=len(init)+len(steps);steps.append((mapping[i],mapping[j],l));old+=1
    assert M.checked_proof(init,steps)[-1]==frozenset()
    return init,steps,gseq
cases=rows=extensions=mpuses=axioms=source_raw=locals=mx=0
pipeline=leafchecks=0
for i in range(150):
    # Actual original raw F and G separately encode private variables; rename G
    # to variable 3 for the proof. F is x AND z AND (not x OR not z).
    fr=K.encode((((0,True),),((1,True),),((0,False),(1,False))))
    gr=K.encode((((0,True),),))
    F=K.clauses_int(K.parse(fr));G=[frozenset(l+2 if l>0 else l-2 for l in c) for c in K.clauses_int(K.parse(gr))]
    assert F==[frozenset({1}),frozenset({2}),frozenset({-1,-2})] and G==[frozenset({3})]
    assert not any(K.verify(fr,K.mark(bs)) for bs in product((0,1),repeat=2))
    assert K.verify(gr,K.mark((1,)))
    C=F+G;c=Compiler(3,C);source_raw+=2
    a=c.premise(0,[1]);b=c.premise(1,[2]);imp=c.premise(2,[-1,-2]);y=c.premise(3,[3])
    x=V(1);z=V(2);w=V(3)
    # Actual mixed derivation through right premise w.
    h=I(x,I(w,x));i0=c.ax(0,(x,w),h);i1=c.mp(a,i0,I(w,x));a2=c.mp(y,i1,x)
    # Add explicit finite basis A2/A3 on arbitrary substituted long formulas.
    k=random_formula(3,3);j=random_formula(3,3);m=random_formula(3,3)
    c.ax(1,(k,j,m),subst(schemas[1],(k,j,m)))
    c.ax(2,(k,j),subst(schemas[2],(k,j)))
    # Extension alias and actual MP through both implication directions.
    e0,e1=c.extend(1000,x);a3=c.mp(a2,e1,V(1000));a4=c.mp(a3,e0,x)
    nz=c.mp(a4,imp,N(z));c.finish(b,nz)
    # Actual emitted ER proof feeds L1654 leaf-restriction pipeline.
    fi,st,gs=flatten(c);owner={1:0,2:0,3:1}|{v:0 for v,_,_ in gs}
    cross={abs(t)for v,a,b in gs for t in (a,b) if owner[abs(t)]!=owner[v]}
    assert cross=={3}
    origins=[0,0,0,1]+[0]*(len(fi)-4)
    sides=[M.restricted(fi,st,{3:bit},owner,origins)for bit in (False,True)]
    assert sides[1]==0 and 0 in sides;pipeline+=1;leafchecks+=2
    # tampered proof rejected by actual pinned checker (invalid row reference)
    bad=[list(s) for s in c.out];bad[-1][1]=len(c.rows)+7
    assert not K.check_er(3,C,bad)
    rows+=len(c.rows);extensions+=len(c.gates);mpuses+=5;axioms+=3;locals+=c.local_calls;mx=max(mx,c.local_maxvars);cases+=1
print('actual raw input formulas',source_raw,'EF-to-pinned-ER proofs',cases,'actual checked rows',rows,'signed AND extensions',extensions,'MP uses',mpuses,'finite basis axioms',axioms,'bounded local calls',locals,'max local variables',mx,'tampered rejections',cases)

print('actual translated proof to L1654 cross-cut pipelines',pipeline,'restricted side refutations',leafchecks)
