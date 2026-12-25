"""L412 control: actual native no-scan table with ground state-history circuit.
All 36 rows verified; finite proof checks, not full V0 compiler formalization.
"""
import sys
from pathlib import Path
from random import Random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,V,cnf
rng=Random(412)
class Circuit:
    def __init__(self):self.clauses=[];self.value={};self.gates=[]
    def var(self,val):v=len(self.value)+1;self.value[v]=bool(val);return v
    def clause(self,*lits): self.clauses.append(frozenset(lits));return len(self.clauses)-1
    def const(self,val):
        v=self.var(val);self.clause(v if val else -v);return v
    def gate(self,op,a,b):
        v=self.var(self.value[a] and self.value[b] if op=='and' else self.value[a] or self.value[b])
        if op=='and': c=[self.clause(-v,a),self.clause(-v,b),self.clause(v,-a,-b)]
        else:c=[self.clause(v,-a),self.clause(v,-b),self.clause(-v,a,b)]
        self.gates.append((v,op,a,b,c));return v
class Proof:
    def __init__(self,c):
        self.c=c;self.lines=list(c.clauses);self.units={next(iter(cl)):i for i,cl in enumerate(self.lines) if len(cl)==1}
        self.steps=0
    def resolve(self,i,j,p):
        a,b=self.lines[i],self.lines[j]
        assert p in a and -p in b
        z=(a-{p})|(b-{-p});self.lines.append(z);self.steps+=1
        assert len(z)<=3
        if len(z)==1:self.units[next(iter(z))]=len(self.lines)-1
        return len(self.lines)-1
    def gate(self,v,op,a,b,c,negative_only=False):
        if op=='and':
            if -a in self.units:self.resolve(c[0],self.units[-a],a)
            elif -b in self.units:self.resolve(c[1],self.units[-b],b)
            elif a in self.units and b in self.units:
                z=self.resolve(self.units[a],c[2],a)
                if -b in self.lines[z]:self.resolve(self.units[b],z,b)
            else: return False
        else:
            if a in self.units:self.resolve(self.units[a],c[0],a)
            elif b in self.units:self.resolve(self.units[b],c[1],b)
            elif -a in self.units and -b in self.units:
                z=self.resolve(c[2],self.units[-a],a)
                if b in self.lines[z]:self.resolve(z,self.units[-b],b)
            else:return False
        assert (v in self.units)==self.c.value[v] or (not self.c.value[v] and -v in self.units)
        if negative_only:assert -v in self.units
        return True
    def conflict(self,v):assert not self.lines[self.resolve(self.units[v],self.units[-v],v)]
checks=0;canon=0;phase=0
# Empty positive conjunction uses no assignment bits, Q=4, enough for k<=2.
F=cnf([]);assert V(F,'');Q=(len(F)+2)**2
for W in (2,4):
    q=W*W
    for rep in range(8):
        k=min(W-1,2,Q-1)
        ps=[]
        for i in range(k):
            p=list(range(W));rng.shuffle(p);ps.append(p)
        def trans(s,i,a,b):
            j,x=divmod(s,W)
            return ((j+1)*W+ps[j][x] if j<k else q+1,a,b,1,1,1,0)
        code=table(q,trans);qq,rules=read_table(code);assert q==qq
        dest=[]
        for s in range(q):
            rr=[tuple(rules[((s*4+i)*3+a)*3+b]) for i in range(4) for a in range(3) for b in range(3)]
            assert all(row[0]==trans(s,0,0,0)[0] and row[1:]==trans(s,i,a,b)[1:] for row,(i,a,b) in zip(rr,[(i,a,b) for i in range(4) for a in range(3) for b in range(3)]))
            dest.append(rr[0][0])
        dest.extend([q,q+1]);assert run(code,F)==(False,'',k+1)
        c=Circuit();states=[c.const(s==0) for s in range(q+2)];schedule=[];rows=[states]
        for i in range(Q):
            allowed=set(range((i+1)*W,(i+2)*W)) if i+1<=k else {q+1}
            new=[];stage=[]
            for v in range(q+2):
                first=len(c.gates);terms=[]
                for s in range(q+2):
                    x=c.const(dest[s]==v);terms.append(c.gate('and',states[s],x))
                z=terms[0]
                for term in terms[1:]:z=c.gate('or',z,term)
                new.append(z);stage.append((v not in allowed,first,len(c.gates)))
            states=new;rows.append(states);schedule.append(stage)
        A=c.gate('and',states[q],c.const(True));c.clause(A)
        exact=Proof(c)
        # Ignore accepting input unit in determining gate value; proof already contains it.
        # Every gate is still evaluated by its own known input units.
        for g in c.gates[:-1]:assert exact.gate(*g)
        # A is actually false; derive -A using state value despite positive acceptance unit.
        v,op,a,b,cl=c.gates[-1];exact.resolve(cl[0],exact.units[-a],a);exact.conflict(A)
        canon+=exact.steps
        partial=Proof(c)
        for stage in schedule:
            for disallowed,lo,hi in stage:
                if disallowed:
                    for g in c.gates[lo:hi]:assert partial.gate(*g,negative_only=True)
        partial.resolve(cl[0],partial.units[-a],a);partial.conflict(A)
        endpoint=0
        for p in ps:endpoint=p[endpoint]
        actual=rows[k][k*W+endpoint]
        assert c.value[actual] and actual not in partial.units and -actual not in partial.units
        phase+=partial.steps;checks+=1
print('resolution412 actual tables',checks,'canonical width3 steps',canon,'phase-only width3 steps',phase)
