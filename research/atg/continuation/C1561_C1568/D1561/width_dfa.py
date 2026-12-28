"""Actual original native finite-state SAT for bounded variable names.
Transition table symbolic for any v, fully serialized/reparsed at v=0.
Actual physical execution for v=0,1,2,3 independent of query length."""
from pathlib import Path
from itertools import product
import importlib.util,sys,random
P=Path(__file__).resolve().parents[2]/"C1201"/"native_wrapper1130.py"
sp=importlib.util.spec_from_file_location("width_native",P)
N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)

class DFA:
    def __init__(self,v):
        self.v=v;self.A=list(product((0,1),repeat=v));self.full=(1<<len(self.A))-1
        self.lits={(i,b):sum((a[i]==b)<<j for j,a in enumerate(self.A)) for i in range(v) for b in (0,1)}
        # tuple alive,current clause,mode,sign,count,partial length/value.
        initial=(self.full,0,0,0,0,0,0)
        states=[initial];index={initial:0};edges=[]
        for st in states:
            row=[]
            for a in range(4):
                out=self.next(st,a)
                if isinstance(out,tuple) and out not in index:
                    index[out]=len(states);states.append(out)
                row.append(index[out] if isinstance(out,tuple) else out)
            edges.append(tuple(row))
        self.states=states;self.q=len(states);self.edges=edges
    def next(self,st,a):
        live,cl,mode,sg,count,n,z=st
        if a==0:return (self.full,0,0,0,0,0,0)
        if a==3:return "Y" if mode==0 and n==0 and live else "N"
        z=2*z+(a-1);n+=1
        if n<3:return (live,cl,mode,sg,count,n,z)
        if mode==0:
            if z!=0:return "N"
            return (live,0,1,0,0,0,0)
        if mode==1:
            if z==1:return (live&cl,0,0,0,0,0,0)
            if z in (2,3):return (live,cl,2,int(z==2),0,0,0)
            return "N"
        if z==4 and count<self.v:return (live,cl,2,sg,count+1,0,0)
        if z==5 and 1<=count<=self.v:return (live,cl|self.lits[count-1,sg],1,0,0,0,0)
        return "N"
    def row(self,s,a,w):
        dest=self.edges[s][a]
        d=self.q if dest=="Y" else self.q+1 if dest=="N" else dest
        return N.Row(d,(0,)*5+((1 if a==3 else 2),)+(1,)*5)
    def run(self,F):
        M=N.Machine(F,5,self.q,self.row)
        ret=M.run(len(F)+2);assert ret>=self.q
        return ret==self.q,M.t
    def assignment(self,F):
        # Independent original raw verifier and exact-width projection.
        for k in range(self.v+1):
            for w in product((0,1),repeat=k):
                if N.raw_verify(F,w):return w
        return None
    def full_wire(self):
        rows=tuple(self.row(s,a,(0,)*5) for s in range(self.q) for a in range(4) for _ in range(243))
        E=N.serialize(rows,self.q,5);assert N.parse(E,5)==(self.q,rows)
        return E
def test(v):
    D=DFA(v);rng=random.Random(1561+v)
    fs=[(),N.encode_formula(((),))]
    for _ in range(30):
        clauses=[]
        for j in range(rng.randrange(0,9)):
            clauses.append(tuple((rng.randrange(v),rng.randrange(2)) for _ in range(rng.randrange(1,5))) if v else ())
        fs.append(N.encode_formula(clauses))
    if v:
        taut=((0,0),(0,1))
        fs.append(N.encode_formula([taut]*250))
        fs.append(N.encode_formula([taut]*250+[()]))
        fs.append(N.encode_formula([((v,1),)])) # out-of-bound query
    for f in fs:
        yes,t=D.run(f)
        assert yes==(D.assignment(f) is not None)
        assert t<=len(f)+2
    # Parent F + every single full prefix (all assignments) or partial prefixes;
    # arbitrary many clauses on same original v slots, not new witness variables.
    if v:
        base=[((0,1),),((v-1,1),(0,0))]
        for d in range(v+1):
            for a in product((0,1),repeat=d):
                f=N.encode_formula(base+[((j,b),) for j,b in enumerate(a)])
                yes,t=D.run(f);assert yes==(D.assignment(f) is not None)
                fs.append(f)
    wire=0
    if v==0:wire=len(D.full_wire())
    return dict(v=v,states=D.q,controls=len(fs),serialized_bits=wire,max_raw=max(map(len,fs)))
if __name__=="__main__":
    for v in range(4):print(test(v),flush=True)
