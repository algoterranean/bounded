"""Fixed-envelope actual historical raw CNF verifier circuit and a
parsimonious bounded-occurrence arithmetization interface.
One fixed circuit per token envelope; the raw formula is PREFIX INPUT.
"""
from pathlib import Path
from random import Random
from itertools import product
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2009_C2016/G2012"))
import outer as Q
N=Q.N
rng=Random(2615)
cnt=Counter()

class Circuit:
    def __init__(self,n):
        self.n=n;self.ops=[];self.cache={}
        self.z=self.add('const0');self.o=self.add('const1')
    def add(self,k,*a):
        i=self.n+len(self.ops);self.ops.append((k,tuple(a)));return i
    def memo(self,k,*a):
        key=(k,a)
        if key not in self.cache:self.cache[key]=self.add(k,*a)
        return self.cache[key]
    def neg(self,x):
        if x==self.z:return self.o
        if x==self.o:return self.z
        return self.memo('not',x)
    def aand(self,*xs):
        if self.z in xs:return self.z
        a=list(dict.fromkeys(x for x in xs if x!=self.o))
        if not a:return self.o
        r=a[0]
        for x in a[1:]:r=self.memo('and',*sorted((r,x)))
        return r
    def oor(self,*xs):
        if self.o in xs:return self.o
        a=list(dict.fromkeys(x for x in xs if x!=self.z))
        if not a:return self.z
        r=a[0]
        for x in a[1:]:r=self.memo('or',*sorted((r,x)))
        return r
    def mux(self,b,x,y):return self.oor(self.aand(b,x),self.aand(self.neg(b),y))
    def exact1(self,xs):
        return self.aand(self.oor(*xs),*(self.neg(self.aand(x,y)) for i,x in enumerate(xs) for y in xs[i+1:]))
    def equiv(self,a,b):return self.oor(self.aand(a,b),self.aand(self.neg(a),self.neg(b)))
    def run(self,b):
        v=list(map(int,b));assert len(v)==self.n
        for k,a in self.ops:
            if k=='const0':r=0
            elif k=='const1':r=1
            elif k=='not':r=1-v[a[0]]
            elif k=='and':r=v[a[0]]&v[a[1]]
            elif k=='or':r=v[a[0]]|v[a[1]]
            elif k=='id':r=v[a[0]]
            else:raise ValueError(k)
            v.append(r)
        return v
    def fanout2(self,out):
        """One chain per original wire. Each link feeds ≤1 use and next link."""
        d=Circuit(self.n);d.ops=[];tail={}
        def take(x):
            a=d.add('id',tail[x]);tail[x]=a;return a
        for i in range(self.n):tail[i]=i
        for i,(op,args) in enumerate(self.ops,self.n):
            tail[i]=d.add(op,*(take(x) for x in args))
        out=take(out)
        return d,out
    def cnf(self,out):
        clauses=[]
        for i,(k,a) in enumerate(self.ops,self.n):
            if k=='const0':clauses.append([(i,0)])
            elif k=='const1':clauses.append([(i,1)])
            elif k in ('id','not'):
                s=1 if k=='id' else 0
                clauses.extend([[(i,0),(a[0],s)],[(i,1),(a[0],1-s)]])
            elif k=='and':
                x,y=a;clauses.extend([[(i,0),(x,1)],[(i,0),(y,1)],[(i,1),(x,0),(y,0)]])
            elif k=='or':
                x,y=a;clauses.extend([[(i,1),(x,0)],[(i,1),(y,0)],[(i,0),(x,1),(y,1)]])
        clauses.append([(out,1)])
        return clauses

def parser(M):
    # prefix is one-hot token length then M three-bit native tokens; suffix W M bits.
    lp=list(range(M+1))
    tbase=M+1; wbase=tbase+3*M
    wb=list(range(wbase,wbase+M)); C=Circuit(wbase+M)
    z,o=C.z,C.o
    mode=[o,z,z,z] # outside, clause, first-name, in-name
    name=[o]+[z]*M
    mx=[o]+[z]*M
    sign=z; hit=z; bad=z
    for j in range(M):
        active=C.oor(*lp[j+1:])
        t=list(range(tbase+3*j,tbase+3*j+3))
        isv=[C.aand(*(b if n>>i&1 else C.neg(b) for i,b in enumerate(reversed(t)))) for n in range(8)]
        v0,v1,v2,v3,v4,v5,_,_=isv
        O,L,N0,NN=mode
        op=C.aand(O,v0);end=C.aand(L,v1,hit)
        pos=C.aand(L,v2);neg=C.aand(L,v3);start=C.oor(pos,neg)
        first=C.aand(N0,v4);more=C.aand(NN,v4,C.neg(name[M]));finish=C.aand(NN,v5,C.neg(name[0]))
        valid=C.oor(op,end,start,first,more,finish)
        bad=C.oor(bad,C.aand(active,C.neg(valid)))
        nm=[end,C.oor(op,finish),start,C.oor(first,more)]
        mode=[C.mux(active,a,b) for a,b in zip(nm,mode)]
        take=C.aand(active,start)
        sign_new=C.mux(take,pos,sign)
        # Literal completion needs value and previous sign.
        read=C.oor(*(C.aand(name[k],wb[k-1]) for k in range(1,M+1)))
        hit_new=C.mux(C.aand(active,op),z,C.oor(hit,C.aand(active,finish,C.equiv(sign,read))))
        max_lt=C.oor(*(C.aand(mx[k],C.oor(*name[k+1:])) for k in range(M)))
        setmax=C.aand(active,finish,max_lt)
        mx=[C.mux(setmax,a,b) for a,b in zip(name,mx)]
        step=C.aand(active,C.oor(first,more))
        name=[C.mux(step,z if k==0 else C.mux(first,o if k==1 else z,name[k-1]),name[k]) for k in range(M+1)]
        sign,hit=sign_new,hit_new
    padding=[C.oor(C.oor(*mx[i+1:]),C.neg(wb[i])) for i in range(M)]
    out=C.aand(C.exact1(lp),mode[0],C.neg(bad),*padding)
    return C,out,wbase

def pre(F,M):
    assert len(F)%3==0 and len(F)//3<=M
    k=len(F)//3
    return [int(i==k) for i in range(M+1)]+list(F)+[0]*(3*M-len(F))

def expected(F,W):
    return any(not any(W[l:]) and N.raw_verify(F,W[:l]) for l in range(len(W)+1))

def sat_clauses(clauses,a):
    return all(any(a[i]==v for i,v in cl) for cl in clauses)

def poly_on_B(clauses,vals,p):
    # B={1,2}; convert to Boolean coordinate b=x−1.
    a=[x-1 for x in vals]
    res=1
    for cl in clauses:
        f=1
        for i,v in cl:
            lit=a[i] if v else 1-a[i]
            f=f*(1-lit)%p
        res=res*(1-f)%p
    return res

for M in [2,5,8,12]:
    C,out,wbase=parser(M)
    D,out2=C.fanout2(out); clauses=D.cnf(out2)
    occurrences=Counter(i for cl in clauses for i,v in cl)
    assert max(occurrences.values())<=8
    cnt['envelopes']+=1;cnt['fanout_bounded_variables']+=D.n+len(D.ops)
    cases=[(),N.encode_formula([[(0,True)]]),N.encode_formula([[(0,False)]]),
           N.encode_formula([[]]),N.encode_formula([[(0,True)],[(0,False)]]),
           N.encode_formula([[(0,True),(1,False)]]),N.encode_formula([[(1,True)]])]
    cases=[f for f in cases if len(f)//3<=M]
    # actual raw malformed words and random legal formulas fitting envelope
    for _ in range(10):
        tok=rng.randrange(M+1); cases.append(tuple(rng.randrange(2) for _ in range(3*tok)))
    for F in cases:
        ws=list(product((0,1),repeat=M)) if M<=5 else [tuple(rng.randrange(2) for _ in range(M)) for _ in range(16)]+[(0,)*M]
        if M>5:
            # guarantee canonical zero-padded possible real witnesses
            ws.extend(tuple((x>>i)&1 for i in range(M)) for x in range(4))
        for W in ws:
            ins=pre(F,M)+list(W)
            c=C.run(ins);d=D.run(ins)
            e=expected(F,W)
            assert bool(c[out])==bool(d[out2])==e
            assert sat_clauses(clauses,d)==e
            assert poly_on_B(clauses,[x+1 for x in d],65537)==int(e)
            cnt['actual_raw_circuit_comparisons']+=1
        # check exact count at smallest envelope via all padded W, deterministic gate completion
        if M<=5:
            count=sum(expected(F,W) for W in ws)
            actual=sum(D.run(pre(F,M)+list(W))[out2] for W in ws)
            assert count==actual
            cnt['exhaustive_prefix_counts']+=1
    # Actual marked native formula accepts exact complete gate word (small finite case only).
    if M==2:
        F=()
        ins=pre(F,M)+[0]*M
        vals=D.run(ins)
        raw=Q.mark(N.encode_formula(clauses));w=Q.mark(vals)
        assert Q.val(raw,w)
        bad=bytearray(w);bad[out2]^=1
        assert not Q.val(raw,bad)
        cnt['native_raw_Val_checks']+=2
        cnt['native_raw_bits']+=len(raw)
print(dict(cnt))
