"""Literal gate CNF and direct width-bounded resolution certificates.
Finite controls use historical raw Val and separately checked native ER and EF."""
from pathlib import Path
import sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'C2537_C2544/D2538'),str(B/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def raw(rows):
    return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def norm(c):return tuple(sorted(set(c)))
def taut(c):return any(-l in c for l in c)
def sat(rows,a):return all(any(bool(a[abs(l)])==(l>0) for l in c) for c in rows)
class Circuit:
    def __init__(self,n):
        self.n=n;self.g=[]
    def gate(self,op,*ins):
        assert all(0<abs(i)<=self.n+len(self.g) for i in ins)
        z=self.n+len(self.g)+1
        self.g.append((z,op,ins));return z
    def fn(self,op,args):
        return {'and':all,'or':any,'xor':lambda x:sum(x)%2,'not':lambda x:not x[0]}[op](args)
    def eval(self,a):
        x=dict(enumerate(a,1))
        for z,op,ins in self.g:
            x[z]=int(self.fn(op,[x[abs(i)]==(i>0) for i in ins]))
        return x
    def defs(self):
        rows=[]
        for z,op,ins in self.g:
            vs=sorted(set(map(abs,ins)))
            for t in itertools.product((0,1),repeat=len(vs)):
                env=dict(zip(vs,t))
                v=int(self.fn(op,[env[abs(i)]==(i>0) for i in ins]))
                rows.append(tuple(j if not env[j] else -j for j in vs)+(z if v else -z,))
        return rows
    def verify(self,F,ys):
        cs=[]
        for c in F:
            ins=[ys[abs(i)-1]*(1 if i>0 else -1) for i in c]
            assert ins
            cur=ins[0]
            for b in ins[1:]:cur=self.gate('or',cur,b)
            cs.append(cur)
        cur=cs[0]
        for b in cs[1:]:cur=self.gate('and',cur,b)
        return cur

def elimination(rows):
    db=list(dict.fromkeys(norm(c) for c in rows if not taut(c)))
    assert db==rows
    idx={c:i for i,c in enumerate(db)};active=set(db);rec=[];maxwidth=0
    variables=set(abs(l) for c in rows for l in c)
    while () not in active and variables:
        def neighbors(v):return {abs(l) for c in active if v in c or -v in c for l in c if abs(l)!=v}
        v=min(variables,key=lambda v:(len(neighbors(v)),v));w=len(neighbors(v));maxwidth=max(maxwidth,w)
        ps=[c for c in active if v in c];ns=[c for c in active if -v in c];new=set()
        for a in ps:
            for b in ns:
                c=norm(tuple(l for l in a if l!=v)+tuple(l for l in b if l!=-v))
                if taut(c) or c in new:continue
                new.add(c)
                if c not in idx:
                    rec.append(['s',idx[a],idx[b],v,list(c)])
                    idx[c]=len(db);db.append(c)
        assert len(new)<=3**w
        active=(active-set(ps)-set(ns))|new
        variables.remove(v)
    if () not in active:return maxwidth,len(rec),None
    return maxwidth,len(rec),R.encode_proof(rec,idx[()])
def case(n,neg):
    # Genuine original CNF: contradictory parity-equality cycle if neg=1,
    # otherwise satisfiable. Candidate g is invertible triangular xor map,
    # hence its assignment output range is ALL 2^n words.
    F=[]
    for i in range(1,n):F.extend([(-i,i+1),(i,-i-1)])
    F.extend([(1,n),(-1,-n)] if neg else [(-1,n),(1,-n)])
    c=Circuit(n);ys=[1]+[c.gate('xor',i-1,i) for i in range(2,n+1)]
    out=c.verify(F,ys);defs=c.defs();rows=list(dict.fromkeys(norm(cl) for cl in defs+[(out,)]))
    old=raw([norm(cl) for cl in F]);gated=raw(rows);checked=0;ranges=set()
    for a in itertools.product((0,1),repeat=n):
        env=c.eval(a);word=tuple(env[y] for y in ys);ranges.add(word)
        assert sat(defs,env)
        assert V.val(old,V.mark(word))==bool(env[out])
        assert V.val(gated,V.mark([env[i] for i in range(1,n+len(c.g)+1)]))==bool(env[out])
        checked+=1
    assert len(ranges)==2**n
    w,steps,proof=elimination(rows)
    assert bool(proof)==bool(neg)
    if proof:
        assert R.check_er_native(gated,proof)
        ef=E.convert(gated,proof)
        assert E.check_ef(gated,ef)
        assert not E.check_ef(gated,ef[:-1]) and not R.check_er_native(gated,proof[:-1])
        stats=(len(proof),len(ef))
    else:stats=(0,0)
    print(n,neg,'Val comparisons',2*checked,'range',len(ranges),'gates',len(c.g),'width',w,'steps',steps,'raw/ER/EF',len(gated),*stats)
for n in (3,4):
    case(n,False);case(n,True)
