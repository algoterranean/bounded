"""Actual split-field rank hard family with supplied GF4 CP witnesses.
Uses the primary uniform reduction shared with Z3139; every positive
witness is checked on the literal tensor coordinates."""
from pathlib import Path
from itertools import product
import sys,contextlib,io
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3137_C3144/Z3139'))
import st_tensor as ST
# Reuse exact historical parser, physical CP/IPS codec, small proof kernel.
prior=base/'C3129_C3136/ROOT3135/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
    env={'__file__':str(prior)}
    exec(compile(prior.read_text().split('# W tensor')[0],str(prior),'exec'),env)
R=env['R'];P=env['P'];N=P.N
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
import native_prefix as Raw
mul2=lambda a,b:a&b
mul4=lambda a,b:P.mul(a,b,0b111)

class DAG:
    def __init__(self,n):
        self.n=n;self.t=n;self.next=n+1;self.eqs=[];self.gates=[]
        self.zero=self.const(0);self.one=self.const(1)
    def fresh(self):
        a=self.next;self.next+=1;return a
    def gate(self,op,u,v=None):
        w=self.fresh();eq=(op,w,u,v);self.gates.append(eq);self.eqs.append(eq);return w
    def const(self,v):return self.gate('const',v)
    def evaluate(self,w,t,mul):
        assert len(w)==self.n
        s={i:x for i,x in enumerate(w)};s[self.t]=t
        for op,o,u,v in self.gates:
            s[o]=u if op=='const' else s[u]^s[v] if op=='add' else mul(s[u],s[v])
        return s

def build(raw):
    # Actual marked native grammar; parser returns signed one-based names.
    F=Raw.parse_raw(tuple(raw)+(1,))
    n=max((abs(l) for c in F for l in c),default=0)
    D=DAG(n);t=D.t
    h=D.gate('add',D.gate('add',D.gate('mul',t,t),t),D.one)
    for c in F:
        p=D.one
        # Actual duplicates/ordering irrelevant to Boolean product; no
        # change to the original historical RawParser Val check below.
        for l in sorted(c):
            x=abs(l)-1
            lit=D.gate('add',D.one,x) if l>0 else x
            p=D.gate('mul',p,lit)
        y=D.gate('mul',h,p);D.eqs.append(('eq',y,D.zero,None))
    return F,D

def eval_source(raw,D,w,t,mul):
    s=D.evaluate(w,t,mul)
    return s,all(ST.eval_eq(e,s,mul) for e in D.eqs)

def valid4(red,w4wire):
    # Exact paid GF4 factor width, each coordinate represented by two bits;
    # verify the actual CP coordinate equations with fixed irreducible x²+x+1.
    n=red.k*sum(red.dim)
    if not w4wire or w4wire[-1]!=1 or len(w4wire)!=2*n+1 or any(b not in (0,1) for b in w4wire):return False
    w=[w4wire[2*i]+2*w4wire[2*i+1] for i in range(n)]
    return red.check_witness(w,mul4)
def pack4(w):
    return tuple(b for a in w for b in (a&1,(a>>1)&1))+(1,)

checks=positives=negatives=invalid=reverse=0;maxT=0
for F in [
    [],
    [[]],
    [[(0,True)]],
    [[(0,True)],[(0,False)]],
    [[(0,True),(1,False)],[(1,True)]],
    [[(0,True),(0,False),(0,True)]],
]:
    raw=N.encode_formula(F);_,D=build(raw)
    assert Raw.parse_raw(raw+(1,)) is not None
    for w in product((0,1),repeat=D.n):
        for t in (0,1):
            s,ok=eval_source(raw,D,w,t,mul2)
            assert ok==N.raw_verify(raw,w);checks+=1
    s4,ok4=eval_source(raw,D,[0]*D.n,2,mul4);assert ok4
    assert all(ST.eval_eq(q,s4,mul4)for q in D.eqs)
    red=ST.compile_system(D.eqs);w4=red.witness(s4,mul4);wire4=pack4(w4)
    assert valid4(red,wire4) and not valid4(red,wire4[:-1])
    if len(raw)<=6:
        # Actual reverse greedy rank-one basis extension, independent of
        # the known positive solution used to construct witness.
        q4=ST.extract_solution(red,w4,mul4,lambda a:next(b for b in (1,2,3) if mul4(a,b)==1))
        assert all(ST.eval_eq(q,q4,mul4) for q in D.eqs);reverse+=1
    invalid+=1;maxT=max(maxT,len(red.T))
    good=next((w for w in product((0,1),repeat=D.n) if N.raw_verify(raw,w)),None)
    if good is not None:
        s2,ok=eval_source(raw,D,good,0,mul2);assert ok
        v2=red.witness(s2,mul2);assert red.check_witness(v2,mul2) and all(b in (0,1) for b in v2);positives+=1
        if len(raw)<=15:
            q2=ST.extract_solution(red,v2,mul2,lambda a:1)
            assert all(ST.eval_eq(q,q2,mul2)for q in D.eqs)
            assert N.raw_verify(raw,tuple(q2[i] for i in range(D.n)));reverse+=1
    else:
        # No F2 witness by exact source SAT truth and primary reduction,
        # not an attempted exhaustive search over this huge rank tensor.
        negatives+=1
    print('actual split source raw',len(raw),'vars',D.n,'equations',len(D.eqs),
          'tensor',red.dim,'rank threshold',red.k,'tensorbits',len(red.T),
          'w4 bits',len(wire4),'F2 SAT',good is not None,flush=True)

# Small exact strict example: 2x2x2 tensor whose two frontal slices are
# I and companion of x²+x+1. CP rank3 over F2 and exactly2 over GF4.
d=(2,2,2);k=2
Id=((1,0),(0,1));M=((0,1),(1,1))
T=tuple((Id if h==0 else M)[i][j] for i,j,h in product(range(2),repeat=3))
V=list(product((0,1),repeat=2))
rank1={tuple(a[i]&b[j]&c[h] for i,j,h in product(range(2),repeat=3)) for a,b,c in product(V,repeat=3)}
rank2={tuple(x^y for x,y in zip(a,b))for a,b in product(rank1,repeat=2)}
assert T not in rank2
assert any(tuple(x^y for x,y in zip(T,a)) in rank2 for a in rank1)
# GF4 eigenvectors (1,alpha),(1,alpha+1), inverse rows (alpha+1,1),(alpha,1).
w=(1,2,3,1,1,2, 1,3,2,1,1,3)
n,mon=R.dims_eq(d,k)
p4=R.eval_p(T,mon,list(w),0b111)
assert all(v==0 for v in p4[:len(T)]) and any(v!=0 for v in p4[len(T):])
typ,pkt=env['partition_core'](T,d,k);assert typ=='no'
G,f,m,_=env['parse_packet'](pkt,d,k)
# Certified actual full IPS proof uses Boolean equations; formal identities
# hold at GF4 point even though that field is not the packet's tested field.
assert P.evalg(G,list(w)+p4,0b111)==1
assert P.evalg(G,list(w)+[0]*(len(T)+n),0b111)==0
# Since rank coordinate errors p4 are zero, the distinction lies ONLY in Z.
# Exact formal monomial replay for this small full certificate.
env['env']['formal_small'](T,d,k,pkt)
# Recheck original supplied test field as well.
for x in ([0]*n,[1]*n,list(range(n))):
    assert P.evalg(G,x+R.eval_p(T,mon,x,f),f)==1
    assert P.evalg(G,x+[0]*(len(T)+n),f)==0
print('strict small multiplication tensor F2 rank3 GF4 rank2, Boolean-only distinction',len(G),'gates',len(pkt),'packetbits','rank1 tensors',len(rank1),'rank2 tensors',len(rank2))
print('actual selector binary checks',checks,'known GF4 witness packets',positives+negatives,'F2 positive tensors',positives,'F2 negative tensors',negatives,'truncated GF4 witness rejects',invalid,'reverse actual rank witness controls',reverse,'max actual dense tensorbits',maxT)
