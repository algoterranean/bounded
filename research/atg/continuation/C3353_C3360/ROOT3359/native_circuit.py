"""Exact fixed-time Boolean circuit for historical five-work native tables.
Used to validate the standard circuit upper bound in the cofinal-selector
argument. This is finite explicit unrolling, not an O-level circuit lower bound."""
from itertools import product
from pathlib import Path
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C1201'),str(R/'C3345_C3352/ROOT3351')]
import native_wrapper1130 as N
from pad_watch import TAUT,grammar_step,legal,padded
SCANS=list(product(range(4),product(range(3),repeat=5)))
class DAG:
    def __init__(self,n):
        self.n=n;self.nodes=[('const',0),('const',1)]+[('input',i)for i in range(n)]
        self.cache={}
    def mk(self,op,*xs):
        key=(op,*xs)
        if key not in self.cache:
            self.cache[key]=len(self.nodes);self.nodes.append(key)
        return self.cache[key]
    def neg(self,x):
        if x<=1:return 1-x
        if self.nodes[x][0]=='not':return self.nodes[x][1]
        return self.mk('not',x)
    def land(self,x,y):
        if x==0 or y==0:return 0
        if x==1 or x==y:return y
        if y==1:return x
        if x==self.neg(y):return 0
        return self.mk('and',min(x,y),max(x,y))
    def lor(self,x,y):
        if x==1 or y==1:return 1
        if x==0 or x==y:return y
        if y==0:return x
        if x==self.neg(y):return 1
        return self.mk('or',min(x,y),max(x,y))
    def AND(self,seq):
        out=1
        for x in seq:out=self.land(out,x)
        return out
    def OR(self,seq):
        out=0
        for x in seq:out=self.lor(out,x)
        return out
    def ev(self,bits,z):
        assert len(bits)==self.n
        vals=[0,1]+list(bits)
        for node in self.nodes[self.n+2:]:
            if node[0]=='not':vals.append(1-vals[node[1]])
            elif node[0]=='and':vals.append(vals[node[1]] & vals[node[2]])
            else:vals.append(vals[node[1]] | vals[node[2]])
        return vals[z]
    def gates(self):return len(self.nodes)-self.n-2

def onehot(n,k):return [int(i==k) for i in range(n)]
def advance(D,head,ops):
    # action trits 0=left,1=stay,2=right; clamp both bounds.
    L=len(head);out=[[] for _ in head]
    for i in range(L):
        for a in range(3):
            out[max(0,min(L-1,i+a-1))].append(D.land(head[i],ops[a]))
    return list(map(D.OR,out))

def sim(D,parsed,raw,T):
    q,rows=parsed;n=len(raw)
    state=onehot(q+2,0);ih=onehot(n+2,0)
    heads=[onehot(T+1,0)for _ in range(5)]
    tapes=[[[1,0,0]for _ in range(T+1)]for _ in range(5)]
    for _ in range(T):
        # input alphabet: left 0, bit0 1, bit1 2, right3
        ir=[ih[0],
            D.OR(D.land(ih[j+1],D.neg(raw[j])) for j in range(n)),
            D.OR(D.land(ih[j+1],raw[j])for j in range(n)),ih[-1]]
        wr=[[D.OR(D.land(heads[k][j],tapes[k][j][v])for j in range(T+1))
              for v in range(3)]for k in range(5)]
        ds=[[]for _ in state]; actions=[[[]for _ in range(3)]for _ in range(11)]
        for s in range(q):
            for a,w in SCANS:
                v=D.AND([state[s],ir[a]]+[wr[k][w[k]]for k in range(5)])
                if v==0:continue
                rr=rows[N.scan_index(s,a,w)]
                ds[rr.dest].append(v)
                for j,x in enumerate(rr.actions):actions[j][x].append(v)
        live=D.OR(state[:q]);stopped=D.neg(live)
        ds[q].append(state[q]);ds[q+1].append(state[q+1])
        # Freeze all heads/cells after terminal. No active writes then.
        for j in range(5,11):actions[j][1].append(stopped)
        ae=[[D.OR(xs) for xs in ys]for ys in actions]
        ns=[D.OR(xs)for xs in ds]
        new=[]
        for k in range(5):
            track=[]
            for j in range(T+1):
                write=D.land(heads[k][j],live)
                track.append([D.lor(D.land(write,ae[k][v]),D.land(D.neg(write),tapes[k][j][v]))
                              for v in range(3)])
            new.append(track)
        ih=advance(D,ih,ae[5]);heads=[advance(D,heads[k],ae[6+k])for k in range(5)]
        tapes=new;state=ns
    return state[q]

def grammar_circ(D,raw):
    states={('out',0,0):1}
    for bit in raw:
        new={}
        for (mode,k,v),en in states.items():
            for x in (0,1):
                v2=2*v+x;k2=k+1;md=mode
                if k2==3:
                    md=grammar_step(mode,v2);k2=v2=0
                    if md is None:continue
                key=(md,k2,v2)
                b=bit if x else D.neg(bit)
                new[key]=D.lor(new.get(key,0),D.land(en,b))
        states=new
    return states.get(('out',0,0),0)

def bounded_family(E,m,a,T):
    """Length field little endian, then m raw bits; ignore unused suffix.
    Each n≤m uses same T, independently pads by exactly a tautologies.
    Actual circuit output rejects invalid raw grammar and any invalid length."""
    parsed=N.parse(E,5);assert parsed
    k=max(1,m.bit_length());D=DAG(k+m);out=[]
    for n in range(m+1):
        guard=D.AND([2+j if (n>>j)&1 else D.neg(2+j) for j in range(k)])
        f=[2+k+j for j in range(n)]
        sign=sim(D,parsed,f+list(TAUT)*a,T)
        out.append(D.AND([guard,grammar_circ(D,f),sign]))
    return D,D.OR(out),k

def delayed_scan():
    """Fixture reads every input symbol twice. On right terminal YES.
    Not a globally sound SAT solver; used only genuine positives for timeout."""
    q=2;rows=[]
    for s in range(q):
        for i,w in SCANS:
            if s==0:d=q if i==3 else 1;im=1
            else:d=0;im=2
            rows.append(N.Row(d,(0,)*5+(im,)+(1,)*5))
    return N.serialize(rows,q,5)

def memory_fixture():
    # Branch on actual simultaneous old symbols after two physical moves.
    q=3;rows=[]
    for s in range(q):
        for i,w in SCANS:
            if s==0:
                d=1;wr=(1,2,0,2,1);im=2;mv=(2,0,2,2,1)
            elif s==1:
                d=2;wr=(2,1,2,1,0);im=1;mv=(0,1,0,0,1)
            else:
                d=q if i==1 and w[0]==1 and w[3]==2 and w[4]==0 else q+1
                wr=(0,)*5;im=1;mv=(1,)*5
            rows.append(N.Row(d,wr+(im,)+mv))
    return N.serialize(rows,q,5)

def exact_run(E,F,T):
    q,rows=N.parse(E,5)
    M=N.Machine(tuple(F),5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    M.run(T);return M.s==q,M.t

def selector(E,m,a,d):
    """Actual finite hard-pair search through historical raw inputs/witnesses.
    In theorem E=O. Return None if no counterexample in window."""
    parsed=N.parse(E,5);q,rows=parsed
    for n in range(m+1):
        for F in product((0,1),repeat=n):
            Q=padded(F,a)
            if Q is None:continue
            for k in range(n+1):
                for w in product((0,1),repeat=k):
                    if not N.raw_verify(F,w):continue
                    w2=(0,) if not F and a else w
                    assert N.raw_verify(Q,w2)
                    cap=(len(Q)+2)**d
                    M=N.Machine(Q,5,q,lambda s,i,ws:rows[N.scan_index(s,i,ws)])
                    M.run(cap)
                    if M.s!=q:return F,w,Q,w2,cap,M.t
    return None

if __name__=='__main__':
    from importlib.util import spec_from_file_location,module_from_spec
    spec=spec_from_file_location('oldcap',R/'C3337_C3344/ROOT3343/cap5.py')
    mod=module_from_spec(spec);spec.loader.exec_module(mod)
    tests=0
    for E in (delayed_scan(),mod.fixture(),memory_fixture()):
        parsed=N.parse(E,5)
        for n in range(5):
            for T in (0,1,2,5,9):
                D=DAG(n);z=sim(D,parsed,[2+j for j in range(n)],T)
                for F in product((0,1),repeat=n):
                    want,_=exact_run(E,F,T)
                    assert D.ev(F,z)==want
                    tests+=1
    print('physical native circuit comparisons',tests)
    for a in (0,1):
        E=delayed_scan();m=4;T=m+24*a+2
        D,z,k=bounded_family(E,m,a,T)
        c=0
        for n in range(m+2):
            for F in product((0,1),repeat=m):
                inp=tuple((n>>j)&1 for j in range(k))+F
                want=n<=m and legal(F[:n]) and exact_run(E,F[:n]+TAUT*a,T)[0]
                assert D.ev(inp,z)==want;c+=1
        print('bounded family fixture',m,a,T,D.gates(),c)
        x=selector(E,4,a,1)
        assert x is not None
        F,w,Q,w2,T0,t=x
        yes,end=exact_run(E,Q,4*T0+20);assert yes and end>T0 and t==T0
        print('literal positive timeout toy',len(F),len(Q),len(w2),T0,end)
