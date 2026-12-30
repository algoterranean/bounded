"""A concrete standard compiler for the exact PaperI flat five-tape
decision machine. It is not an object-PV proof. Literal parser and row
semantics are independently implemented from pinned PaperI.lean.
All Boolean gates have fixed fan-in and are topologically numbered.
"""
from dataclasses import dataclass
from itertools import product
import random

def parse_native(E):
    if not E or E[-1]!='1' or set(E)-{'0','1'}:return None
    raw=E[:-1]
    k=raw.find('0')
    if k<=0:return None
    q=k; w=(q+1).bit_length(); stride=w+22; body=raw[k+1:]
    if len(body)!=q*972*stride:return None
    rows=[]
    for i in range(q*972):
        r=body[i*stride:(i+1)*stride]
        d=int(r[:w],2)
        a=tuple(int(r[w+2*j:w+2*j+2],2) for j in range(11))
        if d>q+1 or max(a)>=3:return None
        rows.append((d,a))
    return q,rows

def trace_q(E):
    if not E or E[-1]!="1" or set(E)-{"0","1"}:return 1
    k=E[:-1].find("0")
    return k if k>0 else 1

def encode_native(q,rows):
    w=(q+1).bit_length()
    return '1'*q+'0'+''.join(f'{d:0{w}b}'+''.join(f'{x:02b}' for x in a) for d,a in rows)+'1'

def rowindex(s,a,w):
    off=a
    for x in w:off=3*off+x
    return s*972+off

def input_symbol(F,h):
    return 0 if h==0 else 1+int(F[h-1]) if h<=len(F) else 3

def move(h,a,cap=None):
    x=max(0,h+a-1)
    return min(x,cap) if cap is not None else x

def native_history(E,F,T):
    parsed=parse_native(E)
    q=parsed[0] if parsed else trace_q(E)
    s=0 if parsed else q+1
    h=0; heads=[0]*5; cells=[[0]*(T+1) for _ in range(5)]
    history=[]
    def save(): history.append((s,h,tuple(heads),tuple(tuple(x) for x in cells)))
    save()
    for t in range(T):
        if s<q and parsed:
            w=[cells[j][heads[j]] for j in range(5)]
            d,a=parsed[1][rowindex(s,input_symbol(F,h),w)]
            for j in range(5):cells[j][heads[j]]=a[j]
            s=d
            h=move(h,a[5],len(F)+1)
            heads=[move(heads[j],a[6+j]) for j in range(5)]
        save()
    return history

class DAG:
    def __init__(self,n):
        self.n=n; self.g=[]
        self.cache={}
        self.zero=self.add(('c',False));self.one=self.add(('c',True))
    def add(self,g):
        if g not in self.cache:
            k=self.n+len(self.g); self.g.append(g);self.cache[g]=k
        return self.cache[g]
    def neg(self,a):
        if a==self.zero:return self.one
        if a==self.one:return self.zero
        return self.add(('not',a))
    def AND(self,a,b):
        if a==self.zero or b==self.zero:return self.zero
        if a==self.one:return b
        if b==self.one or a==b:return a
        return self.add(('and',min(a,b),max(a,b)))
    def OR(self,a,b):
        if a==self.one or b==self.one:return self.one
        if a==self.zero:return b
        if b==self.zero or a==b:return a
        return self.add(('or',min(a,b),max(a,b)))
    def all(self,x):
        z=self.one
        for a in x:z=self.AND(a,z)
        return z
    def any(self,x):
        z=self.zero
        for a in x:z=self.OR(a,z)
        return z
    def hot(self,n,i):return [self.one if k==i else self.zero for k in range(n)]
    def evaluate(self,x):
        assert len(x)==self.n
        w=list(map(bool,x))
        for g in self.g:
            op,*a=g
            if op=='c':v=a[0]
            elif op=='not':assert a[0]<len(w);v=not w[a[0]]
            else:
                assert all(j<len(w) for j in a)
                v=w[a[0]] and w[a[1]] if op=='and' else w[a[0]] or w[a[1]]
            w.append(v)
        return w

def compile_native(E,L,T):
    """L is physical input word length, T is elapsed horizon.
    Generates all intermediate configuration wires and YES/NO/live outputs.
    Paper II's external checker unmarks the input before executing the
    physical machine. Thus L is raw input length; the marker is not scanned.
    """
    p=parse_native(E)
    q=p[0] if p else trace_q(E)
    dag=DAG(L)
    s=dag.hot(q+2,0 if p else q+1)
    h=dag.hot(L+2,0)
    heads=[dag.hot(T+1,0) for _ in range(5)]
    tape=[[dag.hot(3,0) for _ in range(T+1)] for _ in range(5)]
    snapshots=[]
    def save():snapshots.append((s,h,heads,tape))
    save()
    for t in range(T):
        if not p: save();continue
        frozen=dag.OR(s[q],s[q+1])
        # Read-only input positions 0=start, L+1=end, others encode one raw bit.
        scan=[h[0],dag.any(dag.AND(h[i+1],dag.neg(i)) for i in range(L)),
              dag.any(dag.AND(h[i+1],i) for i in range(L)),h[L+1]]
        wscan=[[dag.any(dag.AND(heads[j][i],tape[j][i][v]) for i in range(T+1))
                for v in range(3)] for j in range(5)]
        rs=[[] for _ in range(q+2)]
        action=[[[] for _ in range(3)] for _ in range(11)]
        for u in range(q):
            for a in range(4):
                for w in product(range(3),repeat=5):
                    pred=dag.all([s[u],scan[a]]+[wscan[j][w[j]] for j in range(5)])
                    d,acts=p[1][rowindex(u,a,w)]
                    rs[d].append(pred)
                    for j,x in enumerate(acts):action[j][x].append(pred)
        nxt=[dag.any(rs[i]+([s[i]] if i>=q else [])) for i in range(q+2)]
        flags=[[dag.any(v) for v in j] for j in action]
        def move_hot(old,fl,cap):
            # Right work-tape saturation only on unreachable overflow;
            # reachable head≤t<T before a step, so matches literal moveHead.
            out=[[dag.AND(old[i],frozen)] for i in range(cap+1)]
            for i,z in enumerate(old):
                for a in range(3):out[move(i,a,cap)].append(dag.AND(z,fl[a]))
            return [dag.any(z) for z in out]
        nh=move_hot(h,flags[5],L+1)
        nheads=[move_hot(heads[j],flags[6+j],T) for j in range(5)]
        ntape=[]
        for j in range(5):
            row=[]
            for i in range(T+1):
                keep=dag.OR(frozen,dag.neg(heads[j][i]))
                row.append([dag.OR(dag.AND(keep,tape[j][i][v]),
                                   dag.AND(heads[j][i],flags[j][v])) for v in range(3)])
            ntape.append(row)
        s,h,heads,tape=nxt,nh,nheads,ntape
        save()
    return dag,snapshots,(s[q],s[q+1],dag.any(s[:q]))

def decode_snapshot(wires,snapshot):
    def one(xs):
        yes=[i for i,x in enumerate(xs) if wires[x]]
        assert len(yes)==1
        return yes[0]
    s,h,heads,tape=snapshot
    return one(s),one(h),tuple(one(x) for x in heads),tuple(tuple(one(v) for v in x) for x in tape)

def natcode(n):
    b=bin(n)[2:];return '1'*len(b)+'0'+b

def serialize(D,out):
    G=len(D.g); b=max(1,(D.n+G).bit_length())
    records=[]
    for op,*a in D.g:
        if op=='c': tag=0; i=int(a[0]);j=0
        elif op=='not':tag=1;i=a[0];j=0
        else:tag=2 if op=='and' else 3;i,j=a
        records.append(f'{tag:02b}{i:0{b}b}{j:0{b}b}')
    return natcode(D.n)+natcode(G)+f'{out:0{b}b}'+''.join(records)

def parse_circuit(code,expected_n):
    if set(code)-{'0','1'}:return None
    pos=0
    def nat():
        nonlocal pos
        i=code.find('0',pos)
        if i<0 or i==pos:raise ValueError
        b=i-pos;pos=i+1
        if pos+b>len(code):raise ValueError
        v=code[pos:pos+b];pos+=b
        if b>1 and v[0]=='0':raise ValueError
        return int(v,2)
    try:
        n,G=nat(),nat()
        if n!=expected_n:return None
        b=max(1,(n+G).bit_length())
        if len(code)-pos != b+G*(2+2*b):return None
        out=int(code[pos:pos+b],2);pos+=b
        if out>=n+G:return None
        gs=[]
        for t in range(G):
            tag=int(code[pos:pos+2],2)
            i=int(code[pos+2:pos+2+b],2)
            j=int(code[pos+2+b:pos+2+2*b],2);pos+=2+2*b
            if tag==0:
                if i>=2 or j!=0:return None
                g=('c',bool(i))
            elif tag==1:
                if i>=n+t or j!=0:return None
                g=('not',i)
            else:
                if max(i,j)>=n+t:return None
                g=('and' if tag==2 else 'or',i,j)
            gs.append(g)
        return n,gs,out
    except ValueError:return None

def eval_serialized(parsed,x):
    if parsed is None or len(x)!=parsed[0]:return False
    w=list(map(bool,x))
    for op,*a in parsed[1]:
        w.append(a[0] if op=='c' else not w[a[0]] if op=='not' else
                 w[a[0]] and w[a[1]] if op=='and' else w[a[0]] or w[a[1]])
    return w[parsed[2]]

def branching_machine():
    q=5;rows=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                if s==0:d=1; acts=[0,1,0,1,0,2,1,1,1,1,1]
                elif s==1:d=2; acts=[a%3,(a+1)%3,a%3,2,1,2,2,1,2,1,2]
                elif s==2:d=3; acts=[w[0],a%3,w[1],w[4],2,2,0,1,0,1,0]
                elif s==3:d=q if w[0]==w[2] and a==2 else 4;acts=[w[2],w[1],2,w[3],w[0],2,1,0,1,2,1]
                else:d=q if (sum(w)+a)%2 else q+1;acts=[1,2,0,2,1,1,2,2,0,1,0]
                rows.append((d,tuple(acts)))
    return encode_native(q,rows)

def controls():
    rng=random.Random(1126)
    total=0; compilecount=0; histchecks=0; maxg=0
    cases=[]
    for q in (1,2,3):
        # Random legal tables, deliberately live and terminal transitions.
        for _ in range(3):
            rows=[(rng.randrange(q+2),tuple(rng.randrange(3) for j in range(11))) for i in range(q*972)]
            cases.append(encode_native(q,rows))
        for dest in (0,q,q+1):
            cases.append(encode_native(q,[(dest,(1,2,0,1,2,2,0,2,1,0,2))]*(q*972)))
    # Invalid code cases with missing marker/header/rows and illegal action.
    cases += [branching_machine(),'', '0','1','101',cases[0][:-1],cases[0][:-3]+'111']
    for E in cases:
        for L,T in ((0,0),(1,2),(2,3),(3,4),(4,3),(5,7)):
            D,S,out=compile_native(E,L,T)
            compilecount+=1; maxg=max(maxg,len(D.g))
            ser=serialize(D,out[0]); C=parse_circuit(ser,L)
            assert C is not None and parse_circuit(ser+"0",L) is None
            assert len(D.g)<=50000*(T+1)*(trace_q(E)+L+T+1)
            for x in product('01',repeat=L):
                F=''.join(x); w=D.evaluate(tuple(map(int,x)))
                H=native_history(E,F,T)
                for t,snap in enumerate(S):
                    assert decode_snapshot(w,snap)==H[t], (L,T,t)
                    histchecks+=1
                q=parse_native(E)[0] if parse_native(E) else trace_q(E)
                st=H[-1][0]
                assert tuple(w[i] for i in out)==(st==q,st==q+1,st<q)
                assert eval_serialized(C,tuple(map(int,x)))==(st==q)
                total+=1
    print(f'{compilecount} native trajectory circuits, {total} exhaustive input/terminal checks, {histchecks} exact chronological configuration comparisons, maximum gates {maxg}')

if __name__=='__main__':controls()
