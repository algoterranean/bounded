"""Actual native semantic alias stripping and full regenerated replay.
Prior canonical keys preserved while literal raw queries and true histories change."""
from pathlib import Path
from itertools import product
import random,sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C2001_C2008/G2004'),str(R/'C2537_C2544/R2537')]
import packed_q as Q
import native_prefix as P
sys.path.insert(0,str(R/"C3097_C3104/R3097"))
import alias
N=Q.N;alias.setup(N,P)
A=tuple(N.encode_formula([[(0,True)]]));B0=tuple(N.encode_formula([[(0,False)]]))
dif=[i for i,(a,b) in enumerate(zip(A,B0)) if a!=b]
assert len(dif)==1 and len(A)==len(B0)
j=dif[0];pre=A[:j];suf=A[j+1:];B=2;h=4
states,idx=alias.states()
nxt=len(states)
def fresh():
 global nxt
 t=nxt;nxt+=1;return t
pre_nodes=[fresh() for _ in range(len(pre)+1)]
suf_nodes=[[fresh() for _ in range(len(suf)+1)] for _ in range(B)]
groups={}
def chain(key,width):
 s=fresh();start=s;ls=[]
 for i in range(width):
  if nxt%2:fresh()
  u,v=fresh(),fresh();ls.append((s,u,v));s=u
 groups[key]=ls
 return start
roots=[chain(('r',b),B*h) for b in (0,1)]
ends=[chain(('e',j),h) for j in range(B)]
q=nxt+1
rows=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
alias.put_native(N,rows,q,states,idx,pre_nodes[0])
def row_index(s,b):return N.scan_index(s,3,(b,0,0,0,0))
def put(s,b,d,advance=False):
 rows[row_index(s,b)]=N.Row(d,(b,0,0,0,0)+(1,2 if advance else 1,1,1,1,1))
def scan(nodes,seq):
 for i,b in enumerate(seq):put(nodes[i],b+1,nodes[i+1],True)
scan(pre_nodes,pre)
for b in (0,1):
 put(pre_nodes[-1],b+1,roots[b])
 for i,(s,u,v) in enumerate(groups['r',b]):
  put(s,b+1,u);put(v,b+1,suf_nodes[i//h][0],True)
for i,ns in enumerate(suf_nodes):
 scan(ns,suf);put(ns[-1],0,ends[i])
 for s,u,v in groups['e',i]:
  put(s,0,u);put(v,0,q)
pos={g:tuple(q+1+row_index(s,g[1]+1 if g[0]=='r' else 0)*(N.width(q)+22)+N.width(q)-1 for s,u,v in ls)
     for g,ls in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[i] for pp in pos.values() for i in pp)
def mk(F):return N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def actual_core(F):
 M=mk(F)
 while M.s!=pre_nodes[0]:
  assert M.s<q;M.step();assert M.t<10*(len(F)+len(alias.H0)+1)
 assert M.h==len(F)+1 and M.head[0]==1
 C=[];i=1
 while M.tapes[0].get(i,0):
  C.append(M.tapes[0][i]-1);i+=1
 assert tuple(C)==alias.key(F)[0]
 return M.t

def buffered(K):
    # Number of consumed pending core bits emitted by mismatch/end.
    p=()
    for b in K:
        p += (b,)
        if not(alias.H0[:len(p)]==p or alias.H1[:len(p)]==p):return len(p)
    return len(p)
def prep(F):
    K,_=alias.key(F)
    return len(F)+len(K)+buffered(K)+4
npre=0
for n in range(7):
    for F in product((0,1),repeat=n):
        assert actual_core(F)==prep(F);npre+=1
for K in (A,B0,(),(1,0,1),alias.H0+(1,)):
    for n in range(4):
        for hs in product((0,1),repeat=n):
            F=alias.alias(K,hs);assert actual_core(F)==prep(F);npre+=1
def activate(g,j):
    i=j*h;E[pos[g][i]]=1;s,u,v=groups[g][i];put(s,g[1]+1 if g[0]=='r' else 0,v)
def patchbits(bits):
    for i,b in enumerate(bits):
        E[pos['e',0][i]]=b
        s,u,v=groups['e',0][i];put(s,0,v if b else u)
activate(('r',A[j]),1);activate(('r',B0[j]),0)
d=12
def actual_meta(F,record=False):
    M=mk(F);H=[Q.snap(M)] if record else None
    while M.s<q:
        M.step()
        if record:H.append(Q.snap(M))
        assert M.t<10*(len(F)+len(alias.H0)+1)+q
    K,_=alias.key(F);n=len(F);t=M.t;sign=M.s==q
    assert M.h==n+1 and tuple(M.head)==(len(K)+1,0,0,0,0)
    assert {j:v for j,v in M.tapes[0].items() if v}=={l+1:1+b for l,b in enumerate(K)} and all(not any(z.values()) for z in M.tapes[1:])
    meta=(n,t,sign,Q.shape(q,n,t),(d+1)*(t+1)+1)
    return meta,H
def clock_bit(n,t,d,j):
    length=(d+1)*(t+1)+1
    if j==length-1:return 1
    if j<0 or j>=length:return 0
    i,c=divmod(j,t+1);v=1
    for _ in range(i):v=min(t,(n+2)*v)
    return int(v==c)
ma,_=actual_meta(A);T_A=ma[1]-prep(A);assert T_A>0
def surrogate_meta(F,K,Tr,sg):
    n=len(F);t=n+len(K)+buffered(K)+4+Tr
    return n,t,sg,Q.shape(q,n,t),(d+1)*(t+1)+1
def W1(bits):
    # Odd assignments deliberately leave the old canonical prefix.
    K=A if sum(bits)%2==0 else B0
    return alias.alias(K,(1,)*sum(bits))
def W2(bits,meta):
    n,t,sg,ts,cs=meta
    # Metadata-derived shape and indexed clock gate, true for genuine
    # metadata; key tests actual residual time of A and sign.
    correct=(t-n==T_A+len(A)+buffered(A)+4 and not sg and
             ts==Q.shape(q,n,t) and clock_bit(n,t,d,d*(t+1)+t)==1)
    return alias.alias(B0 if correct else A,(0,)*((t+n)%3))
eq=[];full_eq=[];clockchecks=0;off_metadata=0
for bits in product((0,1),repeat=h):
    patchbits(bits)
    F=W1(bits);a,_=actual_meta(F)
    b=surrogate_meta(F,A,T_A,False)
    if a!=b:off_metadata+=1
    if alias.key(F)[0]==A:assert a==b
    aa=(alias.key(F)[0],alias.key(W2(bits,a))[0])
    bb=(alias.key(F)[0],alias.key(W2(bits,b))[0])
    eq.append(bb==(A,B0));full_eq.append(aa==(A,B0))
    assert eq[-1]==full_eq[-1]
    clock=Q.pack_clock(a[0],a[1],d)
    assert all(clock[i]==clock_bit(a[0],a[1],d,i) for i in range(len(clock)))
    clockchecks+=len(clock)
assert sum(eq)==8 and off_metadata>0
# Real paid Q packets on original and nonzero preserved-fiber assignment.
nativechecks=0;rowchecks=0
for bits in ((0,0,0,0),(0,0,1,1)):
    patchbits(bits);F=W1(bits);m,H=actual_meta(F,True)
    G=W2(bits,m);gm,GH=actual_meta(G,True)
    for raw,meta,H,w in ((F,m,H,()),(G,gm,GH,(0,))):
        K,_=alias.key(raw);n,t,sg,ts,cs=meta
        record=Q.build(E,raw,H,d,(0,) if sg else None)
        assert (record.n,record.t,record.yes,len(record.trace),len(record.clock))==meta
        assert Q.check_q(E,Q.mark(raw),Q.mark([1]*d),Q.mark(w),record,(q,rows))==(sg or not N.raw_verify(raw,w))
        nativechecks+=1
        # Independently build exact initial and terminal packed row bits.
        T=t;header=(q+2)*N.width(q);rowlen=q+2+n+2+15*(T+1)
        initial=Q.hot(q+2,0)+Q.hot(n+2,0)
        for _ in range(5):initial+=Q.hot(T+1,0)
        initial+=bytearray(10*(T+1))
        final=Q.hot(q+2,q if sg else q+1)+Q.hot(n+2,n+1)
        final+=Q.hot(T+1,len(K)+1)
        for _ in range(4):final+=Q.hot(T+1,0)
        for l in range(T+1):final+=Q.be(1+K[l-1] if 1<=l<=len(K) else 0,2)
        final+=bytearray(8*(T+1))
        assert len(initial)==len(final)==rowlen
        assert record.trace[header:header+rowlen]==initial
        assert record.trace[header+T*rowlen:header+(T+1)*rowlen]==final
        rowchecks+=2*rowlen
assert E==bytearray(N.serialize(rows,q,5))
assert N.parse(E,5)==(q,tuple(rows))
print('actual strip prelude exact step formula controls',npre,'q',q,
      'surrogate fibers equal',sum(eq),'/16','off-fiber metadata differences',off_metadata,
      'indexed clock bits',clockchecks,'native Q checks',nativechecks,'initial/final row bit checks',rowchecks)
