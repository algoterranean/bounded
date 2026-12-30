"""K-best distinct-word DAG without expanding candidate strings."""
from itertools import product
from random import Random

class DagDP:
    def __init__(self, q, K):
        self.q=q;self.K=K;self.tables={};self.nodes={};self.split={}
    def leaf(self,key,edges):
        # edges triples start,bit,end; unique node rank equals bit.
        self.nodes[key]=[0,1]
        tab={(s,t):[] for s in range(self.q) for t in range(self.q)}
        for s,b,t in edges:
            tab[s,t].append(b)
        self.tables[key]={st:sorted(set(xs))[:self.K] for st,xs in tab.items()}
    def empty(self,key):
        self.nodes[key]=[None]
        self.tables[key]={(s,t):[0] if s==t else [] for s in range(self.q) for t in range(self.q)}
    def combine(self,key,left,right,leftlen):
        a,b=self.tables[left],self.tables[right]
        per={}
        for s,t in product(range(self.q),repeat=2):
            # Rank pairs compare lex exactly; duplicates from distinct paths collapse.
            cand={(i,j) for z in range(self.q) for i in a[s,z] for j in b[z,t]}
            per[s,t]=sorted(cand)[:self.K]
        nodes=sorted(set(pair for vals in per.values() for pair in vals))
        ids={pair:i for i,pair in enumerate(nodes)}
        self.nodes[key]=nodes
        self.tables[key]={st:[ids[pair] for pair in vals] for st,vals in per.items()}
        self.split[key]=(left,right,leftlen)
    def read(self,key,rid,index):
        while key in self.split:
            l,r,L=self.split[key];i,j=self.nodes[key][rid]
            if index<L:key,rid=l,i
            else:key,rid,index=r,j,index-L
        assert index==0 and self.nodes[key][rid] in (0,1)
        return self.nodes[key][rid]

def build_length(dp,N):
    if N in dp.nodes:return
    l=N//2;r=N-l
    build_length(dp,l);build_length(dp,r)
    dp.combine(N,l,r,l)

# Ordinary NFA, check every state pair against true distinct word language.
R=Random(2572);checks=0
for q in range(1,5):
    for _ in range(32):
        edges=[(i,b,j) for i,b,j in product(range(q),(0,1),range(q)) if R.randrange(3)==0]
        N=R.randrange(1,9);K=R.randrange(1,6)
        dp=DagDP(q,K);dp.empty(0);dp.leaf(1,edges);build_length(dp,N)
        for start,end in product(range(q),repeat=2):
            words=[]
            for w in product((0,1),repeat=N):
                states={start}
                for b in w:
                    states={j for i,c,j in edges if i in states and c==b}
                if end in states:words.append(w)
            got=[tuple(dp.read(N,rid,i) for i in range(N)) for rid in dp.tables[N][start,end]]
            assert got==words[:K]
            checks+=max(1,len(got))
print("Exact distinct top-K NFA path checks:",checks)

# Giant implicit lengths, no expansion. Periodic deterministic source.
N=(1<<120)+123
dp=DagDP(3,4);dp.empty(0);dp.leaf(1,[(i,i%2,(i+1)%3) for i in range(3)]);build_length(dp,N)
ids=sorted({r for t in range(3) for r in dp.tables[N][0,t]})
assert len(ids)==1
for _ in range(3000):
    i=R.randrange(N)
    assert dp.read(N,ids[0],i)==(i%3)%2
print("Huge periodic indexed bits:",3000,"DAG nodes:",sum(map(len,dp.nodes.values())))
# Giant all-guessing NFA, lex rank j has binary j padded to length N.
dp=DagDP(1,64);dp.empty(0);dp.leaf(1,[(0,0,0),(0,1,0)]);build_length(dp,N)
ids=dp.tables[N][0,0]
checks=0
for j,rid in enumerate(ids):
    for i in [0,1,N//2,N-7,N-6,N-5,N-4,N-3,N-2,N-1]+[R.randrange(N) for _ in range(20)]:
        assert dp.read(N,rid,i)==(0 if N-i-1>=j.bit_length() else ((j>>(N-i-1))&1))
        checks+=1
print("Huge rank-indexed all-guess bits:",checks,"DAG nodes:",sum(map(len,dp.nodes.values())))

# Compressed transition schedule, position-dependent forced bits repeated blocks.
# The same block nodes are shared exponentially often, with no expanded table.
dp=DagDP(1,3)
dp.leaf('zero',[(0,0,0)]);dp.leaf('one',[(0,1,0)])
dp.combine('pair','zero','one',1)
key='pair';length=2
for s in range(100):
    nk=('double',s);dp.combine(nk,key,key,length)
    key=nk;length*=2
rid=dp.tables[key][0,0][0]
for _ in range(2000):
    i=R.randrange(length)
    assert dp.read(key,rid,i)==i%2
print("Compressed position-dependent schedule reads:",2000,"DAG nodes:",sum(map(len,dp.nodes.values())))

# ROOT2567 actual toy rectangular local CNF fixture. We only use already
# supplied witness to test exact read-validity, not to prove a compact source.
import importlib.util,contextlib,io
from pathlib import Path
p=Path(__file__).resolve().parent/'../../C2561_C2568/ROOT2567/controls.py'
spec=importlib.util.spec_from_file_location("root_toy",p)
mod=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(mod)
checks=0
for m in range(1,4):
    T=m+2;cells=m+2
    F=mod.build_explicit(m,T,cells);w=mod.direct(m,T,cells)
    # Schedule of forced bits; balanced repeated identical blocks are shared.
    dp=DagDP(1,1)
    dp.leaf((False,),[(0,0,0)]);dp.leaf((True,),[(0,1,0)])
    def build(seq):
        if seq in dp.nodes:return
        l=len(seq)//2;left=seq[:l];right=seq[l:]
        build(left);build(right);dp.combine(seq,left,right,l)
    key=tuple(w);build(key)
    rid=dp.tables[key][0,0][0]
    readw=[bool(dp.read(key,rid,i)) for i in range(len(w))]
    assert mod.sat(F,readw)
    checks+=len(w)
    for x in range(1<<m):
        for j in range(cells):
            address=(x*(T+1)+T)*cells+j
            assert bool(dp.read(key,rid,address))==w[address]
            checks+=1
print("Actual ROOT rectangular CNF witness/terminal indexed checks:",checks)

# Residue single-bit decode with actual integer powers.
checks=0
for base in (2,3):
  for q in (1,2,3,8,16,64,128):
    B=base**(q-1)
    for p in (2,3,5,7):
      for eta in (1,2,5,16,64,128):
        M=p**eta;a=2*B%M;b=3*B%M
        if a==b:
            assert B%M==0
        else:
            diff=a^b;j=(diff&-diff).bit_length()-1
            assert j<M.bit_length()
            for x in (0,1):
                r=(2+x)*B%M
                assert (((r>>j)&1)==((b>>j)&1))==bool(x)
                checks+=1
print("Actual ATA residue distinguishing-bit checks:",checks)
