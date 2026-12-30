"""Actual historical formed receipt of automatically selected DP contractions."""
from solve import *
import sys
sys.path.insert(0,str(here.parents[1]/'C2009_C2016/D2010'))
import sparse_source as S
N=S.N
P,q,R=S.compile_source(('start',),S.sparse_step)
C=(((0,1),(1,0),(0,1)),)
F=N.encode_formula(C);K,t=S.native(P,F);K=tuple(K)
D=S.rawparse(K)
assert D==S.spec(C)[0]
clauses=[set((v+1) if b else -(v+1) for v,b in c) for c in D]
# Each physical auxiliary occurs in exactly one positive and one negative
# raw clause, discovered through polarity count, no original C labels.
active=list(range(len(clauses)))
allc=list(clauses);data=[(0,i,0,0) for i in active]
goal=None
for v in range(1,S.width(D)+1):
    pos=[j for j in active if v in allc[j]];neg=[j for j in active if -v in allc[j]]
    if len(pos)==len(neg)==1 and pos[0]!=neg[0]:
        i,j=pos[0],neg[0]
        res=(allc[i]-{v})|(allc[j]-{-v})
        if any(-x in res for x in res):continue
        k=len(allc);allc.append(res);data.append((1,i,j,2*(v-1)+1))
        active=[h for h in active if h not in (i,j)]+[k]
        if len(res)==3:goal=k
assert goal is not None and len(allc[goal])==3
# Actually exported historical ProofCode, GoalCode; not approximate checker.
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2099_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](s) for s in Path('/tmp/Z2099-codes.txt').read_text().splitlines()]
ev=nd['ev']
def mask(c):return sum(1<<(2*(abs(l)-1)+int(l>0)) for l in c)
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
bases=[mask(c) for c in clauses];rows=[[mask(c),*d] for c,d in zip(allc,data)];gs=[goal,mask(allc[goal])]
w=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
args=(carrier(len(rows)),carrier(w),pack(bases,w),carrier(len(bases)),pack(sum(rows,[]),w),2*S.width(D))
goalargs=(carrier(1),carrier(w),args[4],carrier(len(rows)),pack(gs,w))
assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
rr=[a[:] for a in rows];rr[-1][2]=len(rr)-1
assert ev(codes[6],args[:4]+(pack(sum(rr,[]),w),args[-1]))==0
gg=gs[:];gg[-1]^=1
assert ev(codes[7],goalargs[:4]+(pack(gg,w),))==0
print('actual raw source contraction formed receipt',len(bases),'bases',len(rows),'rows','goal',goal,'field width',w,'PASS; two malformed rejected')
