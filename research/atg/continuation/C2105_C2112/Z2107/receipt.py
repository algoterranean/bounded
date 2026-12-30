"""Actual historical formed proof/goal check of original ER splice."""
from native import run,here
V,s=run([(1,),(-1,)])
from pathlib import Path
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2107_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](l) for l in Path('/tmp/Z2107-codes.txt').read_text().splitlines()]
ev=nd['ev']
def idx(l):return 2*(abs(l)-1)+int(l>0)
def mask(c):return sum(1<<idx(l) for l in c)
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
P=V;goal=s
bases=[mask(c) for c in P.base+P.defs];rows=[]
for c,d in zip(P.lines,P.data):
    tag,*a=d;z=mask(c)
    if tag=='input':r=[z,0,a[0],0,0]
    elif tag=='def':r=[z,0,len(P.base)+a[0],0,0]
    elif tag=='res':r=[z,1,a[0],a[1],idx(a[2])]
    elif tag=='weak':r=[z,2,a[0],0,0]
    else:raise AssertionError(tag)
    rows.append(r)
gs=[goal,0];width=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
cap=2*max(abs(l) for c in P.base+P.defs for l in c)
args=(carrier(len(rows)),carrier(width),pack(bases,width),carrier(len(bases)),pack(sum(rows,[]),width),cap)
goalargs=(carrier(1),carrier(width),args[4],carrier(len(rows)),pack(gs,width))
assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
rr=[r[:] for r in rows];rr[-1][2]=len(rr)-1
assert ev(codes[6],args[:4]+(pack(sum(rr,[]),width),args[-1]))==0
gg=gs[:];gg[-1]^=1
assert ev(codes[7],goalargs[:4]+(pack(gg,width),))==0
print('actual historical formed original ER splice',len(P.base),'original raw clauses',len(P.defs),'actual fresh definition clauses',len(rows),'rows','empty goal',goal,'field width',width,'PASS; two malformed rejected',flush=True)
