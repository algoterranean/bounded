"""Actual historical proof/goal Code replay on GF2 exact-character raw proof."""
from syndrome_er import *
from pathlib import Path
C=[[(1,0)],[(2,0)],[(3,1)]]
z,w,A,g,st=proof_solver(2,C,3);assert z=='no'
P=A.P
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2115_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](l) for l in Path('/tmp/Z2123-codes.txt').read_text().splitlines()]
ev=nd['ev']
def idx(l):return 2*(abs(l)-1)+int(l>0)
def mask(c):return sum(1<<idx(l) for l in c)
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
bases=[mask(c) for c in P.base+P.defs];rows=[]
for c,d in zip(P.lines,P.data):
    tag,*a=d;z=mask(c)
    if tag=='input':r=[z,0,a[0],0,0]
    elif tag=='def':r=[z,0,len(P.base)+a[0],0,0]
    elif tag=='res':r=[z,1,a[0],a[1],idx(a[2])]
    elif tag=='weak':r=[z,2,a[0],0,0]
    else:raise AssertionError(tag)
    rows.append(r)
gs=[g,0];width=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs));cap=2*(A.next-1)
args=(carrier(len(rows)),carrier(width),pack(bases,width),carrier(len(bases)),pack(sum(rows,[]),width),cap)
goalargs=(carrier(1),carrier(width),args[4],carrier(len(rows)),pack(gs,width))
assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
rr=[r[:] for r in rows];rr[-1][2]=len(rr)-1
assert ev(codes[6],args[:4]+(pack(sum(rr,[]),width),args[-1]))==0
gg=gs[:];gg[-1]^=1
assert ev(codes[7],goalargs[:4]+(pack(gg,width),))==0
print('actual historical formed affine-shell refutation',len(P.base),'base clauses',len(P.defs),'extra defs',len(rows),'rows','empty goal',g,'field width',width,'PASS; two malformed rejected')
