"""Actual historical formed proof/goal receipts including triple dead image."""
from pathlib import Path
from actual import *
here=Path(__file__).resolve().parent
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2091_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](s) for s in Path('/tmp/Z2091-codes.txt').read_text().splitlines()]
ev=nd['ev']
def mask(C):return sum(1<<(2*v+b) for v,b in set(C))
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
def receipt(F,rows,gs,name):
    C=a.parse(F);bases=[mask(c) for c in C]
    w=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
    b=pack(bases,w);r=pack(sum(rows,[]),w);g=pack(gs,w)
    args=(carrier(len(rows)),carrier(w),b,carrier(len(bases)),r,2*a.width(C))
    goalargs=(carrier(len(gs)//2),carrier(w),r,carrier(len(rows)),g)
    assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
    rr=[row[:] for row in rows];rr[-1][2]=len(rr)-1
    assert ev(codes[6],args[:4]+(pack(sum(rr,[]),w),args[-1]))==0
    gg=gs[:];gg[-1]^=1
    assert ev(codes[7],goalargs[:4]+(pack(gg,w),))==0
    print(name,'actual formed receipt',len(bases),'base clauses',len(rows),'proof rows',len(gs)//2,'exact goals','width',w,'PASS; two malformed rejected',flush=True)
bases=[mask(c) for c in a.parse(F2)];rows=[];gs=[]
for i,j,p,c in proof:
    h=len(rows);rows.extend([[bases[j],0,j,0,0],[bases[i],0,i,0,0]])
    r=mask(c);rows.append([r,1,h,h+1,2*p+1]);gs.extend((h+2,r))
receipt(F2,rows,gs,'source F2 projection')
bases=[mask(c) for c in a.parse(deadRaw)]
rows=[[b,0,i,0,0] for i,b in enumerate(bases)]
rows.append([mask(((1,1),)),1,0,1,1])
rows.append([0,1,3,2,3])
receipt(deadRaw,rows,[4,0],'dead triple to empty')
