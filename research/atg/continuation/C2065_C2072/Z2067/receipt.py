"""Actual historical formed proof receipt for source-derived t=1 units."""
from pathlib import Path
here=Path(__file__).resolve().parent
p=here/'check.py'
ns={'__file__':str(p),'__name__':'z2067_source'}
exec(p.read_text().split('labels,v=cover(n,g,out,F1,1,1,2)')[0],ns)
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2067_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](s) for s in Path('/tmp/Z2067-codes.txt').read_text().splitlines()]
ev=nd['ev'];a=ns['a']
def mask(C):return sum(1<<(2*v+b) for v,b in set(C))
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
F=ns['F1'];C=a.parse(F);bases=[mask(c) for c in C];rows=[];gs=[]
for i,j,k,p,u,t in ns['unit_rows']:
    h=len(rows)
    # positive u parent first, negative u parent second
    rows.extend([[bases[k],0,k,0,0],[bases[j],0,j,0,0],[bases[i],0,i,0,0]])
    mid=mask(((t,1),(p,1)))
    rows.append([mid,1,h,h+1,2*u+1])
    goal=mask(((t,1),));rows.append([goal,1,h+3,h+2,2*p+1])
    gs.extend((h+4,goal))
w=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
b=pack(bases,w);r=pack(sum(rows,[]),w);g=pack(gs,w)
args=(carrier(len(rows)),carrier(w),b,carrier(len(bases)),r,2*a.width(C))
goalargs=(carrier(len(gs)//2),carrier(w),r,carrier(len(rows)),g)
assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
# corrupt actual prior reference and target mask
rr=[row[:] for row in rows];rr[-1][2]=len(rr)-1
assert ev(codes[6],args[:4]+(pack(sum(rr,[]),w),args[-1]))==0
gg=gs[:];gg[-1]^=1
assert ev(codes[7],goalargs[:4]+(pack(gg,w),))==0
print('actual formed receipt from original first raw',len(bases),'base clauses',len(rows),'proof rows',len(gs)//2,'unit goals','field width',w,'PASS; two malformed rejected')
