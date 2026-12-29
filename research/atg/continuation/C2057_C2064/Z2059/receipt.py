"""Replay actual historical formed receipt code on the semantic palette proof premises."""
from pathlib import Path
here=Path(__file__).resolve().parent
p=here/'check.py'
ns={'__file__':str(p),'__name__':'z2059_replay'}
exec(p.read_text().split('for pub in itertools.product((0,1),repeat=2):')[0],ns)
q=here.parents[1]/'C2033_C2040/G2036/replay_export.py'
nd={'__file__':str(q),'__name__':'z2059_formed'}
exec(q.read_text().split('codes=[parse')[0],nd)
codes=[nd['parse'](s) for s in Path('/tmp/Z2059-codes.txt').read_text().splitlines()]
ev=nd['ev'];a=ns['a']
# Actual A1981 proof rows are carried in shell constructor's checker.
r=here.parents[1]/'C1977_C1984/A1981/check.py'
dd={'__file__':str(r),'__name__':'z2059_dp'}
exec(r.read_text().split('fixtures=prooflines=pairs=reject=projection=ordinary=core=0')[0],dd)
dp=dd['dp'];verify=dd['verify']
def mask(C):return sum(1<<(2*v+b) for v,b in set(C))
def carrier(n):return 0 if n==0 else 1<<(n-1)
def pack(A,w):return sum(x<<(i*w) for i,x in enumerate(A))
def check(F,log,goals):
    bases=[mask(C) for C in a.parse(F)];rows=[]
    for C,t,d in log:
        if t=='ax':rows.append([mask(C),0,d,0,0])
        else:
            i,j,v=d;rows.append([mask(C),1,i,j,2*v+1])
    gs=[x for c,i in goals for x in (i,mask(c))]
    w=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
    b=pack(bases,w);r=pack(sum(rows,[]),w);g=pack(gs,w)
    args=(carrier(len(rows)),carrier(w),b,carrier(len(bases)),r,2*a.width(a.parse(F)))
    goalargs=(carrier(len(goals)),carrier(w),r,carrier(len(rows)),g)
    assert ev(codes[6],args)==1 and ev(codes[7],goalargs)==1
    # Corrupt one exact goal mask and one final strict parent/tag.
    badgs=gs.copy();badgs[-1]^=1
    assert ev(codes[7],goalargs[:4]+(pack(badgs,w),))==0
    rr=[row[:] for row in rows];rr[-1][1]=1;rr[-1][2]=len(rr)-1
    assert ev(codes[6],args[:4]+(pack(sum(rr,[]),w),args[-1]))==0
    return len(rows),len(goals),w
F1=ns['F1'];C=a.parse(F1);log=[(frozenset(c),'ax',i) for i,c in enumerate(C[:2])]
print('actual F1 parity premise receipt:',check(F1,log,[(c,i) for i,(c,_,_) in enumerate(log)]))
for b in ((0,0,0),(1,1,1)):
    F=ns['choose'](b,0,1);d,E,good,bb=ns['charts'][F];assert bb==b
    base=d[5];cur,log,_,_=dp(F,d[4],max(len(c) for c in a.parse(base)))
    assert verify(F,log)[0] and set(cur)==set(map(frozenset,a.parse(base)))
    print('actual guarded shell core packed receipt',b,check(F,log,list(cur.items())))
print('actual exported formed proofCode/goalCode three accepted receipts and six malformed controls PASS')
