from five_to_two import *
from random import Random
# Each table is actual legal q*972 rows. Source reads each work tape
# and input symbol; mixed movements, left clamp, right growth.
def build(q,mode):
    rows=[]
    for s,a,w0,w1,w2,w3,w4 in product(range(q),range(4),range(3),range(3),range(3),range(3),range(3)):
        w=(w0,w1,w2,w3,w4)
        if mode==0:
            # Start all blank; cycle through states, read and write each
            # work symbol; stop when input exhausted.
            dest=q+(a==3 and (sum(w)%2==0)) if a==3 else (s+1)%q
            ac=tuple((w[j]+a+j+s)%3 for j in range(5))+(2,)+tuple((w[j]+j+s)%3 for j in range(5))
        elif mode==1:
            dest=q if w4==2 else 0
            ac=(1,2,0,2,2)+(1,)+(0,2,0,2,1)
        elif mode==3:
            # actual terminal/update depends on work0/work4 and input;
            # limited row alphabet keeps dense test physical.
            dest=q+1 if a==3 else q if w0==2 and w4==2 else 1-s
            ac=(2 if s else 1,1,2,1,2)+(2,)+(2 if not s else 0,0,2,1,1)
        elif mode==4:
            dest=0;ac=(0,1,2,1,2)+(1,)+(2,0,2,0,2)
        else:
            dest=q+1;ac=(1,2,1,2,1)+(0,)+(0,1,2,0,2)
        rows.append(N.Row(dest,ac))
    return N.serialize(rows,q,5)
# Mode 0 intentionally few actual row action forms? many, so avoid
# exploding finite control: mode1/2 real all five live work tracks.
checks=steps=mx=0
for mode,q in ((1,1),(2,1),(3,2),(4,1)):
    E=build(q,mode);C=Compiler(E)
    print('compiled actual source mode',mode,'running states',C.q,'native rows',len(C.table),flush=True)
    for F in ((),(0,),(1,0,1)):
        m,p=run_compare(C,F,5)
        checks+=1;steps+=m.t;mx=max(mx,p.t)
        assert p.out==[]
    if mode==1:
        w=C.wire();z=N.parse(w,2);assert z is not None and z[0]==C.q
        q2,rows=z
        m,p=run_compare(C,(1,),3,lambda s,a,v:rows[N.scan_index(s,a,v)])
        assert m.s==m.q and p.s==p.q
        print('actual materialized marked two-work code bits',len(w),'native parser and run',1,flush=True)
print('actual source/compiled physical trace comparisons',checks,'sim steps',steps,'max host elapsed',mx,flush=True)
