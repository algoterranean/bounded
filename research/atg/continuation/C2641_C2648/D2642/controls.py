import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2633_C2640/D2634'))
from arith_compiler import *
from random import Random
rng=Random(2642);physical_checks=0;transforms=0
def check(d,out,ell,y,full=False):
    global physical_checks,transforms
    assert out==d.n+len(d.rows)-1
    assert reference_table(d,ell)==y
    G=len(d.rows)+2
    code=pad(d.clone(),out,G)
    indexes=range(1<<ell) if full else {0,(1<<ell)-1,*[rng.randrange(1<<ell) for _ in range(8)]}
    for j in indexes:
        assert physical(d.n,G,code,j)==((y>>j)&1)
        physical_checks+=1
    transforms+=1
for ell in range(2,7):
    N=8;M=1<<ell;mask=(1<<M)-1
    for _ in range(4):
        y=rng.getrandbits(M)
        d=DAG(N);out=correction(d,ell,ell,min(2,ell),0,y)
        check(d,out,ell,y)
        for s in [0,1,M//2,M-1,M,M+1]:
            a,b=shift(d,out,ell,s,True);check(a,b,ell,y>>s)
            a,b=shift(d,out,ell,s,False);check(a,b,ell,(y<<s)&mask)
        if y<mask:
            a,b=carry_step(d,out,ell,y);check(a,b,ell,y+1)
        a,b=carry_step(d,out,ell,y,False);check(a,b,ell,max(0,y-1))
        q=ell-1;small=rng.getrandbits(1<<q)
        if y+small<=mask:
            a,b=add_short(d,out,ell,y,small,q,min(2,q));check(a,b,ell,y+small)
        a,b=unary_count(N,ell,rng.randrange(M+1))
        # Independent verification of interval guard by reference table
        val=reference_table(a,ell)
        assert val&(val+1)==0
        check(a,b,ell,val)
# Exact code tables for odd/even padding, including all physical bits
# and zero high suffix, from the literal previous compact reply DAG.
for N,ell,G in [(8,7,9),(8,7,10),(16,8,20),(16,8,21),(16,9,32)]:
    d=DAG(N);z,o=d.consts();out=d.neg(z)
    w=(N+G).bit_length();P=2*w*(len(d.rows)+(3 if (G-len(d.rows))%2 else 0))
    q=(P-1).bit_length();b=min(2,q)
    a,v,c,rows=padded_code_table(d,out,G,ell,q,b)
    assert c==pad(d.clone(),out,G)
    check(a,v,ell,c,True)
    print('actual reply code table',N,G,'w',w,'irregular rows',rows,'physical code bits',2*w*G,'compiled gates',len(a.rows))
print('arithmetic/actual code transforms',transforms,'physical row checks',physical_checks)
# Two-round concrete arithmetic KPT-like source depending on actual code:
# First reply solves succ of a paid unary word. Actual second target
# is msp of that very packed reply integer, not of its output table.
N=16;ell=10;G=64
d,out=unary_count(N,ell,5);d,out=carry_step(d,out,ell,31)
c0=pad(d.clone(),out,G) if len(d.rows)+2<=G else 0
# small calibration: code representation may need >G gates at this
# size; check actual target word independently before a larger paid cap.
w=(N+G).bit_length();P=2*w*(len(d.rows)+(3 if (G-len(d.rows))%2 else 0))
if len(d.rows)+2<=G and P<=(1<<ell) and 2*w*G<=(1<<ell):
    q=(P-1).bit_length()
    a,b,c,_=padded_code_table(d,out,G,ell,q,min(2,q));assert c==c0
    a,b=shift(a,b,ell,3,True);check(a,b,ell,c0>>3)
# Actual feasible fixed-gate transcript, both replies respect the
# SAME G and target prefix cap. Second target is literal msp(c0,3).
N=24;ell=19;G=16384
d=DAG(N);out,_=d.consts() # last wire is zero
c0=pad(d.clone(),out,G)
w=(N+G).bit_length();P=2*w*(len(d.rows)+(3 if (G-len(d.rows))%2 else 0))
q=(P-1).bit_length();D,v,c,_=padded_code_table(d,out,G,ell,q,min(2,q));assert c==c0
D,v=shift(D,v,ell,3,True);assert len(D.rows)+2<=G
c1=pad(D.clone(),v,G);target=c0>>3
assert c0.bit_length()<=2*w*G and c1.bit_length()<=2*w*G
points={0,1,P-1,P,P+1,P+2,2*w*G-4,2*w*G-3,2*w*G-2,(1<<ell)-1}
points.update(rng.randrange(1<<ell) for _ in range(16))
for j in sorted(points):
    assert physical(N,G,c0,j)==0
    assert physical(N,G,c1,j)==(target>>j)&1
    physical_checks+=2
print("actual two-round same-gate source",G,"reply1 compact",len(d.rows),"reply2 compact",len(D.rows),"physical sampled checks",2*len(points),"total physical",physical_checks)
