"""Finite count-transfer and actual anchor leakage scanner; not a PCM proof."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction as Fr
import sys
cont=Path(__file__).resolve().parents[2]
# Reuse literal real historical physical counter/observer functions, not their checks.
src=cont/'C2321_C2328/G2324/check.py';sp={'__file__':str(src)}
exec(src.read_text().split('packets=qbits=')[0],sp)
Q,N=sp['Q'],sp['N'];machine,packet,obs=(sp[k] for k in ('machine','packet','obs'))
def forced(x):return Q.mark(N.encode_formula(tuple(((i,b),) for i,b in enumerate(x))))
def actual_bits(n):return tuple((n>>i)&1 for i in range(4))
def bad(x):return (1-x[0],)+tuple(x[1:])
# Finite toy scheduled decoders, not hard PCM generators or actual nonzero measure language.
# Actually finite success rows on all n by definition; test enough lengths to include support.
masks=[{2,3,5,7,9},{1,4,6,12},set(),{2,10,14,15,16}]
hits=heavy=checks=0;sets=[]
for j,mask in enumerate(masks):
    for c in range(1,5):
        row=set();success=set()
        for n in range(1,33):
            x=actual_bits(n);F=forced(x);Y=[]
            for z in product((0,1),repeat=4):
                y=x if n in mask and all(z[:1+j%3]) else bad(x)
                Y.append(y if Q.val(F,Q.mark(y)) else None);checks+=1
            mass=Counter(a for a in Y if a is not None)
            kappa=sum((Fr(v,len(Y))**2 for v in mass.values()),Fr(0))
            tau=Fr(1,(n+2)**c)
            if kappa>=tau:row.add(n);heavy+=1
            # Exact finite full-cube mode calibration, not actual HSG.
            if mass:
                mode=max(mass,key=lambda a:mass[a])
                if Fr(mass[mode],len(Y))>=tau/2:
                    assert Q.val(F,Q.mark(mode));success.add(n);hits+=1
        assert row<=success<=mask
        sets.append((j,c,sorted(row),sorted(success)))
        print('fixed finite scheduled row',j,'threshold',c,'heavy distinct n',len(row),'actual returned hits',len(success),'known finite bound',len(mask),flush=True)
print('finite count transfer rows',len(sets),'literal Val checks',checks,'heavy',heavy,'mode returns',hits)
# Actual complete genuine native first NO then exact terminal-observation upgrade.
# On the finite scheduled positive n only: actual F fixes all bits, decoder gets real work cells.
bits=(1,0,1,0);F=forced(bits);u=Q.mark((1,)*3);packets=0;qbits=0
E,ep=machine(bits,False);z=packet(E,ep,F,u);packets+=1;qbits+=len(z)
assert Q.qcheck(E,u,F,Q.mark(bad(bits)),z,ep)
w=obs(E,F,z);assert w==bits and Q.val(F,Q.mark(w)) and not Q.qcheck(E,u,F,Q.mark(w),z,ep)
E2,ep2=machine(bits,True);z2=packet(E2,ep2,F,u,w);packets+=1;qbits+=len(z2)
assert Q.qcheck(E2,u,F,Q.mark(bad(bits)),z2,ep2) and Q.qcheck(E2,u,F,Q.mark(w),z2,ep2)
print('actual historical observation native packets',packets,'bits',qbits)
# Instrument the exact finite G2340 repair algorithm without changing decisions.
gsrc=cont/'C2337_C2344/G2340/check.py';ss={'__file__':str(gsrc)}
exec(gsrc.read_text().split('# All 2^6')[0],ss);branch=ss['branch']
# Reuse same actual projected first-offender raw/word function from G2340; independent anchor scanner.
Omega=list(product((0,1),repeat=6));A=[];data=[]
for turn in range(5):
    Y=[branch(A,s)[0] for s in Omega]
    sample=[(a,turn%2,0,b,0,turn%2) for a,b in product((0,1),repeat=2)]
    Z=[branch(A,s)[0] for s in sample];freq=Counter(y for y in Z if y is not None)
    data.append((Y,Z))
    if not freq:break
    word=max(freq,key=lambda k:(freq[k],k));A.append(word)
assert len(A)==2
tau=Fr(1,4);leaks=0;heavystages=0;cross=0;othercollision=0
for bits in product((0,1),repeat=3):
    F=forced(bits);scanned=False;anyheavy=False
    for Y,Z in data:
        filtered=Counter(y for y in Y if y is not None and Q.val(F,Q.mark(y)))
        total=Counter(y for y in Y if y is not None)
        kappa=sum((Fr(x,len(Omega))**2 for x in filtered.values()),Fr(0))
        other=sum((Fr(x,len(Omega))**2 for x in total.values()),Fr(0))
        h=kappa>=tau
        if h:anyheavy=True;heavystages+=1
        if not h and other>=tau:othercollision+=1
        scannedhere=any(y is not None and Q.val(F,Q.mark(y)) for y in Z)
        assert not h or scannedhere
        scanned|=scannedhere
        cross+=len(Y)+len(Z)
    scanned|=any(Q.val(F,Q.mark(a)) for a in A)
    assert not anyheavy or scanned
    leaks+=scanned
print('finite adaptive repair anchor scan stages',len(data),'actual anchor comparisons bounded by',cross,'heavy anchor stages',heavystages,'other-key collision only',othercollision,'distinct scanned anchor hits',leaks)
