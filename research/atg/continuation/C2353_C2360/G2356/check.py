"""Actual delayed public-bit syndrome; finite PCM priority-mask calibration."""
from pathlib import Path
from itertools import product
from collections import Counter
from fractions import Fraction
import math
cont=Path(__file__).resolve().parents[2]
src=cont/'C2329_C2336/ROOT2335/control.py';sp={'__file__':str(src)}
s=src.read_text().split('F=enc((((0,0),(0,1)),));')[0]
s=s.replace('def compile_counter(m,j):','def compile_counter(m,j,bit):').replace('wr[0]=2;im=2','wr[0]=1+bit;im=2')
exec(s,sp)
Q,N,P,enc,compile_counter,run_native=(sp[k] for k in ('Q','N','P','enc','compile_counter','run_native'))
records=bits=neg=0
for m in range(1,5):
    for flag in (0,1):
        want=m%2;bit=want if flag else 1-want
        F=enc([[(0,want)]])
        E,ep,u=compile_counter(m,1,bit)
        # Actual marker step, no private phase yet.
        q,rows=ep;raw=Q.unmark(F);M=N.Machine(raw,5,q,lambda st,a,w:rows[N.scan_index(st,a,w)])
        M.step();marker=P.snap(M);known=dict(marker[4][0])[0]-1
        E_bad=(known-want)%2;assert known==bit
        H,z=run_native(E,ep,u,F);T=len(H)-1
        assert T==4*2**m+m+1 and all(row[4][0]==marker[4][0] for row in H[1:])
        trace=Q.fields(z)[2];stride=q+2+len(raw)+2+15*(T+1)
        off=(q+2)*N.width(q)+T*stride+q+2+len(raw)+2+5*(T+1)
        actual=P.val(trace[off:off+2])-1
        assert actual==known
        val=bool(Q.val(F,Q.mark((actual,))))
        assert bool(E_bad)==(not val)
        # Actual Q initial unmarked dummy passes; genuine submitted output determines repeat.
        assert Q.qcheck(E,u,F,bytearray(),z,ep)
        assert bool(Q.qcheck(E,u,F,Q.mark((actual,)),z,ep))==(not val)
        neg+=bool(E_bad);records+=1;bits+=len(z)
        print('actual private delay m',m,'T',T,'marker syndrome',E_bad,'literal Val',val,flush=True)
print('actual delayed Q packets',records,'bits',bits,'certified failures',neg)
# Finite-field hash density on real matched-width raw clause failures.
hashchecks=0;vectors=0
for C in [ [((0,1),),((1,0),),((2,1),)],
           [((0,1),(1,1)),((1,0),(2,1)),((2,0),(2,1))],
           [(),((2,0),(2,1))] ]:
    F=enc(C)
    for y in product((0,1),repeat=3):
        f=[int(not any(y[i]==b for i,b in cl)) for cl in C]
        assert bool(Q.val(F,Q.mark(y)))==(not any(f));vectors+=1
        for p in (2,3,5):
            vals=[sum(a*b for a,b in zip(z,f))%p for z in product(range(p),repeat=len(f))]
            support=sum(bool(x) for x in vals)
            assert support==(p-1)*p**(len(f)-1) if any(f) else support==0
            hashchecks+=len(vals)
print('actual raw clause-vector',vectors,'exact finite-field hash checks',hashchecks)
# Finite scheduled row toy; no claim global PCM or hard generator.
def S(n):return n%3!=0
def active(n):return min(12,(n+2).bit_length()-1)
def actual_output(n,j):
    # finite true hit schedules per fixed j; one-bit unit target.
    b=n%2
    return b if n<=3*j+5 and (n+j)%5==0 else 1-b
def literal_success(n,j):
    F=enc([[(0,n%2)]])
    return bool(Q.val(F,Q.mark((actual_output(n,j),))))
def certify(n,j):
    # One-sided public checksum plus early deliberately withheld negative flags.
    # False C may mean invalid but uncertified.
    return active(n)>=j and n>2*j and (actual_output(n,j)-n%2)%2!=0
selected=[];checks=0
for n in range(1,501):
    i=len(selected)+1
    if S(n) and active(n)>=i and all(certify(n,j) for j in range(1,i+1)):
        selected.append(n)
    for j in range(1,active(n)+1):
        assert not certify(n,j) or not literal_success(n,j);checks+=1
assert selected
for j in range(1,13):
    count=sum(literal_success(n,j) for n in selected)
    assert count<=j-1
print('finite P checksum mask selected',selected,'actual sound certificate checks',checks,'distinct count rows',12)
# Stronger positive envelope/count implication arithmetic on toy data:
# if fixed universal hit set finite and all active positives included, last bound max.
H={1,3,7,11,19};last=max(H)
for j in range(1,9):
    a=2**j
    hits={n for n in H if n>=a}|{max(1,a-1)}
    assert all(n<=max(last,a) for n in hits)
