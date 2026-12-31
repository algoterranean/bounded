from extension3623 import *
from random import Random
R=Random(3623)
# Independent trial division for small moduli: exact check of irreducibility tester.
def brute(h):
    e=h.bit_length()-1
    if e<1:return False
    for k in range(1,e//2+1):
        for v in range(1<<k,1<<(k+1)):
            if modpoly(h,v)==0:return False
    return True
mods=0
for e in range(1,10):
    for h in range(1<<e,1<<(e+1)):
        assert irreducible(h,e)==brute(h);mods+=1
# Exhaustive all pairs in small extension fields and x^e representation fixture.
mul_cases=0
for h in (3,7,11,19,37):
    e=h.bit_length()-1
    for a in range(1<<e):
        for b in range(1<<e):
            t=0
            for j in range(e):
                if b>>j&1:t^=a<<j
            assert mul(a,b,h)==modpoly(t,h);mul_cases+=1
# Actual original old near-split rank fixture, with a nonbase syzygy.
T=(1,0,0,1,0,1,1,1);d=(2,2,2);k=2;paid=(1,)*(k+1)
status,P=old.partition(T,d,k);assert status=='no'
n,A=axioms(T,d,paid,False)
raw=old.decode(P,n,len(A));coeff=[{m:1 for m in q} for q in raw]
ns_cases=0;maxns=0;neg=0
for h in (3,7,11,19,37,131,283,4179,65581):
    e=h.bit_length()-1
    p=[dict(q) for q in coeff]
    a=1 if e==1 else (1<<(e-1))|1
    for m in A[1]:add_to(p[0],m,a)
    for m in A[0]:add_to(p[1],m,a)
    ext=encode_ns(p,n,e,h)
    assert verify_ns(T,d,paid,ext)
    q=descend_ns(T,d,paid,ext)
    assert old.verify_paid(T,d,paid,q)
    no=[dict(v) for v in p];add_to(no[0],(),1)
    assert not verify_ns(T,d,paid,encode_ns(no,n,e,h));neg+=1
    assert not verify_ns(T,d,paid,ext+b'\x00');neg+=1
    assert not verify_ns(T,d,paid,ext[:-2]+b'\x00\x01');neg+=1
    ns_cases+=1;maxns=max(maxns,len(ext))
# Actual small nonzero tensor rank miss for PCR and supplied F4 split fixture.
def trial_pcr(T,d,k,h):
    e=h.bit_length()-1;paid=(1,)*(k+1)
    status,P=old.partition(T,d,k);assert status=='no'
    n,A=axioms(T,d,paid,True)
    oldpc=old.pc_expand(T,d,k,P);lines=[]
    for op,args,p in oldpc:
        if op=='ax':o=0
        elif op=='mul':o=1
        else:o=2;args=args+(1,1)
        lines.append((o,args,{m:1 for m in p}))
    # Use an actual original complement axiom, then scaled mixed lines.
    a=1 if e==1 else 2; ai=next(b for b in range(1,1<<e) if mul(a,b,h)==1)
    last=len(lines)-1;j=len(A)-1
    lines.append((0,(j,),A[j]));j=len(lines)-1
    p=lin(lines[last][2],lines[j][2],a,a,h)
    lines.append((2,(last,j,a,a),p));q=len(lines)-1
    lines.append((2,(q,j,ai,1),lin(p,A[len(A)-1],ai,1,h)))
    assert lines[-1][2]=={():1}
    packet=encode_pcr(lines,n,e,h);assert verify_pcr(T,d,paid,packet)
    base=descend_pcr(T,d,paid,packet);assert verify_pcr(T,d,paid,base)
    bad=list(lines);bad[-1]=(2,bad[-1][1],{})
    assert not verify_pcr(T,d,paid,encode_pcr(bad,n,e,h))
    assert not verify_pcr(T,d,paid,packet+b'\x01')
    return len(lines),len(packet),len(base)
runs=[]
D=(1,0,0,0,0,0,0,1)
for h in (3,7,11,19,37,131,283):
    runs.append(trial_pcr(D,(2,2,2),1,h))
# Replay full original root split proof with F4 coefficient field and actual complement use.
runs.append(trial_pcr(T,d,k,7))
# Guards: wrong dimensions/threshold, missing marker, huge degree, reducible h.
for packet in (b'',b'\x00',bytes(old.gamma(2)+fixedbits(0,2)+[1]) if False else bytes(list(old.gamma(2))+[0,0,1]),bytes(list(old.gamma(2**128))+[1])):
    assert not verify_ns(T,d,paid,packet) and not verify_pcr(T,d,paid,packet);neg+=2
assert not verify_ns(T,(2,2,2**200),paid,ext);neg+=1
assert not verify_ns(T,d,(1,0,1),ext);neg+=1
# Exact original equation vs widened domain, same genuine GF4 rank2 word.
w=(1,2,3,1,1,2,1,3,2,1,1,3)
_,A=axioms(T,d,paid,False)
def ev(p):
    z=0
    for m,a in p.items():
        for j in m:a=mul(a,w[j],7)
        z^=a
    return z
assert all(ev(q)==0 for q in A[:8])
assert any(ev(q)!=0 for q in A[8:])
assert all(mul(mul(a,a,7),mul(a,a,7),7)^a==0 for a in w)
print('irreducibility comparisons',mods,'multiplication comparisons',mul_cases)
print('actual split NS extensions',ns_cases,'max bits',maxns,'negative cases',neg)
print('actual PCR extensions',len(runs),'lines',sum(x[0] for x in runs),'packet bits',sum(x[1] for x in runs),'base descended bits',sum(x[2] for x in runs))
print('full F4 split PCR',runs[-1],'domain distinction',1)
