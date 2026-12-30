"""Exact finite prescribed extension rank spectrum (field-uniform ST compiler).
h(t)=(t^2+t+1)(t^3+t+1); unconditional Boolean input constraints.
Actual F2/GF32 no roots, GF4/GF8 positive paid CP witness.
"""
from pathlib import Path
import importlib.util,sys,itertools as it
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3137_C3144/Z3139'))
from st_tensor import compile_system,parse_raw,extract_solution,eval_eq
spec=importlib.util.spec_from_file_location('native_spectrum',B/'C1201/native_wrapper1130.py')
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
def mod(a,f):
    while a.bit_length()>=f.bit_length():a^=f<<(a.bit_length()-f.bit_length())
    return a
def mul(a,b,f):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    return mod(r,f)
def gcd(a,b):
    while b:a,b=b,mod(a,b)
    return a
def irr(f,e):
    if f.bit_length()!=e+1 or not(f&1):return False
    x=mod(2,f);y=x
    for j in range(1,e+1):
        y=mul(y,y,f)
        if j<=e//2 and gcd(y^x,f)!=1:return False
    return y==x
def inv(a,f):
    assert a;z=1;q=a;k=(1<<(f.bit_length()-1))-2
    while k:
        if k&1:z=mul(z,q,f)
        k>>=1;q=mul(q,q,f)
    return z
def h(t,f):
    t2=mul(t,t,f);t3=mul(t2,t,f)
    return mul(t2^t^1,t3^t^1,f)
FIELDS={1:0b11,2:0b111,3:0b1011,4:0b10011,5:0b100101,6:0b1000011}
root_counts={}
for e,f in FIELDS.items():
    assert irr(f,e)
    q=[t for t in range(1<<e)if h(t,f)==0];root_counts[e]=len(q)
    assert bool(q)==(e%2==0 or e%3==0)
assert root_counts=={1:0,2:2,3:3,4:2,5:0,6:5}
def encode_spectrum(raw):
    n,F=parse_raw(raw)
    # Boolean x_i independent even when selector switch off.
    E=[('mul',i,i,i)for i in range(n)]
    t=n;zero=n+1;one=n+2;nextid=n+3
    E.extend([('const',zero,0,None),('const',one,1,None)])
    plan=[]
    def gate(op,a,b):
        nonlocal nextid
        w=nextid;nextid+=1;E.append((op,w,a,b));plan.append((op,w,a,b));return w
    t2=gate('mul',t,t);t3=gate('mul',t2,t)
    h2=gate('add',gate('add',t2,t),one)
    h3=gate('add',gate('add',t3,t),one)
    switch=gate('mul',h2,h3)
    for C in F:
        p=one
        for i,pos in C:
            factor=gate('add',one,i)if pos else i
            p=gate('mul',p,factor)
        z=gate('mul',switch,p);E.append(('eq',z,zero,None))
    def lift(bits,t0,f):
        assert len(bits)==n and all(x in (0,1)for x in bits)
        s={i:x for i,x in enumerate(bits)};s[t]=t0;s[zero]=0;s[one]=1
        for op,w,a,b in plan:s[w]=s[a]^s[b]if op=='add' else mul(s[a],s[b],f)
        assert s[switch]==h(t0,f)
        return s
    return compile_system(E),lift,n,t,tuple(E)
def witness_bits(w,e):
    return bytes((a>>i)&1 for a in w for i in range(e))+b'\x01'
def check_word(R,w,e,f):
    if len(w)!=e*R.k*sum(R.dim)+1 or w[-1]!=1 or any(b not in (0,1)for b in w):return False
    x=tuple(sum(w[i+j]<<j for j in range(e))for i in range(0,len(w)-1,e))
    return R.check_witness(x,lambda a,b:mul(a,b,f))
# Raw contradiction (requires both x and ¬x), actual empty clause, positive unit.
cases=[([[(0,True)],[(0,False)]],False),([[]],False),([[(0,True)]],True)]
known=negative=mut=raw_sat=0;maxT=maxw=0
for C,sat in cases:
    raw=N.encode_formula(C);R,lift,n,t,E=encode_spectrum(raw)
    bits=[w for w in it.product((0,1),repeat=n)if N.raw_verify(raw,w)]
    assert bool(bits)==sat
    for e in [2,3]:
        f=FIELDS[e];t0=2;assert h(t0,f)==0
        s=lift((0,)*n,t0,f);assert all(eval_eq(eq,s,lambda a,b:mul(a,b,f))for eq in E)
        w=R.witness(s,lambda a,b:mul(a,b,f));wb=witness_bits(w,e)
        assert check_word(R,wb,e,f)and not check_word(R,wb[:-1],e,f)
        bad=bytearray(wb);bad[e*(R.dim[0]+R.dim[1])]^=1
        assert not check_word(R,bad,e,f);mut+=1
        known+=1;maxw=max(maxw,len(wb))
    for e in [1,5]:
        f=FIELDS[e]
        # Exhaust all selector field elements and all Boolean x assignments.
        # Auxiliary values uniquely determined; non-Boolean x forbidden.
        cs=[]
        for w,t0 in it.product(it.product((0,1),repeat=n),range(1<<e)):
            ss=lift(w,t0,f)
            if all(eval_eq(eq,ss,lambda a,b:mul(a,b,f))for eq in E):cs.append((w,t0))
        assert bool(cs)==sat
        if not sat:negative+=((1<<n)*(1<<e))
        else:
            w,t0=cs[0];s=lift(w,t0,f)
            cp=R.witness(s,lambda a,b:mul(a,b,f));assert check_word(R,witness_bits(cp,e),e,f)
            assert N.raw_verify(raw,w)
            raw_sat+=1
    maxT=max(maxT,len(R.T))
print('actual root counts',root_counts,'GF4/GF8 known CP words',known,'mutated reject',mut,'F2/GF32 SAT CP words',raw_sat,'UNSAT selector/Boolean assignments excluded',negative,'max dense bits',maxT,'max paid positive word bits',maxw)
