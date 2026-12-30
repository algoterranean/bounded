"""Proof-visible affine output chart; actual original-code Q fixture."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("literal1641",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
enc,mark,verify=Q.enc,Q.mark,Q.verify
# Linear affine symbolic values, low n bits coefficients, next bit constant.
# Reject unsupported nonlinear gates, rather than dropping their dependence.
def compile_affine(n,gates,outputs):
    c=1<<n;v=[1<<i for i in range(n)]
    nonlinear=0
    for gate,*ins in gates:
        if gate=="const": r=c*ins[0]
        elif gate=="xor":r=v[ins[0]]^v[ins[1]]
        elif gate=="not":r=v[ins[0]]^c
        elif gate=="and":
            a,b=(v[i] for i in ins)
            if a==0 or b==0 or a^b==c:r=0
            elif a==c or a==b:r=b
            elif b==c:r=a
            else:raise ValueError("uncertified nonlinear dependence")
        else:raise ValueError(gate)
        v.append(r)
    return [v[i] for i in outputs]
def image(n,rows):
    # Column-space basis by exact reduction; coefficient witness matrices
    # are maintained so an independently checkable span certificate results.
    offset=sum(((f>>n)&1)<<i for i,f in enumerate(rows))
    cols=[sum(((f>>j)&1)<<i for i,f in enumerate(rows)) for j in range(n)]
    piv={};basis=[];coords=[]
    for col in cols:
        v=col;t=0
        while v:
            p=v.bit_length()-1
            if p not in piv:
                piv[p]=(v,1<<len(basis));basis.append(v);break
            a,b=piv[p];v^=a;t^=b
        if v:t^=piv[v.bit_length()-1][1]
        coords.append(t)
    def expand(mask):
        x=0
        for i,b in enumerate(basis):
            if mask>>i&1:x^=b
        return x
    assert [expand(t) for t in coords]==cols
    words=[offset^expand(i) for i in range(1<<len(basis))]
    return words,basis,coords
def bits(m,x):return tuple((x>>j)&1 for j in range(m))
# Actual source reads every hypothetical witness bit to compute parity; the
# marked transport on recovery branch has image {00...0,11...1}.
n=8
gates=[("xor",0,1)]
idx=n
for j in range(2,n):
    gates.append(("xor",idx,j));idx+=1
rows=compile_affine(n,gates,[idx]*n)
assert all(f==(1<<n)-1 for f in rows)
words,basis,coords=image(n,rows)
assert len(basis)==1 and set(words)=={0,(1<<n)-1}
try:compile_affine(n,[("and",0,1)],[n])
except ValueError:pass
else:raise AssertionError("nonlinear accepted")
tauts=tuple(((i,0),(i,1)) for i in range(n))
F0=enc(tauts);F1=enc((((0,0),),((1,1),))+tauts)
K0=enc(tauts+(tauts[0],));K1=enc((((0,1),),))
E,run,q=Q.literal_lookup(((K0,0),(K1,0)))
sg={F:run(F) for F in (F0,F1,K0,K1)}
assert [sg[F][0] for F in (F0,F1,K0,K1)]==[True,True,False,False]
# Every actual raw key executes on one fixed serialized native code.
# Its deterministic true terminal record is independent of submitted witness.
B=Q.R.target(K1,0)
roster=[mark(bits(n,w)) for w in words]
assert all(verify(F0,w) for w in roster)
assert not any(verify(F1,w) for w in roster)
controls=0;recover=0;protected=0;drops=0
for F in (F0,F1):
    passes=[]
    for w in product((0,1),repeat=n+1):
        a=w[:-1];q1=verify(F,w)
        # actual suffix branch K1 on unequal first two bits, else K0.
        k=K1 if a[0]!=a[1] else K0
        parity=sum(a)%2
        challenge=(mark((1,)) if k==K1 else mark((parity,)*n)) if q1 else ()
        q2=not verify(k,challenge)
        assert not(q1 and q2);passes.append((q1,q2));controls+=1
        if q1 and k==K0:
            # Identity transport from true K0 challenge to F (only reachable F0).
            assert challenge in roster and verify(F,challenge);recover+=1
        if q1 and k==K1:
            assert verify(B,mark((0,1)));protected+=1
    assert any(x for x,y in passes) and any(y for x,y in passes);drops+=2
# exact standard ER lane for relative target, not absolute proof of F1.
A=Q.A
T={"g":[["1"],["0"]],"o":[n+1,n+2,n+1]}
v,C=A.counterexample(F1,(B,),(False,),T)
pi=A.resprove(v,C);assert pi is not None and A.check_er(v,C,pi)
print(dict(actual_code_bits=len(E),fixed_native_runs=4,source_controls=controls,
           recovery_routes=recover,protected_routes=protected,essential_core_deletions=drops,
           actual_read_bits=n,affine_image_rank=len(basis),roster_size=len(roster),
           relative_ER_steps=len(pi)))
# Guard quotient: a source may copy every unknown witness bit, but earlier
# actual branch equalities x_i=x_0 imply rank one on that branch.
def guarded_rows(n,rows,eqs):
    # equations e=0, affine bit n. RREF pivots are input variables only.
    mask=(1<<n)-1; piv={}
    for e in eqs:
        for p,v in sorted(piv.items(),reverse=True):
            if e>>p&1:e^=v
        if not e&mask:
            if e:raise ValueError("inconsistent guard")
            continue
        p=(e&mask).bit_length()-1
        for j in list(piv):
            if piv[j]>>p&1:piv[j]^=e
        piv[p]=e
    out=[]
    for f in rows:
        for p,v in sorted(piv.items(),reverse=True):
            if f>>p&1:f^=v
        out.append(f)
    return out
rows0=[1<<i for i in range(n)]
eqs=[1^(1<<i) for i in range(1,n)]
r=guarded_rows(n,rows0,eqs)
G,bas,co=image(n,r)
assert set(G)=={0,(1<<n)-1} and len(bas)==1
# exhaustively test branch equality and affine output compatibility
for x in range(1<<n):
    if all((x&e).bit_count()%2==0 for e in eqs):
        out=sum(((x&f).bit_count()%2)<<j for j,f in enumerate(r))
        assert out==x and out in G
print(dict(unguarded_copy_rank=n,guarded_copy_rank=len(bas),guard_assignments=2))
# Joint finite EF-lane check separately, after exact native record signs
# and the actual source's two guard identities specialize.
for F in (F0,F1):
    A=Q.A;G=A.Builder(n+1)
    z=n+1 if F==F0 else G.land(n+1,G.land(-1,2))
    C=G.C+[frozenset((z,)),frozenset((-z,))]
    pi=A.resprove(G.n,C);assert pi is not None and A.check_er(G.n,C,pi)
    print("joint actual specialization ER steps",len(pi))
