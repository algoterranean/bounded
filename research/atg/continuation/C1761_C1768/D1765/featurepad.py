"""Actual pinned raw feature-preserving tautological padding controls."""
from pathlib import Path
import importlib.util,sys,hashlib,itertools
P=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
s=importlib.util.spec_from_file_location("d1765pinned",P)
A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
def signdef(C):return A.encode(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in C))
def counts(F):
    cs=A.parse(F);assert cs is not None
    return ((len(F)-1)//3,len(cs),A.width(cs))
# Taut clauses of token widths 8,10,11 respectively, actual variable names.
T8=((0,1),(0,0))
T10=((1,1),(1,0))
T11=((0,1),(0,0),(0,1))
assert [counts(A.encode((t,)))[0] for t in (T8,T10,T11)]==[8,10,11]
def pad(F,C,W):
    """Exact token length 10*C, exactly C clauses, actual width W>=2."""
    cs=A.parse(F);r,c,w=counts(F);assert w<=W and W>=2
    # A tautological width marker, costs 2W+6 tokens.
    marker=((W-1,1),(W-1,0))
    lm=counts(A.encode((marker,)))[0];assert lm==2*W+6
    d=C-c-1;x=10*C-r-lm-8*d
    # Choose 2s+3t=x, s+t<=d. For the intended interior x.
    t=x//3
    if x-3*t==1:t-=1
    rem=x-3*t;assert rem>=0 and rem%2==0
    ss=rem//2
    assert t>=0 and ss+t<=d,(C,W,r,c,x,d,t,ss)
    G=A.encode(tuple(cs)+(marker,)+(T8,)*(d-ss-t)+(T10,)*ss+(T11,)*t)
    assert counts(G)==(10*C,C,W) and tuple(A.parse(G)[:c])==tuple(cs)
    return G
tests=truth=0
for W in (4,8,16,32):
    for C in (256,512,1024):
        P=pad(A.encode(()),C,W)
        assert A.verify(P,A.mark((0,)*W))
        # Toy digest-backed acceptance over a known positive P, NOT cryptographic signature.
        digest=hashlib.sha256(bytes(P)).digest()[0]
        bits=tuple((digest>>i)&1 for i in reversed(range(8)))
        # To fit W small, use 3 digest bits; remaining positions irrelevant.
        core=signdef(tuple(((i+1) if b else -(i+1),) for i,b in enumerate(bits[:3])))
        E=pad(core,C,W)
        assert counts(E)==counts(P)
        # All assignments on 3 core vars; extend by zeros for dummy padding.
        for z in itertools.product((0,1),repeat=3):
            accept=tuple(z)==bits[:3]
            assert A.verify(E,A.mark(z+(0,)*(W-3)))==accept;truth+=1
        # Negative core stays truly negative; any padded assignment projects.
        U=pad(signdef(((1,),(-1,))),C,W)
        for bit in (0,1):assert not A.verify(U,A.mark((bit,)+(0,)*(W-1)))
        tests+=1
print(dict(fresh_exact_feature_pairs=tests,actual_toy_Cook_truth_checks=truth,max_raw_bits=30*1024+1,
           fields="raw length, clause count, dense variable width",cryptographic_security_test=False))
