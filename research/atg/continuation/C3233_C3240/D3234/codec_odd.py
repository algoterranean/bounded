from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3225_C3232/ROOT3231'))
import rank_codec as C
import st_odd as S
import rank_odd as R

def parse(F,f,binary):
    p=C.parse_input(F,f.bits,binary)
    return p if p is not None and all(v<f.q for v in p[0])else None

def verify(F,w,f,binary):
    p=parse(F,f,binary);wire=C.unmark(w)
    if p is None or wire is None:return False
    T,d,k=p;a,b,c=d
    if binary:
        ws=C.parseframes(wire,2)
        if ws is None:return False
        r=C.ni(ws[0]);wire=ws[1]
        if r is None or r>min(k,a*b):return False
    else:r=k
    if len(wire)!=f.bits*r*sum(d):return False
    v=C.vals(wire,f.bits)
    if any(x>=f.q for x in v):return False
    L=sum(d)
    out={}
    for l in range(r):
        q=v[l*L:(l+1)*L]
        I=[(i,x)for i,x in enumerate(q[:a])if x]
        J=[(j,y)for j,y in enumerate(q[a:a+b])if y]
        H=[(h,z)for h,z in enumerate(q[a+b:])if z]
        for i,x in I:
            for j,y in J:
                p=f.mul(x,y)
                for h,z in H:
                    t=(i*b+j)*c+h
                    out[t]=f.add(out.get(t,0),f.mul(p,z))
    return all(v==T[t]for t,v in out.items())and sum(v!=0 for v in out.values())==sum(v!=0 for v in T)

def sat_to_rank(F,f):
    raw=C.unmark(F)
    if raw is None:return C.inputword([1],(1,1,1),0,f.bits,False)
    try:T,lift,n=S.closure_system(raw,f)
    except ValueError:return C.inputword([1],(1,1,1),0,f.bits,False)
    return C.inputword(T.T,T.dim,T.k,f.bits,False)

def sat_up(F,w,f):
    raw=C.unmark(F);v=C.unmark(w)
    if raw is None or v is None or not R.N.raw_verify(raw,v):return ()
    T,lift,n=S.closure_system(raw,f)
    return C.witnessword(T.witness(lift(v,f),f),T.k,f.bits,False)

def sat_down(F,w,f):
    raw=C.unmark(F);G=sat_to_rank(F,f)
    if raw is None or not verify(G,w,f,False):return ()
    T,lift,n=S.closure_system(raw,f)
    v=S.extract_solution(T,C.vals(C.unmark(w),f.bits),f)
    return C.mark([v[i]for i in range(n)])

def rank_to_sat(F,f):
    p=parse(F,f,False)
    if p is None:return C.mark(R.N.encode_formula([[]]))
    return C.mark(R.Reduction(*p,f).raw)

def rank_up(F,w,f):
    p=parse(F,f,False)
    if p is None or not verify(F,w,f,False):return ()
    P=R.Reduction(*p,f)
    return C.mark(P.up(C.vals(C.unmark(w),f.bits)))

def rank_down(F,w,f):
    p=parse(F,f,False);v=C.unmark(w)
    if p is None or v is None:return ()
    P=R.Reduction(*p,f);a=P.down(v)
    return C.witnessword(a,p[2],f.bits,False) if a is not None else ()
