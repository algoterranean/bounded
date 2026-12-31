from oddfield import Field
import st_odd as S
import rank_odd as R
from itertools import product
def raw(clauses):return tuple(R.N.encode_formula(clauses))
# N.encode_formula returns historical raw (unmarked)
fields=[Field(3,(0,1)),Field(5,(0,1)),Field(3,(1,0,1))]
for f in fields:
    print('field',f.q, flush=True)
    # fixed q, canonical coefficients and table exhaustively validated by Field
    for a,b,c in product(range(f.q),repeat=3):
        assert f.add(f.add(a,b),c)==f.add(a,f.add(b,c))
        assert f.mul(f.mul(a,b),c)==f.mul(a,f.mul(b,c))
        assert f.mul(a,f.add(b,c))==f.add(f.mul(a,b),f.mul(a,c))
    total=pos=invalid=0
    for target in (range(f.q) if f.q==3 else [0,1,f.q-1] if f.q==5 else []):
        P=R.Reduction([target],(1,1,1),1,f)
        for w in product(range(f.q),repeat=3):
            # Native raw verifier incurs unary width and q^2 gate costs, choose
            # exhaustive F3, sampled F5/F9 actual full literal control.
            if f.q>3 and w not in [(0,1,2),(1,1,target),(f.q-1,1,1),(1,1,0)]:continue
            v=P.up(w);yes=P.cp(w)
            assert (P.down(v)==w)==yes
            total+=1;pos+=yes
        for bad in range(f.q,1<<f.bits):
            bits=[(bad>>j)&1 for j in range(f.bits)]+[0]*(2*f.bits)
            v=P.C.eval(bits)
            assert not R.N.raw_verify(P.raw,v) and P.down(v) is None
            assert P.decode(tuple(bits)+(1,)) is None
            invalid+=1
    if f.q==9:
        for target in [0,1,8]:
            P=R.Reduction([target],(1,1,1),0,f);v=P.up([]);assert (P.down(v)==())==(target==0);total+=1;pos+=target==0
    print('rank→literal',total,pos,invalid,'maxRaw',len(P.raw),flush=True)
    for cls in [[],[[(0,True)]],[[(0,False)]],[[(0,True)],[(0,False)]],[[]]]:
        src=raw(cls)
        T,lift,n=S.closure_system(src,f)
        source_count=0
        for w in product([0,1],repeat=n):
            s=lift(w,f)
            ok=R.N.raw_verify(src,w)
            # Native Val exact, standard source plan evaluated. For negative
            # source witness, equation fails (no claim exhaustive all CP).
            eqok=all(S.eval_eq(eq,{**{i:s[x]for x,i in T.central.items()},**{i:s[x]for i,x in T.copies.items()}},f) for eq in T.normalized)
            assert eqok==ok
            if ok:
                cp=T.witness(s,f)
                assert T.check_witness(cp,f)
                back=S.extract_solution(T,cp,f)
                assert tuple(back[i]for i in range(n))==w
                source_count+=1
        print('literal→rank',len(src),T.dim,T.k,source_count,flush=True)
import codec_odd as O
C=O.C
f=fields[0]
F=C.mark(raw([[(0,True)]]));v=C.mark([1]);G=O.sat_to_rank(F,f);w=O.sat_up(F,v,f)
assert O.verify(G,w,f,False) and O.sat_down(F,w,f)==v
for bad in [(),(0,),C.mark((1,0)),C.inputword([3],(1,1,1),0,f.bits,False),C.mark(C.frame([C.nb(2**500),C.nb(1),C.nb(1),(),(0,)]))]:
    assert not O.verify(bad,C.mark(()),f,False)
    assert not R.N.raw_verify(C.unmark(O.rank_to_sat(bad,f)),())
F=C.inputword([2],(1,1,1),1,f.bits,False);w=C.witnessword([1,2,1],1,f.bits,False)
assert O.verify(F,w,f,False);G=O.rank_to_sat(F,f);v=O.rank_up(F,w,f)
assert R.N.raw_verify(C.unmark(G),C.unmark(v)) and O.rank_down(F,v,f)==w
print('marked round trips 2, malformed guards 5',flush=True)
